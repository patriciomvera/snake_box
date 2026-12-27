import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (lf 1384489) (lf 98530627489893313900199942) (lf 15235375275)) (node (node (lf 927837191354318982) (lf 15435874309) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 16040714439) (lf 1153052362329948336)) (node (node (lf 118209782145171) (lf 16912621692) (lf 118209782145171) (lf 118209782145171)) (lf 101716973658265) (lf 121510733439179) (lf 3227907)) (node (node (lf 6375596055) (lf 17046683720) (lf 6375596055) (lf 6375596055)) (lf 69823216672799) (lf 1603338648727093284) (lf 3424565))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (lf 128104447402121) (lf 44535120437257) (lf 15906676941)) (node (node (lf 12013707411) (lf 12080701492) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 14698569923) (lf 136904835801273)) (node (node (lf 119307280507029) (lf 98967321215016) (lf 119307280507029) (lf 119307280507029)) (lf 103916399583387) (lf 139103053717661) (lf 3260685)) (node (node (lf 2214830105) (lf 136354072559706) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 1612349146718330950) (lf 3408193))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 756683911430455428) (lf 756683911430455428)) (lf 102266259734699) (lf 981897982156300482) (lf 1648386740299874350)) (node (node (lf 86321931657363) (lf 15436144742) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 990910679573102740) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 117659824472116) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 69825364451415) (lf 3227927)) (node (lf 55528894341157) (lf 14161633475) (lf 1908841) (lf 3490121))) (node (node (node (lf 918828892453732484) (lf 12080021509) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906250925) (lf 1695823) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 12483436602) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 972895731106496662) (lf 141304358756543)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 1135011022429913260) (lf 6376005665) (lf 3227943)) (node (lf 30239724199971) (lf 125908377182403) (lf 15638257833) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 127007486173379) (lf 129757540335786)) (node (node (lf 401425) (lf 16912449541) (lf 401425) (lf 401425)) (lf 16040452263) (lf 5436465229) (lf 1859763)) (node (node (lf 7896026202252887867526) (lf 98966247473176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 833265998702641304) (lf 122610245001371) (lf 3482023)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 130307497681093) (lf 3359031))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (lf 128105521225897) (lf 12101532530700077023240) (lf 16980484325)) (node (node (lf 12013756563) (lf 12483354682) (lf 12013756563) (lf 12013756563)) (lf 837769598330101906) (lf 22817710100) (lf 136904768684216)) (node (node (lf 119309428007061) (lf 116559507521576) (lf 119309428007061) (lf 119309428007061)) (lf 102816351084699) (lf 1135028616763637916) (lf 3211535)) (node (node (lf 88521290514576) (lf 136354743648356) (lf 88521290514576) (lf 88521290514576)) (lf 175926021586976) (lf 1612349146650951718) (lf 3522881))) (node (node (node (lf 368669) (lf 3506559) (lf 368669) (lf 368669)) (lf 3288703013) (lf 7315497029) (lf 1958063)) (node (node (lf 117108525670547) (lf 16912539772) (lf 117108525670547) (lf 117108525670547)) (lf 828761849185206420) (lf 1540282755446259734) (lf 140754468831452)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 8389107757) (lf 122610245099727) (lf 3424537)) (node (lf 125905692598437) (lf 46734143692867) (lf 66527500755017) (lf 3178833))) (node (node (node (lf 385055) (lf 12482723845) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 6375989319) (lf 17248936169)) (node (node (lf 47832447049751) (lf 14228267092) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 119311441764505) (lf 140754602934462)) (node (node (lf 10805813397) (lf 119859250413626) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 23622975520) (lf 3408169)) (node (lf 88858040197222780681601030) (lf 1026937276495052932) (lf 136904835899561) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (lf 10920940892388331929636) (lf 1035941177349128326) (lf 68726792429613)) (node (node (lf 1450129) (lf 1187847) (lf 1450129) (lf 1450129)) (lf 3288719401) (lf 114912791199888) (lf 25233924200)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (lf 1116994424494424216) (lf 990912328639266970) (lf 3178761)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (lf 140200551833759) (lf 130307497435301) (lf 3506487))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 13893214411) (lf 16980484269)) (node (node (lf 46731190509587) (lf 14228185172) (lf 46731190509587) (lf 46731190509587)) (lf 169328817643540) (lf 121510599237781) (lf 1024059)) (node (node (lf 7969822190145161576596) (lf 126455112319016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846779546229620890) (lf 6376087631) (lf 3326223)) (node (node (lf 1306066984232058915) (lf 138553901154406) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1450199766641705027) (lf 131407143526599) (lf 3195205))) (node (node (node (lf 1417361) (lf 1106053) (lf 1417361) (lf 1417361)) (lf 7315234853) (lf 15906480331) (lf 17114718415)) (node (node (lf 117110136316053) (lf 10201735192) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 120409073868947) (lf 12214403126) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 140202699612319) (lf 3195163)) (node (lf 1026915284316102788) (lf 55531042021443) (lf 66527500738601) (lf 3391829))) (node (node (node (lf 1433745) (lf 14227767301) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 14027448523) (lf 17248919785)) (node (node (lf 87421443301523) (lf 14630920282) (lf 87421443301523) (lf 87421443301523)) (lf 855785096552431766) (lf 119311374647448) (lf 17249067261)) (node (node (lf 14832345237) (lf 138550948364346) (lf 14832345237) (lf 14832345237)) (lf 8523341883) (lf 1892579) (lf 3522857)) (node (lf 127005338443943) (lf 47833655337027) (lf 16040960203) (lf 3440993)))) (node (node (node (node (lf 565253) (lf 3211631) (lf 565253) (lf 565253)) (lf 97318121824421) (lf 44535120453701) (lf 2072813)) (node (node (lf 1812127763) (lf 10201653272) (lf 1812127763) (lf 1812127763)) (lf 11879686313) (lf 14295916691) (lf 25233924200)) (node (node (lf 1261021641035644936) (lf 126454038577176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105016045559979) (lf 121510733455517) (lf 3293449)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196232862) (lf 1062975421309026468) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 120410416439491) (lf 69826438291535)) (node (node (lf 46732801155093) (lf 14630838362) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740197) (lf 8117540287063797563540) (lf 1702429936700833850)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 8523604055) (lf 3227925)) (node (node (lf 55528894275619) (lf 139654889193596) (lf 55528894275619) (lf 55528894275619)) (lf 15235326147) (lf 8781695141208057757862) (lf 3375433))) (node (node (node (lf 1679493) (lf 10200743941) (lf 1679493) (lf 1679493)) (lf 12684992683) (lf 14832738501) (lf 16040911023)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 170427993604118) (lf 118211661586583) (lf 69826438225983)) (node (node (lf 981886983818403986) (lf 125356540198966) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 1004422578034032798) (lf 3227941)) (node (lf 56627600613411) (lf 55531042086981) (lf 15638257893) (lf 3539285))) (node (node (node (lf 1695879) (lf 14630469637) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 13893198023) (lf 17248886961)) (node (node (lf 118208171548823) (lf 15436226662) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297269) (lf 1558297154224209946) (lf 3162371)) (node (node (lf 2214846487) (lf 14630469704) (lf 2214846487) (lf 2214846487)) (lf 8523341871) (lf 59930430971941) (lf 3260721)) (node (lf 1035923583082487942) (lf 56630687899719) (lf 15906463915) (lf 3375461))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 98531217785703672605851654) (lf 130857723248842)) (node (node (lf 1187857) (lf 15436128358) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 16040845519) (lf 1153052362061512880)) (node (node (lf 118209782210711) (lf 17046683665) (lf 118209782210711) (lf 118209782210711)) (lf 136901614280873) (lf 121510733439131) (lf 3350935)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 96114251522628260181950494) (lf 13134568226422339960868) (lf 3473717))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 12101532530700077023300) (lf 15906676909)) (node (node (lf 10403111059) (lf 12214255623) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 14698569875) (lf 140754200363224)) (node (node (lf 119307817394327) (lf 100066832859176) (lf 119307817394327) (lf 119307817394327)) (lf 105015911276715) (lf 1135028616763703500) (lf 3293453)) (node (node (lf 270365) (lf 138553095848026) (lf 270365) (lf 270365)) (lf 4094042145) (lf 1612349146718330918) (lf 3440961))) (node (node (node (lf 237585) (lf 3359103) (lf 237585) (lf 237585)) (lf 1417261) (lf 1679437) (lf 1958119)) (node (node (lf 99516071190675) (lf 16643981319) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 1761367) (lf 141304224653501)) (node (node (lf 120407194837147) (lf 119858847760436) (lf 120407194837147) (lf 120407194837147)) (lf 4094074925) (lf 69825364418639) (lf 3277079)) (node (lf 88253503491431971867082756) (lf 15235375299) (lf 66527500755045) (lf 3539273))) (node (node (node (lf 253969) (lf 12080685108) (lf 253969) (lf 253969)) (lf 12684992677) (lf 5436465223) (lf 16040960233)) (node (node (lf 47830836387863) (lf 589841) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091751) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 10537361557) (lf 12482838586) (lf 10537361557) (lf 10537361557)) (lf 1135011022429913244) (lf 23623090256) (lf 3309863)) (node (lf 56628003266595) (lf 125908377247941) (lf 136904835915945) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (lf 57727649128487) (lf 127008023044291) (lf 130857051963562)) (node (node (lf 663569) (lf 16912523388) (lf 663569) (lf 663569)) (lf 16040583343) (lf 5436465225) (lf 1728691)) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1116994424628740264) (lf 999920078253867210) (lf 3514795)) (node (node (lf 14966595743) (lf 136353669906516) (lf 14966595743) (lf 14966595743)) (lf 140200551866543) (lf 125909316706469) (lf 3408183))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (lf 128105521160329) (lf 12101532530700077006856) (lf 15906676941)) (node (node (lf 7748434236364146507923) (lf 589831) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 186922681532436) (lf 1153058409375531192)) (node (node (lf 119309428072601) (lf 117659019165736) (lf 119309428072601) (lf 119309428072601)) (lf 855787295844221098) (lf 1135028616360984732) (lf 3244303)) (node (node (lf 88521290481808) (lf 138553766936676) (lf 88521290481808) (lf 88521290481808)) (lf 175925887369248) (lf 128108608643271) (lf 3547567))) (node (node (node (lf 630813) (lf 3539327) (lf 630813) (lf 630813)) (lf 4094042157) (lf 14027432139) (lf 17114718439)) (node (node (lf 117110136283283) (lf 17046683655) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 188022797295638) (lf 140754468831420)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 8389107741) (lf 140202699612375) (lf 3473689)) (node (lf 125906229469349) (lf 55530236715075) (lf 66527500754985) (lf 3211601))) (node (node (node (lf 647199) (lf 12483338298) (lf 647199) (lf 647199)) (lf 1433647) (lf 7449731143) (lf 16040927441)) (node (node (lf 84022336846697872777953286) (lf 14362001425) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552530086) (lf 136903762043033) (lf 1153061708313116862)) (node (node (lf 12684894365) (lf 125356808634426) (lf 12684894365) (lf 12684894365)) (lf 4228341815) (lf 15504023779) (lf 3424553)) (node (lf 88859811084653856798556166) (lf 8412670172895966150788) (lf 16712016041) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 3195245) (lf 73733) (lf 73733)) (lf 10920940888539839889416) (lf 1035945575395639430) (lf 1639370194458083372)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 14430150867) (lf 25233924200)) (node (node (lf 13745439023113) (lf 117657945423896) (lf 13745439023113) (lf 13745439023113)) (lf 1531963) (lf 999919527894007962) (lf 3211529)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 860289795624386718) (lf 1062977070778040516) (lf 3522871))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 120410282221763) (lf 139104127590605)) (node (node (lf 46732801122323) (lf 14362001415) (lf 46732801122323) (lf 46732801122323)) (lf 169328347742228) (lf 119311307415701) (lf 1040475)) (node (node (lf 7969822186296669536392) (lf 136350717116456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855786745484361882) (lf 8523604059) (lf 3522835)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 131407143297191) (lf 3211591))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 7315365933) (lf 14027432133) (lf 17114718383)) (node (node (lf 117110136348821) (lf 11274616849) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036613654) (lf 119311441748167) (lf 8523735135)) (node (node (lf 837756402579759250) (lf 116560447045686) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 140202699579599) (lf 3277083)) (node (lf 1026919682631049348) (lf 46734412161093) (lf 57731139051561) (lf 3424597))) (node (node (node (lf 1695889) (lf 14228168788) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 14027448519) (lf 15906709713)) (node (node (lf 100615582834835) (lf 15301640209) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 136354006220952) (lf 17249067257)) (node (node (lf 14832607389) (lf 139650460008506) (lf 14832607389) (lf 14832607389)) (lf 4228309039) (lf 15504007363) (lf 3178801)) (node (lf 127005875314855) (lf 56629748359235) (lf 16040960171) (lf 3490145)))) (node (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (lf 128104447402149) (lf 40136939708425) (lf 1941709)) (node (node (lf 1234000593027235859) (lf 11274616839) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 797232803100295312) (lf 14698602707) (lf 141303956185305)) (node (node (lf 1261025489527685128) (lf 136349643374616) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105016045559963) (lf 139103053766861) (lf 3178765)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 1144019320927797406) (lf 1062977070777794724) (lf 3277119))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745468587) (lf 13893198019) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 15301640199) (lf 46732801187861) (lf 46732801187861)) (lf 101716973740181) (lf 990910679573217428) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124061) (lf 6376054815) (lf 3277077)) (node (lf 29140078370853) (lf 13624729795) (lf 1044962122311188646) (lf 3408201))) (node (node (node (lf 1417373) (lf 10201636888) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 15906480325) (lf 17114718415)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 1144036915530088606) (lf 3309861)) (node (lf 30239724216359) (lf 97926681079912863791333380) (lf 136904835916005) (lf 3359063))) (node (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 14966972619) (lf 1153052362330144976)) (node (node (lf 118209782161559) (lf 16643981329) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 122610379350227) (lf 3187075)) (node (node (lf 4228128799) (lf 15301640264) (lf 4228128799) (lf 4228128799)) (lf 8523341855) (lf 59930162274341) (lf 3309873)) (node (lf 1035927981128999046) (lf 47834057990211) (lf 16040878283) (lf 3391845))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 98531217821735768159698950) (lf 130857723248810)) (node (node (lf 139273) (lf 16643981317) (lf 139273) (lf 139273)) (lf 16040452267) (lf 8781650092566125297862) (lf 1153051262549885104)) (node (node (lf 6715326495144419672198) (lf 17046839422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614280857) (lf 121510733373595) (lf 3416479)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 130307766132963) (lf 3506485))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (lf 128105521160357) (lf 12101424440460528091144) (lf 16980484301)) (node (node (lf 12013723795) (lf 12214919222) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 1744981) (lf 140754200363192)) (node (node (lf 101715094462601) (lf 102265856147496) (lf 101715094462601) (lf 101715094462601)) (lf 105015911276699) (lf 995415378645057692) (lf 3326221)) (node (node (lf 270361) (lf 139652607492186) (lf 270361) (lf 270361)) (lf 175926021685296) (lf 1612345848116068390) (lf 3473729))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (lf 3288703019) (lf 5436448837) (lf 2089199)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 52232641372183) (lf 141304224522429)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 69825364418591) (lf 3375385)) (node (lf 88255274378863047984037892) (lf 8338874188302428700867) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 385041) (lf 12214255621) (lf 385041) (lf 385041)) (lf 15906218149) (lf 6376005711) (lf 17248936173)) (node (node (lf 47832447000599) (lf 1187912) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 999917328870719638) (lf 140754603065566)) (node (node (lf 12684861595) (lf 116560715481146) (lf 12684861595) (lf 12684861595)) (lf 1135011022429847708) (lf 23623090208) (lf 3326247)) (node (lf 56628540137507) (lf 954875284410613892) (lf 16712016101) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 127008023109831) (lf 1941613)) (node (node (lf 1187977) (lf 17046683653) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 5436448841) (lf 15168323762)) (node (node (lf 7896026205551422750854) (lf 102264782405656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1116994424628740248) (lf 999920078253867162) (lf 3547567)) (node (node (lf 10671579287) (lf 138552693194836) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 130307766132933) (lf 3424567))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 1663051) (lf 15906676909)) (node (node (lf 1220629) (lf 1105992) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 186922681532436) (lf 1040509)) (node (node (lf 6789122479188201341064) (lf 119858042454056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 1826911) (lf 3260687)) (node (node (lf 88521156264080) (lf 139653278580836) (lf 88521156264080) (lf 88521156264080)) (lf 1597507) (lf 128108608643239) (lf 3391811))) (node (node (node (lf 9887797121271134814212) (lf 1105925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315267629) (lf 13758980293) (lf 16040911055)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 188022327394326) (lf 140754468700348)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810909) (lf 122610245099679) (lf 3490073)) (node (lf 125906229502117) (lf 46734412128323) (lf 57731273269289) (lf 3342673))) (node (node (node (lf 9961593105864873607174) (lf 589829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 7449862223) (lf 16040927409)) (node (node (lf 84023517438318590189256710) (lf 14362484822) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552530070) (lf 136903762026649) (lf 140203706269886)) (node (node (lf 14832378013) (lf 126456320278586) (lf 14832378013) (lf 14832378013)) (lf 4228341807) (lf 1876195) (lf 3457321)) (node (lf 88859811120685952419553286) (lf 1026937276964839556) (lf 1117020816129425576) (lf 3375457)))) (node (node (node (node (lf 172037) (lf 3309933) (lf 172037) (lf 172037)) (lf 10920940892388331929608) (lf 1035945575865442438) (lf 1639378441399271468)) (node (node (lf 1204243) (lf 1187975) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 14698586323) (lf 3080313)) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (lf 11584834534455803985946) (lf 121510733455565) (lf 3227913)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 1144019321196298414) (lf 1062977070778040484) (lf 3391803))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 13758980291) (lf 139104127590573)) (node (node (lf 29139004497941) (lf 14362402902) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 121510330671253) (lf 1040443)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 6376087583) (lf 3178773)) (node (node (lf 29139809902627) (lf 138555109113976) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 1071984270166999238) (lf 3227975))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 14832771277) (lf 17114718439)) (node (node (lf 6641530511650192507012) (lf 11275477032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 170428463505446) (lf 122610110881991) (lf 8523735103)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 140202699579551) (lf 3391779)) (node (lf 1368103) (lf 55530505183301) (lf 66527500509225) (lf 3473749))) (node (node (node (lf 1302663) (lf 14362001413) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 14966989007) (lf 17248919729)) (node (node (lf 118207768879251) (lf 15302008932) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974313) (lf 136354006204568) (lf 17249050873)) (node (node (lf 8117414157133615939732) (lf 14227767368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228309023) (lf 1859779) (lf 3211569)) (node (lf 127005875364007) (lf 47834058006599) (lf 15906660555) (lf 3514795)))) (node (node (node (node (lf 1220741) (lf 3309935) (lf 1220741) (lf 1220741)) (lf 101716705222823) (lf 44535120453641) (lf 1941677)) (node (node (lf 10134659219) (lf 11275395112) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14430134467) (lf 141303956185273)) (node (node (lf 1261025489527668744) (lf 138548666662936) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399648939) (lf 139103053766813) (lf 3195149)) (node (node (lf 2214846489) (lf 125358956118106) (lf 2214846489) (lf 2214846489)) (lf 4228358193) (lf 1892455) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12550774955) (lf 14698537163) (lf 1648386740300070958)) (node (node (lf 83417800140907063963435012) (lf 15301927012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 99517816152213) (lf 972894631594852500) (lf 8389500989)) (node (node (lf 10404369013426501156891) (lf 12080185396) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389107771) (lf 8523604047) (lf 3162391)) (node (lf 55528357437477) (lf 14161600707) (lf 1071984270166769830) (lf 3424585))) (node (node (node (lf 1679517) (lf 11274616837) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 15906611405) (lf 17114718383)) (node (node (lf 30238247673875) (lf 12215001142) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091763) (lf 999917878962176198) (lf 141304358887647)) (node (node (lf 2214830101) (lf 136351656640566) (lf 2214830101) (lf 2214830101)) (lf 139100905971869) (lf 1144036915530023070) (lf 3162407)) (node (lf 56628003282983) (lf 117111747289283) (lf 128108608659625) (lf 3408215))) (node (node (node (lf 1695903) (lf 15301640197) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 16040714443) (lf 1153052362330144944)) (node (node (lf 100615985488019) (lf 16644186232) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 122610379350219) (lf 3195139)) (node (node (lf 2080595991) (lf 15435874376) (lf 2080595991) (lf 2080595991)) (lf 69823216705591) (lf 1603340847951945796) (lf 3375413)) (node (lf 8486322024707362447494) (lf 56630687883331) (lf 16040878251) (lf 3424613))))) (node (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 57727112241189) (lf 118211393151171) (lf 130857723052202)) (node (node (lf 270353) (lf 16644087928) (lf 270353) (lf 270353)) (lf 12819226791) (lf 1712209) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614182553) (lf 122610245066955) (lf 3449251)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 105015911309471) (lf 128108474425541) (lf 3522869))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (lf 128104447385737) (lf 12101532526851584983048) (lf 16980484269)) (node (node (lf 14161207443) (lf 12482723847) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 22817710148) (lf 140754200232120)) (node (node (lf 119309428007063) (lf 11274879016) (lf 119309428007063) (lf 119309428007063)) (lf 105015911211163) (lf 1135028616763703452) (lf 3162383)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 175926021685280) (lf 13208364209916567142438) (lf 3506497))) (node (node (node (lf 630801) (lf 3441023) (lf 630801) (lf 630801)) (lf 7315234859) (lf 7315529805) (lf 1958095)) (node (node (lf 99516339626131) (lf 16912449543) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 188022797295686) (lf 139104127525053)) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (lf 8389107765) (lf 105785658223678075989245982) (lf 3408153)) (node (lf 99517413531813) (lf 1613893) (lf 57731273498665) (lf 3440975))) (node (node (node (lf 647185) (lf 12214902838) (lf 647185) (lf 647185)) (lf 15906349229) (lf 7449747535) (lf 16040960177)) (node (node (lf 47832446984211) (lf 14227767313) (lf 47832446984211) (lf 47832446984211)) (lf 105015642841239) (lf 136903762043093) (lf 140754603065534)) (node (node (lf 14832345243) (lf 117660227125306) (lf 14832345243) (lf 14832345243)) (lf 1135011022027194524) (lf 193520355377184) (lf 3375401)) (node (lf 56628540203047) (lf 1026932878448541828) (lf 15638241449) (lf 3359067)))) (node (node (node (node (lf 106662426886276) (lf 3539303) (lf 106662426886276) (lf 106662426886276)) (lf 10920688686960707141640) (lf 963883583311200390) (lf 68726792429645)) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 12396576851988690042896) (lf 2039929)) (node (node (lf 1253401) (lf 10201137176) (lf 1253401) (lf 1253401)) (lf 1116994424628641944) (lf 999920078253801626) (lf 3383707)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (lf 140200551833775) (lf 128108474179749) (lf 3473719))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 1486237360290627659) (lf 16980484301)) (node (node (lf 29138736029715) (lf 14227767303) (lf 29138736029715) (lf 29138736029715)) (lf 169328817643556) (lf 121510599237829) (lf 1024091)) (node (node (lf 7969714099905612644488) (lf 125355600674856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 6376087639) (lf 3293455)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 4765294659) (lf 131407277777095) (lf 3490115))) (node (node (node (lf 1286289) (lf 1089543) (lf 1286289) (lf 1286289)) (lf 4094009381) (lf 14832738507) (lf 16040911023)) (node (node (lf 117108525703317) (lf 10200743953) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 1540282755446259734) (lf 139104060407996)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 95509714816837451367415836) (lf 140202699612367) (lf 3522841)) (node (lf 810742502202318980) (lf 55530505150531) (lf 66527500738633) (lf 3375445))) (node (node (node (lf 1302673) (lf 1089608) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 100949364644900102929465414) (lf 17248936113)) (node (node (lf 84023517546408279781031942) (lf 14630469649) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 828762948696850582) (lf 136354006221012) (lf 141304359002361)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (lf 4228341791) (lf 15369789635) (lf 3506473)) (node (lf 100617059377319) (lf 1630279) (lf 16040960227) (lf 3408225)))) (node (node (node (node (lf 303109) (lf 3342701) (lf 303109) (lf 303109)) (lf 10920940892388331913224) (lf 8486466157489704943750) (lf 1941733)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 14295916739) (lf 25233924200)) (node (node (lf 1261025489527685140) (lf 125354526933016) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105016045559987) (lf 139103053766869) (lf 3260681)) (node (node (lf 14966841503) (lf 136353804124246) (lf 14966841503) (lf 14966841503)) (lf 1144019321196298398) (lf 1044961022799544484) (lf 3277117))) (node (node (node (lf 40134926082057) (lf 3309947) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 14698520779) (lf 1957999)) (node (node (lf 46731190542357) (lf 14630469639) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447603) (lf 990910679573217476) (lf 745531)) (node (node (lf 7969822190145161560200) (lf 139649252048936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124085) (lf 6376054863) (lf 3195157)) (node (node (lf 55528088969251) (lf 139654620758136) (lf 55528088969251) (lf 55528088969251)) (lf 14161584323) (lf 1071984270166999206) (lf 3260743))) (node (node (node (lf 1417349) (lf 1187973) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 15906513101) (lf 16040911055)) (node (node (lf 7822122132367603810436) (lf 12080021521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 170428463505430) (lf 122610110881943) (lf 8523604031)) (node (node (lf 981886983952629915) (lf 119858981978166) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021037) (lf 1144036915530088654) (lf 3195173)) (node (lf 30239321546787) (lf 55531042054213) (lf 13282196222757233557544) (lf 3490133))) (node (node (node (lf 1433735) (lf 14362386518) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 16040730831) (lf 17248886993)) (node (node (lf 100615985504407) (lf 15435874321) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 1794139) (lf 141304291885304)) (node (node (lf 1302559) (lf 14362001480) (lf 1302559) (lf 1302559)) (lf 8523341879) (lf 1876069) (lf 3244337)) (node (lf 819750800968704134) (lf 56630151028807) (lf 15906660523) (lf 3539297)))) (node (node (node (node (lf 1351813) (lf 3342703) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 57729796874309) (lf 16980484325)) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 14430134419) (lf 141303956054201)) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (lf 103916399648923) (lf 139103053717709) (lf 3244301)) (node (node (lf 270367) (lf 126458467762266) (lf 270367) (lf 270367)) (lf 4228358177) (lf 61029808136231) (lf 3375425))) (node (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (lf 12550791339) (lf 14698504387) (lf 1648378493358686254)) (node (node (lf 83418980732527781374738436) (lf 15435874311) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447589) (lf 990909030104334484) (lf 208915598770236)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504365) (lf 8523603999) (lf 3211543)) (node (lf 55528894308389) (lf 15235342531) (lf 1071983720075411622) (lf 3457353))) (node (node (node (lf 1679533) (lf 11275378728) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 8707854109071898132676) (lf 140203773452495)) (node (node (lf 47830433718291) (lf 12482723857) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957927) (lf 999917878962176150) (lf 141304358887615)) (node (node (lf 4093878293) (lf 138550679928886) (lf 4093878293) (lf 4093878293)) (lf 851282596235411612) (lf 1144036915261587614) (lf 3211559)) (node (lf 56628540153895) (lf 125907840311491) (lf 16712016103) (lf 3424599))) (node (node (node (lf 1695919) (lf 15301910628) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 14966972615) (lf 1071986469257216176)) (node (node (lf 118208171532435) (lf 16912449553) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 122610379350171) (lf 3219847)) (node (node (lf 4228112407) (lf 16912449608) (lf 4228112407) (lf 4228112407)) (lf 69823216672815) (lf 1603340847951945764) (lf 3391797)) (node (lf 1035927981531652230) (lf 56630687948871) (lf 16040681643) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b25b6c0b909511bee2e783d70af91be637d86f896d70fe42634b698d222d9e05c8b65905e29fc2544b6381720ac25b0c3d70afa2d7e53d84a6955f126c5574b5d94da15fa1b1c3b5089a0faa1b0c36300b60d825adc4950a192d6636686cb16af14844e84b55814a04125a9c1f304692d4622b84530b252d3e5128440965b10345964b4d88b20f925a5c40b0b6a16ec32781f6969311641f54b478c9e1a0a5a2c64b11f12d0e017803309ca22d25a0c9810ba626b259fc5c1003e008443785cd0ba6220c43f8b3d8ad6165a59dc03702392ce64cd84e7131d2cde59b897d0ba624c259bc5c50b8e249a59ac49b0a26142c27280a30a3a054a4f3c51d13cd2a762748a9c9667190c2da4b318fa21c143f78564965f211c56586908f7f20843df4b2d8c9a16d2595c29f13e52c460ea82d4958709c41d44ab594e2209a42ec7d70d261c2c41747ff84c601823bfc8850e6221645888017002a2ad43ff8b2910c20acc3bf87050d4e1da417f830710ca2b0c42e4b29860a1a9a55ac019002e0054593886105661e1438586a30fae2ad2593c3050d492ad62768ab4964b15c42da4b11910a1bcc44686ad162121c60ea82ee8fff13b443887ff15792c6e27586a88fff1f5438487ff16352c8e3228a269587005c00985c115852c8642287f88fbf20ac3ef4b1f93da131a58ec8450fb52b0e5618212963717042f28af110f91e6e396881b0f352c660ea85a6962f072c2f38594962b18643644b0d87f21682584c4950d192b0624a8abb8ada1a32545c017002a2a2a43ac1cb0bce15b43b6c6170b291cc63b68885002a004c34a882f0e161d34580470380da1c0c398476d81b621d407288650eda218400b801500262c323b6cac1002a004c584876d0f7e2aea560c017002a004c5608861161b0acc586877e95832acc5608b1096271a243024b118dea2222587c1510a252c36382874716012b8e57184ac96171f4441d87ee96131c243a58b00960f0ecc208487590ea036c00c80150026069408e87470e921c1438387d10fe22c1c5188ab4960f14b42b24b0585f21aa2581c7050fa212b2580c1a502392bfe1aa86ce95fb05441994afb8c56018257cc83104261dc6386877095ef185c33f476b90561daa57ac7490e0e2bce3f8856495e3006400b858095df0a8c1964aed83e616da55dc019002e004c51f82f903aa1a942e08213157621b2575c2a307120cb2574c5530cbe1b92540c1f315012b9e56a8746951f1b9c54786e895cb0a1c0404ae38fa615a4570c7070fe12b7e299856495bb177c3514adb85f21a9a56ccad50f412b5e3a6870b105e1a5256ac83b0efd2b4e2e486968ff720ec3fd4ad193a61d9a567c7f50e992b363c488450f3d2b2e3838828959320a441587a2958f065c1cd4ac5853e0cb23a8c8350ea12b0e0ef85df11012b0635886ad10d20e244464abf86aa0cb255ec019002a12aa55dc42710ba0fe40f988809573196c3724ab787c6018255ac4ab10e12ace14e82f905d92ac6384876c955f1524556c43d0a250f761ee84b6955718d40304aa98c961b9a553c827154b20ec41c4aa389ce1aa2550c4e70d4d2a7e2738a9d89261382525ca4b0425296652c876c95372a5c3c44a9995120aba54bc70f152b209434a4a938c8a1b92548c43f0a251e1e3868786951f15543298080951b2a1c3e84a8b85662a263bf8a878e0a209c34a4a6994d21a52542c697104e2a0e41d877f05652a0614e82f505dd29fe38587d694fb12ac53dc7ff10421f5253cc2b314ef1f5c53ac7f50f0929ce3dd8a7190761f42537c3030d5129b6502878294d711742944a4d949a109a534c82514cf21144214a658b42298e51b882494c3006400b8a5f8b02297650e869694b7152c2724a59904220b252bc2a5001d1d86411876094ab190c2db4a538e1e209434b4a51802e00541594a4b94961db2527c5db0d451f0638587c0949b1efc525c709105a1a5a524c61f0d95291e1ff84c708da16823dac8230f6929161fc84269487192c3414a418d2e286e50d877e947f0a7417c82ee947b0d041574a3b83be0acc2d28a398efa28de4228804946b11640304a3387ae1602512c44f144928c624984e709bd28be2cb859508b618b40304a2d8b2e165422d83e4945312045144a2b8c86182a514c28b0101289e37986e4944b1144364431f8d160c7c2864a23871a0e2c0404a218ca2287e37886e4943b1fec50dc83b104d286607480e71391285e3c78a159042202a509c0ad095128460d98598941f0e342aa86ec941b12643464a0b815a0aca504c32d032e1432503c1510a19281638487fe9407039416b4a0187ae129a4ffc1df05a927f607280b913f7132c25489ed93da1f6a4fcc45d0c0527de2fb868c93eb0c8c34649f38ae21a324f8c6450dcd27be05984a893db1c3c3e749eb8b32164c2f481ce93d31c3c3ed84c693b3000c0e089d893cf146c03049e586b227424f1c2a7001d2786302860b04ce114403047298e521c7602686ff8dfe1c7237cc6f90005277e2ba843f0c1127762ba800e93b7000c4ecc04d0df220cc38d49d785aa275641289d3908a1e224e8c6270c4a01824e7c43d0a9e142a4e6c689137d272e21c83c4939307940f389c7800601b437e88350e512716394806c93870ee41da8602938303ec27049bf83e616ea4dec0d1097926ee0a9800500c1) (ReplayFast.packedGroup 6 0x1bb2383c0ad05611c16047808d060a13b46194585986e24046118c1b11da1614296807300de225442b87070dc21b74379855911fa125427e84ff17ce234434a8825104e1c3c38287db107227dc06886b111c20a7c34689dd09962e9606d80aa93ef2404028804f11b20d9c1a386bf0d6230d2383cc371202308c049809100a2013c4fb88dd17b623f461c85c10bca17ac47a88d5188630f441e87070ffa19143738681071218341b28b210afe23640d98ba49887161461b8901066a0d1c46c82f915b60a7425882c69873024c0488c3897b72404322809301221a0c5ed88270e0a20e461e833d11c230fe1c486e693ef161460d88ed184630dc4808093012230fc47e86450d061a045ed88270e0a20e461e8335068e0cf435788d911c223c414f849509fe27dc1984c3f8c8a30fa620cb1d0fd930fe04980910d0617042ef85eb11f2235447281df07f21b9c2d283690e13202c384878f05a930f6049809118761afa543ca87107130ee30686450d0130e63228682986f306c2c2807300de145c2ac4c358c1a238419686890c0530ce068813698632404617c6ad120930b637b868098570cf44704c1b9836308e4828c2318531ab44804c27811e023407d8c2585fe04d2611c58500e601bc28b855c98430cd430686ca983f0da43734bbd87de2ef2608c0ad1821307606582ca9837013c029854b0a5230663788bc2982f03ec54e4c15861603441874c11878e12f2590c1bf0afd210e59087888b0b014c02785851086152c292484397a61614474852d00a6013c4828525093613f427f8c111085304e0df85809087024404986190d0218dc5778c130e1e210c36d836906e20ddc47088dd05461a342fe8332982717043f687f9104a1a4447e85eb0bca239446a88f507ae15942c081a5037e234446c8b2989d62ca2608caef0b82186444a88570cd21bd430188fd0d1227743488be7104e234438280f50fa2303e50980aa95df18640498091181a18dc34286c50dea23f453486db0d6a0da41bb88e115de2372606c09301221a0c360867e9817024c04886f51813177c3414c078ae223e2602c60d0af92b865708690980702e41594c0183be168a3c6c82b0f192026415880897ff06fc1578a6d14652ff64248a7f094d2d965b2869697f715c43014bf98c321b2a5e9c053009e14aa2c2c07300de157c029804f0a5601bc039855909fa16142968bd309de23a43778bf50dde1a9447685e511ea2fe432a8bf111f12fe6344807100a21b9c305832304812fd634488e911da01c444a86a109e22c9c17f830711ca2fcc0fb8bf511ea2fde314859497eb2fbc1eb88f9094e16ec3e783ef13d12fce0288857039d2fb63f187f50f212f4e5e9806f00e6156427f85850a5a1a345f688fd0dde27cc47488ed112a215c47c8bf30ade003c47284f107f2131c3ed87e10e1e1c243e7880b095202b4055812701e61a9446e85c10bd216940ef88d497e723e447488ed11ea2fc64728bef87f20f5c26389ed094d2fb647488ed0d2a225442b8825104e1c3c38287db0fa2132c25480db015a02ac4ee4beb853a27ee2b5868c8b0b23a42c288fd13f614b4047808d17ce23440978be9815a2f2a5f3c1a50d2a1594570cae110511616039806f00a6013c2c2855f0dde14aa2c2c5850d4d2c7e58f84a88b0b27ec5e988ed0a5a01cc0378053009e157c29586ef0b0a236456d830511ba23445f2c0e5034a2f8e265870b8fb61c3c3f685648b0b1a8c474808f011a013c42b82ab17c223440978307015a036405088d509521a343eb870b0f0a0acc15881bf066a23d42c286ca97c302e42548bdd8fa21c143f78bd7834a15924fdc8e90a5a01cc0378053009e036c2af852b17ba23f437789fb11b22f5c4688bdf817212a43e881a50e0a1d1c08b4bdd91da036c5ecc4cb152f2a5c3ed4bd7811e0234027885717ae03cc17f80d9026d2f5e06d88ed011e0234037889511ba043404e8137060e23545ea87910e161f8c2654bd585b20b5c0ef836906ee23e4554890493f7023c046806f112a27ec5ea88fd15b6042c182813697ab036c476808f011a01bc44a84cb0fb61c3c3e78825094e2f54085813706022f5a5eacbd505422f6447283d711ea0b240e58bcf11a92f6e2e0869697b30bd45ebc69711aa17544724bd5811e02340378895020e043417b813693f7036c47680ad13f52f4e029804f09f614925e8cb1d10492f3e2ea8696979b1f8c072836b0e161e4416b4bcb951a12a25e4c0e509952f1e38780db0fb6132a5e2c3c308812f0e04980910c8a2f0630c8680977f0cd41574bbd8c6e16825ddc091011a0bf45a94bb9866a1b3a5dbc3030d492ed629c8904976729742bf4bb18b9e23925d7c6f10d952eb61b88bab834a0e9a5d4c6f10d911c3638687a8974f069408b4ba585f20a741624ba38122023417e82369743170c3484b9f87f216925cec091011a07cc1164b9b85aa2e6610183a4972f0f542be4b9587960fc42134b9381ca2e461b582d6971f18343674b8d83be16925c5c2a1001d2e262ef86f50d492e1e3c488450e892e1627388e507ae23a25c1c37705b51bf641a86fc970306941d54b7f83461ca6394806c96fb03942664b7b849e09241d54b7981ca0b625bbc19f06ea0ea25bac303046d2dce19b83a696e30cdc1574a43812602443788a428e371c6c0264b6f8a96)) (q (ReplayFast.packedGroup 6 0x31ee53682ae98a3007460dc16f13a1303600e8021097d2fd647c8bf5120a2f4c48085850c96329a5facc2917a723d45e988f917ea17046554bf5986a145c4748503176a23f25f8c1bb17ab0d0c1574bd3986a145c2818bd311f929ee2538a7b0b012f4e47a88e90b862ed65c2885c97170e241794b8587ae23924f1c9e3098d2bde37786e48a072bdc37a8bc3186a2bdc28b88e918c223d4172850311f2241429c8bf096bf1bcc3514af78b0a24043568b2312092bbe47c85c511c9278e1fc88e48e9b185c34245038b0a278c3a68c3513c62bdc28182e50bbe241429c8aee95ef30d44f185170bbe15c417284c30b0a1a3457b843f0a2632744fb83250d82306c35186a5176a2fd259ac857112a2e2a4f1c5df0ae230d41728585009e014c29584950d1a278c57bc57109862254039840f1665278e2b8843f0a2632741948a2a93bb024c048864315ed1f4e41587d3094d20e641587d28ffb0ca4346474d8dde31222d8c82b0ff90b9661a858500de215c44a88ed09361d3447e8bd305ca13ac2d884e510721a3459a8b549073161461a88ed09362f4c3a688fd0b6213942b888f90d12036c17288e509d6234428b88e910ae22544ee856d0202027447a88dd170a171464f8b5f146606cc41c88d901720b5c62884ac907323b42c2874d11fa30d424d85b109ca036c17284eb11a22f4c16582c9066a1b1418188d5034a0e9c5668bd48b63225403985b1077e15c420845b197a630d4476849b0b0a215c44a868d0b62144c64e832913c618644ef45b191da2f4c44a8073077616c420842e58e9a23f45e98c3511da126c2c2807100de215c44a84df09ba303437786e90d4e0b941c988390d1a0c9463f89e2907301c45e9874d11fa30343778c3511da1614374849b09be1a9c172806f0dca0e4c34488390bf6144a606cc3511da126c2c284dd09be215c44a8c0d0202320c63d474990561d22641cc9718fe295a606c9050e9a23f45e986f5181931fe1dd8512981b23742c28c3511da126c3a688fd17a6137c26e83770d4e1a8c2d885c111ba0fbc06d806f112a23e46068105060e23540ef82d70f1e20844058c470b4d303644a8073001a10425e9cbd30e9a23f4476804f00a6139c2954bd392022f4c6068c7d8d622382606cc350b0a23b424d84dd10ae22544f183bb0a260c9460d8c2e97a730d4606858511da126c26f8bd310ae225463e80f518f531f624d84df00de215c44a8053020a027425e849b001a1a342b683e698cb0e9c56682d6984f18042894c0d91da1d3447e8c35093616140278857112a014c29584e7146213746138101181a035425e83b314ae31ea606cc3518ca23b23dec82b0f791d363a68c0c98cb126c42b889518f930366548c308fa31e3416b474d91da1d346548905186a237424d85850fa2139406d8c830f111e4e3d587928fa330d424d85b111f20fbc61a851711d2303431b861918ca1a54413882d107620843e8880b0b42129c2e183c711ea15b42c94c6591f20fbc2e08a64981b23e41f78c35181a1704348882d1042202c63286c1188e1682632c07100a2215c44a807319321a343018605087e31922d8cc35093601c40288857112a102c2d8868d13c6186432182410c091d3661a88ed093616143a684e518fe102c52b868d0b6316ac2d88c0c98ff30d424d8585112a01cc20883bf19351d3661a851711d223b424d8857112a036c08080fb11a2325434a81a5105e1fd43a681170172236414e8c7e9957190c6064c9591da30d424d8585020201bc42b889513ba3252654cc190c8a16144808ca78dca32163588c84994b144c651c601066132863008332993f327c1b48c1a993f0ddc4824c9d80de013c054c0a902a5326e1dd8513192e1a3264cc3bf0821295e42b889514ad325e037804f05460a940a94c958d1a2cd624d84e502020a8c59a843f001d324e24d868c99230d1c1584c8f853a1a32646c2a30d19322e31b860499130f5c2564c8790ae22545c5868c990b1b7c4704c8386ee2372640c0a3065931fe34683bf001d31f614e8c7b93ba1a3263cc6f1189131de1fc8c75898e1684529ca150fc12016529880498e7104400683bf05521a32638c3550725311e0498091188d1ea63d487ab0fee1592637c12f11a131b604980910c1a190c33f4829905620a434a4c6b853e2aea634c2a31575319e14f868c98cb278c1204c6385421a32630c6290126024437a8c5f8bca1a1262ec6910b92239262dc49309b929d62b581cb0bba165a3ebc7d714ea0ac262cc5cf18af0f5c42ec85d094d31560728bc906ee2fb416b4c5386aa2922628c9d30f9d313e19a86ca989b0b5c50c82d48e571cac0364a6594ca1a42625c5d90b25312632a86e4986b23c40278053186a14a2623c637178131163218c0a98871bbc5494c3d8c522eba61bc1a50ad130d635989050b0a308e3788a9297b714bc5eb4ae18c6e1a02521c1a515c215923f9c5c10b92290c47c478995360b5a387c7f50fe51b7e029804f0a52306c2c2889500a6013c42b852b092a1b7c34689e3064a2a4236fcc1b0712237436f83690b0a289c47e8695009e014c29588250e1e1e2434484950b0a2254028804f10ae27740a885130c020cc41b380cb17b602aa60dc5850fb520e6281815110721a325edc0db05ad27de345843f13be0ca42894839912a215c4ee47db8c8a) (q (ReplayFast.packedGroup 6 0x23362b985b48083023402048c9800a0aa2462c91501ca255a460c4bd02e212da45ec2a1141922e6039806f0ab122662c28515113122d608082ec91631abc456c6b112d122561508894915301740a948a5803e007416648a1806600c42df489d909a166244cc4fd0a32096c03048958196224e16482c704c60742445c1bf055d21ee2b6849507c2214621f83c484b7180c12d860a909b095c0e748458ae62d2a41dc5c314c1003e43b800e906f21cc41b483590ce20d2419c88b1065208e44388229037223c40d481390de204a3fac8630fe91fae42d87ea8fcf220c3f347e390fe1f8a3e3c85f0f8d1ede43587b68f5f21ec3d7408190ae02023d6c8570f591eae42a87aa805b006c0164023909e008a3cec0110f39010600d8040807f006c01f403b810a00ea01cc085007100f6042803c8077009401d4039804a00e201ec0250079020642880808017002c040400980120202007c8b5001d20de458800e906b229400748339192003a411c8c5001d206e466800e902722b400747f59142003a3f5c899001d1f9e460800e8fc722f400747c7913a003a3dbc8a9001d1ebe45c800e8f5b225400747ab9126003a03bc077001d01d603a800e806700cc00740318062003a016c02d001d008e011800e8f3b2134007407980f2003a017c02f001d01363ce804c8ecb1e743b2406d8fd601b238cc7eb0e311c8640d87208e03206c380479590361eda3bcc81b0ef11c5e40d87168007208c001475990461d623a0c8230e811ce641187388e2b208c38a475d906a204a3abc8350ead1cde41a87368eab20cc3ae473d90661cf21d8c83b076106c641d81b08e9f20ec3ca4733908a1f9a04dc7ab01351cbe3d5874e8e4b1fd4392472d8fea1f8a35cc8370d7111be3e3846e87631eb41d847258f5e0ec20d8c7550361026e399809a80db1cbc03647218e5a01b2026c72500991c7e38f804c8e031c8402640038e02000a5ffc5d317fd2d862e28b609697002c5a54a19804e28624e4c029139132a60198ca88c4315b43104abf853e2afa515c5c7164103b601380ec880b15c4515429581120a5205fc015017d070e00b81c2838b005c0e240ef804e03ba075c02701d507ae01481ea83d300a40f441ed805207b2200c02b0801100e015840487b700ac201401980320f6a01dc013007500e60098038891f022c247403d802600f205ec0150179115e049845693bb17644ee4b0780662c1a5a6c02116992eee2f18bba969300845a44b55805e2d5220bc033082d103e019840e882700cc209441580661052208c03308210fa601083e8808300b402044918126124206ac01d01a9035e00e80d681b3007406c429b81220a6a0d5c08f035506b604781ac807f00b401f4a29806628a2082c02f0209041e0178106821700bc0854109805e04220fec03103f907de01881f6821b00bc08643e580420f920d4c08f035107ee01881fa83ff00c40ff41f9806207e21f5c02107d50f9e01083e687db00841f641d3803e074a0e8c01f03a1073e00f81ce998b0074662436380420d8a678c5e90d5133be0b9852b19db017c1b34ceb887a142a674c40d0b7d339e21e860288ef19f423b868499cb10f42b886570c05338e2b885be890b10f42424ce18936137266fc5f90a2120ae157878190561e0266ec1c90b2918863108603089a164a66dc1910659336630d861d00c1335e4e886ca99ab08f419547278e4e01b2669c4590b3133462cf82d484ef09dc13a82d4999f02d41a682b08e4701343f58722999b039416c8bed099d332e55287dc8f371e6c03646fd8dfa000a664c23f05191bfe02686ff0ee92c4e589832a998f09bc13682d48e0f0cd438347b18f9620d43d84cc5813e058c06c4cc38ae216da660c0e5122132fe12b832a997b19543764cbb8c6e1bb265cc281066532de0f285a299030a9c6404cb58a961bb2659c14f033120862f486a49017208431b880b0b4d2bee199832b02ca2782316c62d15f532c603687270ee532be0f982ea995b125428b86cd16b6142c1338165144a01821cbc193032e28c21cac39700f60e52655c5c907f21a445e884ce9953103c23984810cfd327e290851f00c132662998be698e7017402f835e98e3170c3498a6394c616925e1c2c9058a05bc06b4a2d945a288e010859688af115c2484673944619cc017803100ea01dc4508a3f178231c430c8bae97831bcc4f84a9f86d60b52547c5eb176d19ce64f8bc30de62a3c54f827d0ca61bcc5e18c9f193219cc5e04b4387ae25e254fcbc3193e02042aa8b22944732a464f86f31786130c1558a9f0a96126c37486e51686288c32980810722064c6394ca9993e2f0c379864b18f22b742ef86e70aaa13542de8ae580622b9254fcc9f17861bcc30c8645175e1b9c54f83191446181c0058b4e994f194c1c586e6993f154c5104c9b803a008425e4ae78bca166a54fc33517861bcc37286e70aa6155454f86a50d46139c2758ae705fa0e4c13e8c998cfa1a0c317849095cf0aac184838f010222b444e88b1113200dc0d280b9023a2b9c1584a9f8de62f0c37386e50aa6155419a85c10bca17ac3398c99071e02040178033115a22f444e8bff153e22c264cc39304fa2f0264bc49309ce12ea339c673092211543644bc38de62f0a64ac8c50101320e0c984e498e731cc2724c7f82ca1442393c8330e4d) (ReplayFast.packedGroup 6 0x145c36686c906ae0d6422d80609c9705242884e49865a09641994e4783961652722c68d014200ca721c389065527660dc89d8966715c45994e4185f20baa71fc02b0e3a38ea71ec18d020938ee2348183138938e616b827305b138de1f884cc9c6b07cc17e82329c6702bc1584e31868e20aa717c3cb13b52ade25d84bd02e62ada686c6891a1938b62e886929c57002c0174e29803a00842604e2789c211fc5834e2587c6312a711c08b010a10ac4714a8981722a226ddca1b0561294605c81188eff0054009877f14a236ec42c4e2182361cbc3f246138e46184a70fc3b307cd387601280291176386e0df8212955718cc5554e199b1606fc4794e1787a6108a70ac01f004235aa709c02b004e1332708c04d0f99383e694899c9c1b177c3544e0b878e129a704c81f0c7d38160d283a881df03bc6d94dd9812e2f2a6cbc4b71b1f0ed4656c44d07cd2fde6ed84be81df1ac435a8cad13721bd407747158e2a1c7a077c6b5126e26dc34a882715aa365c35a89b9136e03bc34a882715aa32b43148b7103662fdc669c56d19a62e6a5fbc1b30c520c4c6eb8c73173715b42cc85950cd208364e183e481df1ad449b89b7137232b419b8d6d135a1a54413882f10622b54567870d16e2381429680ef123e08346af896106d62e6a106cdf90a5a0cdc56a82b1015a2dc40d98629120a223c69285170a16143425f86cf089a05940308259120a223c2b689e10cd22fda077c337126e0ac45b881b511962234189810f034a2eac5c080af06220da41b5836f041a258408d80db1bb2130c07782ed0e7e363c1d686fc9bb314b469284f31bb1381635a8937136e26e45f38d2f123e0cdc70284e91bfa381e0568a889c0b0cdc41487f1094a232c446899b0d2a209c4128ad5163a2dc415881b51b8226046bd80bf0e6a1be4701c3f1098d380604b80ec9bff13a425d4dfd892a145c25d4dfb889a14426fcc493092a3492309c8150c2537de58e87b89beb176c3544c2581f613ac6124df3866a0ac26eecddd0a1537c630b85929bdf1ce405f4ded8b3237ae42686089bd3128c152868c9bcf17642b58bf69bcb0dc46f1c33717552e3e19a8b8e9bc300dc2134ddf832202aa6eec1910a21376e0b1809f01a9376624a8517181a12ec5ad80ad02c6027c0a982b100de0cd44e886ce9baf187c3674dd587de10a2656c31319ee32b26e9c48b07ea10a26e8c4470e51373e2e581df1b9b275c349444b889612426e5c33d1755372646c800900161fd20becbd7123d04ee24984bc813305f404c813a9b8f060c29b89c49b8b171c2c04a8995120ac26e1c69511851cf639e80ea9b83025c2654dbf8916159a398c01500261cc408c4dbd81f604ca6ddc785159e04626dcc2af067e36de0da89da9b6b11ac2634cad995a36ce35a894c9b6302dc08e4daf8e1e15926d6c6cd0d9618d44f34dab87ae109a6d4c5390995369e2b68bf6995b32b46d2c6b51371368e3c28da194fe28026cec7270e56000c1e6871a995b32b469786b5126e0cdc1898d9c9b3f02ec059871b0e3e1be40ecc71503b200ee01d82129b3b223c48284a513022ffc4d68a490c3e15b463986c913ce096413189df1b370f942cc4d99866e36026cbcd29135936563eb84a89b2708142d24d3d89d634f26c8c48b0ac5363e152881a9b1b10346bb4d8b810a022410b4d8984e209d41084d878e4e1c6c1ec84ac9b0b02cc5e543cd879a129a5cdc8251062274c3868b9a8e830b5c13b874101d92f1e5e3812c9b07187c43f4d8181722eac6bfcad9056135f619b819f074d1d4e09d87530ef20a526bdc1a30ac935e605d82b0995b34bc18986b5120a32b44dc4d77801600240184d6f8ad6185c6b74d758ada188c2cc4d73806e10aa6b8c56b1adf17642ca4d6d837e1744520ca41055d32b64c78c7f8a2e1b2430f85170d9a1b241338495181a32b463f816f00c22894288809f1a0131fe13384950a2e303425f845b07ce01841da8c7e9ad7187c2cc4d69817229e45b64d67850a090240bc615009a205a6b2c4e70d45358e47b88bf0e5130460df8c109ac3069408d4c118ff62b542c08c110565357e24984e91abb03ec26f4d5b83ba07644e34d59890e1a026abc4e9096d355624685629aa7165c2c98265039d3546314867a9a9f2d442484d4d81f60bb219fc33f03760aba6a3c4e71a8d352e0b985249a93122c3944d478bca1a8a6a2c56b0bb616d26a1c5df0d4935062e0857e9a7f13b469ec2ff0d4d34ee05f82b09a730dac4b04d378116021c2b34bbf977e1b2a69ac9930a5e2672478c8f1001600243d74d338d2a2682698c2ff0d4934be35a86b713491d063a0872a9a5b0f642534d2b928614bc4a04d29866e222a693c6b50d6625a2692cd250a6614e44c84d25933614bc4d24d238476181a690c4bd0766138268fc5530aaa002a68ec0e5099d346e0c881549a3300dc10b4d1780e601bc2ae4d15935a174449b4d138c5a01841f185989a2333643014d0f80fe11ec686c60b04b60902685c5d11485342623f847b0789341e03a80790ab13416019802f09c1340e0ca810a9a0306440a94a23803e288a67fc93713662e344b04cfd80f6157a2adc01f003a0b222abc55b00fa155a67dc07900ea157a67cc6690ce2180a67bc6b10d5a25ca67ac4970aea1a32679c195020d2d2e2658a6197da0b62506c1950219)))) (q (q (ReplayFast.packedGroup 6 0x21cc734887f1d0e39f2748caa51d1f0d1c35f4e8d8bd6217a6dec01d003636f273ec689144621fc1548e6510e621bc1eb8e8d0f0a29fc25682a91cca21cc05c885b09d639f43514e8d8d12288c43f82a91cca21cc0038005192202e442d84eb0d520c1c3e38d83868e222a606c5e51d0e21fa4ddc5b50b5f16ec32c81f68b0704dc099818703510aa61548877000a001c60688330b0621cc4dd86890dea1a946c1887f1cba21ba2c1c5af111e00140038c0d10663a242c14e8b8c32180a154c8770b5e223c0028007181a20cc2c182a91d13145c72cc6b30f5d0aa637a887300b2015429289bb0d12001c0028e590fd63a243508a2310fe3a2c74687f5055235a417e81bf0f8d3a3614e8c5510cd3a2e0038005053e0a8c3fa89fd10cd3a2643989bb0d12001c00286a31b0621fc4098e5d97de366e2ef88829b07001c02c801f0aee360c6cd4e5990e61a2402b800700b2001400f8e59060e1fd43e38e5d0d463a2443f861f1b353a262e08007000a06fc7408a7a9cbb001c00283070f8e1a243508a2310de2cfc43f8c6587ae310e0df8a7a8b5f21dc0028007181a20cc4dd85830d12015400e801b00b21bbc62185af053e0a8c3fa8867141a319472e88730a4a27f42a7855110b602041c58e5f0dce04bc33086a10fce288c4378bef10fd397663288770b5e0a8c4338005000e30344198c430dde26ec3458689193613b4350886f0fd6288c0728bc910fe1f943c982d905ae07541b486e70c6e120c20785bb1d121f9a632c8770b5e0a8c4338583000a001c60688331886283437789bb0d4a1a9c2e08c650fce3974276886f0fd60fe45b580e50fca1e4c16b83690dce18dc63a4e5d8546219c0028007053e1fd402a801d00360164439852513fa154472e885a98cb00140038c0d10661bbc6a14b1986d22aa22d7c005000e303441986ef18ca1b9c32a8005000e303441986ef18ca1b9c31b88770b06310c4dd868b00aa01643f38e8b0aa206542928c9b09da21bc3f58b6b0fca1e4c58c8867119216bc072830305b2077c3e34b1990de2dac3f08a1507f23a3435282f10b822c62746c86f07f2001c00282fd0f8e2cfc63a4e8b800e0014606883318861bbc63286e7090629b2632c8770b0600140038c0d1066310c37789bb00ae0da40cb8e8b010215641c788671192396463287ea9d171b8c3448d0e9cdf196c04049bb8d16001c002852d0a7214bc44787af0dde2bdc374828b13760e341928e8b010126ee57b86ef0dd20a2c345885700ae015402c8e6f072202044dd8e8b88fa144a737c6ef0dd22bdc145868b072639bc0c786cb0be2144a606c877181a14b429c8e859646223a606c8770b06015402c86bb0a521a2c2958c9b000e001427687eb181a21bc734887f0036007c74287e707f2171474486370d5a1ac45b5888f0f6e1f843f282a3142a1e4c43385a501ca07540ef82d710be0da4119869f0dcd3a262e28c769d0b190c43b868b0d12015400380050b6e16d40ea83ef081e01f423f84790a26054c1518ccd10cd3036350869b0d763034741c6ad111d303602b80551646153c2a880810ca6329c373838f06ca22944644583800e00142c18833181a0a8c73fc6b110d539a63448021003e3a22606c68b181a21cc00280070b0620cc43b86890042007c4338e7f1cd2216c74187f5068e3a1443f8e898bca165a742c007000a3a1c35283071d0929de1578a77094d3a1e00380050bd63a163e38bff10dd3a0e02b8055053e0c141b288a49cd70f641e889da9cd3001c00280e5034a39ac3ec8b6d0d6239a2740c3d7102539fe00280070b0620cc73ec6ad0de6223a73dc59910fd29b632e80808b0729b44478007000a39e42c187f49cf30a7c739458394da223c43b868b181a21cc73c88670a72315442d8055003a006c00380050d661ebc73d8e7d025a04bc34f86c90d9a183419a85829cfb1a2c506810d031a143273dc68b0352061472f850c9cf329b473bc88f1ceb0a8c739c6b510d539c60cd85649cdb11ec2884a6d80ae015437786cd14da0a74151835e94db1bbc36683350d92183443b868b181a21cc02a8007000a219c7368e6f053e0c5c3fa86e9141a397c2c187eb01ca06945e48e6b0fc9160e344801d0036001c002812f025a1a841838a2310de1f1c43f81bf167e0f5c1578a6d0b0539be02a8007000a232415b8e5b0b5e1faa736c6ef0d9a1a2c00380050a5a14bc57b86e90f5e0c5c145850d031e0e4a735c007000a1cbc3c9811705ae02e41b58e6990c60a7c3db4e678cba1b9a732c68b09ce326a2d7c86b10ce001c002836b0b5e14b46328673001d319607282d70f221cb45e445af90ce2324452886b06d60cd437786a50d16001c0028af70dd20a2c1c9807d0326319400784e50b5e1042632c1a501ca3192731c1890dd1396e37786a7003a006c0028e5b09d62834730c12d1cbf062c0d44e59860a39641ae83550a36140c0308005003600742ad886b053a1a9c27586b5111e396c50685511cbb06a40964e5b95ee1ba41458393032606240964e59914a1b3428189e6869318441a486be9caf03441634e55866a0b2a729c4cd14a7294c2d243a183be03941fc85cd006e2df43f087e515621cbc3c9821502360e8416d4e5187fa0ffc4e34e4f86b60d740304a358d961b241ad835d14691ffe36586c90b2a05cc3ff4e4d98fe) (ReplayFast.packedGroup 6 0x2e1c16c4eb187f23332757c1f70b7d0e061c08ead81c20b5a753c69517a32f442664e9f8c2e008400f85e70b353a6e010801d0a2e3a4624a84be8f2f1c043cb4e8987e2271a73dc4e71cf3124c64d4e77847e020273ac5bd110538565b587e69bb303a42654d7d882213925eac52d0dd92e6e1b78d7c951311142534a7d94fa0e9c0ae84a894fb057c25448c9863a09023bbc19f0ac919be748882685cf1ac441942a98cc20202114c007000a0aa441182e7111e1a5441289d314fa21cc5cd886706ee0b5c46482291bb21dda114c2e7111e08a400280071736219c1bb82a910461a5441289d305aa0754344801b003e075c0f2885f11061784118866f0b6d2326464887f14fa21cc00380050552208c34a882714e20f442534777909e0044001877715112e6e1738e769193001400388c910661a2470a4a89951229f400380050552208c11488c910661a54418870d104a274c4138ad505ce223c02c801f0d6a1edc30c8b9b053e0a8c367887f0fea219c19a837705aa0abc1d281c10406331c14a4bc783822f52544c007000a1a24010801f119220cc11486c10b3221fc53e88730552208c34a882714e23a042534a7d800e0014464883305ce223c3458021003a3a2425f4a23906a0dc415187b691931aec173822905521bda173c2290d16001c00286f110663a6c4138aa505ce1ac437087b70d5e0e34192838b0f5e144c21e808085cf08a400280070de220cc34486b10f6e1abc14f87af0fea19141a386ed0d7e15442a7860d01020ade11f860484533a6c114888f000a001c41282b7106639ec37386e5032e0b9c2a78081194e39fa173c005000e20cc16fc6af0f5d0ade1738e7b0452223c37382dd0dca065c2968007000a0aa4411868b00aa016416f854b0aa6020465388c9056e1b342928be7193613a442d42df85ce39ec114888f0dce0b74433836913a60b540ea82d7163a1b942968007000a1a2442a884f002221dc07380e9098e0fbc2df87e703ce079472842298d12008400f8a7d05ce39ec74d882513a6288c41687bf104e2b543fd82df1512219c1bb82d51cf2219c73d82e7000e0014154830b178e08a42f0887310de1f9c1eb857d0c1a1a0424384230b3e3a7a544c007000a0aa4411829d05461fd44358bc7066e34a4439885f15120bec42d42df800e001473a8007000a39ec34482e71d3620944e982df0b6e1f9c418870d0036007c1bb82d503be217c118828f07520e9419a8ead06023a9c3fa4ead800e0014755c1a50fd50b7e0ea82df1d55288e00380050552208c34485c1144621fc2e185d11106217c2db8aed03aa3aae4338ea986ee0b5273dce9b000e0014322888f0c6e20b44128a150d6a1edc15188671d3e1ab44198637000e001415488230d12008400f86430fce168430c85c31cf53a7e1f789d314ce001c002868b06ee0b5c36d80db0a5a1314272800e9d37001c00282a906fb1a5441142e7800e0014173883706fa223c5e3c007000a008400e868b097e1ab4744883286fb0df44f88e9b1d3e007400280070552208c02a801b0ca21b9429685531cbe21dc34a8be7104a2f1c42d42e7800e00141be87f505ce0cd4753c34717f220ca752c5d11d4706fc5d94ea1832e06441974e9f8102329c1c788c89d370e341c888c885cf0014003837d0fea0aa441182e715121faa173c005000e0df43fa8e9b111e015400e801b1d3a0b9c0078e9f025a398e72f8e6303513a7e26b80f91cca1b92173c007000a0aa44118055003a006c34a88251062274c58e870d1d3e04b406d84cb0a5a1ba41b482e705ae219a74fc19b074e0da472f86e89d3b015400e801b0b053a6e00380050552208c544885b1d3639d673a88349d37001c00282a91046007400d83770d2a209441889d30e1a0b5c1d38e9781b6066c096437d853e0df4739888e94fb21fc452c6170b310df61be88a5066a015400e801b14fa2a4c72f8e9710b604b426b8e949d2f001c00282a9104639860d28829874e20a43d14a7d952621dc1be829d10ce015400e801b000a283453e8e6110b539963298e6e94fb001c00282a9104603943c4437d853a219c14f886b06d20df44f8888e85530aa453e8863053e0a7443588671d2e229474d8e6506d20df444786e70dd2194c328855501013a6e02b80550dea0d92732ce9714fa218c14e8867055239944398007000a1a943538a8f0b8217942ef84eb10de1f1c43f87e71d361faa74bc2a91d2e21bc73288730d121a84511887f07ae001c0028a7d10c60c0c3e383050fd600dc59f869f053a219c14f886b06d6015c02c8ae111062cb42488e9d0d0616dc13d829a9d3b192c35a888e9d2f29f4431829d10ce0a7c435836b000e001418187c7060a1fac1548e6510e63a5c2e0869d0bca177c437887f0fce3a6e01b83d715c3077c16a878b0f1e1fec55887bf142a15f410a842b0b461834147848715c13a6601b88129d2f1a8c53e8863053e001c00286f50de633dc4194e9580aa007400d8e69826e04cc07c81a89b4706fc6d182b294fb00140038e6910661bd474a86a5055239944398689144621fc3518007000a13ac3f580b91cd220cc43783d714fa3a5c42f82fd10ce19cc44783771d273a4c6c04e9790de06fc59f8a329d2b0aa47328873000a001c7348833181a3a4e19a8bf89d0f13ac73ec3070d4d39a61a382a91cca)) (q (ReplayFast.packedGroup 6 0x1c00282070d2a221c43783a30f1629c456a8d79055e0ac405986b11066396c18387c7094e0f4c1e481ba87472f7c42d82070d2a221c437833710ce0dac18980550042001c002801f05aa1ac44198e5b0d420c1c3e3833f83be220c59e8bff10fd081e433836b038a21dc0038005104e20b44128a7115aa1efc4e98db705aa0e8c43782e710ce0cdc15781af056202cc6bc81c510ee01541898bdf10b6215442780070022001472d83070f8e0cfc10381db040a374c6ce43a3838a129427741c597be216c4338007000a100c27588230d2a20c438681c510d60dac19b86b516e61ac4447819b0eae20ca0e2c86707460f340c78191030a07141bb8e94838b001c0028bdf10b6100c2758823074603e4212887310ce3614155801d003604b418582010d2a209c56a8d7910621c34417870f104a274c41687bf14e221bc0bb84c305ae071416a43cd90ce2f7c42d83a301f210944398007000a100c27588230d2a209c56a8d7910621c34417870f104a274c41687bf14e221bc0bb84c30556007400d8ec906d2062416b82d5025a0c2c1008d85038b07141a183cc9d930e8c15588670452015c02a832d066a0d9c7648377111e155475c4ec997be216c4338007000a100c27588230d2a20c4386882513a61e5416b819b0389100e1d18bdf10b603e400d801d025e062402a8e5f08063a563ed888e8f2b219c1148007000a0e9c5b983351d91100e5ef885b074603e4002800700aa006c00e812f1cbe137c24d8e58827713a409d43a397be216c00380050746109441b43a390ce1e54447837700aa06a45ef885b0452007400d8007000a1acc3d7849b074613ac3468abb1d2a04bc2b8887f060e036c3f387c705ae171c0df878b0ff628cc40943a390ce1e54447837700aa06a42618bdf10b60aac00e801b000e00144118d8517961a5405d8827105a2094417883114e21efc4e9870f0e1a0b5c16a81c501b60d0c096840306160e8c43782010aca14fc1e64e798bc216da737c6af10652e6619688578dde0d9a3cac005000e1e542a587af0aa6020402a8d1b04521adc769479597be216c5cc842500aa06a442b80591dba0cd47378795110e13ac3778af70dd21b345148ce10a491e561a2834317be216c21288730986219c155801d0036001c002801f0d1e100c34a828f074620944e982d705aa036c0ea812d061621bc10082311cf21ebc24d87948e2b1c5401c4e798d2a20bc387882d0f7e209c5388d850aca14d41e6479581b608a4003868d09ca16ac5108410884b13a473c44038d1e130c5ef885b10ce0aac00e801b0d2a209c4168825105e20c453887bf13a61c3c38682d705aa0ea406d819f025a0c2c43782011b0a0f3642a884f002203b439f87430e3a1c5c3ca848d1aaa0f4c1e680390dfa10940f2846908053b765cc805503521d5c1b48eb88eaf2f7c42d8867003a006c00380050eae0b5c06d812f09d6208c34a88310e1a07123abc007000a1e4c418867306f9071643383a7033e0e942618bdf10b60aac00e801b000e001406d812f025a13ac274830b104621bc43982010d2a3614413882501da2b544e9873f055e0b543ab8249035e082c62b81c4973301540d484c317be216c43382ab10aa015c0038011000a20cc1b383471cde2e6427584e9104621bc4398695104e20944188d8514e22a9456a89d30e1a1afc1578d7905ae0e9c128819f094e03b41e9871d0e7d2e665ef885b10ce007400d8007000a04bc06d8b230f12208a169c83d10821e043c6870d055e2e6416942a98cbe0aa2737c8670452001c002836906d61edc1958e6f0dd93b6e14086049db31d840f54ed785160e6a76ac28501013b4e3db8ed1847e0e2c1994ecf825e043450681930dd136de1ba80e905ad06ee42a884f002206ec6db4d79868a35e271bc84f00220b440d78e3684170a3c0ea801b003e1704105823110bd2b2656483a68a87150c1fa84c69d9b066c0974b7386d62dca737c2851cdd3b2e43384c30452001c00280db021a063416b819306d63b2619687b69d8f061c0864e379c6e1bf2762c23310bd3b0e1b3832c97c708fc1994bdf800e00145ef882310ce0aac087830d0036007c0d28695104a20bc41889d3159e1c345f188331d860b541d481d5051e08b43e3820903be047444180b9106e3a6c3d78be70a5a14cc63c888e9d8700140038be310662f7c411886706d20ddc4478be70a5a3ae637886e89ba314bc5e44be3800e00145ef882310ce1a54418870d105e1c3c4138ad5154a06941a38ccf055e2eac5bd837306ea069442a884f00222f9c35f856908ca37425efc867000e00145ef883317c63b041bb88371d72223a760c3470fad3ae64338be306ea0dcc002800717be20cc1a381a51cf621dc4378eb90fe23afe2b28ebd8a5a2c8a75dc5371b7d3ae60728855109e00443c0878d0fbe38cc15782d91c6e06bc37e8dc7138a0fd468e4be3800a001c5ef8833068e06944338d81074e20dc3d18e7b0f1a280c43b4bdf800a001c5ef800f17c639ec4398d81066a1bd45fc4be390ce08a402a8007000a0da41b583770f6e223c37786e70dd2152c2a985551a360204142833297bf06944338007000a03945ef88371d361ebc2978be297bf219c0728bde9c7f0d0c71f47d781721f5c5b64eb78172368a75ac0550042007402c84bd1c5212542944eb38232) (q (ReplayFast.packedGroup 6 0x4b405fc19b040e06a201cc039017e071443b8049111e14e4433837717be216c0108007000a007c27683070d4221cc43787c703f60b540ef8883167a21fc1eb8cc30c6e2ff436d41fb8f221e34396884716d6131c36d888307de18dc2de40bf838a21dc024888f0a72219c1bb8bdf10b6075416a87910f1a1e4c396884710621b6c34a8637110e131c18386a107de2c940fd409b817e06245ef885b003600740c9812f025a01ec02b809b05360c1c01c41bb8ae216e204dc0bf03122f7c42d801b003a064c097812d02ee01f40e2887710ce012444783770a722154427800700220014437803909da0c1c34f88730f8e026c31b86db108e21243c0878d0fbe1c3c5f88d7905aa150c6aa81db0e5102fe0e2804917be216c02a801d003600140d4810d07363b5c097812d00fe09f401c869f0137026c437403990de219c024888f06ee071401c409b90ce01244478377038a2f7c42d80590922026c42f8307007300e4277409b8556080418586a10d0501260e2887717be216c155801d0036001c00281bb0f6e012404d80bf0f221cb4173833f07160e34040810d025e04b4183869f0d4221bc0fb8e650dca14b423f8b6b1ce90b9e0248bdf10b613b4173433f867e0aac002800703761edc024809b17be216c00e801b07e204bc1e6812c87e300140e28a0d0fb50f36114805700aa1a7c37386e9079a0644761433f817e1e4439682ab000a001c0dd87b70092026c0e2887717be216c00e801b021a04bc096869f10de1b9c37482a90a5a385205fc2ab000a001c0dd87b70092026c5ef885b10ce08a400e801b017e04bc09684ed0d3e1a84183887310de1f1c1f8840310660d1c19f86e70dd20cb4195848303223b5219fc021003e0cfa201c05500b20f6c366836907160e3429282d50102153c0ef86e50cbe220a1f8c2ab000a001c0dd87b70092026c00e8bdf10b6006c05f812d025e0c1c3e3886f09da21cc350869f10ce015c02a8021003e0cd41b383db067f0da419f82d487b71b9c374848314da0f36114805500b215440c88525066617cc36440bf809200140e288770556015c02a810d141a064c76588570dd1026e114805700aa06a40c481851732398a024c005000e06ec3db81c510ee2f7c42d82ab0452015c02a801d0036208c34a8825105e20c44e9870f0e1a01241058369013620dc05f812f033606a40c2856508060cb205fc049000a001c04d88371c52208c0e288770d2a20944e988310e1a082c1b482ab00ae01545068ecb06ce1b14374409b800a001c0dd882310ce071443b8695104a274c418870d0092082c1e68b1d104e2b545388855109e00446bc80bf05b2132c266809b1b8e12a405984a71c6e0f4c71f82ae817f071443b8005000e208c4338695104a274c418870d0092082c417870f17be216c00e801b01b60b4409780bf1ce1082e4338bdf10b6015400e801b05ae036c105812e879b219c5ef885b003a006c1b98cc71c720ea406d8ecc8093071402484ee873f0d0c157813d84920e9205fc3690d2a20b450a852d098a02fc65e8882817f32ec2d4409b90ce071443b8695104e2b546bc882513a636dc4188b1d14e22154427801105b2132c266852f1b8e14dc3a8872b027a1ed404d84a7075e27241ed409b8166026a024c867038a21dc003800510461a5441289d31b6e2c745ef8855109e21bc01c8373079a012400080e705b2132c266853707f23b6439540498d2a20c4386882f0e1e209c56a8855109e01246e38d91138901262528855109e1cdc05f8ebb1962012205fc1a3073e34ea024c737094a21540038011000a012405f82b1068e0d0c419871d1d3612343d7852f0acd01260248345052a0eaa1e6c867000a001c01c8373038a21dc4118695104a274c6db882f0e1e2c745ef885b05562154427801d0036080418583cd1b8e27141fa8ebb1d2e133a1e6c2ab04020c2c002800703761edc01c8369094a071443b88230d2a20bc3878bdf10b608a402b8055003a006c39b83f101b60f3409681a9030a0cb46bd840386ce14bc74d87ae87e30014003803906d2219c0e2887710461a544128b1d13a60b640ef8883099614b465e43cd90ce071443b8695104e2b54002800703761edc5ef885b0452015400e801b01b6039c09680bf0352061415883a3866a0cb201cc867000e0014411869510621c3441289d317be216c1558055003a006c16b80db03c200e4100830b025a082e0cd81a90312081e0c2879483c30d140d188288073071443b88670d2a20944e982d701ce0b542528db7105e1c3c58e8855109e001c008800500720d1c1a188331d361ebc2978d55098e1c7438f83f507e227140f080028073071443b88670d2a20944e982d701ce0b546db88310e1a20b43df882715aa2f7c42a884f056200e41d241bb90ce071443b8bdf10b621544278007000a0dac19b81bb106e081c276882310de1a544148827105a209441881a3033e2b543df89d30e1a0abc15882d505ae0e9404b82030073082c66380bf0e6a1cec39387170072374a103c005000e06ec41b82e7040e208a173c1c517be216c02a801d0036001475a86ef1cc63b3a0ddc007000a0b9c0dd8207110e0cdc3778c0d0d45081e155805700aa0c4c1af833710ce0dac0e2887717be216c00e801b0d2a20a4412819b13a63b2c09741bb80aa0c4c19b8bdf10b6) (ReplayFast.packedGroup 6 0x219c3f58e7b10ee069456188330dde3a6c35287af0a5e21bc579caf30fbe2dac6cd4ac38042001c00286b10f6e1bcc3228c3e914b001c0028823114a1fac5618005000e156c3fa80bf10fe008411482ed05de0da45cc8833068e2eac3d18acb0d322e842e8888303e6217a561c007000a22943f5855b0fea02fc43f80210036007c561836905d22e64419834717561e8c56586990b8217447624b9986d202fc43f8021000e001474d87af10de173c34c8a43106214cc386888f1bc60e243db4ac380420014003855b114a2b0c007810309261fac0d28b99105e1c3c59288331d36326c3d784d70aca14cc75c888e964b0014003805700aa1aec1b38b2505bd2e6605f887f004208a434c8ba10ba2220c657885e964b08a400380050d621edc195823f01021e547414ac381b60014003822900ae01542618695020e20940c9818d163a28343d78e9b10660d9c1968e7e914b02fc43f8005000e156c3fa80210452007400d88a511063a7427488770d2a209458e8123025a036c50687af1d3620cc1a38ac3195e29b2561c69510621c3405f887f0042006c0038005003e0da417483a5051e08b4536cd6d0f8d283629784ca824700841148055024606a40c482ec914b015400e801b0b0602fc43f8ba1104a2c7400e801b09d221bc43b83f918e20754452812d01b61332452c02100aa048c0d4818905e1219e02a801d003613b42c14857804213ac6de455b8452156a425c0210036007c424c5e31c691f463ca8e768f6b142c3d4c4830c051e5632d854f0dd91d5e32a85be8b6716cc272473783f20a2476d47358dda19a4374472b850e07e238bc007000a3a646b045f3834a02e408b44d9804208a42df82f307de136406d84cd10ed16f619a85a986d22eaa2a1c3471065100e0fc82f287e3008411482eb05e603ec18840bf8ada02fa04dc273013509260d782ae813709b41d240398ada35aa010c03910fe008474f885e8043001c00280210fce219c0ef85a8804300e443f8021003e01262ec8b3c8073001c0028813000e001402488230d2a209c3fd85cf0072026c5cb84028137001c002804910460fc401c85cf01361a54418870d074a209c3fd82490afd04562f082308073026c4338007000a0124411869510621c341f883a5049a173c1d3882513a620b43df803910c608a400e801f0b52100c1ea84470856082442f82c906021fac08a82d68807001c002804910460fc42d485cf01361a54418870d074e0e9441687bf0806150c41b45a990ce001c002804910461a5441289d301360b522a1c1a304da067c114801d003e00e443182c90092215442780110e361c743938775052a0804104830f084a374c43b4403800e00140248c5910450fc601c83cd90c608a400e801f1ca90cfe0d28be705cf15a4232848e840f0fe424740bf8042007c452409b800a001c433836b0f6e0ddc447803910c607ec024882310661a544138aa506d208a400e801f01360b2a024c049111e00e44318229003a007c1658005000e02fc41983551ce502fe4338377000e001401c88630452007400f82c9060a1fac1658335017d01260248229003a007c01c886305921a7c103836913e1081e00380050072218c114801d003e0b2418287eb05960cd4103800f0ce620cc05fc1a5017e0e9a103c007000a081c3f388670072218c114801d003e0b2418187c703be0c143f580e505b61e34173420790ce0124114801d003e00e443182c9040e21dc0038005060a1fac072869f16321f44173c7a30596082e19a8baa840f001c002803910c608a400e801f05920c143f582cb066a012434f86731066069405f8aa906d20e9a0fdc229003a007c0e2c3550595012601c886310ce08a400e8007000a007c024836906d60ddc3db888f05960d54419809b0072218c002800710ce0124114801d003e0b241bb888f06d220f441f8acb0e1e1a5444383050fd606942b2852d0de61ba204dc3350452001c00286bf0d5e18343d786450dda15442a780811da208fc2848606809300e44318229003a001c002801f00921e343c987a310621a5404d4049800e001402487a315960df4024886705aa00e44318229003a001c002801f05920c0c18287c70fd6077c4418007000a069405f8833030b1bd456e40bf8f4e1c3c2b286ad0a5a3a1204dc88705920b2c182833517561faa024c86705ae036c01c88630452007400d8007000a007c1658335074e066c0978eaa807300e45ef885b0036007443381c510ee0124447837701360b5c06d812f033614e43d4820a813700e404d81c510ee0124447853910ce0ddc5ef885b00aa007400d87910f1a1cb43d184cb01b602fc0974039838a21dc024888f0a72219c1bb8bdf10b62154427801d0036004401c81fb0d2a221c276887310de06143c587910f1a29c456a872d0e1e1e8c4238a7d0996150c6aa839f0db6036c074871d025a27140cd8ac2830b219c5ef885b00720124447809b06ee015400e801b05ae036c096819b03520614103884b0e1a1e52103c055007200745ef885b0036219c0e288770092223c1bb82d701b604b40d481850336039c16a8db710de026c29c822910aa213c0038011000a1ad436d87b704ee0cb43ca83350f461e043ef82af0a86131c0d78e8883f7026c4338049111e0ddc5ef885b00aa007400d88251062274c38682d701b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a644138aa50d7e001c0028833017e21fc089857b055209b441b42a9817e21fc003800500360084008886305f2208c17a87c70ba22172136c1231106001c002857104521a3424a82de8227048c4418007000a006c010801110c60be441180bf10fe0bd43e385d10d32209c2b88825163a20b455887fb0452015c02a801d003e15fc306864310de00dc10981d505960d94346860506321362008c85f15961f7c3c0876b017e21fc00881c1000a001c15488370246220c3a3854310663a6c3d78695110e212c73d87c710ee0a4c5068113167e085a008c005000e0aa4091888310be16c43a4876b0f7a2b2c1be8005000e20dc0d280bf10fe001c002884b0f8e06fc73d887710aa213c008871710de2cfc071803716762ff46e98213042e02d41ea826d0e51217e002800705521d1c41987f110bd21ce0c6810690bf001400388370452048c44185710d1a124c43b8e9b17b61eba3a3c05700aa0aac35d8367004208a400380050d5a1abc358888f0f5e1edc1c48aeb1c861e540a78e768e27178457642a9817202fc43f8007000a0aa41a1854315aa1e8441387130f8e0a4c5c042a9817202fc43f82a9037e29e405c84ab017e21fc00380051d010aa642f8713104e20bc56782a88e27001c002802100360bf41be42a9817202fc43f885500222b546bc87131605048e00280070042006c09182f50fea0bf441182fb0fd60aa443980bf10fe08045d08827105e2b3c56a80b90a8635e458180bf10fe2154008871387b20f5c38e8713007a2c022a1c34303820ad2232c3f9084b14bc26342a9800a001c15487af0036008409182fb0fd60bf4411842517ce14b4299888f1d7239ba212c0bf10fe001c00280210036048c17e8823174220c438682f50fea0bec3f583691732150c5d541038206100e2a684de8553001400380210036048c17a87f505f61fac05f887f05fa208c5d088310e1a3a6c419834717560da424a859d05522c9403e81030a9a35f2154c0210036048c17d82fd09e63ad2091c12310ee001c00287c7017e21fc23284250806208c5d08827105a1fec3df82a90fd60e8c4094403824621dc00380050042006c17f87eb08ca0be43fa80b9034a1f1c2018747022e037c07180bf10fe171c40387dd148e06fc42a884f00222f8453d84c507a2356c2d24465824621dc00380050036008441b846505fe1fac0d2886f07f22b0c4198e9b0f5e14bc5d6c70b098d2b0e5618e8288cb00140038837024621dc3e3801b017e21fc0108823174220944178831163a1c3c3868bad0f5e3a6c419846505ee1fd40df879b868e2a62232c007000a208c3e3801b00420b3c1148855109e007400f87eb062206942b482cb17ce1ac423283350a7214ec5c083a705221e6c1c14bad800e00142978a8396d6204a212c0bf10fe171c00d8021000e00143b48ab1105a1a6444382f905fe1fd43f580b908050aa605f887f000e00143e385c70036008417f82f710461fd45d08ea5037e209c6e28a3315aa0aa21f8c293037a08421d1c5c707f20f5c6f041238746223c1f88021000e00143e3801b15061fd4091888705fe39ec3f58873034a02e420187471676204a091c0bf10fe001c00287c707e20e8c4478a830fea06fc2e3801b0d1e2e847528311104e20b421287fb14e22b5455888731b8a048c154c44907a20aa2541c007000a07ec5794403817e21fc0df8a8287470e8c1f880210b3a0e242a5840287e3008405f887f000e00143e3801b10d60fc443182f905ee208c3f58ba110621c345d68c13111d2eb61e68bac982721ac1e68007000a006c01087c707460fc443182f910460bdc3f580bf10fe2e84418870d0b3a152c0d283a706d2100e2018e650dd90fc643580bf10fe171c6948ad5104e1a644438007000a0f3473d887317fe204a1e6c33707990e8e00380050f5e0e8c35b886a8747001400387af00420e8c1c486b3111d0e8e00280550b3a100c0aa8007017e21fc3e385c7003600841f887f507461e1456a8a7f104e1a6444382ff1cf61fac5b6887287e3001400387af03f639ba1d1c007000a1f1c00d80bf10fe008411482ab037e0fc417f8e7b0fd621cc05c83a305690fc62ce822907e232e40fc4403804208a403d81030805303608182f2869b0d3405a82b497fb02fc609887e97bf121c147867e914b0f2c2c0401b803621ba433c021070e0e14040401b800e001400d882310ce21cc05f887f0b9e1a644138a71024521c606d887090af0754119455b8a82132a1edc12310250aa605f887f037e2154427801105662fc405c8d9e824702fc500887e80370014003802110ce007400d8857111e229442d8e9d024621bc09680f7055220cc35887b70de6399461f42a990e6156c05f887f0452015c02a80590dde0f6c1af86cb0d9a18342928b61110627cc15484fb0dc90f6e377802107120f6a452c857111e0014003855b0fea008443388730452043c45282ed1d8220cc37786a70dd2135c27848a580420da41c48d9910d5215e00280070ab61fd44338873114a1a9442b87eb102602fc43f81a501722f7c59d8e8c97bf02e43a38a711911215e45286a5017e21fc433887310ae21dc43785391cb92296003800517f9219e0038005114a2f7c447886717fb1bd4579c6ad1065219e003800510ce1fac352886f1cf621dc29c81a515e52f7e0038005114a) (ReplayFast.packedGroup 6 0x34ee35185030d0e014c56e85e511f223d44728d1b096e23a45b08c3b8126024461d4d1b87720f9a682c56d11e916e61dc85b898bb0fbc59949e398ba278c47c85d91a09344e67a868d09321eb2688c08f011a0bdc09a4d059a2231742e088e513c623d45fa8691104e1fec5388d049a23278c6034c5d93c623e42b888e513c61a544138a710ff6317447a8bf50b9e341650088e911ea01c4037807300a61acc35686b511e224044708495096e0f1c1f3857d076a1834288860906421b3a637c40f0b693176614861f13c623e462e80db0d2a20b4558882715aa29c4038806f00e6164c2ca83c7036634146e48c6f11d2344405684b517720ad2688c07100de01cc6fe8d078d6623c2637c08f011a12ac05680b918dd34162ca81b30b260f1c06d88e5011e02340298e4711aa175468288e907ca12ac1d980ad025e234401b821303aa16ea682c3e10f5a126406584bb1bfa30d262ecc5d0d2933ee09b8135013a043266cc9dd11e931764128b1d1b51278e29c89e318b9335e58e8b6a99872e844f1c825163a278a65dc50b11e132e624c84970f5932c606884ba96bb174c0df8b5d1a5132b62f582fd0d4906de1aa829f065500ee41289d305b2039c07282d502fe20b450a8ab10b460fe413b8e510e4e06dc388803a993f270c6564613954a29c425389ef0176184c35f472b85de1cac1764c9d82e22d3400680d6987f0b24162816f187d326e14f82c518a30d441a98060987f099c0304c1b8e06207a609c2a710692ff61c58bdb8cba1bb25e1c5e314dd2e6651b85a09703124c5c04b97894615340a6850c9703139c25b4b5988ba05cc0304b5786ae1b2a59fc6cd0b621b2259dc5bd06ba1b32592c5e1164307c42db4b0b8c1e2e5a581c8dd0012002c41a4afb92e22a7c4af4ac3854215c442f829d053e34341dd85b50b7e2ade2f081f6956b2b545528a71068e3a3c4f78a9910ba35e4309c25100ae11243094aab892a39b45ad4a9d817635ec58584a8814f029c6794a7991a2002c00487ea94db1a2c17582ef0326041a51ac9ff132928be048808d04621a841164a238a5a2f9a4f5c3af098d279e038806f00e61254263852f11e100160028a3493cb001472649e1800a393a4ecc0051c5527460028aaa9193001466b47ff800a1ffa450c005156d22660028e44911f00146d64887800a3632441c0051aed21fe0028d1280ef001403b4877800a341a437c00519f521ae0028d1090cf001444c4075800a01d2017c005005d01e60028078806300140184863800a3412019c0050065217e00288a090b7001464f462d800a18b242ac00515f5213e0028cd8909700145e147d1800a2d623dec00513cd1d5e0028a2e8e8f00144f54061800a018238bc00513c116f600289d08b6300144f244d98d1614442c2851287b70eec2c2806f00e61a2c20585590a2232741948404879b05cc0b3832e84530f342d886cd04521bd44114229800a0f342d886cd0d1608a426c85b9097e00c4019868907b616ec3f387e310261714306802d1742209c3fd857f036616f406987f514561f1c33a82308b7b001411487ad13a116c6002868b079a08a426c85b9097e1eb460d43db879a16c436684d904521eb41ed45b988b60f9a1edc68b0c5e31441ed45b18ce208a226cc61f04510f6e1f384be879b001411487ad16ad0b8e226844085bf09644644229800a01d4017803300f208a436486cf17521bd419a881b10460b7c17183cd0abe2a7473087ea879b1a2c286831f06fb05940a942e39cb2206a16fc377144508a628b87af04522ebc359881a8453001403c851f0a2e11043d68c9f0d1207ee12c86088247095c12041138ae21d5a05fc2c705960c0c0e840818a8a0dec36d40598a72158a02bc3d907a2276202ac517092a1b3c38384be8043001401880330b82170c3f3801f8ae2190c2dc401d948e0ff42178724803707746c485a28023039408b4007956a12aa002c01d111e001400380bf10fe008400d801110b60bdc3fa82fb0f8e06fc17f88230ba21a644138ad516e21edc09188830ae2007c17188670cae16fc23c8112803f001400380bf10fe008400d801110b60bdc3fa82fb0f8e06fc17f88230ba21a644138ad516e21edc3fd8123110608a402b8055003e01643068ce5055202040a781fb065a20dc74d8366855315c432c82b683f70084008885b000e001400d82ff104602fc43f82fb0f8e174434c882714e20f6a02cc0bf10fe1744590401f800a001c05f887f0042006c008885b05ee1fd417d87c7037e0bfc41185d10d32209c56a8b710f6e048c4418571003a223c114805500b2007c196815500fa110432181138c061864579401f866a02fc43f8007000a008400d801110b60bfc41182f70fea0bec536401d800a001c05f887f0042006c008885b05ee1fd417d87c7037e0bfc41185d10d32209c56a8b710f6e048c441822900ae01541c4864b15521bb437883671c862bac68d819100420e243e84011834a006c010801110c6044c0fd886b079a001c00282f9104602fc43f82f50f8e174434c88310e1a0e9c1b8888f022600444318229003a007c1658007000a006c01082f9104602fc43f82f50f8e174434c88310e1a048c441864b0b7a09b637886e6822700444318229003a007c72a8007000a20cc00d80210022218c17c8823017e21fc17a87c70ba2)) (q (ReplayFast.packedGroup 6 0x130425d849707cd2b4616c8ad104250ad657782b5171e30a256fc4ed1c190ad615a88ed0a7223f45d18cc311f1081e44880830e061f3410384c68e0f0f6442e42b591fa2e8c47c85c30d2220bc38782b515be2342126c24d04a60eaa2a1c4470ad10ad65d188f911fa1c1c07d82b50e0e03ec47e8ba311f2170c2748bbb11c90ad62e18691104e2b543fd808f011a020c038806f10a601cc09781351a2202b417d8dc90a8623540df8ea51b8a0ad42248345068e205a5d1cba3188a23b2689c24b05292eee47483d70d22209c53884ad07ae1c1c047808d00e201bc03980ad025a0bdc17d8dc911aa06fc52f4adf834a2b7c5dd4bd38a7a36fa5ddc7070d6a36d44704ba391fa278c261870715de18dc3688e290bc236345e984ee95df1c1c02a8ba30b822bbc47e85d10b86235447c864315d92bbe3838ba317762bba605c53917c12bbe5778ba297772eec60588d497472e8c1b888e10e0e0a8c02a868d00e201bc03986b31a7623c25e9c0551a252e8e5e988f9188a23b429c8ba30db531166228706988f0a747204adf80e201bc039849b15be23c2622c05500e201bc03986b50d6623844eb88f097a71c1c02a807100de01cc62288d5177623f4348882514ce2f4a622cc290e0e311c4238acb1c5a311447e4d8d85460a7407788e0988f0154038806f00e62f4e36d86b50d6614e447088f111da275e1518c928e0f237438388d513ae1c2447c8bd311fa38b44128a671c291c261bb85c703be1c242d14c0b8ba623925e9cc4518512e3e37a8c4693af275c47c8637171e302c6144b8f91fa1c1c46a85d1185215dc5e9807100de01cc6c68dc9037e3a945c78a409b1b1ad44708355190f186436749d791ba30a438388d506ee077c62386f511fa275c34a4a6980aa321a383c093012229a431b870711fa17ac6c686829c6f34ec3464abf83a608da383ca690c6e2374368868f0d2a20944e98b1d0e0e14e42638ea90b3e38a42f088f88e0f01bc038807314d218dc34a88250d6623c44e9882715aa23b424d8c2900de01c403988dd0d6623c41bb86d10736015430c86030c0a10fc71a86b505ae238406d8abf0f5a372415380ab0e0e0cb271ac07100a21eb40a882409c570eec2084e2981260244341867f0c321bda708c49f0d1929a670888fd14d2385646e837700e201bc2bb80730d5a1b6c35a86b3120214b429c88e111e22f4c476849b0a16143421f81510f59384628186ad12021bd458a4de198ba131a6e3c4ef13c536f60ff822c8dff1bfc14a4db580aa32321e9c3d3094d36b6047808d009e04dc09a809d01b130ae1b48c2a951b2a342534d9f8c2e23d2604c0930122192c6044d9b8bbe2cca6c4c0db15653616250868c98570e941c48c2a9aef11b46da4a078946281a69dc4a309421eb268bc43f190d341614f82ca986b0ddc5014c07887e142a4dfc5dd137d015602a8c06976b173c1eb8a5e94770b2404e884a8bdf0efc20840558ada23d42f788fd0b8601545da88e88beb09341d240558ada014c68d80548b0b0bcc10f82ec80ab01542c289010ada2f4c34384bf096e15d43d680c50bde01cc04e84f31b12306468b40558b0a24042b68bd30d0e12fc47a85750f5a17bc47e807300e201bc0658dc90ae223e45d0882715aa027c28885f500a928be28b8c348b0b28bc2c2859d0ad62fd22c2c8f91a0a17bc47e8a2f186a161435d86890d5a2e844828827154a28ec35f86b1066a238436f85750dca1eb42fe8c8582a20cc251dca2f0d76321461d4a2f8ada28ba39cc739017928be038806f00e623d451d85710aea23e43d680951a76372451788e90bde23f45d0882714e212a405d88910106214c6bb80571b0935de2f7885d11f928be039807100de35dc2ba87ad145e1a1c25f809f16b636426c4c5750ae21a1c6be4d7780a6346a69dc8f50bde23f42b888f91742209c53885750f5a28ec34380531a7635dc2ba87ad11ea15c447c88e90bde23f45d0882714e234ec51786bb0d1201c40378051009e01cc6c281b305960d946c48d918d5e23c26c4c687140d36162f788fd1742209c3fd8a3311c934ee05680cb095223a251dcd8911e928be617857111f223942f788fd0b921a444138aa5145e183451d4a2f945e239460385ef11fa1704296807100de01cc3488825163a1abc5b58b6f11e105760ae8cbb9c22123a651c7cb091d28ee2ba87ad0d121a1c038806f00e61afc35786b1066a23c4470815119461442517c093012219fc36e86848bdf17bc68246638a5a14bc65d45ef9a76140c344807100de01cc02985771b1215c447c85ef09ce361447688e5015a0fe42ba87ad019602746e48a2f0cc61a842f588d50e5606fc51d88dc945f01cc038806f0bde014c2818d3b0aee36142ba87ad0196372404f857111f2239427388ed07f21a1c2fa8a2f0a221fe44788b1d0849198e04980910cfe1a1432286f5186117be47488e50bde34ec34d857111f2024c04886631b221a02331c5ef1a761a6c28186450cc624143648c288bdf15c447c8093012217bc33f8d918c1a2d822f7c093012219142f789050d0a363637a8c289b1315c45774ba3908e202458688e4945f23e402882ab0aee074c69d80710c1a28ac46a8a2f03fe17ac5d14d858d0e35de68d84be9a7734ec37a86f3186135b61dc83ea9ad705442884d3b9a76241461485031629) (q (ReplayFast.packedGroup 6 0x19bc6e48115070617ac47c88d511ca28ac4008a7f0dbe13b413946df856a241401d811511f2239420b86df16c223a236fc41700e601c4037866f1b920e0c01d85eb11aa0ad4482811511f228ac4018787037e140c2bb805314162bba337c417056a241401d80e111a21c1447488e516c2045447c44178f3200ec15a86f3120907f6275810c80770ad448281fd0de200ea1a7c797069d00ee47e84170d32209c53882b5120a24042bb81fd007619a402a8cf90ce2327c472866f01c223443588a0111c223a465c80d10dbe12fa337c1fd120200ec33482b5120a0154338860519f2105c47e807100de014402780731b920d9c1a38699104e209456a89d30d5e1ac415888f111c210fc71a87ad15d60a9c46e832d06d20b5c0568d3b174900ee01d82b5120a024c048860d0c8a19fa01dc8fd082e0ad44828691104a2c7441380e111a201c435888e10076237415183890cde235475188d905ee0bb417580db01f623b40fc8c5d099919be07088d10aee024404680510cde0bec55f403b91fa105c3488827154a1afc15a890511fa0b3c20b8691104e0154038834711b219bc46a803b11f2192c0fb85b68cdf1fec20b80e111a202440468301046e06cc2bf4417976223f20fec1fd0b820e0a0fec8fd082e24043378699056a24144128b1d13a6210446a80e111a201c4037807310ee0bdc46e803b11f21abc47881fd117100ee0ef8c7107de077c4168a150b4611ac41289d3056a2414448808300e201bc42980730d5e00ec16c88f111da036c4f3c49b14b521de35888e1053e0ad44828825163a274c4168a1510822354448808300e201bc42980730d5e23c443b88dd03fa22e447c81df0b4631c416a863708d60da4375803b16dd22e602a86550b7e1b941f7852d0a96131c47641fd83aa07f458c82d490ef0ad4482838905d61b9c55481d50c6e168c47c48418d32209c41688250ff628544e986b111c2038446883010f320244047808d0afe06cc11681d51082237416c80db025a02b40688bcb11d121060468091045a075415a8905173a0e2447c86e70c6e168a337c9010f3201c403780731b9219bc348433f868e3722070c2b5120a038447c833f140a20b45d088fd10021c3c0d28ebe8f330ad461d89048af33a3c6e4433f81c223e415a890500aa01c4028857910821bcc47e85c317661834322860504820cfc15a8905082e15e442086f311fa015443b88d90f32319a43bc79b1201210615a8905187635041c14579856a241419f841712021e640d2805500e201bc03985790d1a198c6e483470c8a3a3c41f88410e1e1c341d3836917aa15923ccc07100de01cc249849511da22e4478852f16462f9c47e4663853e31f22bcc2b5120a191419f805500e2014403980530c1a1814301857911b2198c2208cf5053e0902331c055092a345a2bcc2b5120a105c4808c3b0de623f42bc869110621c344138ad50c1e18440d2808310a606fc1a38ccf0cc51d861d383ab04de0a52331c3a707561c74137877505290cfe15a890518320cfa20bc2b51832241219fc8e9056a2414480833f0de630ec1c185c1170a15f21c1c2b51872241219fc8e901c223e4041885311fa2e84413882f14e21c3c1c186110c1e105c38e87cb14020cfa20bc0b717950e0e07088f9174220bc3878827154a29c42e1808310a62d842bf857d0d7e0f6412784a9016e1c743e5833e83af0fbc038806f00e623b420b84c7077a0eec33140e181c223920c1c49f093a1eb2070c183056a2414087805501220234038864b022a23f434c8827104a1fec5388b1d01c223542f085b515da31b41f7857f036608dc1868ac303ae09ce50088e883af09cc4f940e18306075c15a8905022a23f434c882d1562209c53886f11202038401b8213037e236450088e90d62238414f8cb913e5075e15a8905022a23f4325818300aa024c04880710d06178446a81d70b7e29740fb809101260ad4482864b0d06178446a86810c1a045447e81830afe1bec0df88e911b20a744f98493092a126424b88770dc9075e01b818301c20fbc0eb88dd149a0fbc0c183d711d21a5c416882515622c741098273037e23640edc29d13e5075e1f780370306038434b882d104a20bc55887bf163a2b3c1098429084e06fc1c183d711b223b4474849308162cd44f94183856a24142e788fd022b1bcc60440e1856a241402a81d501c2170432585b681c3045446e88e503aa01540c185bf0b6e0fbc2f085df11aa23f40eb81db006e1a5c416882f0f7e2b3c214842709160f2c6b088910106214c07080dd138d0e0e0728d1d0ac2046a139c49313ce23b20f6c1af0afd060e15a86551209045615a89050caa045447e81d500aa177c2db411591ca045401b82b5120a173c0ea85770b3a2fd40d28699104e20bc4188ad5159e1c3408d80db03060bcc1b48389074e238419a833d12021bc4366418380e201bc039829d0546372469488e0822b07542bb8091011a014446a8183053a074c08a418380e601c403788d5171e372415a890511ca173c16781d50b3a069434c8827105e20c456a870f0e1a2e8c1798bbb04e607b43aa87610ee61e642b2818307060cdc5b883ab16f60a525ddc2b5120a2e8c0d2810f00de013c6f183a711c20cd41968c8102aa041c24d8db497470da41c48de311c12e3e0ea8091011a0bd42f0823495df) (ReplayFast.packedGroup 6 0x16da47cc149066123d606280f5026123b61c8838f1b9123a60ef81e503850d2e4138aa506961afa472c193015511c6238844a91c303bc49d48dd84aa0a6a46cc1f50b6d2356131832a91a310fc20748b992d606fc49248b583260e4a448c5130a16059c0a9488380b614aa440c6b11d1e24ea43dc0a302a521de01d86e90dbe1b92439c939121224ec438c36b1b95214e01d800913b121061b185130a16059c22c852a907f07bc17547f382de0d9a3d6c2fd03f11e661c78e668f2f154c55c474d81ca02e40d28a03170e045a382c03b0016002441946df832628a2144c2890cc700ec441462b8076155468f8009160600c401782f28b730ab42dc4613854a22d2293c03b02c60182291c52300ba149a2dcc0150c25015e00b80568b1300ac7284503855603ba26cc61719a512260148d5a87b7125c69043b79102358a172c62b1c490b4e2418d0e8413193c5924207805638ea0ebc2a31c8505fe1408240822b11e471540938b1216e2048c0a31c7901ce01d800900161f9a038c0a310e501be01d80090016217a02acae5007700ec47240538e5e1f62028c7490ed6046c4388212809f0d1c157403b807623f408a82d30de605fa01dc1d7022a024c048868f0076170417286f70d0900ee0eb8901009e23b4348817f104a274c0298051076e045401d88f501260244038806f00e6081c33f85e70bb2235447c8b0700aa23740ef82d901b6296c6c84055809e23b40eb890100aa014c02883b7191a31f2103c64502ff075c618404f83ae24046178115007623d4049809105ca1a444168a150c8a19fc2ec88f907f2169417281d712021a444168a15104a2c74418870d007623d404881150126191433f85e711aa176447c87bf00a20f1c1fc8423161a109c245804f088e09d40ef820911ba30ac5ea8cab040e067c0bf83a885cb045404980910b8217245a2867e83af045402883c7007623d463088fd03ae24145d487f3145e217447441d7807623d4630811503ae0b9436783550d6a2382172c8fd05ca28bc2618dc683af00ec47a8c6111fa075c348882513a61b44028805500e201bc03980531b920f6c2f385d911aa03bc47c88e1011e23b41db8c8d11ba10561bb89fe876f0edc24983e487b700ec47a8c6111fa075c08a80550b2a06cc1ed803b11ea318447e81d70d22209c56a811500a2130c4f184ef095e2ee415743db85ca1b3c19a8a4083af00ec47a8c6103ae23f2194c19f16fd0b4e01d88f50126024462f42bd89261a320ebc5c913ba23e2028c051007623d402a81150b25014601d88f500a2179447e4051807623d42ec8050811b0a8c1c482ea80a3023447688f907f2170401d88f50bce235402888dd0d32077c5314183942a1692028c115007623d42f3805500a2023447688f900e201bc039818311e214bc0daccd71529060e02a8d3b191d023e29c869919ae2092046c03b11ea179447e85d911f2179c46a85c100e206d446c81f903ae07f446e81df011a036c34b882513a60b62046c03b11ea015408a85990306023c046868d057a0ae409641fd853a03ec17b82ee83af00ec47a8055022a16640c181b311fa234401b8a4b03be237402a8c8e836b045401d88f50bce0aac01d88f500aa014602881cf0b31045601d8d9e81c30a7451d872a81072134302404f809e01c403780730d5e23c402a8e36809f03844748053009e1aec295805500e201bc039868b010623f435888e1054e1eb434a8827104a29c458e86af0d5a23c448284a7087e142c1e383c50a960f6c0eb408381060a9c63e40838cc6020c46880e111d201cc038806f1d823722041c07300e201bc6e48e8f107a20e43c080e1009e036408a8bf300e601c40378dc911aa23a402986bb0a5600ec47a8055011e023419481fd068e3a3c5f88d79055e0ac40da80b3010604bc3508e0b0b2d020e41f870f11ba2244041806f10a6036c093810d05a60dcc1ba87ad075a1bf437c89c50e3612242b1868b00e201bc039852d0a62137447883bb0a1507f602780d9011e023403781fc865301cc038806f1b922244041885314ae0a8c1d688e1095223941a089ef01760f4c6dc411581c223a4029804f0d7614ac08a87ac83fb36b40fe812c822b01cc038806f082a3724345803b11ea015435686af0d62241447888e1087e0a8c26c850b11ba0ca4296854b0c1623b436e89fd10420c1c46840e1807623d4038806f009e01cc070811511fa140c20a86df0d5e1ac447888e1092a2aec15387ad01aa0f8425f46df807623d420bc5e90705105601d88f50bd202440468416822b2a1c039807100de04542bc427386020b2208ac273022a29a2139c27301c200ec47a805501220234038804f001a0f8424b841509860b9425b84bf09d203540e5868d191e0aec6de466f81a213ca20ac03b11ea09cc038806f00e6105443d8d90882f072c5ba438389da0cfe18386a8856b0a9c34640e191aa038415a85cd11c90456038806f00e612546c840e181c223f401d88f500e201bc0398693104e2a9435f86af0d6223c4470849515760a7c19f40e181c2045415ac8f904e700ec66c411589ce23b401d88f50bca239408a88d10126024413989050de61d32139c1a507f214e45d640e18076038447a4115807623d427680e18bca2d7c617403b856a241401d86f3082e00ec07088d1056a2414038806f00e6)))) (q (q (ReplayFast.packedGroup 6 0x2264fc18f00ea128c28648a99dfa3c141f243eb9e0e0fac76c839907d63b647838495139e002c78486e3193e22a41f34f09892a363c2854f078516327c7814d6d92d61ac44d543eb86c63b3c78183eb1dc2142c16984831ada22a602f8abe87d70d8c454800b0a220fac3438f0580be29a2781c28b1a462afa780c00908f635ae2518d6a9dff1a4c4db4c1d8542307277ec44d076a0f9251ac955146a24aa77dc29d14760bba42cc73110b13be64b38bc912193bde25084a3106e21744114ef580fe0e4a779c29d05913bc645c893a9ddf002c00488629ddb0ecc2074eeb9dce1a0434d86f69dd30c041634ee788a61242757c5e31d5d3b96017872a9dc7153c2858ee18942128c03c48a98016002445483ea9dbf027c7654edd8942128c03b4edb80ba017c1b244d589aa103a76cc197031e2d6a76accf70d6a25c2769c937136626dc6e789609d9f065c0c7850e9d9b03bc4b84ecb82c6054a3d4c47b0f512e7e4cd89b3173e2602003c0070d213b264b689471bc62462762c54f0a1d3b0e4db885d131d3afe18182c49d6b26ac4d8893512be200c4a54eab937214e44cc4ea38a72264a74fc53913293a76253898e9d3714e44cb4e9986b2018274bc45307c93a561498e8d8d5a1c12744c061086e21aa742c29f0c0a186c42788f997f223e2741c193031a0cca740c18d014604326cdc3ef07f2366c4d948058b8620142d14c078942301a0cec6870ad6138426f847f0bdd06060ce85650302046a73fc35b0c621b2a0e2c29f0389381e70384be9cf7191c32488529cf31a0433d827904aa179c14d4e778aa615545814e758d1a0a840194e738d120b22738c56b0b6a16fc2ee81f69cdf127c07f84e49cdb094c2748cb09ccb137426f840d01f2214a38ac1a3034a1c52399c7331049398e068813a9cbb15ac2ee85b69cb3155472c4e5b8de2344272cc5530cc539560798310981b15542a98e5503ea30343448ddf0b7d30360fa8c0c9cab0a9400481f513b909b6329826c9ca31dec3b04c61897a230406a44078016101c6304e4f872203f41794e4d8c9639e270ac43f0c05377e2058032981b303417989dd1bbe3854720802e981b0e446064e45868e0e9a721c2890b7526fe2b589be9c83102c2df4e3f8202385271ec27d0d0138ee0cb848305160a4e004800b1035085e09e8293042d36c60d08db09c73040424f84e49c6f127c24e881a9c6b1934327885284c31a0c33d826105351d663ac871e9c5710fc5344e298816103400480329c4b002c004800e8b57315403785ab0d0e1392443c1f5110e139270bc65b0dd920fe14e82f5107d38562b9802e9097212c06b805b03a1382e239840e9bbf197c33088529b8f05cc25f4c6198c212742724dbf808213bc0994dbd87121bb26dac649052e19fa6d6c2a11035367e120860695132a2470b4bd197a21a426c6cca70dce194442946c78d8e0b1c06685bc9acf07cc1774d638cf219c41344d419a8214326adc49516b635062858149086e018269dc4a109461f9a690c4e718b5347e1ab8cd494db00c45364d118fa2344436586c90a3e278268bc44d0c11344631789e09a1f1ac44b34cf3881e16fa66dc331031e055266cc6cf19a70d641ab8060999f1b34364835913a1330e1ab885a99771bc459f4cb98712023437682f305f633ca2fac2c5182a0b2a129c4930932125c007424f84a617d209ec24f0279326e2de86ce992b0c9c52b4c818c8e19240044c7f98fe15d43e34c7f8c061824142864717712d664d585d1126900ee01d8b58987f00ec61f4c7d8076326a59fc03b167d001601d800493cb00ec4f249e1807627824e8c03b13a1232601d88c88fff00ec3ff48a180762282447c03b111d31b601d8c7e910f00ec443487f807621fa435c03b10d5002601d8008801700ec0054c618076347a42dc03b10b518b601d862c90ab00ec42a484f8076213a3e8c03b0fa11ef601d87bc8eaf00ec3ab403f807600fa514c03b1451018601d80608e2f00ec38b45bd807616f22d8c03b0b61317e2e181c10afe094c1574c558076198c004800b006606ea628c5c30af9311630c8606987700ec28c851500c105ae068816b02da395c34584ba987300ec0058822986300ec2a78551192930be5f8871c98571b9c14482f2985300ec0e58e470b2e116c61f4c1989b6340a604ca3714152fe601d8c5097eb099c13282cc97e7158c6bd8cba97ab00ec2de8604977700ec1ac8357063601843de84370a1d2ee601d800b0f8d1b7e01d82ef0b761b7c2db4bb188fa2eb624d851313ce142c5d2c16710f52e8e5ce84df0926127c06b4b9d813a04125c7c19719b52e161fb848b0851200e0ef85c7037e16043fc880313a61dc43c382d504220e741574b7f8a2a14425bac3770db52dbe59a84a309422d1641986ad10352cee29c8c54966b2bbc4dc8b258d5e2692577c6ad15cb1acc4d14a638c32298a534c6091ace180a531c03b14d21b2c1aa8a2f149a349c4b9835b14c52b0e01d800900161eda55fca570c0d2a1e1b58c4c94d300ec5178a4d062634bc5fc835b0d8e298e4f0844f14bb19143038a5b8dce295e1418240949b00ec28d851d13c22322517c03b16761b22505c1df0b9a16924fec6890d0e06546ef49e388f20eec22049dd82020bca4ecc6610dd921ee0c6887a920b0c9c304490185160a0c30248fd8bb2) (q (ReplayFast.packedGroup 6 0x24341788f4b17553dfe2968b6b12cd3df6331885305e13d7623f84109dcf028c0174d399a7225ca617c195031a143a3accc2f06c6161c3ac84950f6a066c7ae4c2f86c6161c3ac84950f6a066c77385d90b821bdc73c8637029a2d6c2a68c2e9ebb3b9c7ae86f71cf13d763248db69cf339e43024c2f9e6e26dc3488c2f10493cde35a86ad12e1388e0ba80608f6b10f43da4db98a72259a6dbcac30d6a0a4a17ac29d05ea0b12617ced51366266c4c08b9987f22e6251ac6b112e526be01f830d045924ce4ca8bc91231066e5d4819b0aa23d72432c009028e3bac030419b86c6161c3228759092a273c2f380410bb2163c16e83c70b821a3439a8cb50a5a3df47ac809501420a84052800909760c2c1358eeb09e638ec096887f0336056c432896f126626bc4ae894903be0dac5b98f370f4521963498827105a20944178ad50f7e274c58e870f1c4628d443286b110d2229c4b189251276355475d8db7185e2712432c9511246253c43288a31272380c6aa833d1b713df634682a51ef720cc35887b69ef30c2c0964f7787f2282a51ac96712aa0dac51a4f7592a22dac4ad4f739312260c5b589749153016c0a3807704811d661b185871151070e3ac81c29ee30dac4a94dbb9b761a4a77ccef9129d3dbe04e802e861f0c3c4494f6d8c060a143044f6b8d6a25b27b4c65d1a453cf66d289709dd7197411d86049a030a9403a46dd997a15c46728aa90aa21b740898605050201ba2d6c25905950d8e16e85c11dd63cf45d483631ec23cb402e805f089a0fa47a185111ec6377436781391a02028c0548dfd066a31cc64085ad1b3e181c03f82390abe13a47b486b512de24344a78691034a0ddc5644f6992e626dc4b0869106d6209c3a7831486c71a1c24a8b1506c633e27a5c377129d3bae775849507d13bae7858f4b1ec23cb402e805f089a0fa47a185111ec637746808c810c0e090425d807f052e3baa0a6c14d00e9395617982eb1caa00ba7b3ca1d1b893d96080802e9ec7142c7a385109ec3363c2f6864317f53d7e0bf82f29ebb0b7439a4f5b9dbe0b2a7acc7e70f8e1edc411883506d6373a7a5c2dd1e9617047a1852d0a963d4c7abc96f1eab1ac44da4f538d22209458e8f4d0d623d464b18f4f92ce2dac4b64f4d933226c45b5897e9e9715c45548d8f19f1029e34582f305d60bdc0534f49805e0bb27a3c1911dbd16b62d685ed05ea3c6410d82f08b5b1a342d682f29d8f04dc44a8ec702653d161b8896a9e87363c1f384590a153d061b889709e7f06fc4a54f3d8a2e2d2279dc00902a538ee4b8895f06d638ea79cc9ab12fe26c44da899907f231c279bc78d15961a4c16a895c9e6b14b42894f27892a348479384e0862f17941f342dd85ba3c3c18b4f33850609f41344f0f87720ed425086091202270c1938513032e3c3a798c38b0a9e002a797c23d0c113cb62f383e69e4f15244294f0d8d1a0a9c43143258b0e1a3218bc3251e4e0b74786858f0b0e30ec24a823d0d1a181433683169cf7214c73d843d0c0d3cae4cc895f14062472242c54f0cb61212670c54b19c13c1614f8f049e53064c42943eb8f7a0d5c447431786460c5c13442dd864a0fac2c389011e520b72758c0ef129e24944b9896312da259c48681df0a723ac2794c90505a6065c00542dd864a0b7424a8b4c9db312bc5a642dd85ba0fac2c38325169a12d41ca89011db20e6271ec0ef15850b761f58587064a38f42f282dc9c7b13f43718602916b1ac44b742dd864a24141f5858712023c9c24a8519096a12bc28b8f2905ba22d47954aad955a002245ac369072622d471e8189025e08ac0984f2b87d6161c4808369008238f418588b502650b764808369072206a434689f5054a0b744768c39158600b409b83371cc229e2794c325120a3c9c1f584950b0e323c4808f230725241625089049e4f2d341924f2590ba20da791c68d054201d2790c0a5005d2416006843f12093c7e07789729e3b263c4a68be1123d3c6e0b8817305953c6617a8ef29e2f02a42894f1590ba2592789c29d05953c4617b8ef287d70c941f5819709fa3c0c78689c31e1f120c0054f0d864a3c2e22c83e687d70fac1924ed98326063c03a82a5015538f671e8971136a252c48e83371cc138f6358890d12de24ec1a38e609c77257c4d889b51b9e24d26fdc6b112d50fae22c83ed1b1e0f9c24a85190a2600341f54d17851638f24fac2a500f12416289816707d7063c0a9432587d637ec2c389011a2e24141f08ed913ea0c947808b4493eb125419286e313ea1812192c49516b60c9455d4d179bae0d5c1ac83191a2e0182482c905032e0fac6fd858712023c2c77e8e3a9e1737ec2c383eb120a1b8c78386050a0e0c8c55d490587d63bf44824f0597f20b2a6fdc3eb1e0a125478586cf06ae0d6418d8dfb00c13c2e7868f0507d63c2c7878ed91b1e38ee78384831d1a38ea786c3eb1e161b8c7864f0f87d60a2c786cd8f1e0d3c2e7848f0587d60d8c7678d6b120a3c14783848300160fa2783c6030c0e1a1c19385109e0b0a2c4e18076920b142c287868712090fae1f58f051db2161c48083991e0a3b641f5858712023c1c16986e10dc61814773824104aa1a02783c90116b633ac0a9805b14ae181432283989e0b0fac2c389011e0a065c169800b11513c161f58587180e22a2675c4a319d6) (ReplayFast.packedGroup 6 0x1ef426c89df04b21b2a7b3c3711a713d860208f789c773d6c0cd83c70b820bc61788e3b11693c967928c389eb7066c00384591dfa0c941f284a10a26059c2c38f2d9e5e0182350c92903be254a0cdc32505ba1cd40cd466d9e0a0a7c12b866c8337066c2f28d8f000e116468d85170d4230ea793c99912fe2c344d849c38c8a270a0cdc2dd03360c9439a4cd5806600bc271419b800e145c61d819b07720ed4350cf2f1e29066e0038f5b08b20b741e385c103361a847968c3b047a3c9c3448e4902a233527adc00705ba161c617c3e1033630bc793c517187618242828b451c9130be11e8c3a8f5317941f64325864a001c27e845905ba179418b8e1f1a360fb42578c2f0f5215347b68f26985f1bcc61747a9800e0c942f2845907da145c61d84b5095e17ac0208d1b062e177c27e83c70b82277c3d48cf9047a157c0ca818b025e3b647c08f37135a26044d989371a72258448f803715c12d2614282810b7d0c9619283b9000e13f422c83c70b82277c3d48f6d00162d247ad8a6900b609642958cf90d953d6e2a8823d0f7a3b0c35682f185e226d25a4c325000e13f41dc8f6d0f52002c2a8851713be30ec11e8f14864b001c16e819b09fa0f1c2e083250d120a9c3048823047a30ec792432589fe13ec1998325047a30ec5a44c8b9916252a79fc5490a9a002a655c4e71e4d322e4bf898d126a26ac75b891c985f153c2a886e70ca6002a4f2c54f056a002a1bec37d1eb5001e00383b9076a0c823dac93f037e24a2336cbf9065507be0f7828c87d311d42418680864312846ee87b51eda002a15ac6f3194d001e61782b5000e066c2f28d8f07d2144419086070c8a19a44f2866c8ffb1ff43044c2f85ba0ad43678bc10cdb0ad42f28c8a856b066c003866d056a3cb42268d6b0a220c8430386450cd2206c3648af2856b30bc15a85ec99431a242848ca08cdb30bc336852d056a001c0cd82dd078e170479f8f2d00ba017c2268d6b1bba1b3c4118031005e1e743d580770fce204c41987e300f21a4c41688250f7e2c747b0868905e620d4356881b0a9638941fc8cab1c0631c4211848b14313d867c28f498d5a0a4a79fc2b5185e19b40cd86a105ba170436783c71e7e339466a4f3f878e31fc284832d054e3352617c5e70b0e19b415a819b05ba17046178dd71e7e31fc2848b4506593cfe322854b19ca180c00788230fce1f1c409850907f21a44575882d106a3bde50a8a0a985f161c336800703363bdc617844d19a62aec5a2c2a7168930be61785109def001c2c3819b0c8a3394302807705be2aea672c551054e05447688f008cdb001c285844d1e5a19b4350819b056a0f1c2e08a0719ab208c3fa87e30fce1f1c34c81bf1ecd19b60cd80071a8208f42c386050b1e3354336826899ab066c003831f15751b76285850d089a052403042b58bb215c4003819b0dba0ad41f482290d1932fe1ab86ce8dbb1b742ec8c8b8336363c63fcd6b16891b7667282dd0dba195465a840e800f125400383e8982b26b449b894d10062582003c5e5000d21fe4d989371302266c4b083a1123d1fae10d828c81b33cfc49a4007893612542778006805b0ddc4ad4007892a1a8425183e500ba03641e385c1104600b441b87f5005e01d400380b9035204bc3f5486f9eea2552350c19b05ba0a7c77b86a108b212d461d8bf9197e3c12350cef7092a066c14f887f182a21bc25986a107ce0b2402f85eb03a121be0cd8ef7092a0a7c4f98ef7092a12ec0658cb1033621fc60a829f05ba363c1f38f4316fe31fc437854908223d2404884e098ff14b424a8ddd0976032c658829f19163d2440987e70fd6003c41a83f91a3a1f8450a8a0b0bd631fa60ac29f064921fe0cd8ef7092a0a7c1e3887f096630546c78f431ad627cc29685c10bda0a7c41187e314be06cc1398a430fd530562c783e31e0921fe0cd8ef7092a12ec43f8c1518fb17847b04c158b1e0f8c2ee8beb182a31f243fcef7092a12ec06580d31962066c14f82dd10fe33542268ddd0a1617b429688230fd632e47c3c86310dd32e63f3807900ee204c0188c8b0c8a389465580e5197220d266ac29f1f0d21fe14f85870b1e0f8c43f8bf919a93e1e5fc8cd500c13bde1f485e51ded3d2617c8f489def066c14f83c70b823bdc55d4f858c8a3a2279dc50f185f0c84304475998e60f9a083cc2f020d066e0cd8759092a0d8c79d83171b1e017c22c8f8309ce142c6ee855f00fe191c6cf4cfd80fe33f27c1c4951ec612ea79dc2dd03361d641b184951b1e0f9c7a1805d08b22dfc2a8854f1ec63cec25d865d0d361b9a7c0c29d05f2224a7acc77d13a6364a3acc3e906c717940cdc19b06c6145c5a6436386c617643ac8f1599ee3cf276cccf71d9938ee3588f148eb31d647ab4d9383be2a7a3acc2dd03363b641b18b4d191630ec25a84950b1e161c1e385c10bce1d6471d868d054a20ca3acc691105a28543df87591eb21ac44b1892512da24ec4b383f90f36364c2134f59991e0b2c1508f589917338465a848108211d6612c8c8b0d62258c4b68b0d12cd0bc642e898c8337066c2ec836283370d8c0cd87590bce1b2436783350b1e161c16e85c10cd233e4302844d1dfa09644f0849510fe05fc0b2816f0a1a37f4178896f1eff1ad44db42f18d3220944188b1d0e1a03bc4b1896d12e63dfc27484d70622))) (q (ReplayFast.packedGroup 6 0x260a717c53912ed38563de86191f9a2cba616c52d0c32126c616851716b6142c25b8e91086e13a47d78dda985b14b4348882714e2126c5978b978d6a258c5008964965f18647ea8f9b06ae0a6411e8fcb190a20da0cdc19b1fcd2bce24a8e1510461874427843f1876392a0cdc08f1fae066c76a49af8d6a24ea0cdc5c1165e3f844d785c10d5a26c43488827105a20943fd8a15163a3e5c5798f4d03363f1c419419b9f121ab44d785c10d22209458e8fbb1fc2066c4d888270ff63e5c4168a1515e63d34417870f13a62b544a583690db618dc61688330dee317c1b488ff118e222404a8151140e2e5c6b58aaf1e0210dc24883851a2e257c306884f05aa31440f6815b07aa38ba616cc3b0ac6187414c8c2c95e7125421f8bbd02921464288419b9fc23eec14f8fc9033630ec21b8d6b19ea2bca7f5c08b010a23ac1fc842883373f240cd4f898d5a25fa0cdcc3b1f7223e403083271afa3e240cd4fe19fc23f9a7f4c6b512d53f8604785c10d5a3f844d54c2d890e30b24d7c9af1fcf1ab44da4fc98c3a3f227f2c23d190a208a7dfcfbf0a2508960b88f1b044a0b1a715c5751c552ef62ba843f078a2ef443549af935e3b527f1c87b18f93f864bf8c5713193f7e2ba843f04b53f76358896c9fb71ac44b14fad85423eb24d7c52d011e17044d7860d0c3a356c34888270ff61ab47ecc9ab12fe1bec4c64fd78d5a26aa7e7c43702e201824d7cfbb135e3f3a7e8c6ad136126be2968d5b1f920a6411e805f092a3f545798151054e2d14642851304c610f437b84910d02345c64088e5070e03140ff89ae9f9f14b47e78fd116de35027e8c52d1faa3f4411f8b6f1fae14ac21b851302a22bca7ebc1710292144c21e8af311cb0a9c5a288e500113f462968fd51fae3f442954fd7829205cc1988c850d12275c15b80751d293f562ba843f13ae0adc1784fd38292144a7e8c4370c0e182432386491fa21a1c2894fd1829e3a3247cc29f11f201827e7c7a9180e281c5794fcd8d0e14047974fcb84d232140d98bb510253f261a88299047a071c1344f89853e2fe47c44e15904615d470a4fc7893605441538b45155e0ccc2a6823f00113f161538b449f8718e41ff85a09f831ad44b74fbf82a2208a7deca0710453eee04785ec9ab730ec6ad4fb9853e2fe47d44fb7848601827c7c08701120ea2765cb5b180e3e3c748814d1d953ed66698c869f6703bc4b54bb980122ee20aec7bd095215942b1824302b93ec623185629d333ea468f8e989f5f27843674fad813e0b2a7d5c2790c0d3ea6196832b02923e827d3c6191f3608f41ab89df190a1f9a2a1c82f0e1e209c3fd81a50a8615a42228c509f4b123c2b448518aea21427d1c08b010e15a27d0c23d00c13e7e01580290b493e7630c8f9b047a0d5c4ef8c850fc53e6e3de8d409f3310dc22f4f978b820f1c602819a9f2b095c0e84f9387b2183c2be4a1b94362dc27c7c0cb1d213b4e76981cd0f7a375a769c2630c3e15b44f0843714d10d0635a8964811f0d047c58629011e3b4c2b68599039a1ef45348dd7086e2782769c3411f1618a42b685991da61b2444782630f7903ce079802e937b12544de4f7582ce144a5fbcf5b18762fda1a0cf751f1615b430b8f8f068216640e68a69087e36b440d8f9189461a321a0c9b912e6185c2b68f8b129a0d042cc89b7129a17040d98a409afb12540698d7c9f1f3dd476a4f8d868e36ea0d0c1a10e513e2e2c6819a9f130cc42fc8b6f0a213de6747894c9eeb185c0474f5b98762d6a61cc38d07120e2c0048c389e5b3c045034c3986d20e2c1c68b0300e630e46e78bb89573153c55c4f2792fe0fe44cc408f800e023c2b685991c760fac769c56d0bce19a404143eb87d61b22642c2a7190938ee57f81cd0f7935f661d84be88671284286850b029210cc0304b4582a2281c724832d0a2630ec0b98325889e14aa047c0070bce023c2b689d7056e0a4c71d856d13ae0adc149814f064a0da41c38ed2864b16644268325039d023e047856d0bce001c5a2829f0b3207346be8b8f06a62fe474484370cd6117c27d868c9afb15b415b89d71d192d162b682b713ae22744ef86090a123a340cb8b450665023e2b682b713ae179c003808f06c635f471dc29f1c7535f62b689d7056e0d8c2cc814f109a277c0e7826306620a9c4114363801230e2047c5c106c60a7c6be808f1c772aec25084a300e9023e2b682b713ae01cc00580091c4a023c4094d7d893631aa1b1c5e7000e17041b1856d0d22166442686050c6e20b450a86ad1e4d304e1518c12856f192415b436386c6251c4d8856d000e17042cc81b3068e29021b1c5c10d2220944e985e7000e126c2b689d706c616640d9884d0d5a181449a894b12be19240ef8a410e0a0b5419a814f06d20cba46ac8d5039d31f608a84e4985f002c4298d7c93af10f432386028cdf12dc33784be86c7275c2b783631c72161a441ce4918751ea602f88828b0f0b7427243ed906a1f9c4118dcf0f8d0d8e08a8b0f00650c96131832e85bb15bc01740078336177c0cd832505ba32f400342f18942002c0a78512800f001c178851708b20fb42ec819a85e3066c63e800705ba161c6178587064a001c22c83c70b823bf41f284a10a26059c79682f08337066c1b1800708b20fb21b1c00708b2066c3d4819b000e38ec7ad83630b1e) (q (ReplayFast.packedGroup 6 0x3dea67dc9d70c0a180c775825904ae303e21f8f7b09463eb400485510a192fce69b8bf286a7023404786450b820a7c607805d06a605247dc8ed115d60da41c68f071e5a10f421f88370fce008c3ce87ab0fc600bc01988350d22279c4168825001e3c9450a89d3163a0f445238c4c981f023404782251f9217b2112c0070c8a018421b8f991e0e19dc373408d811e0234111c6f114990236047808d131a17b43588965053e303c11284f50445303e14f805d02ce05cc64a8fa91da2275c5a2c38d04e508963d486451f0a08942ba8ca70dce2ae441b838d001109ce0058009106d089614f87a90c8a3e1429586870aea10dc41b86071f3a030c0a88b45015608fc3ca855110a502363d4808f0c8a17042f68691104e29c404684f504e638ac6078c95044a181265ccfdb12fd08960b9824100ee0a841124c9582e61a241124c0f8f5238ac2e08691104e29c43228f850a561a1c3448437157e181c39a8cb5048213fc41f80771a06303a139c29f044605cc11242238f5219142e08f850a561a1c21b8607047e088c1c68c951f3a144c55c852d148629e2111cf850aea1e5439a852d0aa229e40048cb8811b1ea4180808d1c56088c0b8817302da0b341138137025a13bc07ac0f5005d088e3d48e2b060219147c2852b06ca1a2421b82c51dd2181c7d28122811b0a7c046817102e63ba2046c29f06021ea43228f850a561a1c21b84550c0e02345098272811b088c10d82270d0202347ce8735196a154472f84ef19f53ed621b8a5c9f4f1a240e88f1a9f4b030c03b4f9d8dc232542894f97829a0c9c1c94e9f847a3a7c4ef881a9e0302cc02b4ec39ec63a42751c57f00ae15f274fc23d19093a6e0a880789c5f146c3644d05887e01da66fc53916e931ee21b8cd2864b126c1924c578292337c47c4a4d949a28ba5facea707fa272416c4bb584b6356a536cbf5187519ae5e48960864b12842518a6c81472434358891c811f028c62b89b7011e125428b8d05066a0c743388007064a381c4a643258cd6315a047c08f014626b44c089b7131e17041928c570d22209c3fd86fb0d7614b4417870f1aaa2ed4128888d120635ec40b4c57814626e451a85c10146023c4d683250a5a3eec4c089b70d22209c4dc89b30ff6315c37b8f97104a2c7463d894d1c5e2dac4cd4e2f868e12542a4854d05260a5c324823f1c2a213c28c8e069c2b1a04225860698f717044d6898118ae125463d866f1f9230ea63dc9ad0a5a26044db8c571cc62f9c48f4c57931e0f5c7614c2d8a92153462b401d803a1be2587c3ef0b490c96051808f135a0c9463d8b0f066a26dc2e08e15129a1a4c6dd8827015a1fec7cb8e9118593856192866b8146023c4d68b0f0cd531ee1928c7b1a0b1b3433886ce98f7028c04789ad161f26dc28b8c2c8f971c6c38e87270f96067c7d243258146023c4d68325161e0cd463d8d5b04be0d444a689b70b82356c30e8fd500be125437b8dbb015a3414289843d09221a04324829311ca01d2682c151103531ee4db8c2d931e1704349882714e228044c04325864a2c3e0518ac5946a26e2192c08f01460c945038c0710350c964dc89ad136e170435889731372232c4468903064a183430e884f1ab605c44c78691104e2ad45d9894d03663412192cfd5064a315c40d843d1dc22c3a192c14f064a3d6c11e8c2c864b053c4dc88cb111a240c4c78691104e2ad44a6829f158a064c40d84a30156144c0b8832498af0a4c40d823f190930b6642881a972f31ec2c0452785060cb218ec5171629066e42786491a45028e0cd80a3063a149c7e0466b8c32001c7d78a2f0cee3e62293c619000e2cbc6168619165e336218ec0a303363f0430c8fd51d3e1ef47de40a38146066c7dd808f0a4e0c747f48619000e2cbc7da805d00be10dc7cc8d6b0cd61f8c2ba8e88965f1ef427e84ff165d0c762e08b97063a25f47b58619000e170457f89470d22209c5388a0113121b3c7488335015a36ea18ec5c1172e1864003831d092a1b3c3648e91066a19dc0b78f991f5e01841ab8e07135d0c7610085c1063a1ad462b431d8b822e5c30c80070d22209c4168825105e20c43fd8a7115aa28545338b1d0e1e1c347cf8d371c2a3dcc24d854d1c5e0c743248c811e7e20da717c05d086e2ef46b58836863b0c7474c8f07087e20dc780823f19a6321270ac5c115e234b45008e150db60da47178669162938be30c831d1d32347c02e8e2e9c2b18dc31c863b1c2a017402f8e2f886e3a246b585751025385630c831d15fe3a64783843f032e24f44098c5f1af23c0438e83850eea27144a8829516ed30b621b845f0cee1b2218ec6890c0a0c743674b978c321ef428b84fd09fe1a444138a71172e2cbe1ab823d1e5e1a2419845278146066c7dd808f0b82149c4d3897b0d22209458e8b6b1c5e264a293c5271ed634ec7d345278b82149c6168691104a2c7435a8b2f18af258c62b8964965f149c6038b2f140e126c541800e985b1a444138a711c2a2e5a051cc2d1d3630b40cd852d09363a8c603850d0a16045441180a309c93a8e29687bd1f823a7e30c8fd506ae3f92616c08f03363eec6168ea30a5a38be24d8f9d1fd130b62968c2d0a4f186400384950a2e2d6c28586cf180e3a4421b8527029a0d5c76f4c2d8b8218640038c2d1d3e1704348882d142a38bc3698b0d18ae) (ReplayFast.packedGroup 6 0x19142e081e106ca0c741b087170bda0c84372852d19ca1a4440987ab0fea1f9c01187e30f3a003c4198827104a20bc1a387fb15aa2c7438782af1b76317c5858e03037235ec6e089da8bdb191461d851506a60a643404361811e07841b085510a9e089c32285ed09221a0414b8a5c86c3023c54981e1844a001c046808f0c8a1bc433b81e106c217b437f854f0aa21b843a983211f32297403b867900c2032474846798cf222a411d87ea8ea715442a78c3b09fa3da452e46ff83c2089424a80070ea6301c37f850c8ea717040f0808d011e1a444168a15104e2b542f682010de20d8433b8225092a001c27b85191876090c52b8765148a26c44b8894b066e2dc45de81b31ef6358c04a82390e6a05dc418870d104a274c413874f06d20e441d283a7062a257c66381a30ea529162e0808f011a001c11286f10cee07842f682011876295c3b2807d04861a444138aa519721464418870d105a28543df87fb092a3f746fd86b115e22c2c52d893b177a3a3c7bd84110af61cd446f83691c8a39bc38a8a4512cd1d9634888310e1a20b450a84950c8a1b4452e8461090a10f44eb83ef077e181c28984131dbe1e5409d83691f2e3b241678f9f0b42169413a8641103a207c3b281e9035e296c47f897112962e6c0364a5b8d62315a52bc225187617040f0808d011e1a444138ad50de20d8445481b314ae25c45b8894a94af1fec6fd857f0d621af4520893a915308ec6b146ff829a3b7c74841e1811e1bc4112808d0c8a170438b820103c214b42a586e10d22209458e86ff19ca0c8440987e716d6003a37fcc3b09fe08f454141e18de212543228d5b17fa3f54121823d0c0e1f6c21e836907120e343828691160637240398c2f1c4a00240f08827105a20944188a8b068e204c3d587e30ff628544e9870d161a2c2c16a83a504ea1bfa38bc225092a023404785c10d321c5c4138c3b1a822b5467283210fea1f8c3e38d8310650d4e549854f0921089e02e805f06a508962f6808f0c8a089c1128ab917521ef428d829910f712443404225811e19141138365044a17043488825163a0a3465c8a930a5a13ba113c225011e17043788691104a2c7465c82270e6a14b42a5828d09df13bc5b589b089df2dac7ee43218aea10fc1904227811e1b842e0808d0bda0894378867914ae301c33b80071f320da4348882513a60d846078a5b1ef601fc76e8283071e10442868cc5028e21ec03081a913ce09a414684ef044e04bc0518a031151295e1b48691104a274c32287a9120a3dec55f8a57094610dc282860500c21a240b880ab01b6064c73d838f05ae22a64af86eb8d62253a112c08f0c8a089437888a90dd62cbc5d448a98de219142e0838b0d22209458e88a8844b023404786450b8208943488825163a1b9c322838b1151089632285c10d22209c4168a1519c233ec675822502922a0c11f87350a9e1544672800b192a1c12675c6450b8233bc589823f0e6a153c2a8800b001233aa67dc38b071a1b847ea8cfb1e5a33aa67dccef19d6128c1538c270d1933ae64a8832984f1a1c0a88c27190932563d587f5106e008c64a4ce18c8a170411e89df0c0a181c21e822d07160e346e4807300121c147cf87ab106e32563ce8ab498af1e6c49d4a838c0a1a241994a5d8016214252dcc070e6a3dec64f8cea8e2f023c322823d13be1814303843d045a0da41c58389071a00241f6422d99421cd2046c08f0c8a023424a822d0ce2213c30e861b0a320bd462b80931b1e296c305422d811a170400385ed0d2208b417ac05b1af908b60038495011e08b402f84370a2a0894761422d892a01847e4822d0cde152c765422d8532071c7e48645104a274c24a8223045a09644ef87170c0e3dec34484fd0a0a032c05587db1e32036c1b482f505ae257a17ac82513a61ac416b894e845b071c17a8269047607fc11682cb05423384686422d81a2032c01f8f7b045a0aec67a485180123dea0d5c00900162142046c5c1011e088c322808d0ce20d943488825163a209c55287fb0c361874427860d0bda13bc52e8c951fb21afc19a8cfb06ca0a3437386e514ae14b42a884cb01b62a0c0d581750a12051c30585751ef52a0e1808a83026533ee0638cfb09423dea67dc0c71ec6338621f8f7a992b187442786710c8a325437386e509fa295c3054a83844e0b3252ec645053e05247dc8ed111530e341b286e5157214b4798800910a33894541807286cb152c37243539f6a0182085c4a110a10236046808f044619142e0835306ca016c715810b0c0a1a444128b1d04833dec063805b048222a47bd8edd05421434055852d0a96036c265828d9a1e2662085c35306ca016c715808d011e088c32286870d12273c2f68f7b018e051c2868511015615442a5860100120a5c70a86e1051a20fc10d8d0302150d961a9808d000e023c1b28061086e3e6433b8a5c86cb1704047822306ca1a444128b1d06a602343228cfb0d0e15d42f689cf1ef6071c14c85ef09ea33846b687350a5a1544004823b051a20fc0ea8ef90d623ce26b6cf7b06d2303c0048f33066a35b473089109adb1a444138a71197228046b64cfb8c8a088c67d4c0f8aa2327a1b2c353011a023c11185ed181e3e1403083650d0e1a2421b8f631dd1303e1118645038e340c4eb86050c063bac12c8c0e9a070c042ba8e730186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36be37a82ab1222069479c8cad125234a46d787849e733dc479c4f9993de3a8a7cbc6b112ce25947c5ccf70a5a1bcc341822712d51a0e5f7896288af19f422b86829f0b02ec2544bf39cc225bc3588e61136a39844b78c231efd005600a8bf2974b185c5d24013810e004a606c38f181939e62b68f849c9f17145864ae9854a393a4eec2a513b90d9632a83650ae22aa457486e50aaa01542df806f0506182c480845113c52b862e28ae0985b152c61648e582a223925d2c56d1cf11c561528ba48027004c38a4c0d8cc230322d5c8530b5518ae2a9862a9f0b016c7d34a578a9e295a673c28b19cd19b602f866c993f065c64f4bad8a962eb20cdc05b0335161e3438586920b24146034e6d898639b25bfc49516fd23d627488f49ecf0c4c7b344d588fe135264ec4b519390b962b582e485c70ed4171403b84ce00ea414c36f033e20a2780c08701120eaa392c0bb1b2910be29d8776809b1cb439284c70a6e10ba00ec0b31a5a317c0dc8f01009a1c6c3e2801c9ef70de431d86da9eeb16e43cd43538c2e0d4a77ac56d0c3e164c77a85949da715b430f8ed30b293da634584a309423d4e018802f05dd24ce499895a9cc339844708f338dea3d3c58a4ae78dea223c3148f330d9215bc3de826304be2b9c74b86849e9f146c28e87bd0b7a1b2c7a0c25f08ef1a1423b84909e73254c4c1893f1222378c5668a029e67303c31487fe998333044c14a17942e169a672c5cd1269335648f8d3912c224dc6728dca8af31b943748ab90ca615e2052c49b09be15b434680a519a93cc64c7894d1b07360c4dc4f258822279a78cc1cb060607fe11b8233052e07fa784c56d0c2e164c2ca8efd1bd51aae18386aa9df321344ef4ef796be1bcc69884f09deb3bf4715cf6d1c553bae0a380aa9dbf0c1c3524ed58ada323a765ca930dd93b266e58ec7959a2e4a761c2f90d49215e4a3893112323adc4be4809901238c42d281b310ad39be0d98a328af3126c2bc8c2e9cc32c8c78a4e399b062532717c26300c1035e04f816301ad0cfe275833e9c57048c3044d839d82247a662c9991d5631f65f7897e98db3f744d84ac58d6226e2470c08d158a238424a8c6d0a2e1a6c25d8b5b096e058c2de8006947328e415748e1958a308c4704a4d8dde2932470c08d0bca23825d2c1010e55238604685eb011a31f46c18ba509d6238263ec08d0bd631f46624e038d6a26ca470cfb301de23844b2892512c63adc4864c7d9b0631f47d94c65929a260463289369b130f5c53d4c7d9e3e03bc63e4d83811a2b146bec6f5149935d61b48d889adb139471c802e9ac725c44c689b9123a252c687cf411b3106ae0d5891c9a0707346ba4cfb9ede224a675c3d71301339e1c8828910a628fa38bc0090e2d33167b589b2958b02345918cc5158933965668d9299c3034418284ed1d8d331e4958bff128131f64b3896518fa258a5d2c49b174a137a64ac2f9192933160468b231da9325614e8f810d1a1cac2ba8f6e98fb14e45f74c57866e2ffa615c00d02092e9626e8115174909064b8897f126a09044af4c0f8c6638ba5d2c50b174a144a5fec36b1b312ec605d8f0095e7072c78c4a9380fa3bd24fcc38f0dd910e603e800d0872054c289489d9f5e10dc301425b8d0e1ef4280825a9107196c673487b89022ec2432c86500ed1f1e21e825a8dff06240c9813487d710dc4fc41ab931a2db44a5408d811e06ac37f8a93011e023437f81ab10f60fac30b87c690f702340d5808f0dfe2ae404783eb0ce2220c3e3cbfd1faa2ef41b146ff835602340478af30a9e30c432986ff0c521bc45d48baf0f7a146c12f887a8dff06ac7ab424187f208b66c98a17141506ae046808f0b8209041f586ff0a5a153c2a8854b0d22209458e822d03550fae31483ea8dff0234120808f0dfe179c2e086450c2e2ff47ea8353113a2ef4712800900e62c0c34888130f8e0fe477b882c977b0e345dac0751617128c7e2489d8936283c61743eb8de20faa1a9c56d13ad0906046808f04821bc41134241811e023412082278ada191430b822706a639e2120c08f15e602342f38f8b0b8219c433485510a9e15b43028603087e13f43488f7b104a002458e823b1f0a090444e4af3811e1cd40468f8b011e2bc632286170fcd276e5ad8e91031e3b7a3f3c56d1202181409185988c631ef43188b56811b1f9c046808f13b62a4e618822d845a19c4653422d847e194c1c582b7045a181a52dcc310ca60e2c5798ce5054e13fa4edc08f0e6a023404787e707160e341b189db1571295e21e87eb1eea273a522c43d1769276e047808d0fce0e2c1c68363110719c44eb8687087a3f547df47e7811a023c3f38883184609b46184883811a023c3f386f1110630c447bc6e311530a0c62284fd1629220e611808e8fd7213c4eb47e7811a3d5a3a9c2a30ea51d9647b8feb11c51d4e1c48d8d18551c5e00587e28dff0e2439a46798cf225ea27fc4ff110519e64d38b6b132519de31b865300e600240058e25161a204a2f6c49b0a960d9455c87350ca630bc2a585798326063c63e851283c30694008408d811e078433885ed194e191430c860d011a17043488827154a1b942a785510af21c122f6c1e1011e191433883650c321704372852d1ea50d863588963104a2c747a742259e1212542868edf097d0786112808d011e) (ReplayFast.packedGroup 6 0x25fc1a38f011b2a37c44938c01083f36cc40343258466037c4a882eb8bca3bda06fcfad108e08cc347820501be253466f89390ada0a8c6f487f481bf08cc01e8e671f5a20f41758ae701be26e4747860d0ada179419240df8d5a339406f42eb81023e244c0408195ce08ca01ec2330d1e081401e8fa5129a1ab4573894a807b08cc7d68847107a1fc4733868f040a020401e841f05d5175e2b683250c1a3a3a192c3470b2a0c942c9441f8bd23dfc2788b5e85d717a4573841f05d60bf44b086ad12bd107e38883471d1e18342b68fa70b2a0c961e381b314ed0bae1928b6b13da0baa192c5391ed22582175c4a7083e158a01ecfad107a08cc34782050df202047d688471cce08cc347820505d60c940d280b9040215dc3478b6d0fb21cbc08e803d0e3220442eb42eb84663eb442387310d1e08144a883071ed1020611985e91cce3eb4423868f040a020417584f116be0c945b68b990f9d0bae7bf82ea8ecb3d3c59f42eb81be240c46582eb12c22c344038ad515ce1c441a38da51b290bae183868f1ed2081206fc53918ed0206733823304023eb4423883d0fe21a3c10280df021e1be417587cf146e2c744c08e130a7236a404084c71a6e3dec36d83ff06ee2dd2175c68f040a08cc7338fad0fe220f442380df0df20c1c39889810a721b6c1b487650fc228542d181d512a20a8c17547658d1e081437c89810a723dec040810f1c263ecc40687c10eca36a426383ff0e421d0c4f780ea9f67384c08782010e62260429c8da90102131c69b8f7b07fe2dd603687210b461d8c3a181e9000203aa398ccdf13011c464dc8eab16e91be6447897f1d1e18342b68c6511062ef454440df84023ecc19280b9034a3ef43e787d9146e2c7439787871f76384c39885f3023a037c01e87110df2168c0d78c029f7b2db4192c91f0a721b6c1bb856d064a242a7d9c88f056a1bcc7d98ab91d823e5c3824fbb87fa16827b4c2a31ed22aea7dac9350b9a25fa7d9c2b50de62ae47cb8a789f5b08cc7338839094e0f1c7d3c5e514993e9615a86f3157237247cbc5511f170e343744f7f8de61a0a7b8c4a7078e2932733c2330d1e399c1024c0f92a61a847544325991a0bf4192488f8dde223c6078cd29eb306cc1574e6784e6263c5738e198d5a2632139c2b50de62ae45a282730aa21ba2701ce1911a537c601580270052394a6c2cbbd0e2e319663282a702a23b42662c38b071a1c5a5dec07b0aa22ef4178c43f05e1319632e823f00ee15d421f860a968b0e2c5a242338d1e081411986318dea18c459f4b938e4a01e247bc2a7171e39243f980aa8f5b0a8c17687ad05e508ce47b8233129629ee356894c8feb1c943fa423391ee08cc4d5898d198a26c2119c8f70d5a08ca392c5751b0908ce4d9898f133626b4760891f0e4a258417f898107f20f5c2e28a0114f631943e787d5036617ac51b87bf173e109c0ea803504651c964c783471206232c446899b1b2a1c945c987f1107a10bc35f834917e6183c38d85370e4e079c1b982d50f1636ce56a8da58b720aba5f9cbef13012e4e4c78d951206232c41c87811d3a27965d882ae91ef1a3c10282b50de62ae4591852d0aa22794004807304e638943f18bef1511088e21e8fd30fd5081647b896f040a3dfa008c1a517262e1c008420591ee08144a48bf3044626d25f9c8f7116929362b68df091ef081447b896d1c0625b44a386b1149a26c247bc20511ee2fcc49d4cc78a9e15446d78ac297e7259c4b28e611afa3e2c4b848f7840a23da5e6cbcd179123de47b8bf31afa36ca5f9c6b11b4923de730854f0aa21bcc5f98d7d1b9223dc59b4bf38de639842a8854f17e62a3c6638daf10a6198c51f4daf871e2cda663c6b1048309044cc4bf38d62252a41fc83f19290816102896f17e63dfc35889b5186209b632986f104d930161e483b0970b2d8c48b4b5d8c3e369c3a6c1230c0908165f9820512da380c4ca85510a9e01cc4b683370d6226c44c48b3706d20e3c4ad874d12322b9c76f89a712622ffc4be466b8cd6247a59bc6f31ccd2a767ac8d2895130024005881291531e6453c4683860e2082102cbf31f2e14b4102896712e22594573868312d51dfe2b68617120108165f98f970556081407785eb1e663692102cbf316ba3e5c2a785510de608142f28ae70d4a26646d7830705fe0902102cbf31f2e1bcc2a8854f16ba14b4155877f11523b7c102899312ee0cdc66342058a5a3e5c5ae854f0aa21bcc4548337166e22ec33c897b10fa23cc4978a9d0fba1f843f283f90b9a29c456a87bf142a1c341578bf1151216945cd871b013608145c28726966f1bcc59b8b150a3614743de8bef092216f44938baf1a52097c3c18681142a19da454c9990e0a26ac4bf865307ae17145b586e70fba09f414187fb180a38523bfc6f30aa2153c296877f1b5d09b6454826c8eff1bcc19b8fa509e22d7c2f5877f1ee219e448b87dd15aa2d8a7b8cf391ee2335c3be4fa59c4a244c13683691b013dc679c877d0f0a2c7453f870f098e34dc1ff8b151a5a057279cc33716c634a44834daf923a1c1419b8d810ca6307a6acc28f1ab12d767cb898d16ba0aac07785eb1e652d765ae8ae78bca2b9a5aec5510a9e1bd429689871b5e25d42e28edf125234a45ae87830c1a28543648baf0cee13f43de825918893b7e37a85eb1dbd)) (q (ReplayFast.packedGroup 6 0x10dc79d86ce863f1a347cd831f0c4e1b3a144c5bb051216d243ec47d08f216d2240c5b7090216ea42bc2a715f91ff64c9897b134e25647bb892e856f185c2b682b68ecb31dc3a3c857134d1ca602f84510e8d1c262cb82650b251a764cc89b112fe247449a83a112bd1a165da857980f601f417840f1839a0b2a01ec03d01e2152c37985788c7721f445d88f30e51175e019802f09c9149e07d82ff0bae35321ccc3991ef9066e66a897281e3066c6be80f11e29066e01e80f10336149c76c85f78bd60cfa293cf371e61066e01e80f11cc215342a486f51e662c542f587bd09fa066c71e44d789360a7c346803302a217dc2a68c19001202ac16083258a4e0cc211ac9b1126a10544af41018d0a19ec13f829a81e300f4080823501e20a7c31887fd0e4a223c2a4854d09ae1ab44d9898f1302206c4d6829316c2320411f860d190a0c9430344d78e1220cc3828637047e32145fc861b086e181a078c49b053e1a3431d82f90e2a03847a9856f1f023e5406b80f0846b18c4080803d046a24dc4a689b9068e26044c78bff0ffa26b211ac101007a1ff431882350d5a322a11ac631007a1ff4080863b0d5a26344d5897f07ae3ad20ffc52d17ad04062f5803d093608d434e829f14de0c0c19f8101111e1c9426b803f103630b40ff8151058602aa34ec5eb0eca08d44dc898f007a0cfc71c42358bd61d9401e869d06060cfc01f849b053e1a3439286ad0469223e14f872509361a342fb8b9300ee01d4617423590663f1c0a885f7155e153402a8705052e08d234ec88f0d3a17ac3b28fd10bd61d9470c803d0bd60cfc3b286ad111224744a589ab12be25fc47f80b907ae06941bb85c519122b8c6c087d5091a0d0c1a28a05102e15f23b2c6f50ec9223e080803c907f1f3424748218dea32b234ec7fd0079045624d84dd09be045434e47fd893615b47d386171dfa0adc3fe85130a223cfc5a648138c5a164a408c9591b2624ba3fac30516351cc62f48f188e330bf4410471181723aca37cc51d0f7a274466e469d8122144a34dc26706cd18ee15180fb05fe1caa311c6c519a610dc6b5410185460bf43928f530c2605440808387155e175e02a82ee841b083479740c7887a3b84288403d8d1e0814063803d083f0ad43798ab91f2e3892139c1cb1d7d00f6063899b007a35f412342198de62a3a078c2c30661031e063868f040a00f414f80f118ca09cc3798b230c8a1c9455c86e70a5a1544662800900e62fbc40940f1807a35f43478205053e1be42eb85f719fa1a3c102803d053e031c6be86f90d0e086464a85d701e232042fb852d02a215d41cd80091e5a392419684751cf200ec14d86810cfe1c440d4869b0d3a01043118cfb026a1ab443f40f18bee14b40a88687053e05dc0788b8f13fa2fe405684430e22107c58f84a907f21f3c58e89328bef05443438c27064a144a10cc6f90d0e00f46be868f040a0a7c7e485d702a2086467e823f0a2610dc47c42198d1e081401e829f018e35f437c82190bae17dc1cd8b0b0a5a1c4431186ad13662fcc4d64623936231f44d545f78d1e081401e829f1afa1be42eb8151060617ac354868701e213c220fc623163e12a4015846b0f9e29c458e87ef0cd634dc499863b0e4e1f242478058843315d43438d7d0d1e081414f841f04320e1441f42198e3232041818575053e0024796843d04323afc739803b1ede181c18c8ab284331c6400481510d0e10f42898475190217ac1818575053e1cc464282c70bee3dbc33f8219147d1cc638c800902a210f428984751e5a32042f5829f058600ec0558e7b0cfe0c6410c8c468e330e1c07e8ab28df300f43478205053e3e4437c4709936226ac4dc89350e12257a388ce19131d188e25487cf14ce2c7431186ad0cd503c606180f101551be63478205007a0a7c6be85d68c471c444af45d78e4a107e5c9881b00ee01d474643d39f2a07441318c84864b10dc5fc40c78d1e081401e829f018e1bcc3928fa70c8a3a5c5d2423380b607343ab40c78d1e081401e8233053e15b419285e506a63e9c30b82b70b2a07341e98fb917f20184787839b171e01d425180c711c90f4e21b83df08b231fa1e4c5e9060630a2192c56d05f237a439285e50c2e391c77242338ada187c71d80818b32001c2ca403d8d1e0814119803d0102223c2b68c65064a0e34712854f110610f432d86e50c46037a192cc650f2a0bae5de8e24810300f44cd8081048f1ab44cc420d8a0a0cba01ec2330d1e081401e820d111e15b46328247071a01cc2a7865b0f8e10f4372860b1a763e72123cc650f2a2ef4039420d93662b9c7e841278cc6002c4298b0318262e2a075cc1b0c8100f6119803d0c6e17943108fa70c2e083206fc60b1dc23e7201ec68f040a037c7d2868f040a08cc06f888f007a3eb441e87f10f46399c19280eb024e17047844127824e0d1c7808d951be2107c586412787f2223c49a83a103be24742d3880d101e17945af82b50de61cb43c98ab90d4a2dac16a8705024e04ac2968369196503ae07585c10b9a3bdc49140eb87f20bac747842f1be231dc5868ec10a6e201c4068a710f821cb455e8f8507a6129c4f784a91fd613341e480eb0b721cfc3a1871d0dfa1c8412381e303610bae175895e864b1a3c102823301be223c01e8fad107a399c19286f90b82175c7da46f98f46) (q (ReplayFast.packedGroup 6 0x7c624a890504fa3d0c4ed85190a2a213c0f84a45806a21c40528fdc806b0d8461180a5136225fc4cc85c907f21a444168a15148a00d23a6c6170e9a1652522c361184602944d8897f0b92024c04685a5148a075403e8361184602944d88645092a144c50e843f126a01d40ef8ae912bd29161b08645031e1bb250ec4950a263d6c225861d053219fa01ac09306c2308c05289b112fe1724348882f0e1e20944e9882d142a1efc4138ad510e225c40468645006a26ac2b6861706a6353c2ca86050e0a36d44264035984625fc1fc85c9118e23fc3688e4f0b4a075413a80350e0a1184320881d085e01b201ac97f0b92231c47f888912962dc40d980d9052e08c41178035007e0bec5ca8dd3150e257a438c0a5012602341b086451ab621c402f861d092219fc14c8c390dd91c262b6870891eb145c3138cbe86c3024c1b08a5b15723d5a1b0c0a51572152c29688f5143a06d465c85c906c21a420dac97f036a266250ec9b106c21a5247ac5510a9e152c29688f493b3181c12a867e91eb31945448073036a389245cc2f705d921de14c81c7046d19be2e185c912f516ae4e880610d9e098c2ca41539742287462840a582a6152c65e866f120a16ac43b8af1095e02922d5c1530ae2125452b854b184632f4337890506d219540498f4313b2146461d8515109e1244302890104aa175c2d5867f117a0e440c485c10bc20c2c47a8f570d7b1a44418870d014629145a488730d621af445c8a98948b25c46f1894a93b3276c65e4877997a15c424a89cf0a1a276c0c7816113f919be32a85710a9623dc5228a0f0b550bc64d5894b1d4a24d20a9c6550ae20bc424a8153197a241452b840f022616d402a82870bc20e440fb41538caa15c417880930a9e154443b8867041216340a98bf28b1b19542b8858d087e103c089805505022aa433886048b1b15c44ec8cf905062aa225cc57300e905862c6800682a7010424a800d0ae62ab446685b71ec614441d981f50972054c740866f061613cc0b0812c97ef12346a44b498d6225ac4928ea512752ae6378831c90ef153c2a8806e8cbf15ac1f0868d054e00c20f8c4910cfd060e0f88e5c8127024c2a58a311a421bcc43b409383062ae42b8865517ee197c2a7855117fe01bc7768b491a8a024c302465f8caa15c465e865f120a103c08985b5050e3aba5ffcbf7030612544f986550ae2153c2a8886700de12fc7b180a11a092fde0c182f1892a27cc32a857118ca0a9c438885f11520bc25f9c54f0aa22c2a5f6c1a3074d2ed614f8f0506a2095c1984ba58776233232fc65f1d952e663798d429717192c5134ab9830612542b8865513e637a4646885f087e36bc6864a6d874e0694486407180e20bca4dec2a309fd23b624a8bf69153153c2a8800a90e312542a7865b087a29142f6c5130aea3a6a0b6c1a902d205b425d441f95261e520c1c6f303050e4e06284bc848313b424a8cb101a20c1453684ed060a26f400386a8844f3b1c4384183863a2ae42f6864516461b9c2a88369030608642f58cad16be115c276829714f21c147128dc9160606940728acc830719143738369164615442f68ab9044e0ad420f8127151201cc5dc83f903be173416a81830f1d089e32286e706d22c8c2a88ab9063a12541138241071e325469f8cc711521c145dc871711da372c0df8e310f45090611386450dce17b455c831d092a0e4c141827d1c2a187461d8093096e12fc05684ed04822e2c3588967129e24944b183a11219024e6c780930c152e4e2768e7c8bdb17b46b24acd85ae2b347224393944e1b9c2a88392971724644ca896d0022256a120c24113612dd60498006939700244e548e58bbe2392590c65916412c2e207828887cb28b46a981cf00be0f9236fc1f305fa1b7c6574aad90fa0eec144484b9096224a4ecc6590c1510e6289850b02ce10e2420c03d0c6221042a8838d197923963258c54908318c4420854f11ca18c4420803d0a9e319400589cb8cc600cc08948e598ca0022420c9d911ca00f42ed857113b200f431888f71082195403748418c6200f432f8ee100f2272c57b884093b300f431888f70946054455648f787162762472c631007a15c401888e513fa276400548e58cbe10242da4631807a15c4318488f9f2a0cc2318c03d111e177c58d86310a5a29dc633864316662b9c2db83ef1d1207540a48b0b0a9a23dc018843f1bba180c677860d171e0a8c472899b129a26e42638ccb1d1d239635688e5163f0ddc4af4b0b93fa2c2c62a4b1b88fe120c2da48f7832a065c47b4b0b8cb208fc3058857087e00ca13dc27f04f616da142c281050a16da57ec99b12c2280c48f4ae7847a1874302488f807a15c44474ae380ba33b2472c9991d56257c2638bed05a9223e4478631007a177c4728ee10445239601e88e513f929de25084a3006123960a7857900ea128c47249fd8512015451485b691cb00f4633850d0a2633bc227843f0a5600c40b882a7064a2392447c631161600f42ef8571111e19342da840900f1223e318803d0bbe223a018c031006616ea447cb0b0d0a223c321884f00de217c0a48edd1521272e20489ca93db002c2eb49338ae6175a47cc98f1302253449b891f1d6e26b2447cb0b0d0a0aa400580331c86217a18fc31f041b146c66987bd0a3a16f411e820c863f0c7c3458e990c4a) (ReplayFast.packedGroup 6 0x764c688ff1112231c4d88971135600744a54147887a196c01a8255139e144c3d48147109e2afa091c43d0cb601f43058a570fd6048c2518f1b06f900765d08825163a20b450a882715aa29c43fd882f0b860cdc5b88f85003903ae21e8571080a1f1c67c817f0b6d026602680bd083d013602680350cc202f4136857b013223840754099817a01342b680b10caa17643a6404d84da02c40268661017a1f6c482839110a1013601a8661017a02c427b85ed051a31b42bd804d0d2a209c412883114e21d3c4e98b1d0e1a2af44388339062a153c1b58a9f1f1e29f416b81e703ca2714073875101323672026c869114e237c4b8894f158625ac34a81770b862f2c4138825105e21745528b1d0e1e0f641a483151eea112c1b989c50e3a01346bd45ed8cc202f4058826d197a19542b88369120a17b42db81d50bf9112e43488df12e2253c4b58695104e20944188bcb14e2274c386844a8bfb1a5441289d315f60b5437545ed8bc2103c0fb811286fb0df476245ad94361a52037ccbd0caa15c41c8806e87fb3b3c12d8512863f187c3f3816116b90bae54f81d519e502f6058826d006a02f406f80a50cb610f47708ee30a261ea40a4815100c217b441140df8b5a0d8c2bc838d063e0ff205ec0b104da00d433080df017a0bac32d843d1dc23b8c28987a902920544030800f0bdb15d41f540df859e0e243ca8685024d02f613680bd087a3b842f68a56817b17f41c6866104da02c406f8b03071a1c1401a8b450d2a209c53884a7078e0da4418870d14fa20944e98bcb0012002c3d580230f3a02347ba80bd149a36122fec26d0fb516b632d85ad0dc90c7e18f80750bfa215a330c26d184516b621e8ee11dc63e6c360823d0c0d037e65e86550ae20e34372806f087a1f1c06f458d81862bca262caa71741112e53e80bd954a29c469683490e021cec16b8a0301ce02f218ac3ff06290ff61c686ec86970a741a5436183e639721a5c0f711710ce60158027099a22ca18ac537098d0916015802717a222ca058c26d006a02c401e8661144d02c60588339136a09b45ed838b116902c632e80b118ca0ce41468cb50efe1a541368c65067202c4146834b0d6220944e9865d196a1b9418a890506d227e403f824512bd0d2e41289d3104e2a943fd826d0cba27e465a83690b5a1b9418a8c6d11c221a445388df12e2253c4b585c31f260d2455a83610c1a0d2c5d987230eb623a416a436184fa01fc781844b0cfd0c562b883610ce22402135c56b11f9091616b80db1e4902c601a84c3098a02c463282048163131401a833904da319447080b10af603ae34a882714e23dc204cc099048902c6262826d18ca130c01a833904d61b4427b858d0ca627e41fe8c6d01d6013602685c31bf501366fd8691104e29c425383d907ae12a44128b1d1c2614ec29b8abd105e1c3c4e9882d142a2a94358834911be253c3e5870301621f140268bf481d723fc44488c712e226ac4af85370a76170c07583148d7b2074320458d98ca00d419c857a8aa31d5c0e480608a9f14ec6ec44c5898609b403d807f0b1a0d8219cc26d0671013629d84c501ce16944e483d100990ce63298a1e862b1a644168825142a274c7dd8a86848b0ce41d282450629121619c871c84db00d42a7855104da22a4331800900661214089803c8a97176c2b58288890b15442a7826d0a9638942968c31090a01cc34a8825163a2dac544448584da153c2a888a913950a0e331811284db09b41418b36882715c42f18b20850700d401e85710cba153c2a582870506044c468860a84db152c1368c65051a00d42a586bd18ca081434a852d18ca1af4136848487fb15ec146826b082631b4432802b07fe0ff434a8827104a20bc53889d30e1e2af469b88908827229c46f896d0d2a209c417841314e21c3c1ff83f9094e10bc2b18703029a20fa448ca8710e31ac44af410b878e042a35ecc6504da3d5c35e83ef04da31942a5852d10cb104c34a46bd8aa2153c2a5858d166516b601a857b931a1ac44b244ef9622044a242c825163a13bc65c44398b9e269a209c825163a131c14643ed952e131a00ec01d1b750d8603d807f197a15c44fe42798cea09e430242979c06235a0f7c29703dd095603e843d11210046008891a844b028411441f18b3217040d98a84829b11142b140938ae601da01ac093006a0d8461189b510e222d2052cbbd06c500d61b080a5012619140468871006a05340f8856d0c2e0d4c52682330c42165430289c31eb62194091414d892a01f40a685191876145442784910cfe095412f825d13be307403a41f1806a21c43228361044a146461d884f13b6125403f843d087201e43038d0d0196048c2d6403590e20294049808d0c8a0d842098035196a24141f6841103e2064c4f343ed8c8a12544e7843d0a3230ec5d6884f08e627620f8c3610c8a32d4052849503e230ba01ac64506c200d4376414d980e053428640358c8a0294049808d10e2104c522866f006a01f41b08c2306d224140c4818f0722064c50e804107da0c2c35e80c50259104e2b6861706a6353c2ca86050cfe048c14b884c806b00d41b08c2310e2029424a8a450cde1a44413882d154a1efc4ed843d0872104c2428487197237ec358893b12ce0fe43cd88810af6108a4edc871014a024c04683611846297432283610dda)))) (q (q (ReplayFast.packedGroup 6 0xf244b089b91336247c76489728127225408380930061041e24a84e70ae623342db83b308120bd4083818916120a7c78b4107912a139c03d81f7053a041c25888928973029444a8e0d09ce177c3218ba5012621f463740938972024c03c8c54820f041c7678ab28dbb2e9c48a45ed8bbe0a742b886de88672ccc20585ec801f10cc503800e82f70a340bd89a50dba3a423a7cb3b13711d3611389728e93289c130838d08ea062239dc91d126a257c4d1897f133206946e8803701ca38820c2c573076626ea0b5c1850bfa02942c78d7d0bbe1fd40b5891f0d6624520b5c16b0e0319944c746eb934a1ad44b4416b8792349c44688cb120624dc4b98b411302037c01b84a70faa1f645388ab10f7e1cbc38687ef1ae636c40b5821703022fda2fec5fd1669199635989848cc32b944dc45fd8bbe0614422849b0bdb177c59985711ce906160c28841014a2cd42c7c29f0dea2cfc1aa86cb0b7a3c6c0b3888e830b06141828b891e29061605285df09e2061462e8cf712fe247449a895f131a26644d581a7006e2df42e98df7084d157e198832b031e3b5a1e4cd391ece3d2a0fac8c51321069e4bf83d7135503361bb8956814b15ac2ef81a70bda0f2458282f9053a1b7c3218d4504d6102c1d9840903ea13c40208593014a033431643c9834e0f242b585df02ea157c2c745ed834e0f847d3457b97ae244a1e4c3b31f4d09ee7b382d4834f15ac2ef803105420f240d3857b1d86163c705840f04f607dc240427b84f62d1a2c7c56b0b5e05d22bdc6f50bbe15ac01882a10d1a1bcc5b7454b82ea19342a541a78bbe15ac018856b093e318a07bc0530239033607b81a7019a04b22afca8f0cca391a2acc5eb14dd153e20f8b0700fa2e72295ce490fe60cb21edc53312ad0356273849301aa12ec25e845907ce00341d983db020a065426e40d589ce124c295852d1a4228c404e8c6101aa0ecc02e83e68a570ff42a785590f0a1c3c2af89b9123a257c4a581a506ee14ac1d3455f8ab21e1438786ad02f915661fe80ad0a9e13142ac803f05620d1c48e895f034a0ddc15983a903660a3c11881d51d521e44387852a8a9f02b43d18781098a153c2acc6ad1295153e05687a30f021e9c38782b10a570d1c5eb891c898b253464889b88803124c27084dd032a1002225c3371afe2dca215c939121637944a7440589ce0fec202841f89ce124c7138a30880b139c249840100fa06545838d2088032e7408284bb001a147c1f343fd8bd61bd46b243fb892612f4630809d001a28c47ae84e0872713b424c839287ef189c42d43f3931e037c25343af88ca26921bec2a704510c7e1f983f7138d0c561d7840085d72f844a2427394062e1c0f0426d8bc61a920d0c3a5074e0a440d0425b832a062212ac6890d160f120c4c5590022157a0b5c29106da381207fc0d300b6260412a891f04da05ac0c4896105d60b2c1398937006e096c61d8167034a0a3446083e10b16163c2c8881b0156036c08d87450e921fc42b285690a5a349424384dd01fe0fbc60489b31c6a38a413d867e84b7130425d83e104b50bae0b580d300b62284146c49704b7126440d418981a60be45828ef3058e163c0b984c082d709b412a891f1302034c02e84e7034a06244b08af305f224dc163816b006e27845fc8d25137225cc2b287f10fee1d24386811b1aea372a0c4c18904da2b020b5c26d05ea05842528b3901a60b242c8825b02d506262528b3909ce09540c4891e84db095448f84a50d160a746d6896107c20bd44608205167105ae4d9805b02d60a3412a82f904da247a146c6890d0e034c73982c70b16371a136c961021e26cc4c0803f0e620e8449b425b8bca15ac30b859307c222f440d4255882e010409b416b93020fe42c98e47078e0f8c1f08937008201846d6881b0b9a034c24c8137123e069401b84270f721f0c58e872f08ca046c4d280db1dd504de069830509da05ac09b40138faa29c43df87ef0856004c2b44205898606266928be482f7269431884950196319c2b9881a82f307ac3af87630dfa01b429b83fb098d051e57e891f0f1a1e8c5d541238ada18b42cc81cd14d2113c03040eb82f605e416b40df931e33ac4d640bd839a1652058c1c90ead00d61c486e8802300441368035171600f2052c00b161501be2f18bb6802301bc33089b5116a02f403780110162029455787950292054419380eb104502f603780b104da037a037c011093609b403780bd024621ec0a38cb482eb15ac2ec85b4824701bc0088aaf0f2a05240a8832700f203ae42789de817b01bc1368a2081330b5c4a9406f8cc2004424d826d016200743ed8bbd120a026413680b10022126c00e8661177a00d465e857100de0da448281930312063c26f85130a1a13d421b852b02e23c8c2fe8f6103aa393204cc1931e49007600489ec802309b401a80bd003a081432a86e501d602f41368035003a08144b780b11eaa15c4037895d197a0d8c0c78189120a19544b78997006a262c1fe843704aa004404c894880233c8c4f0825b113a16f40ba80ad019a004204cc95d0ae2048c04c4255863e26a2091c33715aa0ac447d88c3009902663c582ea809b29c456a89e5094d007605e8035016209b427b8661009a196c3ca86e5120a02644fa835301d6051c343888302461834636828d003a1ac44b584c51101) (q (ReplayFast.packedGroup 6 0x1bcc68885e50c522d7c35286c909da216c28f8309053211da2ebc0111b2108b631085df007a23c435785fd001600242eb87e30c42177c03985eb177220dc1eb8397160620cc3398e2507f208b43db88030b1e37222fec6210bbe00f42fe88f08c43188437a86f31d29188600580090c4218c4478865f05261cec71286730e9b1abc382473b89861abc41987179dbe13c4351465f9a0e18c6005800900662ccc01e4621801600242eb87e3106e2ee431087af002200f4318816b0f6e315c6e44621801600242eb87e31772174c41b83d7072e2c0c1de8637094e1f3c51b86b30526239460080728bfb1acc14945d7801600242eb88330dea18a43648b4d1f4d175e00580090066152c01e8d90873317943b643978012002c1cb82bb03122c8c004800b072e0a4c1cc86ad1066161e18e8d068577139c15d439985261bd474643978016002441b85d7072e0bf44298663147e37241cc8a79017217f47128621007a002c00488371772214c3318a3f1b9200cc5448da30e2e17941f2855d0b0d18865dc8dc914f2002c0048837017200cc2a587e31b462a222fec00b001220dc2eb8293073229e44298663147e302c6e445d790a6198c51f8dc9073229e400580090de61d4c3db83370fad0e66005800905fe0e5c00888e50de623c403986a51a7e34f454485e5106e38942978bef0fc50e5e00580091ea60a8c1cc42bb8926218a139c6291751083602d823d17a9045671287af0047126c2eb40218312126c008829316060ddc004800b006620cc0108cab10c620dc31884eb0f6e29e46cc8d7d1b91008600580090fc600445818363022a20dc6db8011052614b434a882514ce274c754882714e234b41bb86db04ee20bc3878d7b10621c3456a87fb0016002441987ab0f3a008c0108619165e2bfc6e4839f0e361c7440b87550eea15f45d981ed1d4a07ac14a8bb10c722ddc6c34115801600243f18363031214b408a84e9151229e42e78a42822b062424d8eee820b00441498b0306ee0e6c00580091b6e1b6c35686370ada20cc106862119a6375a050c303001d024e0498661007a18c46b18bc3012619843188d630bfa00f2049c2f50926041404985df1c1a028415d84ba820b15641cb82f512be26e41bb8f3d0bca1aa41848273020a1e3416b80db083e3e9a082c91d12be0ddc3d18bab0d660cd44d1811502090e5e32f8235860e17ac3544115872e15343424105892608d408a8705047e32146308105083d045623f81148cbf0bd42f580d4846b1374270854d0a9202444298b550649024e4d882f509ce24744af89b9126a077c049894b061208d4354878f0b821794558897f135600dc70d40939362257c49a81df05ea139c249891d034a024a15ec4bd08b2325a049c9b906ee3cdc16a829f0f1a2aec67a87a310660e9c19a809281430bd427386a9092609cc0508309108a12f40528f0a84e7177c18182730926139c0508b5f097a3cf432f80d484e7257c48e899904e61a7c17a8011134637443f2879315520da450142738bbe0af2050c5df05760c0c13984e716be3cf427384930d1a3c340508c6107c20352139c2bb060602b42b5827309ce2d7c06a427384e60af65af82f484e7266448e895f0d3e0bd458c827285770aec065830885770af415d801116be139c39d42bd8ae620ca15dc30905760af417a474b966a30ec3a4c5710c862b9a17ac2f51331136e14e8c28877b115c1de82608513136c0ca828882d7003c17c816a8dbf139c182813701a239a22f6c5e3053a2a0471f86de8b5f15ac2d78d44806326fc20581f30bba15ac4ee803089a711641658f1b096a149225cc2fd19e107ee01d81730aea11641da81fb00c110ce24b83e1097e00ec2cc43d391de004448142478d5e25840088956820f124c64b84bd07c614a2051c6ad0d76003c182830305f2091c2968b8b0bfa028c6fc84c31656041a1dec49100be0a6a051c0a3048e14b435686bb001e0c0c17c80a50bbe17f449b899b0926069442284e718b628c44c08b4107de036c01b811b0e961efc21383c70ae2226425e42478d5a1aec007830305f2091c1de85fd1336124c3588b2b12e50ef612380110de61abc1b28990848f091c051c00f060a1ab448f85df16be1aec051829f16462ccc4f983bd09a9091e26186ad001e0c0c17c85df034a1594358824712c2253c379864b056a1d2437342478fe21f7c62e8d1c81270a7c0658499012612f425d80bf08b2016c294409387a63072007cb991712024c007824702f628d429988ac848f10cc123448586761212219c49b0bbe10ca123cb99001e2e240498cf71d55003e049800f1732383442084b91a4905ee4dc85331345024e5c4800f1c1a024c0bd898d13061ac425c896482f7177c0528b99001e024c123899b0fea247c06f817a8973177c599857109a6319a123c5df014a2e2404986ad13321fd448e81a702f706942b287d30fe1024e0528b89001e177c049898d034e129c3e78b1d1bc1024e5c4800f17321ab451a88411669003e25c8adf007e177c04988771c1a139c5c48b99048e14b46928eab09ee30ec0bd86b1001e259a0bdc52d0a72258448f817b0e99091e25c8e0d09ce2b7c5c48b99048e0bd4356896117ca247a17ac2f51239091e123899a897317b4049cb9917122cd47068adf0bbe029425c864301250bd63a7895e820f) (ReplayFast.packedGroup 6 0x17cc0c780910012154c32d87970d3e137c271868708f2182a326c09f02c6035c0aa849309ce152464a8ba2893f127c24e80748c631b943738ca7032e0022266c4c7099a14bc4624623870a2f8a310ccd30dea147c59f45fd89da0c1406881328bf327346b34523854e384210ec8410a461bd410e45f386620cac0c7839a8b3f25e4500899c843b2104291801f043a167c2f587168b3f19cc38086731d0e3c74359859e85d70bac48b44ad8172069459884ac8baf29c42d984a90c1a313c02645b38ff629c47cc459f92862f8448a44578aaa002210ec8410a5a08744c285330a5e263c4c186e90f2e2d1210ec52d043a1b94374828b071a196c004421d8a5a2104291801f1a4a167c4a68e87123e2db43ec87870e5e247c01f85f301b6300c5b181b3066a1b2c2de817102ce18344c085eb0c521a944d68b611366175c59685f9043a115c71b85b28bf308c433385b68baf1a1c34480ab1265167e4208523003e14cc4a18cad019a3b7c74989148b0f24f45b589408a13146401e44c1819201d21a8c24106a20a7c0488ca50d19116e6038a0700e904864d98961126e364c4b9409d853a3bcc22d872b024202747b78a3b05ba0f842cb445b8ad62cf42ca845b187d128e2508a908513138414484dc88e309940e844158a662602207c9ad0a66267209fcddf0b7e01dc02a40798946128403a4077832e320a03ac07500f201dc004405b898212fc24984f2806700cc30c89b9146a00cc30c89b9109e186c30681f30bc2190c2b8805b104e2a9435789a5029204fc305823f0d7e0d1c4a68fb90736065c53b8512827f15c4321861900b6209c55289b90c1a17e45928e851ef1016e34a89b68067190c2f080330cf615c423886028067178432185710dee1864302860306c616d443e83bb0066016c02f817f054e1a3471b840e80b7178437b86190ae2190c302860306c616d4104887d0012016c0ea81f312c226dc030820d12e62a6c54f405b877600cc2b8805d00b604fc4f1817f14ee1474311850d054e2e3a0a1c1430a2107ce0f985e106c50e76327864d00110d8e2b88a5486c31ad435b899b00222642188c913125625dc4c18eb713250bbe2b8886a857726d435689b685070bdc6a6403186c200c40f989bf1452064c177840b1a01041673b85550aa604120e7c68b07c231820aec027005204ae16c88a2825315b430f86c90b2611643ff411587220022047c2ab066e0abc0478f390f6902fe707892c811f2e144c3407395261b9c24186e880470f9c25e402180fe0e6a00fc6f506aa1b34629829f1192016c0b880be803b0a7c1aa8cdb036d002600f829300160024019801d050601ca00fc2bb104a299c00f8637022a161a00fc01d004201ca00ec00b0012214c331808f0526041441a8023001600240828835045a0d8c00f8bb90b96023c1498699104a299c2ce88530cc61ab435986b510661ebc3db8c1302ba389424d82f30e560074431852d0db618dc30c8b2f1e0e2bfc21b85090622334c198812b025208f4711415d845a0d8c00f8bb90b96023c1498699104a2c744168a1502ba2dac3698b0c82bb002c00484c3039e20dc00f8bb9045a0d8c2e5808f05261a644168a151f86041435a87b718261acc3d786ad106620d4417870f104e29c43d5879d10a6198c0c4853905e618645dd86cf02ba082e0a684a6839f002c004808f05261ad43db86b30f5e1ab4419849511ea06247cd4105845a0d8c00f8bb90b96023c1498699104a274c20a408f845a0d8c00f8bb90b961a5c413801111e21d3456a800b0012023c3f1822d06c60044478801f1772172c0828dc90d2e06fc157882d104a1adc55889d30f6e049c0ef82d5073a0842082c6190016002404787e3003e2ee411683631c5a20c4386882513a6167408281cf053a007c429872b05ee29e433182f306d2082c5d741cf845a0d8c00f8bb90012002c5818d930f6e0d5414f81c50bea02b45e58836820b023c00f81d106b62eba047c00b0012175c419808f020a0d5461e41058016002408288370022007c5dc822d06c6172c42e83c70bae20cc30f856d08ee1664220805f039d11de30f856d1bd9023e00580090022023c4784105820a175c382422983be20b450a85cb0b4504160058009003e2ee411683630b961a644128b1d151208a400888f108ca094c55d401f8016002408287b7003e0a4c00886b711e1041600f8293002223c400580090d5e20cc3788645002218643738b4f175e0c64622408f8d6e1eda011c36906e211dc3db4021801600242b8885e803f08b41b18695104a274c2fe86d5045a023c16a82cf0012002c35987af022a3a3435d8b1d14ce00cc331801f011a01cc082859f0042131c0118e24811f002400586b30f5e17f436a822d0da204546db8e8d10621c34417870f0c6e00cc33188351826338c04786191ea60bec53c81a507522f7c2b345fd822a161c4238acb0575161e36888530016198c0048db70db60da41bb883508ef304c17941158016002429685390a6604521cbc72d105e2e8200fc5e1003d0aee116869506c508b654482bb052608b40058009072e20cc37a8586872f3d2415dc22d072e2c0c005800911ca1bcc15d80731c4a0fe42eb88330fa2344419a8dc908ee1f8c2e285fd14f22e4c5dc8a0b037e28e22fecb7d01ca1f843f28a150f2619dc60f82d688ef))) (q (ReplayFast.packedGroup 6 0x7441eb81010bbe17ac37a86b3126e26cc48f873b12c10e8e0ec80fd03a2007c18e81010bbe17ac2e083a31a4a103a1d1c4a5133624dc4d9891f10fe0e8c17c87bb01c21fec73741d981fa074400f831d0202177c37a8b291a4a0764207ca010f9e2c741edc6b51ea1074618e812903a103f6252831d02521bd41ed840f1a7a03f437a83db081e34f418e81010bbe17ac3a384ad125a250c75b89148e8f251c4988eb7123112b609481010bd6129437a83db081e34f447c83d70e8e2484483853309591d1e09481010bd6129437a83db081e34f447c8747121214cc5ee8a008e8f0f5c0df8dc51b422002207c4a5063a04042ef85eb0b8204a420786b3129a26b449b80df1885103e4ce8991125a267c4a183d7037e37143fc8d2519ad023e3a384a516d61f7456a8bef128a023c4b543db825204042e085eb0bbe0c7438a812107b614cc4d943db825204042e085eb0bbe0c7438a8121081e0c743a683db12c11d363a6853312991d3608085eb07ae1704094874d0a6624da3a6c1df07e23aa460a4715933a24b44ab899f134a250c0ef83f11d51137617c829d0e2a212a170c41f05c21f443468c731a35038e08d80e30911047e27681290dea2ca435381210a5a28c462d811f097612f428f8e1e880313742708401032a2e7425e46cd932625dc4aa892b132a259c6c983f11a2225020ecc99b17de26ca090c31d02520764339812103a3267435989ac824304042ef81d90ce604844d981010bbe0c74359899e8243076433986cd0ec61bd409481010bd6177c0e8812112c21db43a6894e8edb04042f58923037e17043108d89181d048608085eb0bbe076433981290eda048431080df18291db61bb89ff063a04042f586b312591d8e18e87608d9b0764339831d0d9a1d864a686b312851b363c58ad50ff61bd409481010bd6177c0ec867303a21d8449186cd184228aa3b0c673063a04042f585c107e224b4359893687e31e3c50a8ab10f161fec0ef8a0b037e386c20d8dc483a325ec49e892712a225f44c081bf03be0ddc75481d10f16183456a8bbe83b30c740ec862107e21d6e4b186b712f10fc60ec8621063a04042ef85eb02520fc44b58993133a269c40887910e9f1cb423243f183b2188408085df0bd60fc44b3894112aa24ac54e899487e3076431081010bbe0c741f8896d0d6e267a1f8c1d90c420c741f88679929e1adc4ab43f1820217ac18e81d90c420fc41fc8a0b0baf24b435b89248b0f250c05f896887e320343968b6a83b304042ef85eb0b8207644c18975125226244a98f7303be0fe452941d98dea04043a7810f0bbe17ac2e081290d76161c455886d12f624f449388e312a225f40ef880307b207643c18785140a2ac453f8a2b07e23e1440b41d987b206fc5f88d790566175c059876903b1161e08085df0bd604a42c386790fc228543fe45878202177c2f583d7094e1f3c58e886f0eb62dac2c3880312551d6e08083d70bbe17ac2e08947188624c23aac6b713091d466978972863b04042ef86f5063a00f23a7c1010bd60c2437a86a709e204042ef85eb0dea1884758807380e60bac329c6450ca5188637a86210fa11d3635a89608e7700dc57047179a522b646f2431186222502080c619020102ae0558074885710ac4b046538dce065c37242eb801206243298a2681fb103c1758986805f03f4017470586060b1a37ec9950a82267a366c93912b2222c49141018dea1b24365817302023d0403041018dea05cc02f851f08aa040410e8a8f06bd04a62f286f502511afe797820d08fa0b8a34fc9411a5614e4008894c8d17127c55d46779c5621f41714667832e0622331c5e9176d197e3648d4b0d95193e2b58c4a8c9b0a8403a412389a61b3a002cc530c3e28bc524800502e6048a05ec635017910262b58d530b5e0f942048eec8c5b120c0c443998ada0e622ddc56d0c1238ac4268cd3043a375a2cac5710bb63bd46d3861f003e334c2c986cf1dfa08746f54051836601422c5c325054f0a9c03a4503806626ca146c5eb021e080425289031196208417e89b9130200fc3548b39068e069414689ad03e626cc1fc85030f461fc441e8bab07563aec217834904de1c9c3b987608a071714404428d904226e414686b118d225ca271c58b097d03264b98503051a25cc2b686170b2616541f183e10392018403a80c90976148456244d78ada164c2ca8e2b109a105e171847d0c09073e4d681cf05560a3424e41cf855626b42b684a5082e0bf448f8961051a2aec153807507c2073c2c98b390c5a081428c843f1c9512762b68abb1aa60a9c1f08074890312042dd8eed1aa511463238649001107662e3871f03b239aa1e7c49f13f5008603e802087371bf41e7871c83a328ac42189fe81af0a7c198409f8c0a11f430440918cae33a203bc29f012201dc2b8849f0d19024614f807f047e0c9419583850516024404f82cb058e0e6c34680d703a211c42ba84e700be348c420844087371a1c24e849b0c0a182c228844081af01fc14f868d09c20744238857509ae017c2208d22813f0a7c192823f06560e14048838b013e035c24984e719ea3e1c5184077853e01dc16282c71f2a0cac198818f0c9a002203bc29f05f2138c7ca82cb093e1a342ba80751ede027c196839b001217bc03b439b80fa0e6c2a987970d3e137a271c32b0662) (q (ReplayFast.packedGroup 6 0x149e2968c5a8833106425345238dde1b9a27ac0cb0d1903de07b84a886a30d4442044d782b2395224cc0111d3d0fc62e983f084f70b3c13d427f8e963c5213cc27f04f1061e24a818685df190c177416b814205aa24bc9f7054d0e46151862285070a7414142a58caa2fea065c497054901d60658074828b051403a414b829601d2060c0c100e9031606280748187030c03a415182a201d2152c49900e905661528074812b025403a400d801a05620aac00d02a90426006810885bb0a7424f83910aaa154c02a82dc87230a7424f84d707220b76176861305ba323a1c8c39100a9135e26b82e91c2d135e26b807d053a127c26f88870e56086427a44dd84b2181a26bc29d093e0a0c07d81fd07220e3c2038e59110e07e42c68074895b14d43bb440f904a2c747a64409931a1abc4c241cf934614bc4cc40c9839e0322169cb1f137108b61698938820b04147c5822c880b069448e440396d625e21c9c8bd19ea01d21bfcde900e90326064894c82e30a9c55d40f1896a03c461d401d82e2216c28b80cb04ae0072150c37f04ee1b6a0c3c0cf0a3212ea086c0d1060a13b40208137186617f40c383930dbe043467082a107c6395c71782c8872717f418284ed1866061c1c98e6302190f7e0688f10874703ec20f437d8b8e30420d4c1df0b8e386a09ac7d106ae16c442d86c880d71254646406980d201ac31f413385da04d409986ff019e06a21b0c5db1a62293c34185db09da2c9c204431d881616ba09fc49f05fe13ac6ae89c1081a0c740cb813f0d12149a18ec6131bbd04fe27589c1081a35740cb852714520a9409f4311832e27f2175c0d10b050b86273855885a70ddc4a640f9893613ac07c840283a7178c17e803f10922d4c12e81d28573102c466426d82de098c161835e844b0c1c136421d871a00220ecc56718822f220e8cccf10b618d45ab4129923a257c4a5898d17fa25c2090c65b0cba0022071c61f017e369c071812109ce124c3548abb057208941be8dfd09ad04862b6861f0b26369c77a8efd003e37aa071c56d0c3e164c6d383e107be0ed477a801f0b7502fe1fe85e9067e038c05f856f007e048430f8da70b260f7c1da85ba824317a4398830309b503f60568af2817f17a407e80be823f17a419f803f0e6104060d98da681fb15b4291807481c715ac071852300ea038c00f83fd0bd208742b585950c3e0f7c5a8872908bd038e2f480bf87fa3bd2039c571155231240cb82d3031100d60398035063a1bd405f84c30ce6038c56d84e70cca2ce2071c0e30dea01cc05f8d3d006a0c7408085df025203f427384930d4e0b841fd40e3817e19cc01a831d0c421c0205fc035063a04042ef85eb0b821bd405f8b3f0c4225d44c28989130614bc1fc8c750c6e186432f805f144a11543408fab053502fe0398035063a04042ef85eb0b8204a437a81d9017e25ac46f8869124a25a44b6896512ce34fc4868037023e24ec77881210ea2194c3e882eb066a118429781a508ca023c3ee87e50ff62b5439788a51c66038a090c03707f2150463b89e90c6e1d9c3dc86191a323564214411f8dea00d46888964817f00d418e875503b20c7408085df0bd604a408f86b7133e250c4c880bf0efa2c746978ebd16d5047e37a8d10811f0fe45298b6a80e70c740e886210eb6074408085eb02520104039811f19c2048418e8d3503a204042f58129008201cc08f8ce1024214b42ef8621011e0c742e086f50d9a0c44727863715ee1d442a087148623074408085eb02520104039811f19c2188418e880715aa161c0e881010bd604a40208073023e3384297812083a3023c0398035063a04042f585c102521bd44c38975130a24a44a981d1130619cc594898f127e0fc460741d187f2282c3a7880c811f00d408085df131204a403985eb0082047c670808f03a1047e0398493023d023e01a81010bbe2624039831d0bd601040948ce10dfa0482039c0730dea3444039801f006a0c7407e4073806a0c7408085df0bd617040948073011e18844ba8985125226244a989110f6a1a8401b8ad1198219cc35988f8811f00d418e81010bbe04a40478989080a048437e81d1895a26ca047c035063a023c07ec9850d6e2592047c31d0cf2040418e85eb0bae0c743ad81010bbe04a4202831d011e245435b890c811f0e841b0896680e700d408085df0bd604a4497897b134e261c4ac8917080a0e844c940358dea03f4339803500e603f408086f50f32023c39a8a210229023e07e86f5006a0e8c0e88673094a04042ef85eb025214b42788adb011e0c4201ac3a303a203f433984a50202177c2f585c102521bd42c784f106221a9c1848035071214b437386370ec90e8e07e8673020217ac09486f50746163c20781210a5a1cd4510838d05d50e8e25283a30c320c7437a86cb18e6197a256cebd02410e8e07e8673094a1bd426e807283a303f418e8979074612b40e844dd8dea39fc51783050ce60c7408085eb053a1e64363829b0cbe1154340865105d6339c1a544ad820219cc4bb831d12f217ac09486f50b1e14bc090840f806a0bfc151838905da06546c643a3820204a44bd85eb124e243c0ec858f127a06fc6b441d9863a1d6a0e8c6b712c503f618e80fd12f21acc4c040fd863a03f400f86eb094a03f408085df0bd604a40ec83a309ba03f400f83c903b2) (ReplayFast.packedGroup 6 0x1222064c937037e01dc48f82ab130200dc01185710bbe1a341b181d504261d9c4e984e305463c7a03bc023130224dc099896100ee13b4086894d006a26e406485d3037e0d1c0278783142a2cd45cb8495078e12dc13f89b303be2e7a064c077135a04cc4b0810d129a24dc0118035137213b44cd8981019215b430b8399136606cc42685cd03be0fe4027860510161e0a09bc9b3007a0eba099c07705fe010427681371e3e0a8c67a80f30265041e06881d08047010401184eb020e263c2498171027e0e8c6128d5d1182397a0b8c171033700d44dc41718082008c083898f0dbe3c7c0b88023020e263c24984eb0bbe211439841718082008c083898f0dbe253449b8961092613ac4c089b30b9a05c44d681bf035105c635d80410046041c4c786df1e3e124c59a86170ada05c477c8080820f129403b4023804600d44dc898f1c7205ac01e8b3480ef00d44dc86b10b5e21045924023926e260448f803709ce124c01184e11a42036c29681a515ea3582011c9371302247c01b83ef00ee0f1c01189b3083e173406d80ff884e1f0c078c72f1ac1008e01180770766124c07840778046124c03b840b01e305644f940778926139c01183fb192a179417040238926139c01180ff00ee12f446083fb0c261794409407781fe01dc078854f192d03fe01184e71bea029418440f180460f8c1f080770926139c64e8035062e26e43548309014a03fc4d98411083e041c030819b08fe0d4203bc0230926139c2708d21032a2e7425e83e3192e30ac7908035062e152c4dc86a913660c240cd80ff17f203c408340238926139c01180771a4213840ca8b9d057901de01189371682247c4c0803700ee2e0428f8515166901de1f78981123e0f1c22c8427192e1f0c056872f1601008e03b849309ce34842708195004501de03b830909ce383470f83fa80ef00d44dc80a3136601dc0cd41a9868e0df45cb8769100e06a420d8cfe819325344d685db019237d22bbc99b12c203941fc81df1ca5148e302860908fa1102195c32b070e0e14004431195ee0c44291455b85fe1652281c47f15ed138e4cd8b7912c10bae276816d018a04ba09bc30509da04dc175443385461c9424a8c8d08b605441c885111556002464f8ca0863b176c18e43a18c8618121b2c0310bd90b6e2bb868f1a2a170c2814285850a0c942868511059311ec0044285829e28220e8c1d1039a228425e82c707c219320e8c2c903a20b3210bc4951f7210dc30d85150a220c840a8420d850a237433f41d18d1210cc326412390b60d6c290885b13a2073409182cb0d1219341f085988247216c0e6852113a212d40d0409183a20a7c048885b0a2e1b040e6812305960686309859881230a7c0658aff13a218cc0698f0509c61a32003c909000e2524106894306ca06844a58921000e2524048894712120b6c10b43818dca1b9c1c5845685b718dc4a48be70a5a287a10bc5cb12721a5c4168a15180108360488947000e25244908011045a373c49c41a18d5e250c0088a7a8123068435380071292085c4a5869510621c344398909000e25240d08939041a1a5416d8941144623dc32a8571141e00240fb809085b7209458e80e51d4e2f242ad83ef0a5a253416d836919790b6e072838105b5085e4848939042e250434f8be48703075408942178342001c4a48909042e0d9664c894c842f1bc41b2420d800e2a6c4a441a1800e25244a181a1153624e44848011186a25320d0c941000e25244908939128600444a6820d045a24242b88c93127a18dc46b8861113e00dc2ea8699105a20944188ab10f7e274c3868ea904ee0e0410b81d50b7e0fbc2058429084e0a9c23384451276271424281a0800f0c2400383a112822e6436889430612383427380ef108216ba368c309000e2e6435343a19732242449c8b3b1299001e00383a1007a250c18485e50d4a1bcc353c6b312990e86003803d128624fc4908939128e077c4848945127a0e841eb89410d66129c4a687cf0fb204144e9870d006a21cc57d4007927224841848947121224f41d0894109ce0fec35486a70ce21bcc0038760841b24e4368822d1b9e251c48486ad0d661ad44a58943127615c434a882514ce274c16b86db1406036c2968941093613947cd840b041a08f41ab82a70abd008e5ce8c2b004501de5fc80768e6315c4786472985163ca238acbcd123912060fb84808e17178c57647018ae21bfe0658c8c8dfb194410ec21d0dd109d62d282750b411bd617b8e56820b1bcc15a87970209154e27382ff05f20fea170c4e70d522c1417f83fa81ab17ac17085f701a9115e2a984568dd7023433d46cd82a202aa350c4ed15b915ce3258a0e85d33d9417485730b7d19e61ce8055037510e633784388ce715342a480088ccf02e407b45f985f617e2332c40b01e917e607d85f91ace102c0ac465f878e3422194c5630aca111c19445ed8bda074a018c2fd006101ce1b280728cbb29cc253465b88f6199a329c5df06c518fe0ea8362801f0be400744ab81c61202029c4ab00a6046207ec0fd0951188e24a8ed48c433d9420f44db89b62bcc309c56f00e917f662084648baf1bcc65645bb8a5e1c2c23245b19402258a2d7c0350b19165627686a88b1f1bcc6b2458d92e23c5400888b08b0f056434645558c9a0b2a00cc0190f62123a2a0c0ad0155))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac03b863b0b8e0a5a03bc3471e021e8c3c08f590731007e00f88fb011223cc30b8d71036601dc2ea88e28113022400f88fb010a174406981611c59007e00f819b014623fa0e6c6af07a5066e0cd81cd1ade23ca0e6c8d7003e23fc069836303aa07341a38ab10f4a3c020e6c1bf01120214107419b8366007c47f88d70112021c1a383ab10561e8a03bc69314b2362a00fc19b11e615c4069861f0b260f1c100801f11f601dc05e8aff02462a3447340bd9b4e02f430f85931c56113477e885b1f5d01de10080d3033623cc2b8861f1b4e21341d0401f80ee15c430f85931b4e007c769867680ef187c6d3857100ee213430289df0cb2073410681f6839b15c4255419b806a23ec2e880d3011202143498161905a2ac431f821481a7034c2ef88fa81a705844168ab101a50586022804700c6019403380430bb238b431d40d38b820224042821503aa1a5c41687bf0b8215c4042808b0c8616fc6ea88e281931acc45b403f85ce1592001c03f000600d4064898f01a6360c2ac894c819300d40648b3481a7000c01f82348193000c01f80c9092a12ec056819b12e63e0c21b843f018a247c0d281cd129a034c0b08060839b000c146844b12c105861818160833700fc001819b046a247a0cdc0c9007e125425d8003007e043c05680c9006a26e42ac894d1bb6116c1a38511098a10fc56a80230f4216a4650403f8006066c25284ed1672247c4c0803f0bc607344a68035051a26e44b08227040a25cc064845b06c6366c29681d51999073600180a1007d051e2f484da807f066c276891f000600fc4a6828d028d00fe01a819b094a2ce44c084ed123e06944d989b90b76269424a80c9000617ac01f829d039a10cc392868d00ea1c147488edb1a3500fe00185eb033613b401f830310ee129459c8981123e06944d985bb134a125406484e712c2089c4b98d41042e33f4563419b806a03da0a3c9b3123e258425284e71672260412087ed0f3e1df43a28147009e066a0a3c961123e000c10088cb120606940f08b7b1d760ab40a383ab06e60dd4036827f8ef60a52132c43f054d09061fc8b1d16f908de77384e4846727fc0ef8a16841b15b41bf41d18ae20e820e4c011116d06a62ea842681ab1a444138a7113de21747c28e6a819303540088035019105862f58241007e21da06ac01102c2000c04080d5133630ec01a89b912c206a41838303123e253411380e5034a2b344b983690c3a08f44ef82a7046506a60088003053200d44dc85eb0b2a247c01f8227046e25cc132826309310586008800305fa17ac0f9803d1876156c48f803f051a21dc4a640b199ea01d2040c011010202c44dc81610392000c25c856d0c2e164c25781a8839b0bf405284db007907260588011136e26e40408695104e29c467b82a30ada0adc1a98293070e053c342852d09f613f44de867304b6263c4cd8e9d17960fb41e380ad07de0f1405541618bb20832058c081002201e4058820d0ad62fac2ee8c8d1e3d02c60b087090f790206008896104fe26cc10680b11372145c3de851d03a2020401e81cd03921a242b789b7126e373c78f836904670544724420d802202341068002816315b4008827f136602c44db82bd129a08cc61d898f0c2e2c5c2c98937078e172c42e40b18022000c058803c857b004415586bb04fe13dc1e98347057a263c01e8309136d0af6008827f1366146405887571302000c49b81b3136e1734520427f802213dc1e9856b05c226dc2ec8081057a0c2413f898e861325344dc88cb0d2a209c56a8f7509890b8600880030ad617a437c80f7016330ec28c80b0857b00444db856b0bb208cc61d8695104e29c430b8593078e3a72124c2a7066108362f4808c83a305844e8859a835300444208a3482c3058428b81a882c30584040c7bd0c6a004404086f9017a098c24c8f1e835315bc5a641818bc202320b8c56d0c2e02020a1c07902e605bc0a1843f015505ae06284bc826f01e40a8851118f60a12099c6490c0a08ec74440f7966a03264208f1480ef15b46d3861f109a164c20b860880470a9c34640038006253403b891f1302008c4cd8937034a032405289b30b9a16ec2bb89a50c4600f2064c0351372000c4a680a30046000c4a680c9126e2d0403b891f034a26044cd89b30b7615dc4d28495192903264cd898107e61f3c58e816b026d000e49b898100ee247c01b8003131e02e40d280f68007066c001856d055624dc4c08077123e00dc011899b01921f046cd861707323e9c42683c7084e17341d089b281931e14001856d126e01dc48f82ab0046260430b83991f4e06cc42683e107c628f42d786050a46190c24a89b3191a17342bb4003926e01dc48f8981006e240c44688cb135a2d040df803513720324400876f0f0a2294109834d03aa000c51586531365000e30786110e3e0d1c7198249000503264c08023133624dc03b891f168200d46cd89b9055600dc56787c10e5a10a42438427078e032430681330a5a37e469285610d62047408d88ed0b5e02b406d823d092e277c3664133826615c42ef8643041a1812099c9810046266c5b589b281931cb44c080231336366c0648d25098d03264c08937168201dc48f80370046266c4d687c1172a374c3878acf1b360aac481888d092a03244d98a2b0aee3c7c3fc8c8d146e15d42d28181012a) (ReplayFast.packedGroup 6 0x2f3a037c02700a6230c0148025117638b42e8882d15623874109889f03660f7a035c08b117e01bc013856b0d6a032403588a680df22ec04588bf00ee01bc44b82fb1ace0a8c0a3407780a6230c45585cf0092014c46180fb048901be0298234809301dc44b402780a6230c0128027115e027444d806f112e1a54416882f0f7e2b3c08c80f1015a227c02488a315e622ec05f88aa8093014c461804911961a5441289d30052038a037c0e5013a226c02488cb115e022c45f8029004e20b441287bf13a62c7419c88ab017e22ec2ee85f900dd02fe02988c3004a00ac05f40e580a6370a04ec053118602742ea88aa813b014c461824500a6230c34980491196022c45f8029004a20b455882130366039444f8e1d1bce0272078c025004e2942072c0491196051c07288a3004a20bc56780491196009c0788283041d03c604588bf070a0e1c004840d073a0ba424f84e50a920322072c029104a274c02488cb01c7009c5c140499156038c44d88af00a6230c04588bf005200942ea8bcf1496209c0d98a71094e28041e380491175038e45580e501c622cc04588bf00a6230c32585cf1176060c0ba84571c52287c5078215118d039607888af00a6230c072889f01c622cc04588bf16d2225c2fc869713aa0572078c08b0bc222fa072c8af011622fc02988c3004a00ac45580e5094e1f543df84270b82173c45d856b0396192c022817481cb022c45f83c707ae29d445d40e38986034e02988c3152e0ce205fc5cf1b5501be5c188a280a722ac029806f1166022c45f8025004e00ac05f88cb00221bcc45b86a10a5e225c26480f10fc9014e457805311760f5c03788b3004e00ac25387cf163a13246d4852f01c5014e029889700de022c45f80d306c1038e0e488ca80a701bc45988af011622fc02988bb01ca009401380b902321d1458e8e1280a722bc04588bf004a009c1eb80530172227c07180a11135038e45783d7004a00ac2e9865d084d01be01280270056038c45d88ab0256225c037889b0ba6050445783d701fd050604588bf01a6139c56e406f8256225c04588bf01a600a4012802700de178c1b2889f1aca228c38888ae8257022c45f80d31156038c45d8029004a009c09f84eb1652228c44f81410256226a0a0c5e30d5504ae2e981bf15a1038e0e68141011622fc2ed80111196038c04e40e5814a227a045c08b03b203944598225042e022c2e08d65115e00a401280270d4622ac27585cd112e226c38c866311461c4444f40e18dce1b944808456811700a40128f9f101e1dc409588bb01c2022c7cf812b1176203c3c9880d0f820894146824111550a3617e815c848303944598225042e0094015824081c33e7c09588bb101a1f0407288b3044a085c012802b113e038418188ab04832a846d588ae81c3089444f8f9f025622ec40387fb101e085c07288b30b3a090445182f901c22a840d988af146622aa120c7930052009c16c412b901e1e4c3b880e51166089410b859d005200940138241113e198c44d8213036604ac070cb2905f22a840704241901e1e4c4068acf048222bc0ae8225042e03944598025004e34f452888968483089410b80e51a8e22ca112c225118508d64618077804a009c0d28076844b22ac2e48224842f034c461821701a6230c112c693105a28547cf42178b9222aa069c6f301a5085635888a6839b00d446341478d6a229a0a0c6af116d047e2f4833f023e0c0c0e5814705ba3bea072c141119607343798df101ca076645d85c51155039607288b7004e00ac0e6852f09a21f943c98df103b2226c2e688aa841f358444b41d98e3205720e6c8c302c3009c0158ea682830324072c0e511860044465802b004e14e454b84ce81cb0044069c8cb017f00d404ec6ad118d022e70d889a810f15bc0b5408591621adc4d14067847a052c0a0843500c1019603d807d065617ca031c2f305da0bec39b4047806a2682021c043060e2e62022c597076628b2021c5e30caa15c438585b507de16dc0ea84130086011c0088045122a1abc48e4045808a26640e7895f01ca2d2a023c5b50a060c42022c6af132207d44ab8a610999010e22b8b8a803f115c73240138026034c47f86ad07a5004e00988eb00c6019402280670086011c04383b711c617f40b04013813a23ec00f88d300260c0c18388d7119e022c47f83fd0109022e35681cc8027027447d801f11a6004c2f58aa28027021c04e88fb003e234c473803d11de238c00988f3017e1abc47f401387ae018c032804500ce010c0238087076e171400f808b00262802043c08701a61ab447f40d3813a00d447d4087803e234c04e88fb0bc6021c0458903039a23fc3778225176e1a9446788d705fa021446d8d6511d6034c0ec420d99a21b6a0f0c123097e0f8c1f089e10aa9066e0a2806082c314bc69b411b944a334a04ec09d0d29034e297853907a501de56b811a803f01dc47d806300ca01140338043008e007c1db85cb0d26027604e882e80ef01dc01a88fe810b0214043866711cd01de03b88d700c6019402280670086011c00f83b70402034c7808f8f066a0cf41b488df053e058446d83771206041437986e90dce2e3c3164161853e311c0fc807f05020caa069c7a7013b1c3c7d1408985f20274582407780c6019402280670086011c00f83b704020aac1a38f010f46)) (q (ReplayFast.packedGroup 6 0xd8c42782a903ed00c60188043006e0bd401e811f092a31a40218f14807b010c018803705ea24742f28eab131a13c45828044806f179401b895f0ab6010c07b40378086179401e8037126a0e0c07b403d8086041c07b403784020b3c2f28031006e26c42b5828d030a0a6c24040378402010c4dc8377059e00c42ce80530c6e15b430b8083073100c601b80a50062127c48e894b0ad6179401e808909ce0a4c08182468113010c4dc8105131900f60218031123a00dc052894b02f600f45f0898c807b00dc018849f0bca15ac59684e705260a242058586806300dc0188043137200f4359833880a3190c135403d827e0c7427585e50ad62cb40528041093603e4144866505d60f9201bc043137200dc27586b3134615b430b8353007a061c07c8133001100de48e85e5080a04a401b803d059a2a8a01bc5e512fe00c449a89b10b9a010c4dc803709ce124c58286b5093a25c201bc5e5008605ec018893512fe00dc4c68bd717c21fc44a5829d01120be402840318bca010c2fb891d006204a417e8aa3131a00f40bd8bd717c21fc44a5883901f904a6021829309ce00f43304031808617942fb80a500620a4c27381291082198208fc0430cc104164208d0f0b5d023e02182f4808b2f844a5404392fe04144cc8011039e1bcc047811f008a26ac02189b11e9a3c9c2e286a50bae1f9463a83070f2618dc60f8f2a8087010c08fc08f020a00440e7811f13623d343f08a1503561a746d7864505c106ae08286f312fe24d42e68f271a622e344af411f8c962e2c17382e0811f25fc08289990022073c37985c10bd6177c49a89b11e4e023c63a81df0c6e257c51383090051041632286f300220e0401440b980220e2c11f83cd0c0e113c2944045820a0114052894a808b17a40d5833f123a04142b58217131a02e46b48d9503660cdc02289710ae6152a082c5e903560cfc48e8217131a26c408f894b16da1f643c385d7020a16bc19b8b628357004410b81cf00863d343ee8a7104321bcc34181aa842f00441138999039e17a41c186f30e32257c38a8216844f17a42c74217867a25c2102c4950a2e326c0a48e4b04ca085a0dfcd2f1a4e25ca070c5d1037e2a12051c0470d222682023c047125a028c4a180e1133a06fc01a89a306721bcc3228b230dce1ac42d78ca70c620e2423a895704c2013c2ef877d133e274c16e40a3806a00a44bc80a3133e0ce43798047125a0c4c65382b50a5a115c184831112ad028e01a80a31345011e0238985068a2e4c48a80350bd632b44d18d6512ae26441028227056a14b45f24047862e24541a28e87008e268c18f800301c226741a2897907ae264425387cf163a1ac415a80430a5a083a18bc317008e268a18bc6bb062e250c10c8b34862f02e4070899d0d1e25e464483170fb21e1c1a38b6281c303841a2c31f0de6000a19ec56d0bd2185c2c983e1054e13d219cc04716690ca642688d4863f011c35689a2808f1a3c02340e18d1e038418bc0471345038607086ad00050ad62d782b50dfa1b92188c99103be1734047430987121b9c2418daf0ea606543d640e18c2e15b4184864501c10c2659186170ada1914373865b0c050c0e2e18693105a209450a89d305ae0b540ae80e903ce3eec174c0d3103e190212ac255054d0b9e03f807b03110b863798a27077a11d413042dd83be27fc75483691782000a083c4ed060a041a16cc4dd157d0b3616683e10aa50b363108552857b032c25f42b9892637fa15bc29d0de901c61c4807115d50ab603a84ba820f032c083429b80fe01ec58542978ae2323213fc06d04fd0a4e5af8092851b15ac6a94115871e0452129c45f00c1091e596839d11b20022122c9af129909061258146846b06945648698844b089424a8579087e15d46ee8c3b047a3cbc1338ea08287053c724832d02860d9a119c9b7135a20144d94225829e08945ad8517054e3d6c00882330dee08f4032825f00761254289868d0ae217ec046867c8467053c1128b5b0a2e3d6c00882a71c920e1c0c98495000602ac25880c50d5a024a112c2a7092a065c0ca84ff1bba053c1968e49086e050c030421b80f2054428840f382b2071c17b80f30e55085e24a8284842b32dc07f85a084270df43c5420f8806267a06ac34517d9007e07180848027007c00980d4840f007c009832883b3004c24241cd803e004c2d941c98026007c1cd41c3803e004c18f41a9803e004c7354179803e004c0bc41838026070a026c013003e01320bac013102d0586009801f1d45057600f80131899051e009834e8283007c00985b88257004c00f8ab480af007c00980568233004c10340ff80261622078c01f00261d02072c01f00262712071c013003e1c9a069c01f00261c0a064c01f00261c82036c01f002601b205fc0130e450276009871e8117004c38e408580261c6a03bc013143101be00989c880d711444354053926a257c4d8897f1e4e173411940498d02345c14d402b8c9a0a742df82b903ee087c10d82cc805302142c6402796ca2632012c6ad048d007e02988c315360574013801f00a6230c0b08252803f034c01288cb00a6230c024808b117e009c2748d5f181a007a012c0531186012402988c300d6226c04588bf004a00ac037856b11562f3c014882d03661efc0d483c70bb2165a014c053118600a401285d515f2) (q (ReplayFast.packedGroup 6 0x29c45e588b10086250c14f86bb166a21e411f838b027e2154376899d0aea14b41a48d2d012a35ec5f387390139006602389a10d2a209c53884a7105e1c3c4128b1d154a2f2c027899f0d762cd445884610126264405089571b7a14b42b18b6b029a27ac00a83490031028602389a10d2a20bc387842f104a274c4168a15009e267c02189430d5a0294036881d0c8208a449681410d0e02844ce8617162d028607187c901ca011c4d08695105e1c3c4138aa514e228041a48d2d007e068c0504141809e267c02189431162011c4d0887918d6319c4ce85750b86025410a4093808e268434a882714e2010c4a188b1093e31ac2cf404f808e268402789850d2a209c53884a7078e25e4500899d01131764526404f8ae2010c4a188b10196319a021c04713421a5441289d3105a28544138aa5068e0aac35d8b3511621ab4747860d040602244bc8205042623c4021852d1b7a255c049804f133e32f4152836908f213ba027c5c9014a032403687e9103a151c3208b0c8087080c155804713421a544138aa51d1e18340448979040a0d1c54c825115aa0ac4417870f104a2c744e986bb166a22c435688791aaa35ec10381410086013c0528dbd12ad084e10182ab008e268434a8827154a3a3c306808912f20814417870f104a2c7453886bb166a22c43568a0f1322084c2968d551af6158c2638b6b0832010a109c6bb166a22c45078991071a05dc41289d3105a28543568047134236f465e8957133e02942e4806d0d7a2c32102c04713421a54417870f0d762cd44588461091600242b18a0f0a6e2642101c6bb0c8a2cd20ecc563098e118c10340898d762cd404488b083a7170c0dc81ed18be35ec52f844902e906be0688ee8835702b406886dc8343017c42d80cb07c6066e36783351c0d03de32286f101ee1b9a044c07f047e0e2c58986070c0a2b8c5e2404f8b3a14b422b820f1321010e02389a10d2a209c56a860d15960d1c0248969134a21e44cf8043054a0aa44ab842d009e0224049825106d20dcc05f808b0fb6039440e852d08ae122c4c883f50c7a11ba0c3c0d70c0e0514427416b8aea180423d8479046e035a0b4ce6d122902e61c086e108ae08fc05c83cd14d501160eb8dbd047e115a021c047008a268c4d081690086264429682cf10f205ac4a18be7068e1a54417870f104a2c744138ad5154a15942b18e8f0f3610bc0d1844704a2132c15880851b821cf20b5c16b12d20e241518047134205a40218695104a2c744c8852d09962f9c06d88b9122905ae0b58045808a1bc45544045808a05a663c816902d625a20c2c49f165505ee5fc83e30b320b0c15e41798ad61bfa0b4c6551b79034e0698e08827f08fc2b68854826f3e842914115851604460cb84830011019e11f823d00ce0024218843b0335026e06583dd023d025e07380fe80930c4c0df8313012e14b40244097866e0c4c0b4813712ae0dac0998827104a20c408a809315aa274c3868b7105622a7c5c8839f074a026c1018097022204fa09bc13702d71ac44d14169808e268434a88310d621c344d18b73026e255a08ac969104e1ac44d188310e1a20944e98ad5066e011c4d080490a5a06fc09b8c7912ae267c1b58093014a373c29b839f04fe0e92024c96902d2045435889a30d6a01244d24169808e2684261869512d20cdc413882510622b5435889d30e1a2dc415889a30d6a2e6c4d2804912ae0dac54f8b91073e0e946f182030136025c09fc0ed052a1de43a14115808e268419b895706d621e44c886951052209c412883115aa274c58e870d16e20ac454f83a51b8206bc101809b080605e2024c6f113e2011c4d086f1026e04543718475027e250c72d8e7f053a26145178049133a2f9c48a82f70d8e19ec2e08b4310b904fe08a8369008e26843788969066e1a54418870d074a0a3c30c80fc826f3ae451081148267011c6994129933a00444d6411f81960ab2083c1350a2e041c1538136821b032c0f084b30341041e28b82050d860c82082c3cb0af9040e34a89b481f327c442d825904be0fdc29080f90022040c549864505b22f541e18b4e8207045407ec3e9144103e66618cba81ef0e341c580090ca21864510847b0c0e0c6436540498c521b9c6a885e7009103ae4968011126d02960f3837305a9028604586af10f1024e418870d104a274c1ba80eb074d023e246856103b20e9a044c82715aa0ac4418870d104a274c1cf82d71756027404b8dee8107170c127813d176500c6018860680e7329c3cb8457043901161c486e100e5010e6068456807b05a40d6403794022632007c04301ee00f401b84e70086003c049403d801e00dc047400f808626e40078f3715de0a8c21982250e4a142461d8451109e08f40a88607072200c621e8008801f00c40078934806300dc01880a103a600f2007c031135600dc48e804512be010c4dc800f12961c5c380897080a7034c3e64045859e00f62ef803700860a4c27382f4806f00dc2f58382806f00dc01e80450546047c24a8c8d0ab613b45ba8cf502d501160218ecc807b00dc17f8031053a03444494037806e043449a895f1362077c02189b9006226ac4a58ea907e225fa01bc5df12be1654182894b006213b402182d3126a26ac4dc86b31346125401b89b1042627fa01bc595060a13b402189b901de25c435989a3030e) (ReplayFast.packedGroup 6 0x3924198828b04ce182434381110a25027621f84a1013a144205bcfdf090615d411e8f2f04ce0cbc750828b001501ae0088f15029214140a8857500d501fe00180111e2a027415380b7109e054403f8009047e0aa4541808d04fa1bdc33e40b79e2a05cc0b3832500fe002204ec0111e2a15d421f80cd000602dc4cc84a1087e15d40088f15136a128c296809d044a065c4c680b9065a07ec1e283ef07d90276251809d031102de21f857500223c5406784a30a9a19cc11f83911eda182c01d80b7065d033e21f857500223c54066c14900d7053c03540b9800626d415384a30a5a0fb454683ef02150276008807e810f000c4c68be9136901fe0018b3500f23c544da888900fe11843238353087a033406380871356144c4cc8b59126a14b43488827104a20bc3fd8a71163a1c3c265856301b602e43f589d710ce056c306898d17661bec38381bd013902e600189b50d1215d405580ad095203844c680751295021e78a8b3500fe03341a989ab010e15c405c89b0810f000c59a81811e2a01e421e851308fe0d4c4d580c713ae0fac3068087000626d412a8b33078e054c4d84087966a031c3f58173010e01fc03c843d0a263c545638fa8810f3c5459a808708a200d400480cd03e626c41a989ab01733c9c05c40cd80f219cc55782230aea054205cc003136a26647558397098d021e00181f3136226d403d83870d0a14b433981b4806b08fc1c281ee8037000c4da891d0022073c5f3400f9372124c48f84e9001e25841518d5f182e03ec646847f077e03140558dfd02961572007c9b9123e011c00789ad006a2534048882715aa021c05680cf01c20acc15885bd126e06cc19a86cf0036216a043c9b9123e0ae41fb808681231a5402340879372247c15c885b09d237f409d808707721afa043c9b9123e0ae409d851f001e0f9a01ac00f059e0a7c7368e6306aa06bc06885170a3e216c29084d31f2a2ed4336855f00ca00840aa82e3030d003e00783550121003e02382cf09d2124c4a68695104e2b5401a80ad1be6003a01ac00309d2124c15c813b0a3e14841f082a701ea0674055814b02da04c40978f6104561542007c0ad019e274436784b5010e07c42c94003800616bc01a86b1001d01060208582812707240724003806a003c00180928047008c0fb8e4080a711742278606800700d40018052816f048476b40038022000c08386ad001d02c60b9836681470a8c67a8f6480a7014c00740939082014e3578018809316bc4b74047800626da00dc357047a024a00cc0471342006c4a1804912d2014c4ce80191346187c2b68133104e2b54051833519a60abc0d081b31b4e00e422c8efd19f2333a051c01b128601244b48053133a028c11e80191346187c2b68133104e29c45248dd710b6261426c84a7109a0f1c2f38592814700644d1861f0ada006c4a18133104e2b54304860508fa0b8c01c859303660abc050c335011319a4524405380a625e202cc0d50dae35ea029c053134a00644d1801b128604cc418870d105e1c3c4138a71008e268443c8a01130a032c30c8059078e0f540cd885b0142090c04440a1808e268400d8943009225a400c89a30266209c5388a01130a032c09a861900b20f1c0cd885b047a1b142e78bb31d4a06cc4968093853209a202cc053008e006443c89a10036250c09988270ff629c441687bf134a28044c285cf10621c34417870f0b0215f40e08089091a30dc02c8563084624544c883ef09d2149a044c1750c2a03540d1881506f60de45e9806c80a700644d1801b1286012407b89688037006c00c89a3009f1bc4531401b809e011c4d0801b130a00644d18879134a06fc14f8355038a1a54413882f10622f2c538870f0e1a129c1e38053019a022477481cb122a26740d280b717ce28046968569074e0ea429e824b013902264d280cd12ae00644d18619037e011c4d0892d1b9e267c15485f301123e52029c0471342006c4c28019134606fc4d2804f06aa0a7c1638695104e29c425388310e1a20bc3878bcb1a5e0aac43c82f7122a069405b8be70ad21b5c2228e0504820e9a027c0ad008e268400d8bcb1309006e02389a10196013c00d80d1096224545f386950a5a20bc56781ab01b6137c02981f4803700644d1804f10b6090c28f89e10246267429080cb008e268443c8093037e07143368bb5047a16f40d981c7031e0554291892d08a215c471685d1188a267c413882d104a20bc22087fb1562285458e870f02d615fc00d89911a4a0762049c0191cb6268a029c29d0161013e00c89a3009e2bfc72d81be809f006430c89a2808712fc0f083e30b223eba00cc6bb166a1914027899f1162010c4a1829f0d762cd402389a1003205dc507838d13221f6c34a852d171e20944178be717f2274c58e870f122a110c5b584c70ac60d2c1ff8957091e029402940199162010c4a186bb166a011c4d08019130a024c478838b0dda14b40c48be7017205a2049c8b10086250c14f8cf500ea032c63586bb166a01fc049852d08ae264402389a1009e267c4ce85c30146209458e820e813b022c651409388c2011c4d0804f133e010c4a188b118d626742e180a3104a274c14f86bb166a1ab443c8dbd1c2e255c1b482d70606036c4c884e5015611e418d8327030d006604980190011024e02389a10d2a20bc3878827154a)))) (q (q (ReplayFast.packedGroup 6 0x1ccc27c403b8c0a019c3014035805e06440c4800300160064357802f0a5a00944d58015136a2cd423d82a51362103c5d0402f8006002c00c86af004a26ac00a89b500522cd46de895f006a15c437689b106d20e2c1c685c300121a4c41289d3163a0114193860708f200bc01d8998808b000c00580190d5e2cd40148dbd12be00d43768369136a00944d585711362170c349882513a60b5c06d882714e20e2c1c680090aea1a243438015015602b402280cd066208f430080551e560314254840880ab02b435784e509be11cc254898d098212c42598252808b000c056800b00321abc01a89b50aea01d45e58408806b002c59a80350dd900ee00c86af11120b5416b81e503ce03a404b8424806b000c00580150c0600a4302823f166a0e340048431087604dc00c86af1b7a257c4da847908c20c8c1b48067085a00944d58889005e26640188827104a274c16a82d71406075406d80e9123a044c06089b1015602940ae81e5012e032c1d883d1081100c600180190d5e040a017c49f0061009600180150016006435789b500522cd42b686050c0608fc0128dbd12be00bc24f8a0f0dda00241b484790063033c272402f8006002c00a856d0c0600a400c86af005e0ed415383c7136a2aec0658a8d081100be001800b002a15b430180290c0a08fc59a802f071a002423c846106460da400c86af133200946de895f085a26d444485930b822aec73880cb136210243488827104a274c0ae897f1e4e3012017c00b166a1bb4012c00b005200542b686050c0611ec1718025053e16642c985e710990096001800b166a00a400a856d0c0a08fc22b860308f606241c682e304b614b400c86af00ce26d41968335004a252c5fc8599089e072c16182bf02f62f9c6df891c804b000c00c86af136a284454c40158c2e000c30d884f0016006435789ab0c1a26d40148b35002a0b3c15183891b7a1b9c338802f136200c401a862b00362e8417d882505da2c7406d80248063000c15189b505e22fe457581d7008a058c11f82c703f20bdc038402f8006002c59a80291b7a0a8c16780190d5e26d42b888d90e262c6c178812717f22e3a00ac0030016006435789b5166a257c00a8571005e24d472685e104122ccc1f78a9503aa002c00c86af166a274c58e82d5084a0da44cc8e59197900be001800b00321abc014861b135618344da82010ba238b41788471104e0a7c5fc85f50ff610240d3857c802b002c00c86af12be26ac4d880150006002c00c86af136a170c577869306e60dd44128b1d005e31c4402846b05d100be0058029166a0da400c86af03aa0b440178025941a266200ac0030016006435789b51362170c4af884f02b618344448029166a00543498dcd104e20b4412883103ce07943fd8a1513a62c74386857f0afa0b5c09e80db004a0e2c1c6800908c200c44cc80e901ce024a018c15b1112127c20382a7012a051405581a909822632012c00b00522cd4012802f80e61bb433a8cc908ad009600c86af1332073c4f588891332291c03b40158006002c00c86af12be26d40ea8dcc8017004478a800b02a2004478a800b029201ac42783208017004478a80150016128c21f80b68017004400a809d0d5a011c250843f0a2202044d682db1e2a002c14f8697104e25344468c3b0256263a005c00b0022005404e86ad008e128421f8511010226b416d84a30a5a15d478a8333065a08fc0fd803b0ce60f14301899b07de18dc3218c751365002e0088015013a1ab402384a1087e144404089ad05b6128c2ba8f15022a065c3058867047e263c005865f10b900560088f15054e021c012832d066208f403c8285005e005403f402f80f2065c0c985131f9e02aa00ac0111e2a0a9c0128331047a01e41428c3b065a162c35680470102263c4d682db0d222174413882f07ae0f645388aa50e1e12a41a480ad0156064c0048461087a3cd400a40258006021c0088f15004a2fe421b821b007611541f586f70ae21baa012c0111e2a021c0178ae3054e00c422d80c7004a0e440048197032a050a012c003018e116c03c80110d5a25340238335054e13dc012805500c205bc05580db032a002411f833306d20b5c3c5879315aa20c41578eff03660b6c0b8812880ab000c01280c700f20044356894d008e0a9c27b823d1c92097c13182670c0a0da464f80550ae215b404689b3135a373c16d80eb1f1a08bc11880ad061a0494055403180f2004401786ad1e2a021c0238335054e02c401d8081017208f472489ad015a181c1b482db015610f434980db1d06209400489d307220b5c012402f800600444da80871e2a0a9c0178bf9086e2dfc10d898d00f2144c03f8bcb032a1502017c08700223c5415380e1072201e401780ab02de14ac34d8319070e00c2017c0111e2a021c1c8802f001201fc06340e1810e004478a82a705a6257c0668003136a004478a82a700f202ac067c0db0f110336001894b136a0cd4056816f0a5636ec34d83190c0a15c42b6866f1361021e0088f15054e021c21b843d0bf617fc2f88333066224043948115066a2fe4004822500f2143405580ad01721ab44a58d95131902e60088047010225344d682db1b75021e04380790a25021e00180111e2a0a9c05c848300f2086c61d8115066608fc33982bb04b602ac05680870d5a2f2c4c740b9847a) (q (ReplayFast.packedGroup 6 0x36407084e91bb6363c01b401d8062009400e86b3004b0274018800d0c321b3c639803506be096401584bf096e042c0128081018900c603d809d10b600c4023898113361a544128b1d08ca1d244d9407b8c321b3c669835900d601ec03ec6b3008d01ee0358695104a2c7403e89811336050423289b30c860a5c177807b0cd6363c06284be80fb1acc035407b8aea10d4301406b80fe0064021c0cf0172114201ac16f02ca12fc6c780188057363c68d8608803701cc6cb80e0801b396c00689e10a3e006c736835b06aa00ac312851f00e601fc070801905ce06442288d9e803700d40068043003601aa03ac48b0a62159a00dc493053a0d741aa8cf500ea1a347b2801b015501ae01a8043053a00344f0835b06aa124c317851f00fe33d40708f650126044c09d8f031ebd010e00689e10a3e009404d40359cb600341aa83c913c2147c0218335027a00d435989ad123e016c11a4035801a278431283550792147c021835d066a04f4039807f021602a407084bf0976114c0128113006a36d42e0869510621c3403586b514d901ae11a891e802b0da40db83c8801b396c643885b0a3e148404e800d01a20adc00a802b8d66007635b8972802b0a7c68f823d00d6019401080f701ea04ea006cc8710b6032c290809d003a003400a829d05960e4c67a82571eca02ac015801b822203ac272807d003500ae14e806500c605ac09d4015990e007400685210246216c04e813d023a050c1e4864d028a01ec0bb80150d2a2094417883113a62b3c387870d0d6621644c089ad123e25844d989730b9e290c61b80a50a62023c07240158c9a190c205802a801b216c31381230196147c01284bd002a346c6c7800d1e5e38ac789401d819601d42ba8c8f190e007403a83ad096202b4091809d027a03fc34a882f0e1e01bc359817c803b01d4065809d027a0504006829d13e61a54412882f163a1c3c2bd86b3130211944d9400d813a039c42d8521028a06b4091801d02120e540068198828b15d4228886b17aa10ec11d8008823b048c28f814510b503fe07f840b00e901be34a882f159e216438785330a6a14c420a89ad123e25844d981a5186e045c08e80dd083a01bc638414382860b2a0a2c29f1e0a050e0e38034828314bc299899a827f012435a8046827b396c0238619027a00c6359809c803b3444362885b053e3f24018801d006904f657f810d8d6a0122021c61f00860d544f0826d021a026a09dc451188904e6030885b097605bc36740a9803203840c880a8819f04d40674137831e013a09ac0810aea180a099c6890aea033c1984131996e168c2d081e7038504ae2b88657025504b60968602825f180c573812d80fe0182095c08d0c0504a603f80e0817b02f400c4127819e0362092c18d05e503e6378827301f230f2090c56f07c2164a08fc56b0bba337208ac4931aad044e0498087001104460c880ea821703847a38018820f0e9c00fc1a3033e007a081c1fd050e0a0a07fc4930801010e065804281fb13dc292400d89ee003207bc4f702a903d627b844081d713dc0ab40e789ee155a00cc51100310386285801881b3143400c40cf82a20062066c4fd0031031e28e80188183141400c40bd8292006205cc14f003102de28380188163140400c409d8a2e006204bc51b0031024e2a68018811b10f400c40878a920062040c43f003101fe21b801880f301e400c407789360062039c495003100ae344802a809b01346ca40438246010a038c5c31765005e00b818280d7017c5da40678ada02f2031c2a3065500a6545802880b70b6c0234033802200ca02ac83b0051013e2878018808b144c00c403b9eca0bca001c003046500de001805a806b000c1874033800600ca018c0030be900be00184d68053000c442402780060c2a012c00309e5006e2b885ee802b032c03a811f1e1612f2008c00b0c322ebc3788b15009e186407b8645002205cc1af825f04b203f45ea8575169e3112005c00b166a1914001800b00321abc4da8015004a26ac01385750c060eec00d85c10b8623344d8401b8006002c00c86af136a1a444138ad5005e002c59a8029002a009c2ba8605047e115c301847b031210d41dd80190d5e00944d5801b136216d40898031171e0cd45fc894b0bc20364157403185462ada00dc02f002a002c59a8029004e15d4302823f08ae14b400c86af1332209458e84cb084a274c4168a15104e180c23d8189071a05dc12d83c104720eb401289ab11121674523801b12be039c03b85a30d1a0a7c4a5827701fe06e40d8401b8546018c00d4027800600d4017852d001600643578025135600544da8029166a0a9c7688457133200c4152860313621a1c2e18ba1104a2c74265802701b6257c055838915d60bb4160852a804f000c00c86af133226d401482a709962f2406d891d015602b406280268063002c59a8029002a00bc01a82a7007600643578ed108ae266429680251356180423d84410312096c1c6818b171e00c4413882514e22c747a68003136a006421283ef054e3b442da8113006e257c176858515c60bdc49a8d0b123900de1678bc903ee247410f822112fe04b406280368063002c018403b9da20ccc303838d059100d6001802f0a5a002c00c86af004a26ac00a89b500522cd409c803b0ae226c42e1803508ae08fc303842d0d22) (ReplayFast.packedGroup 6 0x29c00c403b9f5e01fc02f829d026a367c01d82e6807b2e84417870f1af63ec40194037853a18647d7801d00fe1144092804e8067031c04b8fb7008100b614e83690db236e4402807703aa1a3401b82f280430004004802d006600f435a869510621c3441386bb12d624ec43485c3010603543838020807b00cc016800100121aec34a86b50079010607180550b861c1c042403d90621c34417870f104a299c4168a15055625ac43485c301061c1c01e8f7b0db635ec31c8147020d00f614e852d0da636e42d0807707de1a3427280378aea3d92019c00100123dac018c6190c8604d40ac807913e500be30c86430ae2076c30180b7016200767d7805d00621a1c00e402d800200240038340804b1864321857103e6180c077807f03b602c47d740098c32010c004801f812e01e4035400987220a8c669832d066201e41c3823d0012018404680c70179003e01880d9001b031c0304001800e1aec000888d131e26b44b08695104e20944188a7113a61c3400689b3001e0f244b9808304f6364c0f2801700260cdc02640139a5a004a00bc1a306760e9a009c01702ea01c2007c695104e2b5453887fb00b6223435d8313007a25347c28c5f0d721c1c05f400d8066003c0068f1e8003001c00f804100020f241a0869510621c3441289d3004a1ad44a7896b127625b416a85c30106079400940018082001c00f8695105e1c3c4138ad514e21fec01286bb00021b5436b802d06f20ddc116895312b23e1462f820b0b862014045817503da006e3af802e8003010400f869510621c344138a71004a1aec01b80010036256449c85c31a5a020c7c2802182ea073200dc61900861a54418870d104a2c744e98a67003627fc16b80a501b6008436d8637026a0a9c03c8be90155008629e853f019201b43a1877b0042069403240018d2a20c43868825163a274c533882715aa29c401289a712b6251c696801b05aa0b5c7c2839f011605d439f875f10323a945b3806f0db60a84034800103d501be29f80659c022f2a01bc61900860104003801f0d2a20c4386882f0e1e209458e89d314ce00944c38953131202644ff8083014a00dc2b2820d0db6067c0d284c70c6e18e40788135012900de418870d0a5a14f429c853f006e03244c185430e8601dc076804501020252020c0070d2a209c538800d06821ad42d8896a801b186432185710c0601fc09a8043055204bc1538cd3065a2b1c063800c803f00f41e48007001e0d0415586bb0d6a253c4b5886912da1a546e785c3104a20bc4188dcd14ce1c3c38681e70e0e020c01b86db1af618e400f8040806f14f429f8036807b1864021835515fe035c06380971f41003e30c86430ae204ac74581350c0a01fc32689e11f5e031c06680c1001e04bc12b823b072a0b2c00480c31ede00f40cc401b8a72006c36d83ed1aee09dc10680d28003000407640598346057c01f83ab074e1f2413780e2806b01dc01a8103022501060a380bf1ca100a62e18028806f01b400f877b004100d60fe80fb03aa2c3c2724031812e04a2017cea503d100a65328ad514e21fec29e87071402016462f808b02ea1ecc18a8c50804f187c3028603109a3bf401c402580522182011ca2f018e025c4f088c880430ea468983a6803b16f4007805f1f5d006e2a280e917b1003e2de812c801b01e40934007803603e40038047021a001c0188046800f004400780210036001c006801d0d6626044b98f1f1366179c569882715aa04045b8401d801e008400d800d0d2a209c00e8ad512e63c7c5b885e7020100760068007001e0274039801b0c521b3c00e8c730d92209441889d30e1a3dac01180930226021c35a84510efe12442b68605026a09e411d82810cfe04e42f384e9005e249421583c913fd008e03980d901c205947f1401d8d2a209458e802307b5003e00e8021000e006c35d802709261a544168825105e28544e98acf0e1e00c444689811366003c2e481a500ea15b46468961014a00d4012806d0d7a04c201ac0af01ba045a018c6b30039009e34a8825163a00c4359802680631acc4d94027930211944cd4021804200341224021801a1a9c00ec0730039001e00d8de70366001c01080270b5a00ae35989728043006c2ec86290242379c172800d02f2334c15386cf10b6047c12e8257079e0ca40328ca9004219e2003c01b0c52193c172800d129a001c35980278bb218a40908de705ca15ac04e80730d9e16ac13181650272074432180d909aa05fc0dd4007803600340bc8cd30d9e216c29084af096a047c00380270081006e008801a804b0dd475640238d6a36e200ec09d0c321b3c0358cd28037032c006801d004600944b98091105e1c3c35b809d0056006c0ff891e804b1acc012402b813a0ae408a8d8f02150096011810d001a008c00e809d0036024c12284510c3204d436787590335008e00e800d0d760094018894d008e003c4d689810d2a06942e7882d105e285438780750c32008c14b80a313662f9c296853509ca0fbc2d0827505d1008e0238981034a1a54417870f00ea20944e9882715aa26b44468961178e008c4d980a50a86159434a88270ff6043c29a80e50eba022c30a80b5005601ba011c6430ae200cc154802280631acc012402b88720412012c01d001a027400d80930226027411f813b0c3201fc66c401b8036))) (q (ReplayFast.packedGroup 5 0xf640ba8bb28007000403e80010056000430c800706aa2bfc14f8003000a263c5f38bcb123e02b40e28ee91f2a0cc42af816700a603f2002c6b30001000e14f83550002001c35d8003111a263c4d681410a6214d402d869510ba2f2c62c8185105e20c41ec80ad13661c3c38681c5058e01640d9807102ea020c1268015034a3e54180891e800714cc000c0070002000c0048005001a03bc0078048801b0024006400f8002000c004800f00261a544128b1d12e636e40188f50802701dc55d400f801215b430c8159026a020432486091c560b7c0448da68007000c09f80070002000c002800f001a03ba007c3c9000e25cc4a78695104a274c75481d500a225b46e78925001b179c77a40058ada1864002806719f201fc77e8faf1a060032000c001008e003c004810c801f0004023810d0007186400f86190086334c03c8003001e2b1c11f81331201003e669832f047a003436740038c32010c669800f008a08f404082488003000400480070d76006c446898f135a25cc02d8691104e1fec5388ad5000625345e38d79066e0ac405981611a5a05d2001c01b000e263c4d6805b0d2220bc387882d142a00040048973004a26cc009836906de0db40108d7b000600f4019856308ce1682001c6191f5e005c03f80230c6e19242288003022606440ea8018804718647d7807f00be002401d8d9f05023112010c00912e60db41b789ad00b61a44417870f105a285441387fb13661aec2968017018e025c0308243003a1684234811901c600cc3ae87c90096068c30a86fb007d007623682e8802f186400e80290c6e07540014013853a008c4c789ad00b61a44418870d105e1c3c4138a710ff626cc0048973002e020c00980210d8a2f5c48f82f714260b1a010c9ad111a186435d8faf088605d406f8c50802726b402d869110621c344d98083001225cc00b82ab105a28544138a71111a186435d852d0042000c2d081d507de11a401480c7012e0184016803303ba078c009402d8a5a05dc29d8145133601dc6b640298c323ebc01b801d00fe04dc22840218a5a0a74011805b0d2220c438689b30c6e04d400e80c7012e1b14030802104e20ea40d2891f05ee03cc162402188da1a444168a15111a0104320853b1032266c04580350a86247a00dc00100120b3c00386bb00420dc47a2837910d22594016893b0d2a00c4413882f106225b43fd8a7115aa1c3c38685c31f0a00a436a8707178e2014045817503a6006a014c5390db200a2016c00906e225941b88009005e25b45d0882d142a170c1bd837906d2186401686d5100a16840ea803d1f5e00dc03f803b0c92114408981910033) (q (ReplayFast.packedGroup 3 0x179c4268f1f08ee009c04f86690236018a004c00100fa00040038005131e000c14e86190d2a209c4128a71163a129c1e380090c9e26cc4c084650d16266a004c007000a0032001c00100fa0024001856d000e00144c7894d0d2a209c5388ad5094e0f1c01c8a4d0366179c15780a1004d0026000807d000621d40008619000e00144c78961126e1a54413882d105e29c45588a150e1e129c25683c70072193c52681b3136617040ef89811496084420d84210522169c00e85628007000400386bb00121adc001400d931e26b462c8980801301f4359888d131e26b44a680911796016c41380bb0166013442e80570686) (ReplayFast.packedGroup 1 0x58011000201f400480030c32001c34a882714e200144c784a7078e00342b685930072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h58 h59 h61 h64 h81 h100 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,Z1768,(R u117 Z2745 117)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3927,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u71 Z2003 71),(R u120 Z2909 120)⟩,⟨⟨Z516,Z4012,Z516,Z516⟩,Z1415,Z2307,Z3321⟩,⟨⟨(R u7 Z704 7),(R Z4112 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1553,(R (R Z2565 u49 49) u58 58),Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3830,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z987,Z1812,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z402 65),Z3948,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),(R u121 Z2107 121),Z3098⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,Z1462,Z2374,Z3376⟩,⟨⟨(R u32 Z751 32),Z4137,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1595 32),(R (R Z2615 u49 49) u59 59),Z3615⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3879,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1051 u69 69) u81 81),(R Z1900 u69 69),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z448,Z3968,Z448,Z448⟩,Z1307,(R Z2169 u122 122),Z3198⟩,⟨⟨Z609,Z4053,Z609,Z609⟩,Z1488,Z2394,Z3425⟩,⟨Z863,(R u65 Z1684 65),Z2647,Z3658⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1099 70),Z1958,Z2850⟩,⟨⟨Z480,Z3988,Z480,Z480⟩,Z1351,(R Z2220 u123 123),Z3247⟩,⟨⟨(R u70 Z661 70),Z4076,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1529 u96 96),(R u48 Z2444 48),Z3501⟩,⟨Z909,Z1727,(R u120 Z2680 120),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1784,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3935,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u48 Z2013 48),(R u121 Z2943 121)⟩,⟨⟨Z524,Z4016,Z524,Z524⟩,(R Z1422 u96 96),Z2317,Z3335⟩,⟨⟨(R u71 Z720 71),Z4117,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1573,Z2573,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z995,(R Z1824 u44 44),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z411 65),Z3952,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1263 u81 81),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z569,Z4037,Z569,Z569⟩,Z1471,(R Z2379 u112 112),Z3384⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4150,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2620 u49 49) u59 59),Z3619⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3885,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),(R u6 Z1924 6),(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨Z454,Z3976,Z454,Z454⟩,(R Z1319 u122 122),(R (R Z2192 u41 41) u44 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,(R u32 Z1496 32),Z2419,Z3434⟩,⟨Z884,Z1695,Z2655,Z3689⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3911,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,(R u7 Z1976 7),(R u120 Z2890 120)⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,Z1365,Z2253,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4081,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3509⟩,⟨Z919,(R Z1743 u100 100),Z2688,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3799,Z35,Z35⟩,(R Z973 u28 28),(R Z1795 u100 100),Z2771⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3940,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1168 32),(R (R Z2059 u100 100) u112 112),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z528,Z4021,Z528,Z528⟩,(R Z1427 u96 96),(R Z2327 u125 125),Z3351⟩,⟨⟨(R u71 Z727 71),Z4123,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1579,Z2586,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,(R u117 Z1881 117),(R u120 Z2794 120)⟩,⟨⟨Z428,Z3958,Z428,Z428⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2156,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,(R Z1479 u125 125),(R u48 Z2384 48),Z3390⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4156,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R (R Z1661 u41 41) u49 49),Z2632,Z3633⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3898,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1076 6),(R u70 Z1941 70),(R u120 Z2840 120)⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,Z1339,(R (R Z2196 u41 41) u59 59),Z3211⟩,⟨⟨Z625,(R Z4065 u100 100),Z625,Z625⟩,Z1512,Z2424,Z3443⟩,⟨(R Z894 u81 81),Z1701,Z2662,Z3708⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3917,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),(R u71 Z1988 71),(R u120 Z2896 120)⟩,⟨⟨Z501,Z3998,Z501,Z501⟩,(R Z1373 u123 123),(R (R Z2271 u100 100) u112 112),(R u120 Z3292 120)⟩,⟨⟨(R u70 Z677 70),Z4088,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1538 32),(R u121 (R u117 Z2525 117) 121),Z3515⟩,⟨Z931,Z1748,(R u117 Z2729 117),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3820,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z978,Z1800,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u1 Z379 1),Z3944,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u120 Z1202 120),(R u121 Z2100 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4026,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1456,Z2362,Z3357⟩,⟨⟨Z735,Z4130,Z735,Z735⟩,(R Z1584 u96 96),(R Z2592 u122 122),Z3609⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,Z1004,Z1889,Z2823⟩,⟨⟨Z437,Z3962,Z437,Z437⟩,Z1297,Z2165,(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨Z580,Z4048,Z580,Z580⟩,(R u32 Z1483 32),(R u48 Z2388 48),Z3415⟩,⟨⟨Z854,Z4167,Z854,Z854⟩,(R u65 Z1676 65),Z2643,Z3652⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3903,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1091 70),(R u70 Z1949 70),(R u117 Z2845 117)⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2211,Z3231⟩,⟨⟨(R Z631 u69 69),Z4070,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1517,(R Z2430 u112 112),Z3491⟩,⟨Z902,Z1710,(R u120 Z2674 120),Z3715⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3921,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R u71 Z1997 71),(R u120 Z2903 120)⟩,⟨⟨Z507,Z4004,Z507,Z507⟩,Z1405,(R (R Z2298 u41 41) u46 46),Z3317⟩,⟨⟨(R u7 Z691 7),(R Z4104 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1543 32),Z2554,Z3548⟩,⟨(R Z947 u81 81),Z1754,(R u117 Z2736 117),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,Z1769,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z315,Z3928,Z315,Z315⟩,(R u71 Z1150 71),(R u71 Z2004 71),(R u120 Z2910 120)⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,Z1416,Z2309,Z3328⟩,⟨⟨(R u7 Z706 7),Z4113,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1560,(R Z2567 u58 58),Z3568⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,Z990,(R Z1820 u44 44),(R u117 Z2786 117)⟩,⟨⟨(R u65 Z405 65),Z3949,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),(R u121 Z2109 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z560,Z4033,Z560,Z560⟩,Z1465,(R Z2376 u112 112),Z3378⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4138,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1601 32),(R (R Z2616 u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3880,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,Z1905,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨Z450,Z3973,Z450,Z450⟩,Z1312,Z2170,Z3199⟩,⟨⟨Z610,Z4054,Z610,Z610⟩,(R u32 Z1492 32),Z2399,Z3427⟩,⟨Z866,(R u65 Z1685 65),Z2649,Z3660⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3908,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R u7 Z1965 7),(R u120 Z2886 120)⟩,⟨⟨Z481,(R Z3991 u100 100),Z481,Z481⟩,Z1353,(R Z2221 u123 123),Z3257⟩,⟨⟨(R u70 Z664 70),(R Z4078 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1530 u96 96),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3505⟩,⟨Z911,Z1736,Z2682,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,Z958,Z1786,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3936,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u48 Z2016 48),(R u121 Z2944 121)⟩,⟨⟨Z525,Z4017,Z525,Z525⟩,(R Z1423 u96 96),(R Z2323 u125 125),Z3337⟩,⟨⟨(R u71 Z721 71),Z4120,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1575,Z2577,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R Z1825 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z417,(R Z3955 u100 100),Z417,Z417⟩,Z1269,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3104 u122 122)⟩,⟨⟨Z572,Z4038,Z572,Z572⟩,(R Z1476 u125 125),(R Z2381 u112 112),Z3385⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4151,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2623,Z3620⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3886,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),(R u70 Z1935 70),(R u120 Z2837 120)⟩,⟨⟨Z457,Z3977,Z457,Z457⟩,(R Z1320 u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,(R u32 Z1497 32),Z2420,Z3436⟩,⟨Z886,Z1696,Z2656,Z3690⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3912,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u7 Z1977 7),(R u120 Z2891 120)⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R Z1370 u123 123),Z2259,(R Z3262 u123 123)⟩,⟨⟨(R u70 Z673 70),Z4083,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1535 32),(R u121 Z2516 121),Z3510⟩,⟨Z921,Z1744,(R u120 Z2691 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3811,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z975 u28 28),(R Z1796 u100 100),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),(R u121 Z2093 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z529,Z4022,Z529,Z529⟩,Z1428,(R Z2328 u125 125),Z3352⟩,⟨⟨(R u71 Z729 71),Z4125,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1581 u96 96),(R Z2588 u122 122),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,Z1883,Z2796⟩,⟨⟨Z431,Z3959,Z431,Z431⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2158,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,(R Z1480 u125 125),(R u48 Z2385 48),Z3410⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,(R u65 Z1670 65),Z2639,Z3644⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1077 6),(R u70 Z1944 70),(R u120 Z2841 120)⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,(R (R Z1343 u25 25) u28 28),Z2198,(R u61 Z3225 61)⟩,⟨⟨(R Z627 u69 69),Z4066,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2425,Z3446⟩,⟨(R Z896 u81 81),Z1704,Z2663,Z3710⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3918,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),(R u71 Z1991 71),(R u120 Z2897 120)⟩,⟨⟨Z503,Z4001,Z503,Z503⟩,(R Z1374 u123 123),(R (R Z2274 u100 100) u112 112),(R u120 Z3295 120)⟩,⟨⟨(R u70 Z679 70),Z4089,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1539 32),(R u121 Z2528 121),Z3545⟩,⟨Z933,Z1749,(R u117 Z2730 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z981,Z1803,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3945,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1210 u96 96),(R u121 Z2102 121),Z3095⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4029,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1457,Z2363,Z3372⟩,⟨⟨Z739,Z4131,Z739,Z739⟩,(R Z1585 u96 96),(R Z2593 u122 122),Z3610⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,(R u117 Z1034 117),(R u117 Z1890 117),Z2824⟩,⟨⟨Z440,Z3965,Z440,Z440⟩,Z1298,(R Z2166 u122 122),Z3158⟩,⟨⟨(R Z602 u5 5),Z4049,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1484 32),(R u48 Z2389 48),Z3417⟩,⟨Z856,(R u65 Z1679 65),(R Z2644 u123 123),Z3653⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3904,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R u70 Z1950 70),(R u117 Z2846 117)⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,(R (R Z1347 u28 28) u59 59),Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,Z1525,(R Z2431 u112 112),Z3495⟩,⟨Z903,Z1716,Z2675,Z3716⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u71 Z1999 71),(R u120 Z2906 120)⟩,⟨⟨Z510,Z4009,Z510,Z510⟩,Z1409,Z2303,Z3318⟩,⟨⟨(R u7 Z694 7),(R Z4106 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1544 32),Z2560,Z3550⟩,⟨(R Z948 u81 81),Z1757,(R u117 Z2738 117),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z1772,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3933,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),Z2005,(R u120 Z2911 120)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,Z1417,Z2311,Z3331⟩,⟨⟨(R u71 Z714 71),Z4114,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1571,Z2568,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z992,(R Z1821 u44 44),(R u117 Z2787 117)⟩,⟨⟨(R u65 Z408 65),Z3950,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),Z2117,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z561,Z4034,Z561,Z561⟩,Z1466,(R Z2377 u112 112),Z3380⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4139,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2618 u49 49) u59 59),Z3617⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3881,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),(R u6 Z1918 6),(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,(R Z1317 u122 122),Z2188,Z3200⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,(R u32 Z1493 32),Z2401,Z3432⟩,⟨Z868,Z1687,Z2650,Z3670⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3909,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1102 70),(R u7 Z1967 7),(R u120 Z2887 120)⟩,⟨⟨Z484,(R Z3992 u100 100),Z484,Z484⟩,Z1354,(R Z2222 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4079,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1531 u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3506⟩,⟨Z913,(R Z1741 u100 100),(R u120 Z2684 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,Z1789,Z2753⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3937,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,(R u48 Z2022 48),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z526,Z4018,Z526,Z526⟩,(R Z1424 u96 96),(R Z2325 u125 125),Z3339⟩,⟨⟨(R u71 Z723 71),Z4121,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1576,Z2579,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,Z1852,(R u120 Z2792 120)⟩,⟨⟨Z421,(R Z3956 u100 100),Z421,Z421⟩,Z1286,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,(R Z1477 u125 125),Z2382,Z3386⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4152,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1640,Z2624,Z3623⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3896,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1073 6),(R u70 Z1938 70),(R u120 Z2838 120)⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,(R Z1321 u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z619,Z4062,Z619,Z619⟩,Z1500,Z2421,Z3437⟩,⟨Z889,Z1698,Z2657,Z3696⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3915 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),(R u7 Z1978 7),(R u120 Z2892 120)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R Z1371 u123 123),Z2265,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4084,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1536 32),(R u121 (R u117 Z2519 117) 121),Z3512⟩,⟨Z923,(R Z1745 u100 100),(R Z2697 u100 100),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3816,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z976 u28 28),(R Z1797 u100 100),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z368,Z3942,Z368,Z368⟩,(R Z1186 u56 56),(R u121 Z2096 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z532,Z4023,Z532,Z532⟩,(R Z1449 u25 25),Z2360,Z3353⟩,⟨⟨(R u71 Z730 71),Z4126,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1582 u96 96),(R Z2589 u122 122),Z3591⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1002,(R u117 Z1884 117),Z2797⟩,⟨⟨Z433,Z3960,Z433,Z433⟩,(R (R Z1295 u28 28) u58 58),Z2161,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z578,Z4046,Z578,Z578⟩,Z1481,(R u48 Z2386 48),Z3412⟩,⟨⟨Z847,Z4165,Z847,Z847⟩,(R u65 Z1673 65),(R Z2641 u123 123),Z3645⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),(R u70 Z1946 70),(R u117 Z2843 117)⟩,⟨⟨Z468,Z3982,Z468,Z468⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2201,(R u61 Z3226 61)⟩,⟨⟨(R Z628 u69 69),Z4067,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1514,Z2427,Z3479⟩,⟨Z898,Z1705,Z2667,Z3712⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3919,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u71 Z1993 71),(R u120 Z2900 120)⟩,⟨⟨Z504,Z4002,Z504,Z504⟩,Z1403,(R (R Z2275 u100 100) u112 112),(R u120 Z3301 120)⟩,⟨⟨Z682,(R Z4102 u100 100),Z682,Z682⟩,(R u32 Z1540 32),(R u121 (R u117 Z2531 117) 121),Z3546⟩,⟨Z942,Z1751,(R u117 Z2732 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3824,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z982,Z1806,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u65 Z396 65),Z3946,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1246 121),(R u121 Z2104 121),Z3096⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4030,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1459,Z2365,Z3373⟩,⟨⟨(R u48 Z746 48),Z4133,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1589 32),Z2594,Z3613⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,(R u117 Z1039 117),(R u117 Z1892 117),(R (R Z2828 u53 53) u56 56)⟩,⟨⟨Z442,Z3966,Z442,Z442⟩,Z1303,(R Z2167 u122 122),(R u61 Z3167 61)⟩,⟨⟨(R Z604 u5 5),(R Z4051 u100 100),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1485 32),(R u48 Z2390 48),Z3422⟩,⟨Z858,(R u65 Z1681 65),(R Z2645 u123 123),Z3654⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3905,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u70 Z1951 70),(R u117 Z2847 117)⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,Z1349,(R Z2217 u123 123),Z3245⟩,⟨⟨(R u6 Z644 6),Z4074,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1526,(R Z2432 u112 112),Z3498⟩,⟨Z905,Z1724,Z2677,Z3718⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3925,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u71 Z2000 71),(R u120 Z2907 120)⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,Z1410,Z2304,Z3319⟩,⟨⟨(R u7 Z697 7),(R Z4107 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1547,(R (R Z2562 u49 49) u58 58),Z3563⟩,⟨Z949,Z1760,(R u117 Z2739 117),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z955,Z1783,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3934,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1421,Z2313,Z3333⟩,⟨⟨(R u71 Z717 71),Z4116,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1572,Z2570,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z993,(R Z1823 u44 44),(R u117 Z2788 117)⟩,⟨⟨(R u65 Z409 65),Z3951,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1261 121),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z563,(R Z4036 u100 100),Z563,Z563⟩,Z1468,(R Z2378 u112 112),Z3382⟩,⟨⟨Z766,Z4147,Z766,Z766⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2619 u59 59),Z3618⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3883,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1067 6),(R u6 Z1921 6),(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R Z1318 u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3204⟩,⟨⟨Z613,Z4057,Z613,Z613⟩,(R u32 Z1494 32),Z2408,Z3433⟩,⟨Z882,Z1693,Z2651,Z3683⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3910,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1103 70),(R u7 Z1968 7),(R u120 Z2889 120)⟩,⟨⟨Z490,Z3993,Z490,Z490⟩,Z1360,Z2252,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4080,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1533 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3508⟩,⟨Z916,(R Z1742 u100 100),(R u120 Z2686 120),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3792,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z972 u28 28),(R Z1794 u100 100),Z2770⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3938,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R Z2034 u56 56),Z3052⟩,⟨⟨Z527,(R Z4020 u100 100),Z527,Z527⟩,(R Z1426 u96 96),(R Z2326 u125 125),Z3341⟩,⟨⟨(R u71 Z726 71),Z4122,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1578,Z2583,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,(R (R Z1876 u5 5) u53 53),(R u120 Z2793 120)⟩,⟨⟨Z424,Z3957,Z424,Z424⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2154,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z575,Z4041,Z575,Z575⟩,(R Z1478 u125 125),(R u48 Z2383 48),Z3388⟩,⟨⟨(R u1 Z795 1),Z4155,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1644 1),Z2626,Z3629⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3897,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1074 6),(R u70 Z1940 70),(R u120 Z2839 120)⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,Z1322,(R (R Z2195 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z622,Z4063,Z622,Z622⟩,Z1506,Z2422,Z3439⟩,⟨(R Z892 u81 81),Z1699,Z2661,Z3707⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3916 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),Z1979,(R u120 Z2894 120)⟩,⟨⟨Z500,Z3997,Z500,Z500⟩,(R Z1372 u123 123),(R (R Z2270 u100 100) u112 112),Z3291⟩,⟨⟨(R u70 Z676 70),Z4087,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1537 32),(R u121 Z2522 121),Z3514⟩,⟨Z929,Z1746,(R u117 Z2727 117),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3817,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z977 u28 28),Z1798,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨(R u1 Z370 1),Z3943,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 Z1196 120),(R u121 Z2098 121),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4025,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1455,Z2361,Z3355⟩,⟨⟨(R u71 Z732 71),Z4129,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1583 u96 96),(R Z2591 u122 122),Z3602⟩⟩,⟨⟨⟨Z161,Z3871,Z161,Z161⟩,Z1003,(R u117 Z1886 117),Z2806⟩,⟨⟨Z434,Z3961,Z434,Z434⟩,Z1296,(R Z2164 u122 122),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z579,Z4047,Z579,Z579⟩,(R u32 Z1482 32),(R u48 Z2387 48),Z3413⟩,⟨⟨Z849,Z4166,Z849,Z849⟩,(R u65 Z1675 65),(R Z2642 u123 123),Z3647⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3902,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),(R u70 Z1947 70),(R u117 Z2844 117)⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2203,(R u61 Z3227 61)⟩,⟨⟨(R Z630 u69 69),Z4068,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1516,(R Z2429 u112 112),Z3489⟩,⟨Z900,Z1707,(R Z2673 u56 56),Z3713⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3920,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u71 Z1994 71),(R u120 Z2902 120)⟩,⟨⟨Z506,Z4003,Z506,Z506⟩,Z1404,Z2276,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z686,(R Z4103 u100 100),Z686,Z686⟩,(R u32 Z1541 32),Z2541,Z3547⟩,⟨(R Z945 u81 81),Z1752,(R u117 Z2733 117),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3825,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,Z1811,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z399 65),Z3947,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1249 121),(R u121 Z2106 121),Z3097⟩,⟨⟨Z556,Z4031,Z556,Z556⟩,Z1460,Z2372,Z3375⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4134,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1590 32),Z2613,Z3614⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3878,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u117 Z1045 117),(R u117 Z1895 117),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z443,Z3967,Z443,Z443⟩,Z1306,(R Z2168 u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z607,Z4052,Z607,Z607⟩,Z1486,(R u48 Z2392 48),Z3424⟩,⟨Z860,(R u65 Z1682 65),(R Z2646 u123 123),Z3656⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3906,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),Z1952,Z2849⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,Z1350,(R Z2219 u123 123),Z3246⟩,⟨⟨(R u6 Z650 6),Z4075,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1528 u96 96),(R Z2433 u112 112),Z3500⟩,⟨Z907,Z1725,(R u120 Z2678 120),Z3719⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3926,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u71 Z2002 71),(R u120 Z2908 120)⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,Z1411,Z2306,Z3320⟩,⟨⟨(R u7 Z703 7),(R Z4111 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1552,(R (R Z2563 u49 49) u58 58),Z3564⟩,⟨(R Z950 u81 81),Z1763,(R u117 Z2742 117),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
