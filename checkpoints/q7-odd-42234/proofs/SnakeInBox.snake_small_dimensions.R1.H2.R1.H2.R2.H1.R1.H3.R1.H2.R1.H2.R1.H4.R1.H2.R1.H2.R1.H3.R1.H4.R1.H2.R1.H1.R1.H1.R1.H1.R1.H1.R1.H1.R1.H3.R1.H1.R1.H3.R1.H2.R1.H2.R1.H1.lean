import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2473314 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3260685) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 105565196386356) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 141302345490641)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 120410282221763) (lf 1908967)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571364) (lf 121510599237843) (lf 24831082578)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 12839492372788972978204) (lf 2089087))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 14228652096) (lf 1384489) (lf 1384489)) (lf 14161600707) (lf 6913024067)) (node (node (lf 10109185061857406386195) (lf 3162443) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 3154468903) (lf 14027432133) (lf 13355938164704931299370)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 188022797254678) (lf 2039929)) (node (node (lf 53328528777241) (lf 17046683655) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808193998979228) (lf 139103053717661) (lf 140204578824415))) (node (node (node (lf 9740061023700435124228) (lf 3195173) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222821) (lf 138553095848026) (lf 101716705222821) (lf 101716705222821)) (lf 6912860231) (lf 15637979301)) (node (node (lf 99516339626131) (lf 3490139) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 7449862223) (lf 909415)) (node (node (lf 2214830107) (lf 10201636888) (lf 2214830107) (lf 2214830107)) (lf 105016045559987) (lf 52233044189259) (lf 1153058410315055288)) (node (node (lf 8265006124671624741008) (lf 15033171985) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8523341871) (lf 69825498701855) (lf 141304358772929))) (node (node (node (lf 918828892453732484) (lf 3211569) (lf 918828892453732484) (lf 918828892453732484)) (lf 102815948431523) (lf 15638143185) (lf 13208364209366475784230)) (node (node (lf 204823) (lf 3539303) (lf 204823) (lf 204823)) (lf 12148170915) (lf 14027448525) (lf 139654017630414)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 122610245001371) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 123155503644696) (lf 29139809902627) (lf 29139809902627)) (lf 1441187619047702560) (lf 1144037465621381278) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 126455917625396) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933327044768) (lf 141302345474257)) (node (node (lf 401425) (lf 3277119) (lf 401425) (lf 401425)) (lf 11879686309) (lf 119860593516738) (lf 15638257833)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 121510599237781) (lf 2023603)) (node (node (lf 10671579287) (lf 1736711) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 123709890977949) (lf 210015244501054))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (lf 8338874188302428700867) (lf 1892579)) (node (node (lf 14161191059) (lf 3440975) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 15906480325) (lf 1941613)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 864792845361676440) (lf 15101272277) (lf 25233924200)) (node (node (lf 87046200935750735069642768) (lf 11274616849) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244511) (lf 9298167940976811278492) (lf 140203773386943))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15503843527) (lf 127558517031076)) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (lf 4362477615) (lf 14966989007) (lf 8523735143)) (node (node (lf 2214830101) (lf 12080685108) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 52232909840411) (lf 17114833147)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 8523604047) (lf 141303956119745))) (node (node (node (lf 647199) (lf 3424565) (lf 647199) (lf 647199)) (lf 102266125508770) (lf 1044949476048404616) (lf 9076870068535266394310)) (node (node (lf 83573018345606) (lf 3457387) (lf 83573018345606) (lf 83573018345606)) (lf 837768498751226002) (lf 1728595) (lf 7449976937)) (node (node (lf 14832607389) (lf 16912523388) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 9224371956933029609626) (lf 141304224768221)) (node (node (lf 99517145063587) (lf 139648178307096) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421857) (lf 53332690051105) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 105565599039546) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 9445746397716005191888)) (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 7315497035) (lf 16712016041)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 20804059158) (lf 8117540287063797563540) (lf 1859795)) (node (node (lf 14966579351) (lf 15033171975) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 139103053766861) (lf 141304358985951))) (node (node (node (lf 319495) (lf 3440927) (lf 319495) (lf 319495)) (node (lf 10920940892388331929608) (lf 15034122336) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14295802051) (lf 15504007331)) (node (node (lf 12013756563) (lf 3408215) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 5436465227) (lf 8389501005)) (node (node (lf 120407194820755) (lf 57349) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120665752) (lf 14564368537) (lf 141303956299961)) (node (node (lf 123705863954585) (lf 12482723857) (lf 123705863954585) (lf 123705863954585)) (lf 8523358271) (lf 6510338139) (lf 9445881521099197104318))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14564253893) (lf 57731273252903)) (node (node (lf 7822122132367603810436) (lf 3473761) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91880723694654925561987088) (lf 16040714443) (lf 8523735087)) (node (node (lf 6241361941) (lf 12885991488) (lf 6241361941) (lf 6241361941)) (lf 9224227824150619963546) (lf 12765561280206010400794) (lf 17114816699)) (node (node (lf 10699552938607316860963) (lf 17046683665) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 140200551866543) (lf 123710025195679) (lf 1157564759124213952))) (node (node (node (lf 1433745) (lf 3408183) (lf 1433745) (lf 1433745)) (lf 4094009387) (lf 1663051) (lf 9076870068535266164902)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (lf 169328347742228) (lf 6107586627) (lf 7047094321)) (node (node (lf 4228128799) (lf 1105937) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 53332555817037) (lf 141304224653501)) (node (node (lf 99517413531813) (lf 14228455464) (lf 99517413531813) (lf 99517413531813)) (lf 106115691323553) (lf 12986944728738600452128) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 783718705347707014) (lf 126456320278586) (lf 783718705347707014) (lf 783718705347707014)) (lf 13356277955) (lf 9445746397715736690848)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 14027432139) (lf 7449894955)) (node (node (lf 50029859659795) (lf 3416479) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184565) (lf 990910679573102740) (lf 17114800375)) (node (node (lf 35736342749209) (lf 16643981319) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 123709890928797) (lf 141304358953151))) (node (node (node (lf 1368199) (lf 3244321) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 17047388286) (lf 92919941079177) (lf 92919941079177)) (lf 14295867589) (lf 15906660517)) (node (node (lf 29139004497941) (lf 3539287) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 5302214727) (lf 16980484301)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 1414164371881812010) (lf 136904298930329) (lf 141303956054201)) (node (node (lf 123708011454617) (lf 1736721) (lf 123708011454617) (lf 123708011454617)) (lf 4228341791) (lf 6510338127) (lf 141304359002337))) (node (node (node (lf 1679493) (lf 3244331) (lf 1679493) (lf 1679493)) (lf 3959808043) (lf 14564253833) (lf 13208364209916567371846)) (node (node (lf 1677910035) (lf 3359079) (lf 1677910035) (lf 1677910035)) (lf 797232803100295312) (lf 1712209) (lf 8523735087)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 122610379350171) (lf 68726792364093)) (node (node (lf 11476983971) (lf 102264782405656) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 140202699612319) (lf 3187075))) (node (node (node (lf 1695879) (lf 3522871) (lf 1695879) (lf 1695879)) (lf 7315267629) (lf 6107553867) (lf 7047274537)) (node (node (lf 1261025489527685128) (lf 3391859) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 99517816152213) (lf 14295916691) (lf 1657385143260282928)) (node (node (lf 4228112407) (lf 11274616839) (lf 4228112407) (lf 4228112407)) (lf 95507501207548606221221916) (lf 68725718605853) (lf 1153060609606910140)) (node (node (lf 6641602578041397330052) (lf 136350717116456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728433) (lf 141302345490653) (lf 3227913))))) (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 14228553780) (lf 3154452519) (lf 3154452519)) (lf 9445602264933595545776) (lf 123710025113761)) (node (node (lf 1187857) (lf 3178813) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 120410416439491) (lf 15638257833)) (node (node (lf 119307280490633) (lf 3375481) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571348) (lf 119311307530389) (lf 2056439)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 123709890978005) (lf 69826438225983))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 119859653066816) (lf 26940786663461) (lf 26940786663461)) (lf 15235342531) (lf 6913024035)) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 14832771277) (lf 1630363545496010794)) (node (node (lf 10404369013426501148690) (lf 3359103) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136902151184553) (lf 188021991850006) (lf 25233924200)) (node (node (lf 53330676293661) (lf 17046757502) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 9298167940976811344076) (lf 140204578824383))) (node (node (node (lf 11342651529) (lf 3227941) (lf 11342651529) (lf 11342651529)) (node (lf 97318121808009) (lf 139652607492186) (lf 97318121808009) (lf 97318121808009)) (lf 12027736546106338197510) (lf 15906414757)) (node (node (lf 117108525670547) (lf 3178845) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 100949364644900102929465414) (lf 1040495)) (node (node (lf 1946378261) (lf 11274616837) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 52233044189211) (lf 1121531562716496056)) (node (node (lf 8265006124671490523280) (lf 15033573472) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8523341855) (lf 6376087631) (lf 141304224751841))) (node (node (node (lf 253969) (lf 3244337) (lf 253969) (lf 253969)) (lf 102816082649251) (lf 15638143113) (lf 131407277777095)) (node (node (lf 188435) (lf 3359083) (lf 188435) (lf 188435)) (lf 12148170899) (lf 15101206735) (lf 139654017630382)) (node (node (lf 14832378013) (lf 16643981317) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 9224371956933029675210) (lf 1711436585126035516)) (node (node (lf 29140078370853) (lf 126454038577176) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047604256) (lf 1144036915530023070) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 6912532515) (lf 136351522422836) (lf 6912532515) (lf 6912532515)) (lf 9445602263833815416992) (lf 141302345474209)) (node (node (lf 663569) (lf 3309887) (lf 663569) (lf 663569)) (lf 12685025453) (lf 1679437) (lf 2040041)) (node (node (lf 7969714099905612644488) (lf 3473785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228177943) (lf 119311307415701) (lf 2056419)) (node (node (lf 12819095707) (lf 1736839) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 121510733455565) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 138551351017536) (lf 57727649128485) (lf 57727649128485)) (lf 14295802051) (lf 1859779)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 15906611405) (lf 1024109)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120764072) (lf 136904298930389) (lf 25233924200)) (node (node (lf 87046201075363972919820304) (lf 11275477032) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956091) (lf 9298154428528259072156) (lf 9445881521099734106334))) (node (node (node (lf 630801) (lf 3309863) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 139653010145376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486173379) (lf 129757540286628)) (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 16040730831) (lf 7449927759)) (node (node (lf 4093911069) (lf 12482723845) (lf 4093911069) (lf 4093911069)) (lf 7010609527555859234970) (lf 12765570287955625001034) (lf 16980599003)) (node (node (lf 2886000675) (lf 16644186232) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 8523603999) (lf 1157564759124410592))) (node (node (node (lf 647215) (lf 3506485) (lf 647215) (lf 647215)) (lf 1417261) (lf 1044953874094915720) (lf 9076870068535266394278)) (node (node (lf 86871620378758) (lf 3285391) (lf 86871620378758) (lf 86871620378758)) (lf 1482805) (lf 745555) (lf 7449976881)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 9224362949183415074970) (lf 139105067180253)) (node (node (lf 11342749859) (lf 98967321215016) (lf 11342749859) (lf 11342749859)) (lf 106115691389105) (lf 53332555735073) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3358995) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 14228602938) (lf 127004935774371) (lf 127004935774371)) (lf 6644359235) (lf 8302034753247350751392)) (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 6241787981) (lf 7449976875)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170428463366166) (lf 990910679573217428) (lf 1859763)) (node (node (lf 14966841503) (lf 15033491552) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 139103053766813) (lf 141304358985919))) (node (node (node (lf 581639) (lf 3490079) (lf 581639) (lf 581639)) (node (lf 10920940892388331913224) (lf 15436775526) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14295867589) (lf 15906709731)) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 5436465223) (lf 8389500973)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 136903762026649) (lf 136905775456441)) (node (node (lf 123708011454623) (lf 12483436602) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 53332690034767) (lf 9445881518900173848766))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277897) (lf 61029808365607)) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 14966972615) (lf 8523735143)) (node (node (lf 6241624093) (lf 1736709) (lf 6241624093) (lf 6241624093)) (lf 9224218816401005428890) (lf 12765570287405265141786) (lf 16846119099)) (node (node (lf 11208532131) (lf 17046839422) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 140202833862863) (lf 1157564758855778496))) (node (node (node (lf 1695889) (lf 3424567) (lf 1695889) (lf 1695889)) (lf 7315234859) (lf 50032947060803) (lf 9076870067985174806694)) (node (node (lf 18143619751945) (lf 3457393) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136010772) (lf 6107586579) (lf 1657385143260479568)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 68723839311901) (lf 68725987057755) (lf 141304224522429)) (node (node (lf 11611218085) (lf 119858042454056) (lf 11611218085) (lf 11611218085)) (lf 141300197744817) (lf 1585320401457250336) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 136351925076026) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 13624713411) (lf 9445746396616225063072)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 13758980293) (lf 6644391979)) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 6376022039) (lf 16712130791)) (node (node (lf 53328528793625) (lf 16644104312) (lf 53328528793625) (lf 53328528793625)) (lf 7084401006900703232156) (lf 139103322218701) (lf 141304358887647))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 101716705222823) (lf 123159932829786) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 15235326117)) (node (node (lf 10182728842672787832836) (lf 3359067) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819226791) (lf 6375989323) (lf 16980484269)) (node (node (lf 981886983952629915) (lf 1089553) (lf 981886983952629915) (lf 981886983952629915)) (lf 1414164371881811994) (lf 16711884953) (lf 136904835801273)) (node (node (lf 7084274890716363292816) (lf 1736849) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523341883) (lf 8523620447) (lf 141304359002305))) (node (node (node (lf 1417373) (lf 3309867) (lf 1417373) (lf 1417373)) (lf 3959775267) (lf 15637995657) (lf 13208364209916567371814)) (node (node (lf 1677910035) (lf 3408231) (lf 1677910035) (lf 1677910035)) (lf 864788446912544912) (lf 6510223439) (lf 69826438291535)) (node (node (lf 12684861595) (lf 15033171973) (lf 12684861595) (lf 12684861595)) (lf 35738222026797) (lf 121510733439131) (lf 208915598770268)) (node (node (lf 12013854883) (lf 105563317338136) (lf 12013854883) (lf 12013854883)) (lf 1581121) (lf 1144037465621479630) (lf 3195139))) (node (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (lf 4094009381) (lf 6107521091) (lf 66527500754985)) (node (node (lf 1261025489527668744) (lf 3424627) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916265447573) (lf 14698569923) (lf 1657385142991847472)) (node (node (lf 6375596055) (lf 11275395112) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 68725987057741) (lf 1153060609606779068)) (node (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (lf 141300197728417) (lf 123710025212065) (lf 3178765))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 119858847760436) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 141302345490593)) (node (node (lf 139273) (lf 3277117) (lf 139273) (lf 139273)) (lf 12684992683) (lf 113263389532354) (lf 16712016103)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 828761849185206420) (lf 121510330785989) (lf 2023651)) (node (node (lf 12819112095) (lf 12885426183) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 123709890977997) (lf 210015244632158))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 57727112241189) (lf 123158187999296) (lf 57727112241189) (lf 57727112241189)) (lf 14161633475) (lf 811075)) (node (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 15906513101) (lf 1630362445313294378)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 188022797156374) (lf 25233924200)) (node (node (lf 53330676293657) (lf 10200743953) (lf 53330676293657) (lf 53330676293657)) (lf 4362592315) (lf 8265136760400524181660) (lf 140204310388927))) (node (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 126458870415456) (lf 101716168319113) (lf 101716168319113)) (lf 13893165251) (lf 129757943185604)) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 14027448523) (lf 909391)) (node (node (lf 4093878299) (lf 11275378728) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 51133398278219) (lf 9445854497302006923448)) (node (node (lf 1335331) (lf 15435874321) (lf 1335331) (lf 1335331)) (lf 96114251527134608856825886) (lf 8523604059) (lf 141304224751809))) (node (node (node (lf 385041) (lf 3375413) (lf 385041) (lf 385041)) (lf 95669055742114) (lf 1044953874766020804) (lf 131407143526599)) (node (node (lf 253975) (lf 3391851) (lf 253975) (lf 253975)) (lf 12550824099) (lf 15101206733) (lf 131407076245678)) (node (node (lf 12684861589) (lf 16644087928) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 8191345281055680184474) (lf 1711436585126035516)) (node (node (lf 10773096719422698307588) (lf 136349643374616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1441187618913386528) (lf 1843297) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 138550545711156) (lf 6912598055) (lf 6912598055)) (lf 1597507) (lf 141302345441441)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 5436448843) (lf 16712016041)) (node (node (lf 7969822190145161576596) (lf 3506553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 20804255782) (lf 121510330671253) (lf 2056403)) (node (node (lf 14966579355) (lf 14630469639) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 139103053766869) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 10920688686960707141640) (lf 139650862661696) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1614019) (lf 1859747)) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 8707854109071898132676) (lf 893005)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120764056) (lf 123709622493337) (lf 141303956300009)) (node (node (lf 123705863954589) (lf 12080021521) (lf 123705863954589) (lf 123705863954589)) (lf 4362592303) (lf 9298167940976408625308) (lf 9445881521099734106302))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1035941177349128326) (lf 129757942939812)) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (lf 4362477613) (lf 13893198023) (lf 7449927727)) (node (node (lf 6241394717) (lf 12483338298) (lf 6241394717) (lf 6241394717)) (lf 9224227824150620029098) (lf 12765570287955625000986) (lf 16980598971)) (node (node (lf 6644097059) (lf 16912449553) (lf 6644097059) (lf 6644097059)) (lf 140200686117039) (lf 123710025195727) (lf 1157564759124410560))) (node (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703019) (lf 1044953874766020744) (lf 8781695141208057757862)) (node (node (lf 86871553228934) (lf 3375473) (lf 86871553228934) (lf 86871553228934)) (lf 169328817643556) (lf 680003) (lf 7315726417)) (node (node (lf 2214846491) (lf 17046741118) (lf 2214846491) (lf 2214846491)) (lf 35738221977629) (lf 9224371956382669815962) (lf 139105067180221)) (node (node (lf 11611185315) (lf 102265856147496) (lf 11611185315) (lf 11611185315)) (lf 106115691389089) (lf 1585320401457348688) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (lf 5570650179) (lf 9445746397716005191840)) (node (node (lf 1204243) (lf 3473729) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 7315529805) (lf 7315677259)) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 972894631594852500) (lf 1728691)) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 123709890928845) (lf 141304358953199))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 16644735096) (lf 97318121824421) (lf 97318121824421)) (lf 1679557) (lf 15638225093)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 6376005711) (lf 8389501005)) (node (node (lf 120409073868947) (lf 1089543) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399019) (lf 16711950553) (lf 136905775325369)) (node (node (lf 106113677893785) (lf 12885426193) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 69825498701915) (lf 9408965512754617893054))) (node (node (node (lf 1286277) (lf 3162411) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 14027382921) (lf 56631493189671)) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783081) (lf 16040714439) (lf 7449927727)) (node (node (lf 85837127663781805736280084) (lf 1736837) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9224227823600260169882) (lf 122610379350219) (lf 1144052860663316666)) (node (node (lf 11476967587) (lf 92369177608216) (lf 11476967587) (lf 11476967587)) (lf 864796144299262110) (lf 140202833862815) (lf 1157563659344150720))) (node (node (node (lf 1302663) (lf 3473719) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 6107537483) (lf 1908841)) (node (node (lf 1261025489527685140) (lf 3482023) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447603) (lf 14698586323) (lf 1657385143260479536)) (node (node (lf 2080595991) (lf 10200743943) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 53332555816989) (lf 139104127525053)) (node (node (lf 12148088997) (lf 123156577386536) (lf 12148088997) (lf 12148088997)) (lf 106115557171377) (lf 1585320401323032608) (lf 3178761)))) (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 1035923583082487942) (lf 138550948364346) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14161584323) (lf 1859683)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 14832738507) (lf 1630363545496207434)) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 5570617367) (lf 17114783975)) (node (node (lf 53330676293663) (lf 16912449543) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401632412) (lf 139103322218653) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3457315) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 126458467762266) (lf 97318121824393) (lf 97318121824393)) (lf 5302181955) (lf 15906709701)) (node (node (lf 99516071190675) (lf 3391835) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 6375989319) (lf 138554371571884)) (node (node (lf 981886983818403986) (lf 1187973) (lf 981886983818403986) (lf 981886983818403986)) (lf 1414163272302936090) (lf 1117015867454554264) (lf 1153058410315186392)) (node (node (lf 8264866511433774596240) (lf 14630469649) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 6510338079) (lf 141304358969569))) (node (node (node (lf 1679517) (lf 3326251) (lf 1679517) (lf 1679517)) (lf 10994520702001000833058) (lf 15638077637) (lf 13208337187768711561254)) (node (node (lf 2080579607) (lf 3424615) (lf 2080579607) (lf 2080579607)) (lf 864788446778294416) (lf 6510223437) (lf 140203773452495)) (node (node (lf 14832345243) (lf 15033475168) (lf 14832345243) (lf 14832345243)) (lf 35738222026781) (lf 121510733373595) (lf 208915598770236)) (node (node (lf 8338730055520019054755) (lf 14228324376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356260913) (lf 1008928926708908190) (lf 3219847))) (node (node (node (lf 1695903) (lf 3391803) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 12175256455500821782594) (lf 8121032745)) (node (node (lf 119307280507029) (lf 3506547) (lf 119307280507029) (lf 119307280507029)) (lf 101716973625493) (lf 14698569875) (lf 1657384043480219696)) (node (node (lf 6375858207) (lf 12080021511) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 25841275035683) (lf 139649252048936) (lf 25841275035683) (lf 25841275035683)) (lf 141300197695665) (lf 141302345490649) (lf 3195149))))) (node (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 123157382692916) (lf 6912548903) (lf 6912548903)) (lf 9445602264933595480224) (lf 141302345474265)) (node (node (lf 270353) (lf 3211583) (lf 270353) (lf 270353)) (lf 15906218155) (lf 119860593524939) (lf 136904835915945)) (node (node (lf 101715631349897) (lf 3424633) (lf 101715631349897) (lf 101715631349897)) (lf 846776247694688404) (lf 121510330785941) (lf 2023635)) (node (node (lf 14966595743) (lf 12886007872) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 139103322218715) (lf 210015244632126))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 126456722931776) (lf 26940786663433) (lf 26940786663433)) (lf 15235375299) (lf 811043)) (node (node (lf 12013707411) (lf 3342667) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 14832738501) (lf 1630363544824922154)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 1540282755110715414) (lf 3080313)) (node (node (lf 87045020344130017658339344) (lf 10201735192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244527) (lf 9298167940976811344028) (lf 140204310257855))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 136354475212896) (lf 128105521160357) (lf 128105521160357)) (lf 15503777987) (lf 129757943185572)) (node (node (lf 99516339658901) (lf 3342685) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 14027448519) (lf 909359)) (node (node (lf 6241361947) (lf 12080021509) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 52232909905995) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 15436226662) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 6376087583) (lf 141304224555201))) (node (node (node (lf 647185) (lf 3391797) (lf 647185) (lf 647185)) (lf 102266259734699) (lf 972891882010476680) (lf 131407143297191)) (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 1008921229322190992) (lf 139654017433774)) (node (node (lf 14832345237) (lf 16912449541) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 9224371956933029675162) (lf 141304224768237)) (node (node (lf 10773132750418941878276) (lf 138548666662936) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 106115691421881) (lf 53332690051153) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033746499) (lf 141302345375905)) (node (node (lf 1319057) (lf 3375425) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 6241755211) (lf 1908905)) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 20804255766) (lf 990910679573217476) (lf 2056371)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 121510733455517) (lf 141304358985967))) (node (node (node (lf 188423) (lf 3522845) (lf 188423) (lf 188423)) (node (lf 10920940892388331929636) (lf 14631469146) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 13758931139) (lf 15504007363)) (node (node (lf 14161207443) (lf 3359063) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 1695823) (lf 892973)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424494424216) (lf 16711885013) (lf 141303956299993)) (node (node (lf 106113677910169) (lf 12080783412) (lf 106113677910169) (lf 106113677910169)) (lf 4362592287) (lf 1826911) (lf 9445881521099733975230))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 138553901154406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14027382981) (lf 1892455)) (node (node (lf 6641530511650192507012) (lf 3440993) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477609) (lf 14966972619) (lf 8523735119)) (node (node (lf 4093878293) (lf 12885426181) (lf 4093878293) (lf 4093878293)) (lf 9224227824150620029082) (lf 12765570287955624935450) (lf 17114816731)) (node (node (lf 6644129827) (lf 16912621692) (lf 6644129827) (lf 6644129827)) (lf 140200686117023) (lf 140202833862875) (lf 9482770506747171569856))) (node (node (node (lf 1302673) (lf 3359031) (lf 1302673) (lf 1302673)) (lf 3020251173) (lf 1044953874766004360) (lf 9076843046387410583718)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (lf 169328817643540) (lf 679955) (lf 7315529777)) (node (node (lf 2214846487) (lf 1187847) (lf 2214846487) (lf 2214846487)) (lf 68723839311925) (lf 1810525) (lf 141304224653533)) (node (node (lf 12148056227) (lf 105564391079976) (lf 12148056227) (lf 12148056227)) (lf 141300197744825) (lf 1585320401457348640) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (lf 6644392003) (lf 9445746397716005126304)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 7315628109) (lf 7449894987)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 990909030104334484) (lf 1126035161941164210)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 139103322218709) (lf 141304358953183))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 16913170556) (lf 101716168335525) (lf 101716168335525)) (lf 1745093) (lf 15638225061)) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 7449747535) (lf 8389500973)) (node (node (lf 837756402579759250) (lf 1106053) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399003) (lf 15101272217) (lf 141303956185273)) (node (node (lf 123708011454621) (lf 12886089792) (lf 123708011454621) (lf 123708011454621)) (lf 4228341807) (lf 53332690034719) (lf 141304359002361))) (node (node (node (lf 1417349) (lf 3195179) (lf 1417349) (lf 1417349)) (node (lf 3959791659) (lf 139654889193596) (lf 3959791659) (lf 3959791659)) (lf 15638143175) (lf 61029808136231)) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 16040845519) (lf 8523735119)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 138003676373211) (lf 2072701)) (node (node (lf 12013838499) (lf 98966247473176) (lf 12013838499) (lf 12013838499)) (lf 1144019871287591070) (lf 140202699612367) (lf 3162371))) (node (node (node (lf 1433735) (lf 3506487) (lf 1433735) (lf 1433735)) (lf 4094042157) (lf 5302214723) (lf 8121032807)) (node (node (lf 1261021641035644936) (lf 3359091) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996995733) (lf 14295916739) (lf 13577299093589848621104)) (node (node (lf 6375596059) (lf 10201653272) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 68725718605901) (lf 1153060609606910172)) (node (node (lf 12148121765) (lf 126455112319016) (lf 12148121765) (lf 12148121765)) (lf 141300197728441) (lf 123710025212121) (lf 3211529)))) (node (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 139650460008506) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624729795) (lf 843875)) (node (node (lf 5570224147) (lf 3342663) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 15906480331) (lf 1630363545496207402)) (node (node (lf 10404224882845128286226) (lf 3506557) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 188022797254726) (lf 139654621749478)) (node (node (lf 35736342732825) (lf 16912539772) (lf 35736342732825) (lf 35736342732825)) (lf 9298010295745849426076) (lf 139103053717709) (lf 141304358756543))) (node (node (node (lf 9739988966106397196292) (lf 3178789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 136354072559706) (lf 101716168335497) (lf 101716168335497)) (lf 6912794691) (lf 15906709669)) (node (node (lf 117108257235091) (lf 3440987) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 7449731143) (lf 1957999)) (node (node (lf 1286173) (lf 10200743941) (lf 1286173) (lf 1286173)) (lf 1414164371814563866) (lf 1794139) (lf 1153058410315186360)) (node (node (lf 8265006124671624773776) (lf 14630920282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705567) (lf 69825498701903) (lf 141304358969537))) (node (node (node (lf 1679533) (lf 3178801) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 14564237449) (lf 13208364209916567142438)) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (lf 12550840499) (lf 12396644407632502292496) (lf 140203773452463)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 122610245066907) (lf 208915598639164)) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 1441187619047702576) (lf 1144037465621479582) (lf 3227907))) (node (node (node (lf 1695919) (lf 3440955) (lf 1695919) (lf 1695919)) (lf 7315365933) (lf 120410416455883) (lf 16712016103)) (node (node (lf 88520954912905) (lf 3539315) (lf 88520954912905) (lf 88520954912905)) (lf 103915996881045) (lf 981901281160872082) (lf 811091)) (node (node (lf 86441664369572614550798358) (lf 12080701492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187741) (lf 12839366271999406604316) (lf 1153060608667254972)) (node (node (lf 2751782947) (lf 102266661453876) (lf 2751782947) (lf 2751782947)) (lf 141300197630113) (lf 123710025179297) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2473314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f645424c0386de1d7a12bc25704b615342a58117023a11ec23a8a82914324444504c0189ea159a5ffc75f122a1fcc4918a76962f0e5458b4bfd894a12843224bf997f22fee2cd86b90eed2fe65a687770ef2167458b4bf395221ae435d8bf297ef25845fac6290c912fce3b1806117e30e543bd4a918eee1de41c9876291c71d243a58a550b6a28fa3b1c5931521151e3b189150fe6238c47b869d0a8e1c025f7c321037204425f6c39106052fae224866897d31c4428a4be7819614b40864be5885a19225f1c9050e492f864948bdf96e21c8a5eec6a90c892f6e021811097b316c42f74bd7886e14625eac3bb17312f1614780609773010c0874b6587621e1a5acc31f0e812d1e3f988af0a3d2b3e3ad884f96162452116c963045a2b3c4a380e1127e213c5e28b398d161d1a427c021003e0c94193894f12860bc443387e9109e2d945e2873d0e361c644af896b040e0ec459c430b8d521be2116c963159e251c116895b0f921f0c3de894f12ce25ac1d88b58845b0c2c567894701c224fc116894f0f7e25ac29d85bb1786008400f871b12be1b245a3422d81c224fc29d822c973b1fcc4918b98845b0c2c56789470042007c178886510ce1fcc3f48923109e22445e9896b0e3208b45ce874286172b3c4a380e1127e008400f8325064e1cc439b894f12860bc443288670fe61fa447b8923109e2244116896b17a20ec428d8b390f0e1c040fd82070d7e1874335895e845b008400e82cf045a0c2c3db8bb907bd2f4e2dd8bd187621e225e7cae70a3d2f3648488b2979714ec3a34bc9924a22ba567c68b159d2f1e29d8742959f038449f831f178a1d0c5678952978b14cc4a94bc38d161d0a567c7091272006c0658acf06060a3c1824bc1901a23ac4444bbf89b2185a5dec35f17771aac3ae4bb986de259a5dbc021003e2c7a5dac35f06752e2e25a8b8a9767209439587f1121d2ec616f837b06012ebe314866a902301b43f38810975b13ac2d8854c97571fcc4918ba98d861e125d3c13506a92e961c8877a90a324244284ba38d221d0a5d0ca6d0ebd1e2e2df878a973f10dc3224a6d94da21a25cec69112852e6e30f865a973316ec3c44b978dba1eaa5cac78517272c2c4654b91857602025c7c7eb119d2e365c28890971712dc3c24b8990461fbc5c3c90d0e4d2e1648c886697072dbc3c24b81921a2dfe46a882296232c445314b7d95ca1e1a5bdcb6d0e491986369866096f310cc2874b7790de2dd6492888e96e7298c5b8c7eb120d2dbe5868a62904f24444134b6d920e24244494b6b8ea20d3a5b4c6d70f0d2d9e0368121101220a6489882896cb19d4010801d059e08ca5b1c5bb16c31b4c3c24b5f8d9e1e125aec387069d2d6e17f864a96b3008400f836f05e6219443388690fe61fa43f589231122246c3c383df0dd61d725abc5350c312d564858aa70cb52d4e287870d0eed2d4621c806090a70d7c3af47ed8fda214a5a7c68b0e792d3635d806096971a1c5a4c3230e7d2d1e17888650fe6248c3c24b458e561d7c5a1c9051683246448b4b3f8ae61fa448b875e967b1f2439e4b3b86321cfa59cc021003e0bc41868b3794fa219259ac751079629e2599c74b0acd2cc63f488da965f1a445894b2d8d221cf2595c5b50f112bee57d885296530c3457bcaf710dd2c9e58e82ec964b1fcc491878696471a4439f4b218fe221b258fc2f1163b219c58dc7e9163324143934b178726018258ac7c50e812c4e18e87429623240c3f9892315bd2c3e3958787161b240c585c92512452c262168018960f1cac32c8b0595a2240a581c6fb1603241c48488f095ff1c4c1804afd8ae61d7a57dc8f512152be64918af78fe62bd6481872695e70ce443dc7f310f52bc603684af01012bbe3dd877695db008400f82f095d719fc39e4ae98a5e1cf2573c8b315cb24244944ae390162276480889c95c3187c3804adf8da61e1a56ec4eb0b86110428f4adb8c522b66340866e955f2abc4334ad78e921eec1c8877895ab0d941764ad38c4213b43804ad1924a2362567c7090e0e144c28a830302d2129c0304acd8d6a1adc0264ab5893a2ad214cc29904b92b0626a8ac095971b7c26a80809593084c343866e958f1c6c38b4ac5922a2b0e49288e295830afc0404abf8c62006255ec12d026a04cc55e801904c2098c030847f01012af609681330902120c030825f01012aee24f828700c12ae61318354956f1b04522484d845e2364492884c956b127c3bb4ab384be0d42558c62d0e2d2abe48c8904955b03940718aa495570c3432d8aa990ea2a9e47a88de954b082c1068a7394e60012551c1df0c952a8605a82f0953f04d42b34a9d87920d3a54dc0e1061d2a66103830c952f0d3c38487ac952b17642eb808095271fa443382ee952316440304a8f85ca0b9c00c4a8d83be0772545c809151301343eec7dd0ff92a1e360865a950b1f5c0024a83800a01343eb89110ff52a061868a7f920629f6492886e915722ac4034a7b915e1fcc4818722915724444554a7985be0dec1a74a7787761e1a53ac36f0eb911162228483085129ce03687db12262022538c80900d929be3ad8a6d8fd6246a535c8f7124a240a534c4370c91299e021824e94cb032c28a4a638cee1c8a530c1f50c91297e33b8a0894bb19dc5194a5b886e143a52cc025014a056409b806f00c1) (ReplayFast.packedGroup 6 0xb8c38b4ced886e1692675c62903ea1a0c3244ce987561e1a673c0e118ba0ec4672cc7f061d338e009801709fd29be53789ba99c32b4c62bc30f155a0c32405c80b00d929be2948c568f6729bc39147b18f621c0c3d94c57937e013c02985a50a62315c4d389c319bf1c9c4818925115e33662758cad8b62317263bc68f13552e3e5c985ee91a706945c785ee8fd7235446943458ade014c02789cf068a16a43de8c0913951fa63f4891719450d161a287bd1396273c2b78c08868b273c1a283cb136e1e641d18751044a15bc4b98053009e24f44e185ad09ea31dc38b8a8f05be0d244d7856d06de106c3af891712361fa43f58891120a21a41f082ef034a02d44d385150a661c9c4e54c778ea2013c02985ad09ea08940398053199a25cc49e8c76957f10ac28a4345868a1d442b78abf0e121c741a6834f138e095465686c10c3e33644e78cdd8b1a26ea66cc6ab0eb62b16562869e997f0c0c18381f5066132b6038806f00a2013c65f4abf868a1d44112807100de014402787b5195a0d341a78abf197f04e40098264957f156c09a8abf0e2d32b63a882250f6a0d14039807112e6014c028893d0e261c5454782e505ce32fc3dc8cd90dca1af46564cd98ea201c40378051009e337265fc2e705ca1d4411287b5068a01c40378051009e32fc3b78cd919bb04e466dc26506a133661728973127a2a3c38a871300e601c402886e5195b09941a8855d1959335e2238428995b10b46564cd381ae0c3a65fc75100a6013c2d685a905ca25cc49e8a8f0e2a1c4c039807100a6014437286bd04ca0d442ae8431195b19143318428868b1d44112807300e225cc0298051009e24f43b98cad0e121c4c38a8a8f05ca0b7c1a287b507421f042d4856d08361b9435e864b0c8a1a0c0fc4cad8ee60d5c65f87bd195a273a65fc7730ea208940398053009e16b42d484f5197e1c643da8717157e333600a813518a12afe0398071157e1b9265fc773139e0d5c656ccad13951fbe3f78823197b038407a4cad8ade302a3f9c2650699089611289bb199a272c65f8cbd0b5e15bc039806f19a617e43cf8791138617742ac89b7139e1fcc65688cd0fd2245c429875f13660d5c6584cad811e02342f781a5134e14bc18f8cac8fe726dc4e78093011e02344d7836f0d161d7c48a891712361fcc3f487eb115e233443485ef05de069405a89a70a5e11b4085843b01ae1492669c225136e32f466689cb0e3226ec65f89cf0b5e15bc039806f19a61cf4299852b134e270c2ee80e1034a1d3c2ac85ef119623343f987e910de245c18788530ebe0e8c4d9835706de32c44d74cd3999a1a2c4e54cd189d63172616c6ab0de9089665e8ccd13961efc38c8cbf139e26ec2b7822507460f2c4d98c2d199e1d7c4d7835706323342616c9150fe621bc616852f0e8130b61928c2d061d089665e8ccd13961efc38c8cbf0122023c028804f0812101c18c8323064a0d5c1cf89af1356269c62480e10d7e334c48a891712361fcc3f487eb10de23bc434831105da081c0ef82250446271c37a867f0c523356354864699a70d5c65f89cf0ade1d7a668c091011e10043cf840a999f0d943af4ccd968632fc4e78ccb8ade328a664c7e9122e300a663cb430eb533165e488ca998719d43924cc18c3e271a65fc9bb00e601bc2c685970bb932f64dd807300de17842c185e299772b4448a4cb992422c841764cb7924632d649288ec99671d6c5d5891499630b7c1a74caf85ca0992656c0cb022532ae3ad884f0f092dce5b9891a995319f464a4ca79752329649187f3122a328e355875a994317bc3af8c9f9682233264ec6c10c3e19625c7cb8f0e45326e0628306993310ec2364c978656032c1984c9599221c8a571cae300d9324e3938c919756240a598c2070e02196c59888f8991f0ec45e88c8d861a322e4948c89921221ca643c929190b242446e48f7917623dc491854b0e021a5c3c24c83829217ba640c359067531fe45b88d510ed31f6345873e96371c0458d88f898f71fcc47b870098f322c448c88f898ef18b43158018957f25cc49e862f157d31963938c65120531d60d287270bde2e3e5c7890698e70d5c3af4c7181c2069429088af0fe6232c2f74c6f9792240a636cc5d116e03841d287ef10ee0c3a635c8b70fde21dc54d4c698cea1912633c26506a9319607087f3115e1482631c2cf0de931862b7861698bf13f409b4c5d81c2148262dc31d0e7d3166026847d11421fea535c70114d61ca262bc52f139531563a585870ef5314e33a846898a312142b64b2b87562caa627c7490eed313658e82f2912f24bc1f087f18fe2225a625c6d30cb131263a887ac988f1b0c622c5bb0f09310e1d183bb080e0e044d94c418da6196a61fc6bf0cb530f62b78516987713b43ec4c3981c230de1d2830e986b1aa43be4c3394fe0c3a618c86f124a2072617c30d16fb2df44394c2d81c2269a3edc9130fb52a2e0d283e490bb2a2c03647e790ba11f43f388a6985709ec13a83e4985303841884c27875e3096072830e98471a9c34f849108f930860ce83af07c5307e05c82ee983b0d641f04c1b840e196a60cc35905d9305e3698b64982b1a241264c13840e26aa608c7fb0099303e00b8484981b0dbc605c75f16872d0c3934c098e4e301e3558a6f94de241a602c3cb080d2a161d1834c8fb3)) (q (ReplayFast.packedGroup 6 0xc420a7cd9514061a3c0c189b912a626ec4aa8401032e372451a8723120a241c481890d1232242449288d510ce233c43788231b6e094c12881df03e607ec17682f10622053c07080e313ba02ec6c781b5103228c4030890109161ffc0268375146e1d343dd86b914721df42dd8dcb8ade17ba6e4c68f044226e44a989890f7e1f243a18a39146214ec4ee80e11aea0c440fd8251007a116407c882311aa24b462286bf0d92371e3388a329aeb03842dd886f10f2249444c88cb103a24bc2f980f9188a359c26d80410da235d26e2ca350e4624144818919124a219c43782ed1b26077c0fd82530622010c6e0c0e113b936f60fd824a9b732b9c62e4db7807a010c4ee8d9981c203e20c1c98b03061c243818d9905aa0b5c1fc8dbd1b6d366638187051b2a280c347898b137625546dc8a371a2a0d5c1bf837d00c210d4322864919731aa40ef8cb90eb9361e484886905d9060e6ca8a030d1e035c4c5818305aa0b5c1fc8dbd01da03a40c48043178e28d46cc87250a6e240c492886f062207ec12781eb1b8a28e46e08d871b6937163a88cda83073654501868f01ae262c6e28a350e4a24144818919124a219c437831103f609446c980430802060c0754dc5931636e451b87bf0f921d0c51c8a310a7616ec075818308020d5c3558dc39752213c3ae4dc19472262c4aa87cb1b6a1d3435f834f0e2636fe54784470cd136f600982e7015609941a54dbb9232245c3ae4d89814636226dcc74d070234562008d15030603b26dbc0ed03120d3a6daca35146216ec68748418e4a242c47a88df0d9236cc4838909125223cc482891910ce1e1c1e183c1108136ce10586230cb536c64dd895506ae0e041bf837d05da28dc03081df086a1d746d7c6a90c9922ae51c89b913121f2c2f287850f0e2e2c26f817d078222aa6d6c6ab146d36ae27286129b531b2c3668bc180da2f041e24da7893e1af26d2cd91069d22ae455806c9b4716d46874da18b5e343a6cfc34f1b2210026cec0a5069d210636486f50df61adc5c5806d1012244c3fe8841159a079405c82f09b370d5c0ef82ec9b331c94482890312322494433886f062207ec128824f07fe077c55081129b2f10b43224d9386ae0fe46c94d9583ea2ec26c9c2ed03be092a68ac2e71a29363621d8d8c9b2306040ab81bc9b1f010c0dc853702212c260f58b089b03360432c4d8d89b2119a6c5c3570eb932d637988d9996a23626c4c37b06fe034a6c3c6d3146536163d687af09ae06440404d8389d628ba6c0c6ff0a4535fe094834e9afb1bd43ae8d7b968223ba6bcc4350c8935de1bd84009aeb01b469e87f49ae71aa437e4d7189ea16343bd8c011adf158c149815b156a01826b6c6291ad711243374b75834a31741f08b75115d35a648d88cf0afa1d7c0a585ee9acf0f0c6b2c5cb0f11358e4fa8a4b142e0b3c1d583de9ac30d2c6afc2b904c9357655782ec9ab716842cf80609ab3166c2ce8060848f091c122846e9aaf16e42f98d558966147a6a9c05d00be0e6a6a8c305060205940684d4f8e9e1d4c50f4d4d94861d4450a4d4b805219226a4c3a5061923e647c87009a8f07ac3234b9180722e426a2c025005214526a1c99b0101350600a80171a1934fe54a84258ace15a4212848498f31c0463c8c5c9a7b24444034d3b8836121269cc52f147d34de3808c790a3d34d601280290a2d34ce3da87ab07961f52697c909120e1c9a1a2ccdd0689341e3db871919e933ee16786fc868b32cc1a24b5785fa19221a2c2250126023c02780530b5a2d5c1a28093011a25cc03986070d1611bc236842d089932ce2978cfa868b1a14699871b0e7a1c6c6998cdd139e1aac46e82250ade26ec2c189c30e8632cc3a783450f7e26cc4db835f0ec2245c48c88911a5e341a659c9c3139e1aac4e985bb196534ce0298cdd009e14d429785ac9a6322dc46a892d0f09337666e88dc904324244104d2f87460e943d787bf136d34b63df87409a57069416783e29a4f349c6014d298c3e1b4c60d4d2792363496644830e9a4724a43c34d21913221e268fc06f009e347605881369a37301c5314d19980e1c9268bc3a30f0d3456055834e9a2700540558c509a231b0c5874d0f8e462c3658687849a1b0ba438b4d0b920e24244948b609a1333b444a4c438122023c6214ae58d921c043c28ae511f5341e1f083df034a0b3c4d38327135534162da8ba89a07321c3c24d018d0a1d0a678c9091166147a491c925124629be361878691bb08940498a6f011e013c02988dd0b5218642d589cf0ade33c44e987bd0f820d144e589b7136623dc67fc85319fb2f7c48d4cf194de2374029804f0b5626fc2e28c1319e219d4345878517c2272a67dc68b182533c660986810d92271a47bc6751825237646e89cb137e15bc67888f713a533e65b7878691ef1c9c2e284eb1206249447b4cf191ba272c53789bf044a024c047808d009e014c67889c30b4a10dc60984670cea10ec27585b114f729ec28f4cf78876147a46ec68b11b933d63a487aa99e724ac37d8ced91ea23ca46ec8dd14de013c029873d0f861694609c4370126023423748dd94de26fc1128093011e023402780530e321c6c4e989c70d86187c2e28ced0c3216945d489291212237421b846f0cea1a34609865a99db1c1402780530ede1cb43e18ced0c8933c63dc861899df) (q (ReplayFast.packedGroup 6 0x22bc18886570a491e0e0a78323146a0c844ee83db066608844dc89890e4a241448589071206246447a8909124a245c479892910de22bc34780e106220c3c153886114720f0c3c18b0d1b6a17243e3806d146e201c43389110d6e1ad442f88ab05a21bea3c1c1fb0d7e2bc43c14861829e0c8c51a831514061c94481892510de0c844ee80e1061e0c4445783db06661eec3e08a3714622ebc3928903124a21bc070830f06220a9c48588f511e6241448c8917044221825d7c78103f61a3c1ed89b913121afc5788ddb175e28ca433ca370de6219c3ad48618d5626e44a98860970315cc6514b378da628e2578c1fb0e0a2bc451c871f0d123352578c3db137226243c0871d1bb628ca430c6f50de61d7426e837706ea1f76168804d0fba21823c1c7830a4a10ec32b8dc690cf124c4554183853a0a6c186414f937625540a7868f1b2a280c0c18b3705860b5c57887051aea28d439489051232219c5c0835706fe0bb403081df086a19225c0c18313ba03846ca8a03029e1a3c59b82c305ae2bc46ba8a350e52240c492886f062207ec381870905aa10141a681971702093c0f582649aeb1c0c38489dd1372254c4c489bb12aa1d1c38d87190a6a28cc51c8a310d9236141bf80611ba635d421a81df1b5d2bc66ca8a030d1e053c5918a350e52241448c891710ce2bc45c081971b621012578c221137226244a9818313ba053c5918a351b2a280c394890d11aa208c07089051232219c3478903124a21bc18881fb049e077c1768357080a065c07c80410fea2444403830f054e22bc48588f511be23cc59b82d705aa0b0c1ed898b1376366c51c8dd1078606cc5784d9b96461d443d78ddd0bfe14f259bcd951406060c4ee80e10d1e053c4dd8955080610241ab837f06fa065c0308435166e2e0451a8b230e8e1c1438487030a6a19246c881bd03d6364e1aa8d8f80f609925c0c729170236da0c1cd9514061a3c0a789bb12aa010c0c187050e121c0c3968a350e52241448c88671b1e0b5416b8d9300c210d432481df03d6099417683570699364e1bf81b50809060e4aa814f0e8a28c40218d9514061a3c4c589bb164628d43948905120e246448488671252363c16a82d70306364c0da81af00c2020421a84e108d2112426a8a3318922d8c51c4d93880a377c1ab80b505dd363e2018d9b04a536266ac877a9b0b3694202474580861d146c74c9987021de2396c6911795060e0a781830086262c4dd89550e5a28e46e887458a6e06e40898d8908091cb63a88d8483071a4429d8744829f0ccc4aa8183029e1c1438487030e5a28d4391890b120e240c47a8909124a23cc46f892910de22bc6c982c307fe0fe41a7868f1b2a37946ef89dd01c20c3c18881fb193228e438f8de30f8e28dc6ec8cd58d7e1e0c6f04c998d1e0b0c38283db137226243c087c10e3a14f45198c991bb6090c66a86f49bcb02940ac80d29bc728d43918903124a22bc5188db50b761afc6f0c525087619b26efc0430211364e3968a350e46243446a88231206249443789051232219c0a787030e121a3c6ca8a031bbe2774070831103f609446c98db7032e10026efc68f0086094c12881df03d607cc17683571b3b0d3415a826491170e043e54887869a21d614182648e5b053c38187090e0a060c4dc895313121c6c38c872d0f921cbc5198a3914621b246228929124e242448c8869122e3654501884105860ffc6ba8dcd0d52277432381df1ba521066ca8a030f9226ec4208db11b3d21066ca898b12aa010c0878dcd04a6057c1fd81eb01a600546ce414f830608844dc89531312053c16182d505ae0ffc1fc868f1b2a280c6eb8875146a1c8c482890b120e240c48c88f51212249443388f3125221bc4438a39111627740708dd106221f1c0fd8a37108228cc33586bf1bb31bd437d86b51155222e6ca8d8f0f961d346ec48878306053c16a82d707f2375c43a8a350e46243446a882312062494457886f121623d446f88f3120a24644338d9507fe0b0c1ed83331372254c4c487810ea21eec3e08a37146237644ee853d01c20c4418782a71bba36dc0d0819b078a221c445891311921ff44078acd00da1bd425b86fc9bbb07ec3a887811bae1a3c199898b137226244aa824f03d63264519866f088e2a3c3f94c999bb61bec6c084d91931376e6d4865702fa14926ecca030d1e262c4dd89550086042405a82f103be093c6ea821f1b3a0054216844701a611a4334805d0996139a6eac1db03b20d3243acd9514061a3c1ff82c30f7e1f143e48dcd0e8628e451b8a3113ba21d46ea824308be19226ebc70b0e2618b43f948758d5621d26eac68f1372254c4c4824f03be374c51986290cd619bc35f845117ba35d26e9c0e10b761b246228929121221a443988b311f60bc4188830f0a4a2b4c05b83c308822a926e8c6c31b69373e6238a389b3b2a3c6ce80189aeb311465b86f490eb038416182211372254c4c481fb062221c443a8d75123223d448b88f30eb617ac37e4dcd808614ec0884dc58ae61d6a0a7c9bb12aa1a3c6ca8a03029e0d5c1c0837f06fa28dc03084351b8a1a3c3df87c90e8628e4518853b13ba038459b84591b9a07ec11c83110c9a21c43548dba9b9b16ec12581df05da21b44338899123222e449788710a4a311418886570d7e371a59bc25304a2077c0fd82ed166e) (ReplayFast.packedGroup 6 0x100450181b9104727740d5ca3507b608844dc8953131203843938907121a2c3448488d50b9624a441181ab11670f043c34235846a1e0e31486e90f062fd211ac62903d608d4097866e90c328c41fe8a350e4e241c48489291b9e0ff451a814f0e4e241448c891707f218a40928675131626ec4aa87bb0dba1e6c36f8a370102328c2b78573145e04cc3748d3f093e15a21fec3f90cae053c33a83230f7e1f2438d8a39146218a41fe87428e5f010c08943fd8e3614ec4ee85bb188a0384494890910e622cc188852503f610ec33743f9829e26ec4aa8a3307f21cbc1bd837f06fa280c0308a8f064619d44dc895313122c8c21a872d0e8e1c1438c864913ba14d41fe8a388e5f0fe40a78a8f029e19d4430872e87f3053c1fc8a8f94ba28d2374c6450c8e2a3c21a81f300c10fe609287bf0dd20b54371412587f2195c0a78675024a1c2c38187530ea228bc51c8861146a2974334843b09d61714479cbcf0f0921863818b48824b04941c08a3706f6280c1be89bb12aa0dfc0308357029e19d44308629086a191465c8bf491cb28c46cf8a3490c30df44dd895506fe01841bd8a0307f2053c33a89b912a626245198a5d146a0c8c6ed8b23086a1cb43a38a390e0a19244ee853507fb077c6e98a30824b0fe40a78675131626ec4aa83fd05aa0b5c3978acd069e0d343148265042607ac3368bf5089210d4040812500c1202638d8b4a8e5f053c33a89bb14ba28d41918b230e5a1d1c38485351b090ff61fc8657029e19d44c589bb12aa100c2038323064228d44048a3914ba2b3443081b70c5237246da80610e0e10d45fe864517ea127c25582470e4e17fc58685631bb10fe61fe872f05ae053c33a862907f21c0c3a6866b046a2fd43238783886a1af21fcc7830e5e053c1fe862912aa262c33a8acd07f2369416b82d513760d3c1a688e50f8e099458481eb086a2fd2472ca351472217e51887fb8b76324a3c1c9551316053c33a83fd159a1cbc1fc8da514720b5c16a89bb0f8a1f2438d8a3714621e0c42f8db487fb1cbc1fc8da514720ff41618657029e26e44a98a3314ba28d43e287c91b2a28dc5188a03188a24a4493892b1212246447a88fb122e23944798ad30d56187c5708ca317821be434e84eb0af61fec26d88a108f92a3e3228647085a07ac5478d7f00311cbe374872f1a2b0e0468a4869921221a268aca35146e0d5c55ec6ab1b751cbe68a872f1472053c33a8629157a0c844ee8dbf0dd228d468a814f0c5225544c58675159a1cbc51c865713760d3c1a68daf0f8e37246da870716121c9c586805d086a16bc2e28645145e12ac55d85629613018435e81290c8a2c243234db58cd608546da4dc9959a0d341438dc89b5f1ba451a8a390cae28c46cfc727120e24244948c44957b3454374814f0c521cbc33a898b1376100455e87030e9a19ac33487cb042a11240d98080957b1ba451a814f080234544aa898b0cea2b343978a390cae26ec1a7834d02ae367c3e3860d0c16183c55e82870d7a10d42328daf088e098c00c8727026a2c346ecc5c5145d2af6566834d069e37240308435095a11942668abd088e12226e4c6291b8f07cc3234d9f92aa262c0a78675159a0d344dd8d9f1bb2010c10a821304a607cc1324d158dd228d452e814e964f2414420c91911c91cbe3748a35029e19d44dd89550f7628dc6d2835706f60dfc1be8a0300c2371c21a86a90c9a077c59346e98f7e28e43e28a370f9228c43c18657188a24a44938909123221a448b86e906ae2eea374c323029e19d44c584011a2a065c6e487090e5e210232bc14f0dd21afc6f086571469378e38e8c489bc31afc1918ddb14721b245198ddd8e362c8a6edc719189136fe38187530cd619a451781fb087617144374acd8e261c246df46578cae2026624871d14b91ff66ba86d700da202448987fd159a2f026ecc2510086367c38987090cd536d633586691baa04be2248447025d1ba60a786e91b6a0d5c1c08a371b8e195a6e8c4350c99371e3df8a351b771c9c6dbcdbb120936d635f8da50cad36be224844701022a3c0c0834e9b4b053c33a898b137625543a887bf146a297438e87b50c5219ac33482150892111c0408a8f031a0d3a69ecd3d00d9366e14382649aeb15f466ac3770ebd2f063ae875b06ee0dd42bd804c85530aac154830c975f0f0c2e0878895e302e41bb82ee952b0544177412f81022a3c09748df97be23c2097c12f069d200e02688c91005234638a834e825f04bc00c48af8ae628ba455c8f311ea2342437c0e1062231fc2924807968222c23c1c753145e16d42b98ca68caf1b0c51c414f829e0c8c51a832113ba0c54501878304420f6c32b8a3901c21ca4481892510de0c3c4c489531372243446a882307820f0c64a81ab8b761724036880d100e23ac488883b0fea010407b80f9017206aa433c2d505ae08ec337871310bf18c43f94657866626e44a989890f021d4432b80e10e52242c481890d11ea249446a88df10de22bc4118311061e0a9c42f871d146636cc6c08441087e219c0b88bc090cf03e407a8041016e1fdc3edc7db000921866d2840690bf03844c589b912a626244dd87ad0f5e16bc62e852509da13bc2758a2f152a1b7c5198db30882001455287d702e2244407c87f50081195e35f8c490f621c742d78a3301c21ca4481892510de)))) (q (q (ReplayFast.packedGroup 6 0x3842924d4b831a04e269fca4b0ae6290a69dc1870379345621c864a9a270ae415e81dc99f3085c3394ce180b201542d48d34999b01d403c85dc997306440754c9989a61132620c61f188130ce5288bf98d821a725e7c18d026d2f06039806f0bc12d760138d4a96970eec3c44b4994320eec19c4ad380f617822efc2e10e2d176e2ef807d0bb52a3e63f8310934710cc233499f832203b24cdc62f0cd1265e003800905d1261e07089de921324244c3875a9327263c2d4850e931f14540b3850e93170b8c27c8716930f1d741b28a070ae628124c1c0cb021925fe45b857311f125ee536875c92ef009c012830892e700ec01c867292e3220432e851d8a3a0c42492c1d5124925a633e8724921324243ad49598a5e340249bc3a507bd24ce2978bc2924b0a0c0fc4919874a244e1038911861a2ddc1ef4909942e15cc50a48ab91561bf2483c7c717f124063a98ad28033255400c48fd92a223f247dc96911f523e64ae88f891eb259447a48eb92da23aa46ac94911a923264a088c89183258446048bd928a22f245dc94d117522de4ac88b691ff1d3454748a98e36241a040c93d0101228e49e88a8911b24ec4514035804600d2015c9350055011600d888c8083008c022402d810a00b201fc085008100b6016803e808300b40204081926e0202008c0110101003e0078080801b003404040199316006247ec987003123ee4cf801891f3264c00c48f593360062475c9a3003123564bf8018919325dc00c48c1932e006245ec97b003122ee4c18018916f263c00c48a992e60062451c971003101de03b801880eb01d400c403b8076006201cc039003100d601a8018805700ac00c488d9266006203cc079003100de01b8018809b22340264005911a0012036c8c900d91f8e46487e2900323ac40047e591d61f923f0c8eb0fc11f7e48087de908724044214819920220623fcc9010ff1226648988a290af244c42b48179226205a42ac91110a9211e4888846901b24244064881923223e243ec919117920f648c887c814324940504833924a22ea0aac89902a920c644c8880904b2264412417f91aa05fa417c8d51181204e46a88b683a323d40e8470191fe1c02407c8fd0e01203647d8700898722a426141d1907a07420bfc83302fd2016418817e82ab20bc0aa40a190260282036c80f00d92006406806c809b201402647ff8ffe01323f2c801009900163f280048fc71f8c00247e18fc200123efc7df00092c3e3648da8955b00bc5564aa580622a92584c727148d2b8627e8d1295a713f4666486180422182330c61f0cc12a5e3a88a96959b1d343bd4acb8e921dea396c3270e592b263408d6c95830c9c6e64a8f85be2d7248bc03b1595069e04381a68353021c0d440bb803e02ea168c08905a1079e01081e683cb00840f2420f8062083a221c0330885137e04584de920f18c4564403f803a00fa020c01d00810ff63e283fc91d30c546ca444d80761132273c09309cd033e01280ce81a3009406840d3804a034a16cc09105b10b7604882dc8377023c0dd41c1811e0702022c0350089070e04781c2853309b414c41bd811e06f2472c03b158103ae01b80ea81d300dc074421d8072087210cc039043103b601b80ec81ab009406a42db81220b6a0dfc08f037d086e01c821a843f00e410f41f9804e07e243cc08f1b2121ce0128de490db126c69d48679a9e3532430c6210c461f5e00281e50fae244441f4823834a0f823c1c1690b5a1d1602f83a0846b03846198726824b08d451a8125079628e41d183f98e4e2dc44948a6e846b08d438d8a33024a0f2c51c86c9131626ec1e383c9010212bc1d189b912a626243c38929121221cc47d8ce0846b08d41fc81248dd321e444c892f14dd08f657c8786846b28cc11a8a35024a0f2c51c86c9047908d611a865786462c8a1fec74d193108d6092823507f30f2c51c898b13760f1c1e4808107461a0c31486c3089219bc0fd8c2e848331744ee4235824a0f2c51c83a3146608d45888a34847b0e8c67c423b87462c3a11aca33024a0fbc1e58a3907461b243c38929121221cc34687430a7606ae54d89dc829f1064337412f91ea23a2092c23507f2202468a823507f204940a78675131626ec4aa823d03560b5416b823b048204bc32b83fd0e0636243c1465792aa26ec4c5814f0cea04941fc8235047a06ac0978629048208ec16b82d507fa1c2438186e90f060d3c35c877b17e605742d243fd9ada1b9a097c2d50ea21b7438e80810f5e219c0c6812f05ca0d3a0d5c9bb131604941fc8235080e0ff44048657035608f21fec6df07f908f64dd83f9046a2024092865713162554201840505aa365450183fd147208f43a28822847b26ec4c5812507f208d4202840305aa0ff451c880904790ff63a886dd0e3a02040c387ae846b08d40a783fd146a0dec501867510c222644368b431b6121864878726847b195c472423587fa0fe40928657029e19d44c589bb12aa18a411a870f0e061e3c3a687cb0356218416a82d70dce138c2248d6d042608f46b08469086a2c220d5c1ab147121861fe82350e9a04943c787cb120e28e211ac3f907fa053c3148675131626ec4aa88610f821f1c547891705aa0b5c11a87090dd21e0c1a681eb1b352a3e51c865703570c8418a89dd0356280a48bc7c114720ff4483c6571b2a) (q (ReplayFast.packedGroup 6 0x281c2dd8789125e1fc470e4e638e961dec73187789cfb025c1874c43839e0ccc6218a4b149225744e18a3109ea16347278d6f148e39ee2d78c929cf31b2473bc207185d39d629d8b4e9ce7021404482329caf1d2c4b28e5697172e2c2f64a918e962a42738c6c9144d39be3a5859317e139b60ba830e9cd71a2c3264e69864a2f2a733c53b15d5399637a86f3058e35b2731c6bb0ec539861ac819d07c13656090882b108607926b8c74b17e5310e0e78c431ae2365452b4e5f830e101a72ec011001a00e26cac5bb1b29394e1778143067536566ca8a529c3710dc28b4d7186661d2c6b8896d13a628e427a858d0ef61ddc6b7829317e6394c1cd4d719ae2386a72cc1a70be135c63a5858d0ef61ddc14984f51a6a0ccc72c8ba90b5e35c4600856300a601cc52c8e5b90da145a72cc74b0b1a13d469a853f1252383c6978a291caf272c5f94bcf872a2c5c55a84a90ad62f3c28b4c43839e14fc6218a570b7627ec5a58a37125232247078a2b077631e41878a4f0e3637a407089e69c1f24bc3f88927107a24a443483ab06b2383a72ac04d118e1602621c3331886274c7278a389887310c70dc5bb1c3535be3a5877b0eee35bc2b34e1b92aa26ec3a5853f17e628841d583591c361e22621c3331886393a729c15b02ca15ac28b8e51899e21b2621c74b0b1a1dec3bb829306ae0ccc0278bc107363004621811517323916722833a9c9f1d2c2c6877b0eee0a4c27a8d351ae2393c0b28061156a15ac5e7c0a5179d393e27a858d0a5e144a726c207191d392e3408bf49c9318843118a729c8f1b0c53b4e45906224ba721c6c9148939063648a769c7f1b643c34e3d8cfe2fd271dc4f30fbd38e64e2899510b938de3128e3589e22202719c205040229ca718c6490c8a0a440fc4e2f9c3a27e2716c3611c57078c1764e29859e2a2a534c8a11821073e0e78a391b2229a45a58e2792522dc46f64b47968e240a534ca691471389643f88bf04ae0ce2534c68b14d1388e2758ae494d328bc6c884eb15ca36445348813125a2d2a534ca330e3618a427587210a3e148421d822d1c0a19bc35f82bd0f0a24a4406841304320af401981c501c61f6c44d86e7095e110a0e7c1cf14d1387e5758e1798f2293a646c7f1125d31e65a583bb040e32320e7cd91039e290c50784eb0d1631e451683591c32294430f8c7b10ca0bbc2978437016a1cf4383851498f313ac70b8a510c3e31e44f48533137d073e6c881cf13d6281c50284eb1c3e28041d58b99125232243458ae90e36388654c8a089c3f2d2c4948ae5179a282462e871b1bd2275a0e7cd91039e28ec2758ae51c32291270ec2cf07bd26fe1928746839f36440e789bf14460eac1ac8b991c3724a4493892f10d220f43f88e0f85de0cec41183e1028202640b681210176206441549bf969624a46448c85137e28f438d8de9130e37fe1dd830e937f27cc34589bf1bcb081c33049bf937e1c8421d8d391c1d073e2758de5128625e46ff89ef07560d645cc8929124e24bc4348bcd101a20f43f8851f06720cec4118413039e045c08e87d9102a02ec1774dff95ca27dc38d8de913aa36e66dc8b4a95cb187c5724de589d637941d58359173224a4493892f10d22f34406883d0fe20bb4177851f0a420cec411802103c2025c0198413022e37fa6f2cde51c3319fc70bc71b15d137966f2861f144e187c4e384eb175224a45e6851f08761a2c2978e0f886e1d1c235832500813816314867f0e3619a2534ca69141e27ac5038a0b140a19f43618da294d336447028a55148613ac3938905170a220430e8e0f1832077c70a8a689c1f13ac5258727120a22044818bc90a3e104c290890d0fd626844b5861f0c4e317407280e30fb2001441a8e0e9c13104c25f86971c1205d42a94e158c3e382e3408a509c13189c34b86c71c1538166c88e05192627e2702cd911c122d2c4948b711c2238146f54e1192d2291a702c92916e21c9c49787f11c0a20f45c28963133238441d5835910460bbc19d833905da045c08e81c90176205431287d89c231bfc31286271c21384e06485189c2327244cc8963125a1fac4948bcd191214841dd8c5d01ca038c18687df040620e44058e0f89b6355c2f6814d034d383627b84310851382e2a9880b023a1f7a704ce05110213ac6ca8a3e9c0f240c5858b4a9c0b249c5d44e038c522e7a6f2c4eb1bc937e62758881124e1e24407882f102631ec43288cb1a6e37e42904e0181e217ba6ffc0bb0fc2206a575c71b15d537f662e89e89bf704745414daf81b636bc1764de98a6637a26fcc1791bea00cc1de8785097e34f46fd8df90a9937ee2ba857118220d841764df9866e0bb26fbc3a514592b8e25f8ae3088537d604580870be537ce58b87789be326fc008800d001e22da6f7c35912330b3c48c4ded8e4e28d26f5c727147d37a619287409bcf05bc04e8141023d37965a58de19102249a6edc1a71ba71f9441d4dcf806612e4002c443000a227a6e6c6850e7d372630f88809b7f1f7c4524db58b6228126d8ca310b6228ba6d7c361150536a641a81a69b4b13ac2904d9595f22d2a6c8cd910b76171451d4d91949616c452148e391c6291a6c4ca470ae628fa264c4c909a611b26c2c3a506be0f7a6bfc963148e26644e489e50bde17b40d0819b1adb137426d885c9ac303341c783029a9b) (ReplayFast.packedGroup 6 0x143ab87cf0dae27244cc8963148e27e41ed836503fa28fc6c485b51d62333c1df83bd1236245448f886910662c2c3f58ad505de38b40f08ea717151b5e00286d7118e0eec75b48c78a7e231a36bcaf917a907f61dd8e53077639b2002ce4712522dc40028e1113e900160028e271c8d00162dd8e471db63b744fc81fd000a27e40bb87d3147e0f6c36b4c838aea3b3a36bc92709d6220432789c912c624a45e6851f082624a45e684eb0a3e148449687eb10d238b464181a70ae22a2441b889b088624b43f58929179a01a474241a78bde17b40b781a709ba374a002c9f9000a07f663c8a4c800b27e451f864f1aae24a44348e2d08ee26644b18bcd10a2249c27585211102147c06d80df08261b5c03582c7000a07840fe822e8daf03bc4e4899912c624b43f5892910d235fc6b685710be6304407886d70fb1355e3278a3f1332258c49687eb12522f3443489270cea10dc5fa81df09d637e417885210a3e38dc31380b701e2355c0024ee187563b7e1ac88229dbb2be47234edb9c8e24a45b88edb0e4e294a76dc4f51c8e163457c8ed71d7e279276cc4971ca9320e49687eb125221a41b18a9519060bba76bce471dab24a46448ec69da717cc26e8e549da318944404ecf822e1532766c6d3149d3b2e0c6856a9cb335b472c4ec9834e20ee400883a9d8b21b42b54ec3834e17cc24985ee84532e1417881e1045203dc06d87db09da2204209851e9d77056405280ce976b2ed43934c1f8a62307a700c83d1121307e27a874b0b1a143c2898c010ac6056405281370836126c03e8484976b24343f58df4952b0d8c54a4b9d892e2a2236bc1e105e111de1b18c1e839f1ab47324177839e05dc50789eb140e280c23b8a050ae61b5c5ce8929124e24b464487eb1d891b5e50189eb0666282c5ce8929124e2dc45a08e01121111de0bb81cf141e280c4d6897d128e281c4f5853f1d863aec4948927125a32246428b41107a21043f58ec50af615f41dd8273151230444138bb5061e0c3406e80d91d5a07fc101833b0fb229c43ac86250dae11dc34e4bb5877609cc4eb8533176909ce1b3875d04e60ce25dac9d7077615f42bd89ad128e30444138bb50e821d1c38d86751a5228225dac325061e28047568bb49d8b2d043af875b10a60d9c1b485bb1d8a3b1e1dd8a9a9d8b28044d6894713ae37a438d83bb1412081c18980e50bde17b40d384951ba53b0e0bb8a0b15f23aea700c6a91c021c9275dc1771d76283a760c49510b93afe2988a5a9d7b1acc3ae4ebb97aa281a700c6750cf6380c5044a818cf6081c5408724973b281450385b51695150e1af882288e726bc0068011001e23520bbc1cf02ee150c4fe83651a7e333c48a887b173a290c19d8117023a247c3f58833123632244348a4b05da38b417781e11b2211cc700830e88e727444d0896b0176205440d87d90fca13ac239854a9d5f1c9433a867b1d6629425ceca391a7e333c48d8b71179a21a4521836505de02d43938a551b222e7466889e8973b3abc38383a51bd228b22a1c177039e150c4fa89f307763ac22a1c177039e0d945ce8a3b07763aec4328b2110f62c2c490833b0f12150c6674ebb87763adc1b282ed1c5a077c0f08ebb147627044ad899106ca0ccc4848ccf0d52125c2bc87ff1b221e242758929124e203441e861d0676191c08e867f0fbe18845224eb79476291c75b8ebb922a2c2c75ccd910f113ade1b28ccf0e4e3ad64828903107a2c2c19d85430f113ace21b8bf49b5338dc7474b8b9bea2e2c2f78d3d029236a2753cea7016e16d45c585ed14e22a243ed848d09e2152a758c5730b6a333c42787889d5b05d404e812082ef05dc51c84f5039e0d944628a551d5a246c43482ef016a28e42978e969d5f14cc74b4ead947213d44628a55199e28e4579c52f15e53a4e0bc817101f12d9e0be85b914e12bce2b78a5a918b2d0c667856f163a0d947498a3882ef14fc0e78b9d13ea0eec4e0895b13220d94462891b122a21a443d8b0b05de0cec3c3878916d2050c04c86d902ee2d9a462c365199e1d7424b8af30afe051c0a8833b05de21a443f457f8afe1f9446248c796860d944e0895b199e1d7446381511d572c7417748c7892e15fc46386b300992e760e783bb17393a9600788bc9d47003c47a4b9d973a3a561b28bba9ca70d947294e6d973a14fc1b28ccf0ade15ec74a8ea30f1224a44938869191220f4576833b1cda3a22751cea3176e258a751cea31d4a3aa639389989ca735d448d891510d221ec7294ea79aea29b45784ea58b7e17041b28ccf0eba15ec5798a8914e21b643c38929124e21a441e8e8906753a8e1b2890512062d045c2883d1616333c6ba833b0f1215ec2e08e889d43247c3f585ee9d3f025c27785209d3b1b5c69e401f803e007474dc0e101ed3a6621b864c9d2f10dc28a4e9586ca27244dc84f50e4e24145c28e9385de3a4605a8e1a90d721ac5bf80f69d1f0bb471681e115053a36277809d0a413a2e218850e9d1338b417787e5013220b40904e8782e217ba742c1a71aad39fe34586489887209c6084af39c5a09cc57988648d270ce43498786973b2e7448a44bf897e147a5c5c5bf1715073e0e78c431cfe283a5e7c74b0b1a1ddc3bd84f5179e35ba73fca0d13d60eec73f4e838e3619ca740c6c9141139fe4d789490e962fcc73183571402))) (q (ReplayFast.packedGroup 6 0x1ffa09fca3913fa1f1451682cf06b204fc248cb85112224da09fc9fd0f8a28b4167835913a226844b582ef05da02d40ef813f0d3615bc2c68a430922068c0bf83e50fe2235a248ce2d059e0d643f084911196223c2f685ef07be136c26e819d074e2172248c2ed03be20cc2a58c7b0a9a105c30e811d1d1e191c26e84910cea22ac2f647e186b20bb40f082ef059e13cc2788e8f0fc2137440d85ed0176235c3f88a8a8d37386c3888e84827f1f14516835913fa0bbc05a82cf13a625b4354876f0d721aec030813f1c3613a434d888f126d1a6e1ac82ef17923a7c17681e1059e27444d0896b18f6147c312861f08763a3c3f08a5109ba206c70280bb0d7e2a2c68486f881e703cc0028a38882718943ef417f834605442f740f3800a295c0bf80f2845316346c8417f800a29544fe81770fa608a44f4817f1b2103ce0028a5502ee1f4c52b80f3000a27f44f4817f0cfa1c944828b851c5a24343f5887d1206001452183db14962f244e8896b09d6320c63d85210a3e069c2b887ff082626844b586270d2b038c3ef417f8cfa1c944828b8513a625b40bf858d09ea0d5c58b82ef0872073e05a851682ff16343a589d312da1df435c86bb00c203242988d0481e7001452a89fd0cfa1c944828b8514ae05dc21b80f306ae1dcc3b882ed05de077c05a864b0e22145a079c005149627f452a867d0e4a242c4828b8508ee03cc716890d0fd633b434a81cf0236066c06f817e839f24145c2847712d62744485843712062f24676890510fa2e144d08e3709d6147c34d8c7b0a42077c3138daf1c12073a34dc90309d631ec30e8e150c911a56525843701de295c4e8896b148613d43a5858d0a2e1df405a8ebb0d521ae41788c010ad6077c26784850c56192434a819b1da617ba34ac9fd14aa19f44e889a112d6292c73286c11c1503ce0028a5502ee1f4c0798a57066608a46c889e90b5e307a114c0ef0452364219bc1df154108a671385af0e9616342b38ebb1c3503ce00289fd0cfa1c9448687eb12161fb44828b8514ae26844b58a4b02ee08a417682ef03be02d419b843701e627a429885190a2a1dbc388864a81e738b433e84770bde17b40cd80f31c1e0a9c1b1c29d04610cde00289fd0cfa1c944828b8504520bbc716890d0fd6240c4858ced10fa20f44e8896b14962a5419b83630ae21ffc40c80bb09e6026463d833d0d36154a1b1c9fd0cfa27444b58ed91caa124c41d86f2866f2e144fe8a9505de02d44e889a112d6292c05b83370ae236a219bc56f148613d470d4229800a27f433e8725120a2e14716890d0fd621f41ed8a5713a226844b58a4b06c60cdc11489e90d2a14c421b89231486153427484f309e2145405a82f103c20edc1dc87df10723962682c4f50b1a144a491c4f50b1a296a34ac00513fa19f43928905170a38b44858ced120627444d0896b1496341419a833706c6210477189230a8a31ec34a83b91cc93b8e76c8e55091e1a8a682c00504520d8c4fe867d0e4a24145c28e2d121a1fac41dc2ab13a226844b58a4b0d8a20ec2b88a8917170ee4538483b87b627444d0896b1caa124c1dc8d0484530d8c4fe867d0e4a24145c28e2d121a1fac4858aa70fda33b44e889a112d6292c11485ef0bda066c70782ab054e0a74732822f0d52077c21b864b0c3a18a432d8a508453292c19a833706c627f433e8725120a2e147168903121633b44e8896b045215c45c589d112d615c43ff889d1792268471b883b1246151463d86270d2a1f7c73280b702f20282491c84110fa154c37f86a6907727444d082ab0d821b14538817908861492114c56f06c619f43928905170a38b448687eb16fe240c5e4890b19da27444d0896b14863b6472a84f5092617cc37986fd03360aac21b85170d8a02d41148a70877f20ec0d44005877e05dc00289231d96292276dc86905dd3b3e29d8bc29ac71ad4379492386661f1451283ab06b2248c6b14ecb877625e45374eb9968221c275bc9271d4f2d045dd4e858d16191a736ca6d199d394e53682ee9c4f13d46c843bf8b760efa70bc2cb0d6e1bd2708cccf193e17b2707c08b1ad934166fa8ec90be50efe1df8b4b12f3249c40acb411d290efe1df89f10b760efc0bb800513f61f144f783ab12f2250c3c48929124e24bc43487f11dc234144f98359075620f419d811d022e0ce464782ef03962052682c92f0fe23b844ea853306b20eac493883d0676045427a874b0b1a15ac2b38e510a1d0efe0028177077e341451b4df9864a340638d8d009a0b1f146824dd387560d6416783df1247248c4474d05988e24bc3f88d571441340629d8d008f9f104c22143bf877e1f3c4ce8967148216d46828a2b07560d643c48929124e24bc434883d0fe20bb4177833b1dc2078408b811d1029341600283bf0f9e290468289e7064a16d436b8e169aff20cc4654d059daa34125c5c4771c5a2a223e7c00502ee1f3c49787f11716355e1d58cf786b238725c5c7c51252322451185b507760c3463c81fb144e1c6c2da8929179a1a14275880d0c3a33dc33748158176205471b87d88f9f1f3c1d58eb88f9f05dc00287c50f9d25661d58788918f131c27347cf9a0a288a1dfc0050a7e0eec1df8b991252383c6448a2b1536279c192830d040e293c36bc71b12b10efe27a80050b1a0ef62978a5a83fb3b2c2b1400582ee) (q (ReplayFast.packedGroup 6 0x240038e7f11ea3cfe3898029004e3c8e393890516823c8a79ec3cb132d3c460058009000e39fc39388f49e1f3c3c78881be846b002c00480071cfe08d447a4f3b919231ac62e4f39849e094c15782da9e6f0c9c3a0497b92f60bba79ac7c91e6714d439e486b90d60bc2798c68d08b93cbe2958d449e5b1ebc4b648c788d6231c2374f2b840e22f2794c2bf07aa3c9e03e86e49e4b0f2c3df87ae9cff1c4c01480271cfd3c8e3ad8f218d52192a78fcc7b12293c76267856a9e3714ec0854f1992923c5e16f88ba9e2b00240038e4f87220e04174493d927a002c004800701c20c3c43b881318ba13ac00c8e4f116d3c4e0e181bb0bfe3c460c287ae9e1f061c0df4f0d872e1dec3bf870f05220c0234ac2070c421a541884f0b863e3c1606583029e071084263844c94e710fc2208a729e030e5c1cc8060978b1de43bb864702d22f1277ec0b50a251cce3998df7886e28e2549c41908991cd62dc8d4c8e670bac38d8a510e661c0c38487050e6a295c7828327064a27f451682071e060dbc176886514fa0c341d183a5143e192471881ed124a0d341aa815b07411cd638d8a510e661cc438187050e6a27f47818a93143e19146fb877b13a625b435d8d5b147137de10389d312da0d5c176886514fa2d3418683951bed2a4e38287330c8a274c4b68a9307162d32549c7350e0a1ccc39887030e123bf43bd47358e621cd438187090e0e0c8c1938a9314593bf617589d312da19245a6892502ba0d4a549c2eb13a625b44f480e11dfa2a4c50f8f0b10e20c3c1d18f0114713c2e77e82eb13a625b45c282ef06ae1de43bd8a390a2a356c75d828706a52a4e1d28359061e2a4c4384f058e0e1cd44f48efd01c20bac38d8a511e0a219453e8a3906220c3c28a898f040e0e8c75d89fd06463c1c784ca2d074a287a783c7030e120d3c1aa828507413c16399870505e23c0e0ef86489e0314542878ebb1ab63bfe1a7828506a93bf605a851514713bee1af891891bf237c3794ef98542072c12e4ef799620d4c15b8d9a9deb07d43234ef3859e19f437d4ef1861e3b8c1d78d3c9c431d743ad837306e2124c7104eef830e06ea776c9c3001e003447c4eeb94fa31ec187830d0c42036406e8aa49dd30c5c5d84ee7897a3b960be8a709dc70c3c15383109db302dc1774b518a2614540b48b509da71a3c021846a950f187c5434eaf8c7e19042564e8f801e004401b4e5989da1f6a70fc025005214626e9c6751a1d2abe55782ee964b2c9448a4147828e15fa349c87f12521a4a412c82511711176765845c98f32454419854a906320c4490445d81e6327c63c89fb08ba14d42d787c30666374c72c85c513e5382e16483de9ba71b0c1dd87871252322418787c30b5e171407089f313aa161c0dc861488bb382c6e989ef06b20eac3c4892f0fe224a443482ef07c202d40cb89f10f86165c28c85130c361c1c22e873c9c1714ac4f84dd38666382c4f84c79993e03cc63c8e1f1d1e374c5154e8f8a6a1f0c19985af1cb23a3a74fc3ab19ee1b24592888e9d1f17146e98a229cb3161c3a586150eee1dec0b082930735387e11287c90a6a387a72bc4f50b06144a70fcaeb149e38261dd8e7898f3327c0798e1f18f238245154c798a6a31e272ac59d0ef531e63e18aeb1c1231e45134e1f993e03cc11285350f92387a5f8c71b0e7908963e48535044a1a2c39e87050e062d74483859d17e138562958740993f327c4fc8e1513de0eac1fc4e15993e27ec07987c713f2324c4a289ab13f617146b889f29c171f1c4a289ab0a52165c5e789f309d62b9470589f69c07022c04486fa969b1ae45a64225844a39526b6c025005225542cb8518844b023c04982250c35327e6b68e03193e385452985c51cae28fa72ac08f01261862717c033005e148a70acdaf12d132a63fa802c993f380c6548c91193d32a60798ca90666385451a4e2189be01344564e15939625942948597179e28fc2758ae5149a382e09f8a5b0d721c3458b877a9c130eac67b8c8d0f11380e0798e031adb0eec3618787125224bc5b887f11ad9380e3e38c9f1b5f240c5858e469b5314a42c184f514b535b64b48a2906b238ba64fc96914a505de32c86ff0a3d03ce0798a0f140e16ec0bb4c1f97d21fdc6088aa18af61ad43ad47f78afa0da43af417782ee1fdc3ab87d101e620e45078aa113d52fa61b38ebc95430eec3c4892919123884550832516430c3c07089d695431b5c501427d84fa1d723fbc0f3141e281c0bb8a0d10721f142dd87f6951733cc3c347f79402281c1d58789125e1fc44f582cf07c606741ef835b06ba23144958ced125221443618a03059e26b44be894715161bec26e8d6d15121fdc016820304612a2e16789ad12fa251c33c8a09027e1aa464786f9040635b2462c1a507c5080631182010cb522ae165883b8d5e1bd241cc0f3141e282c3fd8a0690330eac411413f8d02380a079c00501e627f409f8a5510322c844908ccf0ade34fc51c881b89ea0ef240cca3906ca0bbc05a8ad503be27f409f822914a91fe664f85f489233a8466742298a5e1a2c21b8be90c9104fe51c813f199e246c4348b7115aa077c757413f947234fc27a88c481e700140bb8a5701e627f43e28a2d059e0d6424887c5145a0d6417780b5149604fc1148a388fc30b3c49b42299c4e08a470d469b8ff2) (ReplayFast.packedGroup 6 0x61c79388c918ba22e469080e10046009c18881fb1e8200a401382071c7a2582793c02500460c94084478f8e1a1d243a7878f19c333844aa4f21817600940138f468f1f1d3c02a80070ea204f43d0878f0e921c3426a83cf00b206cc0ca80e91eb216ac2968d449e33002c00480071e42002c004800709aa0f3c6298f190f5e1efc47a87bb11f61f04274807d00b212143558f3d198d3c8e03d8f269e3313a401480250016002400380270e0a1c6447a84eb003222dc28b858d0ade3c8c47d4c538016002400385d91e29135635f84d50dbe0acc15e800b000e0024460861f16aa23d433b8023004e1ca44858aa70f4a196c4a28f2b04992d56012800b0012001c013822900312cc633c8b3095570d5c6dd47a5840e2d544b444d58d7e015c014800b0012016400380270102135c26a84d109961b7446082651e321e9438587491eb51e960058009000e23045558f2d0f492aae014802318a51e9600580070012230430f86bf0052009c3d287af0e0a19243478f4c8f4b1afc0058009000e0e8c3d28aab128a195c53588f49557081c5554f5d817600940138391060d3d3600580070012230445e82070cb623845538d2112160c341d187af0e321c8c47a4f4786320c12796c00b0012001c02b802900b2009c3dd87bf0d7a23d4326867716621a3c4a24f198c3e002c004800700ae00a402c802709d23cb47a388f50cee3c643e087bb11f61af479e864d1946246c6428f2b0cb53c6679680bb00ae01540148059000e009c78c813707961ebc1a6870507023d6a78ccf2d1e313d1e7968055000e1c643df87af1e320f2c09b4f41928a0c8c348824e9e7f0dec1a64f3d80160024003856f0ac625fa796c00b0012001c790c74f1e293c66274800b0012001c2b68f1589d622da788c61f18f63b264818a6296631b0430f8b309cc31a3c324497785660b623c5c3a30c0f16bc3da42f5875239820a5c6cf0f1502ee0a58f5d0012002c003897711fa3c54788890314fa0bd418780d7061a02ec58580e501c225047a68f1912da2da430389410012002c00388fd127624d40128023032e3b2408482030642251278ccf5d0e1e1c243dd8f3d0f5d372e0128023037214dc085414b9b96052c3034dcb9b96181e30389549cff03844644607801600240038f11121a1fac7ae87150052009428b8e7f0b1a257445b85b10c0d372e78882f5120a20f45c281490282372a78bc5311281372e0058009000e0bbc4a4833b1e2d30561f1814b07bd265e3dc8cf492ef3cfc4cb83db1e22240c53e82f5061e0c3449a801b12ee30546e580e51c1d372e17a800b0012001c788890f0fe2068c1f0835d06da3c6260ac1fb00ae008c01382970406083416d8945182a25824bbcf11121a1fac4bb8954932f0bd4788890f0fe20b347b283de92ef3d7438a8029004a002c00480070a2e16342b788b70b6217b217ac009000e002c17a896d1eba02ec387870907461ebc3dd89510f6a1afc788890b19da3d043898029004e1924325868f0d52318c45e48178d9e16fc3c242f5801600240038f1112162a9c7a087130052009c3248f2b0d02310446040bb9e22240c58585af01762ea44b640bb8e2600a40138f21017508d6084894083071eec3bc40bb9e8224ec49a801b1e22242c481890f19da29f43f880bb102e0e8c3d4830f046a25440c18f5f0dea1bf41f183df096e05bc0a58f651a7a383c41a80e10351060e3d4823512a23c444818a7d07460c340fd8f5d0e1e015c02a8023004e0b0c16789450492060c2b782f50ef5060e01180271e22240c53e83a3061a07ec16182cf128a09241668183061e064c48687eb0b5e03844a0831b132e0f4404085d312ba17bc2f681a31ec108d67ae8f3d1e2a08d44bb48178176002c00480071e2224343f5890b19da16bc7ae8f410e1e1c243d686bf0dea1bcc1618f2d12ba3d1c7b188fd1e2a205c3bd81971b953d8e788890314fa060c1668f60902f205c7ae4f479eba002c00480070c0e065c0d188fd102f3c5420346078e2a002c00480070c0d02ee0058009000e3c4448687eb0b5e3d7438a87bb0f7225444ae80bb0346181e7a385ee8177002c00480071e823c444858ced120629f47ae87bb12a23d7c3dc895d121e1fc44828b850c0e24ec49a8f63059a1bf426d8f6507be0f941d288bb05be0ebc0d288d514e20bbc40b80ba9ecb002c004800706b60dac78c4f639e823c444858ced120629f47ae87bb12a23d7c3dc895d121a1fac2d787151ec23d242f64f619e22240c53e893b126a006c26d84dd1c1e30440728ef09ebf0b2415486f49ebb1c4c02b802900b2009c7adc6bd0c953d6629b86149eaf1c3c38483cb0f823d562e787ae9ea737244604f5186ca36ea303c0e30c0e3cfe4ae8f2d92aa39fe0058009000e39fc47a87150052009428b856f0b2e3cfc47d46078e1e1c243038f11120629f45e4830f074613bc29085af0b763cb2795c00b0012001c340868f1e5623027a0c71316bb19d45ae460792aa002c00480071e22240c5e48715005200946a285170ade181c4ae8f4111f6163445b84f31e9f16c42904f4d862e25da7a5c3c105521e1a7a4c00b0012001c7a3c56f1a6a00627a2c4eb116e00642c685169e870ec4186434192062c2c5b242f585ea0d041cd42358e1e1c240058009000e1eb41d18f3d062e08d44644f418016))))) (q (q (q (ReplayFast.packedGroup 6 0x1c004800b054a23ec11a896d0f8a0fcc4ae84d5128214ec1fd44d5929a0eec2dd893c87f700940118007064a044c08781af01d90fde440887115350fce0058009000e00642958d6c854b253411a82a507e625241fb8f2112c90fde11a83f3129225b4393890516e22d041dd80bb004a009c18383570d261d721f9c5e512da002c004800707e623d41b283bb1276006c6dd8727120a2d045c2883d199e09cc75a8a9507eb125c2bf43f387e614ac4aa43f38f920bac4b683f3064611721f9c74705d63cc44b642a5846a25b44a683bb127624d40058009000e25741f988d51d620d9445b83f5199e2ffc48d891510d23224585887b175e2da419d8339054a29c441482ef061e050c75643f5801600240038f4909ea00621f9c23512da25341dd80bb127624d4012800b0012006c00380271e420c1c47a83570e4e24144818b41107a2c2c53e875f0fee09cc19c8baf16d20c342bd8c11054234f211ac0bb004a002c0048007004e13541f9865111f608d41d183cb079a0f3c3d3808107ea25241f3c30507ce0c1a1fac007001600242eb88b709d6174c4bf84d3129a16bc1b2893b126a006c7128c89101a0c3430e861f03f619cc4b04235800e0024005865111f60fcc26a80bb00aa314c47a83f50f823d6c3c888d51eb21c944828b411d1222ec11a8d4b12fe31cc1a7423587e6001c004800b0ca223ec26a8c5311ea0fd43c887c11eb623547ac8725120a2d0474488bb0bee13a44818bc90b5e02ec01280230abe267c1a78c5d07f60fdc11a45f79eb21c944828b411e790fd600380090016194447d84d507e6314c47a80bb005200941fa87ad0e0e2d744cf8729120a240c5a08bc90bee3d247b188d51d1222ec670875f00320d5c28b8559069d17de2d7800b0012001c2e788b709d631746e543f58016002400384d507e619442d780bb00ae0094013870d0ea21d3c13488b70bee25241828307062e0fd44648ce10ba6175404082c109d6038462e81fb151d3c9e69083108bef1d444a6800b0012001c26a865118a623d447d8f5f0e1a0fcc2fb89549b97372c4a045f78052009428b85f71a89314e003800900161c643df87ad0e1a1d3c6708f2f00311e3e38c87ac8ca313541f98007133e1eec3a485af001600243c788f50ca213a438387ad07460f341e780810bae13fc6298f3a99cb339462e4c53804a008c629877b0a02043c1f6810a98a7009401183e907ce04223c7c7bb0e9216bc02a80590e321eb41d183cb079a0f3c04085d70ba624f44a08de91e4e16941f4877a8ca30024003800b09aa0fcc3dd85af0ca223243a480e10f1e22e44098d21121a0c3c39483a316ba1eb23c7c029004a002c00480071e8a3172328c009000e002c3dd874907e616bc26a8029004a19441d187ad0e3a2d74460899f0e5224144818b8517921e3c6298081052e3d145e4893b126a006c290851f01ca038c53986231101314e004800700163d7446a87bb0e9216bc49d893500aa0094011801b00b205ac0d785d50bb2314c08581090a42147c19080e3117a14c42d2877b06ae0e04176894d03c23d323c7c00b0012001c2eb88b70e0313ac6e446518012001c00587bb0e9216bc05d878f0e2e1eb430e83cd079e020426985d7116e13ac38088811a6e3484482830d0e5207ec33a86510ce225823c7c5af127624d4011800b0012006c00380270e3a2d744608729120629f45e4830d061e07ec1068207041603940718a73128a147c190824918a613b416a8081095e2a921f9c4d5004a008c0058009000e009c1f987b107460f341e7878f11f6341c67a88f50e3a03b45ae88c1043e1ca44818a7d061a0c3c10380e1128a2504190824907e204223c7c78f12ba0fcc7b08f2d12a91e3e1f9878f1ec31c1c38687aa8f1f17943ab83f30f620f2c4a68009000e002c3c788d51ec2259438c87ab0e9e33827b0c5e51ebf2d0c74443f38012001c005878f11aa1f043dd87bf11f623d47ac8725120a240c5a08b85107a29f41f98e8911761d443da87071e7b3d246514e878b7a3a1a78cc0e50a413a260058009000e333c632c0190ade25fc27a8d3487e7002c00480070f7623ec3e0895d1276008c00d802707460f2c1f783f3061a0c3c4a681fb06ca333c3fb8249067615ec2b988bd02ea3a223c7c0bb004a009c18283071eb60f9c3d844d589aa3c643c78f3d18c938f67b0872898cb25240058009000e38f447a83cf1ebe3d8c3d785af017600940058009000e009c182831718ca23227b1c0bb004a002c0048007004e1c7418288c1062a0c5c45e88c90e4e081c0708f61920629f41884f5f9eb62522442c7e5110a0de27adc0bb004a009c1828f4187ee0c1a79ec00b0012001c26a8f190f1e38f447a8f3d1e823d6633a8029004e19dc5fb4b5d8e0a2d727a0cf4112a93d361db8a729e83002c00480071c7a23d43948903179225740b5802500463d0427a88b70b623174290894101ae06bc7a3c53102153d060058009000e23d439489050d7e02ec6a28f4112c21c7438b861d11013d060058009000e23d4394890b154e36cc78b890d16fe240c5e48a7d12ba24ec49a801b01c2317477183110a4616e41038a731a7a02dc3fa803f01ed3cf626a878f0016002400383cf0f8217543d7870700323cb62948d449e5719d43244e3d879e002c00480070e321efc3d785af0322) (q (ReplayFast.packedGroup 6 0x1b0437a401b854e006a011c1c705d9006e14d83de801731fc2914009812e2a0a003c00b0012001c5aa88f5046a2544011801b129202ec01280271eb20c14183872b06ae240c4878a7d0fe20c3c1ef82cf128a0c6c73f40238036252405d8025004e008c0058009000e2d5447a823512a2006c4a483a51176016455e88fa83131bbc1f24059817600940138057870e0c1a02acdc9120900a63a4871680470d5c183401b846a2544012802300160024003801b128200a402a896d0762255402c830f01ae042c0cb8189125e1fc44bf83fb00ae22ea0c4c23512a201544b6802917a6257202cc02912ba01544b6823512a232244948bd280af1c343a6875319c10156014801b12820bac11a80250046002c004800700b222ec1f9805500ae0f4c49a4057933e08d41758029000e002c004805911760fcc02a801b1282009401181890216015c0844189933e01ec003800b0012016445d875103122db202bc7190ea21ce402b87ae933f08d41758029000e002c004805911760fcc02a801b12820094011893581da3c6a02bc7510176015c004807b031a319a02ac7190ea202ec02b8055037e06140c08b6b1e1d0fce003800b0012016445d87510052257400d8941046a0bac05d805700aa009401188f50e4e240c486890f14fa1fac3f8895512fe0e8c00c8e1f0ade0fcc0858197037e06042f78935069d0fce4aa80070016002400c8e1f00b222ec3a8823511ea1c9c4818a7d121e1fc44bf83a305d6015c02a899f07e60e843b987af0e0e35124bfc0290036250411a8055004a008c18780d712fe042a4aacbf712a930361b58e2a84eb0dac176827507bd2ffe1b58c2b05d92fde00d8f16926b24d41d0497f832e06fc0c2818112fd016600d89410016002400380190a62001c0058009003201645fb88f480b300a400d8941046a01540128023000e1c646a280590e1a1edc787810b01da267c0c787ae97ef08d4175805700aa0ccc1cd895106b20e9400d8941004a008c39385f71206065c53e83f302152db605d80570012319a4bfc23512a202ec0058009000e0f841fd835712fd2dae1a787b707412d7630e880c952b3324448497f869e22ea4b2c2bf07ad088e1b783b1125224bc4348c890fe20bb41868223127524f62e28c8e92770dbc1ef45f78e4e2db41f045118e9a1df2014c02912a90fee1d28c1c87e708d44a880bb0016002400380d701da0624187818f074a0ec445d8b6b12d900a600d894100160024003852d0bee23ec6a28e1f0ade08d44a88025004e00a4114896481031a1c3a140298e2200a40138c0312362dc479587248037006c4ae80810ade002c0048007003214a470f408192aa006c4ae800b0012001c0148025010222dc27a85830a521442040c01b12ba002c004800707e623d407782eb046a254449d83b112da02042d783fa810308d44a8893b076225b4003800b00120e9445d83a3003625741f988f501de0bac04083fb87f6303447d40818ea214fc00d895d0016002400382eb046a02ec02b80550ba617546a58081069e0d5427583a1057231743dc8de31026230430f880e927724ec07084eb19c924ee2d7893b0b8a25b249dc01b12ba002c004800701de0bac11a895107f623ec0708d2687f7015c02a85971ada1ee43a48d350ef61c1c7b0839b1e261ebc30b83d107a6132c040401b800e0024005801b11f60fcc47a823512a20fec63a8019126b24f42d888b687f7001c004800b003623ec1f988f50e4e240c5e4856f12aa002c0048007127a34d445b84e91959006e0058009000e0fcc47a823512a21c9c48787f1121a1fac4828b85168206942f2836f15e20bb44118c2b075a0ebc1fd81a5127624d400d8c750eca17d425a8ec087e7002c0048007003225fc1f98a9492ff08d44a883f312ba02ec02b80550016002400380e1003224f445b84eb0b62339c290896d11721c643db87491a420c3c1d183a50f5e1eb445d84d71a96364c2ee43f387e614d411a8951000e002400588fb00ae015417583a101c202ec014802512fe15bc00c85151cae1c1c3868d2707460e941d888bb12da0d3c3de8d4b0f5d25fe01480250a32255211ac009000e002c11a896512fe006254ac52f00b30154014802500b2145470f84f50b5125fe0128027045125863e4894d8a6a1d1a152c2190ce508d611a896d0016002400382a5117a00a4013894d1c9625824a6c94d0e4a242c5538d28929b00a401386750cf62fda0bdc3c3061e05ec3c4465186ea3af226ac3c301ba0c3a1fdc00b0012001c63242a5854a1d5c02b802900b2009c34786bd0c990a96152823512da002c004800711f60fec46480070012002c47d83810e9a3d643928903179213544ae80190ca224f445b85b518b924f601480250f231634349c4f50a2d19460058009000e13a469a858d1e2913560038009001623ec3e3877b0b2e25521fdc3fb1eb21c921fdc00906420a941c0874d0176015c0128023120629f41fd810909aa0fc416a87f289ab002415283810e9a02ec02b8023004e09240fd830d074636721fdc90314fa0c8415283810e9a02ec02b80230012009c06b830f06220e8c0fd834d04920ab413242a5846a253415283fb09a917de003800b001200642968d6c89ab001c004800b11f63d740058009000e23d446a896d077600a40138b11193e25843418bf487f7) (ReplayFast.packedGroup 6 0x318a0c4c1890be53c56211844c9e2709e41ef4f0f8f721dea786c58d11b931de049808d086e11a21a2c6290c5601cc2268345012602347608468868b31dc30e86750c52271c1a289cb0d821e92781c6751a313c0609a83529dcb1a3c1294d0b9a16274a760c43713753af61ab82f2868b1c441a283bd13753ad609a856a980b02440478c049d6313ac6f086ee8ce3375410c41138e0a19c2051c1110226028c0764d0b9a16271c3408c131375342e7588d0b0e46193c049808d00e619d47444eb18b76270c037807100e617146f8808f0b5e024c309858313753a3e06585129d1311b4549846e9aef02440478d769cff0e1c736c2df069938066948a1e926f0e9449b8e010671392e182830102ca392a731c2df060239761c1838500c1393e170862d060a0c04323864902ca12a4725c29300c138fe14e8e3e95a31a1c58942858e061c241a7835502d20a14030417795a22f240bb4e3b863a0c7c0204e2b808211a2712c2bf07b201f43734e1f8c5a192a703c4ab02d201826f9c4f11c75372e16f8f049b3b0e243bc4d938ef61dfc386870f1ae3145c32183069adf0f3c3d74d6d8f761d2436f83cd0f5935763df88088bef2d0c3af85e90bed356e3c38b6902e60a7c5384d59888e00ea6a8c4f51e3a3002464c9a7001e004400688c89a9711bc781846a9a8b05940674d3593d62824500891913fd349e166885c99cb01c4037807309d213d428f85b11be1001e0038f0099c3001c7474b4d800e2d325e2c00717892d460038b50999b001c6b74cc9800e398a548c007152132b60038e5c979f001c5e74077800e01da03ac00700e901e600380788073001c01c403b800e00ea4b9c00712e5327e0038d5a98e7001c6ac4c67800e35c2629c0071aa12fce0038bf2920f001c4834b17800e2c5a3b1c0070ec52aee0038aba80c3001c0304ad982d205741a842f78e121c4c56c403785ee1c5401b83bd11e900de0038079006e1ae424288a3169a0bdc387871518a6319c21b85290a2e33340ac856a98cf001c03c80370d7212144518b4d05ee1c3c38a80750a2605640b2856b0ef633343dc85e298a7001c17b80370d7201e4242870f0e2a158c45b84eb000e314c38a803b006a01e452d84370a52139c23487230d023d4c4824c4f8b8a1e1247cc531019d0bde003803711461aec6ad4037800e313c47a8c5305ee165c47c8723121a1fac4818bc900f2167c273858d116e15bc01b803b006a13ac2d885ef032e319c7a38c5d1191313e00382f70b4201d42cb88a30b3e313c0df88fd11f201e4273858d116e15bc3878037007600d42d88c670a5e11b434888bd059e042c46481a50bde235c3f883e5118a0d5c1d887790f6e23aa627c0070e1e1f146f942f78e1e1ddc3be8e4f189e1edc3e1800711d61c5403a8037114614bc289850f02ca0bdc2198061037e235406783891582001445d4c4f8e1e1df438a88f5189e386a632c28b05b5314e00387090e2600e401d86750cee314a627cb1d06ae02d417b82ef11a92ec6697889296d7056c09b4b558c3e20324cfc4390a2d1da6003876916aa1eec47587c511ea1f1c47c839100ea01dc03c8bb111760f641dd8c6516d61df44cf86e70d8629dc4948bcd16e2313c45b85b518e61c4c18184eb18ba006406588c898e7001c47a8039007631cc38f8cc30cd931ce0038039007619cc53188c098cf059c2d2850d0a12119a4cfcb550f761f1447a8bb111760e443b483010e261c244cf4c538cde23024cfc00711d600e401d807700f21b9c3618673133e29da5b5c76916aa1eec47587c511ea0e445b58c530601319600388eb007200ec03b80790e161c0c373867318cd314e003876916aa1eec47587c511ea0e4403b88a316d60a4418181f5169a0b640af84009763001c3b4839111460b7c3a68bb10606314c3be8ef702b22d32629c0070e9a0b7c03a88a302ce313c09c835305063192627c007114607dc3b14769800e2d543e388f90f7623ac3e288f5072201dc18a831707de22f433e872b12062c2c72388bb05be1da43a6834d1b361df23b4c00705be23fc03a88a30ed2313c0ae8139069a1d8c1418306989f001c03a816701a2163445b81390b6a23fc5a588ba96ab001c1c8807700f2313c6298319062a23d416c828d0ef21c2c38187490e9a23ac37388bb07762d52633cb111181314e0038c4f072201dc4518c5318ce1c3c3bc828d09560b64030816703ea0c22633c00700ee0c0414481f505b1314e0038c4f072201dc3bd8f0d0e1e0b640fa8300989f001c1c888a318ce314c03a8077189e2d343bc4c67800e314c03a80771146016c6278ba518cb356c00c4c4f8e92313a629c3910806101c18c8315062e23d445e867d18a6058c73781b702ae1dec45b88f911fe1d2445d88eb0e5616d47034c53800e0e4403a88a3037a2d3462a88b70ef21d2447587250d862c362e28b0c989f1d341ec4c2b82c606f260ec15d02712fde6ae872496db12d47724b6b800e0b7c45d83bb0e121c4c3c0807700f21b9c5aac6c312e61e1c4cfcb6f118125fe2dd85ec92db1ee4627495d86de1d924aac523097a14824a8c53515d525267368ad4928b17145d4494189d616c428f493589d6171429046ef8b8a1e221f9c4eb1e9d0a9e3e2873e82e705c40b98788846b134424240bb859e0dbc6be40598eba009e5a08890804b))) (q (ReplayFast.packedGroup 6 0x2b32027c9b700e601c4037809308e623744e1834500a2014c02789ab0d1e26ec21b8c770122192421d81df0d7a1c9c786890512062e145858bc9188e3db44e985170f761d2405a8ebd0ef5013e027808f182502461a28b9e811f013c039807100de024c2398221136e0d1433e808f136602443dd8749137610dc78686490ef6077c7bb409181261c8446e8838811f26dc60289d311ba270c33e808d845e1c92041c67d0c3e1e92027c96912062c2c0278ce513a5013e027807300e201bc04984730d02271c4b4890314fa24145c282210e4226dc048808f011a0cbc1038311061a035c1d18083139e1eec203835705de02d47a389ba810701cc038806f012611cc34089c711ba270c4b4890314fa081c188830d02f2242c5538905170a2d0433a896f010624e447b86b705f21ad458782010f4a35d47c742f980e601c4037809308e60d9466782ef0ade3d7c74889ba809f26dc17c807300e201bc04984730d02271c4b4890314fa24145c2867512de0244047808d010601440278939040e0c4418680d7074605e4200840906ae1eec17782ed139e0e7c05a809703c6078447b833302121ad458789a70f4a2bc43108a8285f3024c34089c711ba25a44818b0b04421c844e988390d9226cc68b88dd0122023c200888b081108be4818b0b188d024e65980930d02271c360822f136e024c4e586750e56242c553890305f229f434089c70d1e26ac4b780831272080410387a50cbe1a542208311061a05e4070880b134e0edc18b8d7713650be6340868f135619d44e589c713a61b2466087a48127272c04989d31d8223744e185bb05f23252049c22f136e23741a280930122023c046805100a62ecc23786450d7a3dc41c88f0d0f7614f418b840a976708bc4db8bb31ee2304e77289ce976710dc46e804f00a633742d6422f845e228e65989ca845f2be411742f9868a19240fa8f4e845f32cc4e588dd13860d1417c88a3139e23dc5e987270d52274c485871d0fda271c77286750d1e26ac16782071f2208ba451c9bb1f260be438388dd138632cc4e58345086e304c78685170c9214c405a81f5134e26ac0d280e10cfa2ecc07a42f999660d147c389cf1f2626ec21b88a31e1a192438a82f90a2d3e4e65989cb068a19d43478681004b1cac4d589c712160b3c1038ced0fda08bc0128f9183be3b043254ee591ee1aa41a28ec10c8932ce65989ba914710dc46e89c313960f6c1a28f0d1146191432586750d1e3b9439589ab134e243c16781a50fe20f941ab877d0efe1d243e948a3886e23744e18345188e274c3a48717131613dc45181ef0c9219d434786810e5626ac4e3890b059e33b4012c6a90049314e00981ef18a53e361b782ec9f170b9438b4f878d5623da7acc92506993b960f780cb0a2e13e427b88a29cc3004c0674aef8e922bba672c8dd188e270a602c7bb0702301253dc91b194523de47b89ba94b30d944bd49af86be1f8247bca7b11ba270c038806f009e01cc730847311ee1c9c7c3890512062d045858dc51be226bc0678ebb014e1d7468f8a7506ae26cc4db875319ca0d3c2d783a307961e244e949af80de01c403988dd13861c9c4828b411b8a37c427a8f5891ef3e2c52c88f703d6228c27c80bf1eb123de039807100de39842398a59012202347c68ee5020a0c8447b89b70e4a0dbc4828b85135d3e36047808d00de3d6427c80ed1e8d3d665a18f591c35398621b8a5903ea0d147304f8b886229641a28f8b03ea39827c5c43109ee3e1c28b850f002a013c47c4f8796863d662b7875a9a3f0d943ae4ce58ea63d625e0c71d0ea21c5a52cc8dd13860d14038806f00e6014c4d58f870cea3e2c4e38cb3139610dc63b843b088e1214393890512062d045e4875b19ca15bc2b985171be229642b1856b1782347c38e871694b32374037805100e6014c3a787530bc229642b24f8b8cf629ea7c3c9ab11ba270c4b78083127232cc4e58f87138e081c39289051216240c5a087ed154e29f47c5865d0eba1d6c3118f8d0af615f47c7c6950ffd3e2e392890314fa081c7c54f8d84f609dc1174f8b8876024c046843708ce14c461489a69f13240c5858b629f0f1d5c02880530d7a04fa7c2c6810cd53e0e05a8b7f01f53c9e79388e09f0319fc38d87429eff0c9c5d14f7d8a762d627bdc3870ef935de1e58d769ef3032c28b4db79b6e1c927bbc35717ed3d7e46e89c300e201bc03985731ebe26ea303c3a30c0e17ba7bac3cb0f593dce18e8b229ee31d243dd8ba49edf1d3c3d54f6d91ba33944e14f6b910222c27b4c3a315353d9e00a80ce9ecb2e141794f6384f209fc1f24f5f89ea37c2736c7531cd9342e2da8bd098ff16ec54d8c7f1a9923764dd88dd14f732cc4e548dd937614a4685808f11ba024c4dd85290c2616bc046807100de01cc2e78df109d63d7c21d8ec108de19d453d4aa38d522a8a7afc093137614a4046843708cd3d760a683e0935f02d417780cb135d3d6e1b782ee9eb304d460048dd9376160c46e4f538f1205e42904f4f8cfa26aa7a6c5370c25349e1648d269e931b444594f4586e21adc6dd4f3d8d6e1d7413b86f4897f130425f4f3b89fa04d43a985669e6307bc1834d1f8162347c17288a29e5f0d7c3ae4f2d81a20c1a795c4b509821bca790c3b115353c7616783e49e37107438b423d8d860ec411e4f178cfa) (q (ReplayFast.packedGroup 6 0xc74180500d94ae16ec524500b8b762912804c631158d401e5288a27148a27dc4f18c47191a34aa802c21d03b9400e52b8d03149d40063c38b99156d3ffe0ee868f04393ff62dd8a469ff724ac67686c30de93fe63be877707021f4a7fbc71f0e2d3fd65298a4f150227ea7f9ca4d166227e2775ca7514412e5e38e8b969c933bac63d83c11c913fc61038c289fdf2a941864cdd9cba337254fc4fd153d2e2e1db8b8a9fdb07d418a83089cab1aac360861f0cee196434f884111b5241e3e38e55120d3fae10286d50cb53f3e0078fce9fd31284253861a80af0b7c02b4ec589ea35447624fe7973a0c1a755c517016a3aaa72dc58d09ea33243bb8b4d02b605946a88e5b0ad53f96030838f108d07a60f48c049fc714a47eb4fe18e2e0b84171803a9fbf1c4c1824ac38c5219a4339868304312076561881c9fbb07c41844fdb8f621ed43a487d49fb318a4341866a9bf7045c6fd4fa78c523e9a7ebc6290d02373a7eac90512162d046768d750ca23992577c3651a3e20c6418833a872b2bbc3bd839516993f4e28a898f019d17e62fe85f90a1d3f461b783e09f073e0c4864fcf801a00444754a8d84aa2a327e6c2cf1af93f2e0b081ba9f9315cc469435d86ba383a61ac56f18693f1e33e89f69f8b1bc41f24fc38fea00fa7e0c67d16f634aa59fc35f0a862cfc4484fbf84a2093c14482da9edf2de40304e9d968237126adc28905b132be2968e910a2518360f783048277043c0848157037e04ec3068f6e972b29444fe8ceb141d194e0e382a104de194a2f8cb950be12e7617182e111d521e615782d88ed712ac3b587c5173a101c2018163064a01841438351069a21e40c082e70b0e04e25cec4ab0ed60a34030815d15b20d3c1568cae92771b6474e4847818e0c0a1c7c38f071a0182329c20f108e0792004c3b10ca61884004427986de224c48d892912760f8453a8c0304f2356c0a68b9c9f7b13ec27e88c0971b0f7c5c682ec9e1f165c3a48f0e9ddf186c77786109f771de43bb859f000d00261b787871252249c497886919122d043f8830d061e300c53a827505de008c0a8849700113ee63a687169f6f19f446f4fb583d61922681c6d31a0631027d9c1ef0c953ec602084669f5f165c4b64fab8dbe1eb268acfab072e0e6468a4fab8e2a1c341838fab0a0e2d343be4fad86a6062c09c4fab8e2a03341834fa986fe0df40304fa78d02023a7d2c70d0e22192c21c85050efa3e8e1c5838900c13e863bd87771f3f0e2c5a6447588ea217268ac71100c22d3468a4f9d8602325c1834f1384fe3c4a703c13900c2062c1c48261069900960128e069c77009471d4285804a0a12731c0251cc538ae0128e2a9c9f00947274007804a001a5a6c02516992f160128bc496a300945a84ccd804a3332664c02519912a460128a90979f00945e7400f804a003a006c025001900460128010993f009464f4c73804a31ca633c02518cd2fce0128bf2920f00944834b17804a2c5a3b1c0250ec5245e01289169577009455d4041804a0102472c02511c9018601280609f3709fc4424c1d86a60d340c58c1c9f330094027800d0022003c01d81129f2f00942c7858b00c13e563a4874b14853e4e315862d11e93e4614883069d4700940088ea29a8700942eb85d91a853e3e0128c9f0d79392e01281f51dea19242548e4a9f0f081c5224f6d8e0a1c1c6e74f5f995a1c9272ec0251cb93d3e149829106113c7e0138f2e9e1b0094342846908ca14ec0204ee7804a13ec03087630902158a752c02500223a92772c7090e2619bc4cd8ec1857a0862748c0250b2a16640304e7f8b1615aa71cc025001e003400888ba9c670e9462b4e0d9aee1c1438386911406373e012843714b61914324898f09560a440304d7786462e8a040c71b010134b638c8d2c9a6b005c1324cf98e361a1c3354ce983d6344a46ac2e705ca2352672c6df0f6933860c9818b1665337609683529983136c3794847908e20fa659cef910aa3042656c90516822ef264ac3cf079a11ca63bc90d0e51312e193872e86270eec1894c1384aa1a7a427cce9109e3cba602c213049d2fae44089270f192ee6147834c97673cbc5d0c84f12b12e4678f875a96db28044ff835f1a692bc62b6856302ba04da566c05b0b592a0e1d2854294e700940068ce094cf1b0450449d3915e28c24e7c49d0909272e262849909cd271e0cb8ac0838306fc0e0815f1771270e15f86e4937700940078011001a23ea4dbc04304a526ce0ef8a66934f0af4027c025009d1b8e457875a88bb088422e46e18f02269a002c2eb000919b6012815900c1044e089866c8b4f1b8403f86e28b47168c02e85a6834f37d40d3445d8f0211723d2c67b0f4926ae0198a72934f0bac22e40058f0200124b7c0311c6524e64af8e3891ef103c6e748dd8c3e312a451c08b16d9222e0198ee6907318c467c47338e9a39fa1a2c7190e650be63158e0c839f0094007800d00222302049c4d30d0a19a2048c025001e003400888fc811f2fac0384073804a1b7448b806f0cdd01c6012800d0022003c4b9406f804a2e42027c00f19590096027834500de19d4345868f0d0200944e5406f937601cc038806f012611cc65989cb0e4e240c5e48905170a3b944e78345086e31dc78686490876077c7b681cf05e1014e5d082ec809f013c45140518702) (ReplayFast.packedGroup 6 0x1a3c165513b89f644e62b38563025a120403051378d56328c35191358ade11c42b142cb8d8619d444582cb0c3a1c443899077026a44ac1aa834f0b5e09541ab8ba912522dc43929131958a294a83bd0771f2544ae09a8a9f1dfe0d3c2b68f9720e605a424e85aca0ef18b4315861d11821e9445e42cb8cea222c31a82cb0266192c492910d05ca0d52445c6c3047644a2165d12b0cea18d483b81f905ca071449286c306660d341ab9131139229344fc8a5317761aac30f891b122a35f45628c8516160b2c163825d22162ea43c38857111544c61ab9130a26713d47cb851711f2143a898d0170cea3a9a83bc9250d86169c02f8289051e07b48968a5320ee44a487c834d026a1c5447a8445225f086c1608010a25b08ec1a6871505ce086c39282c112162a9c2228ea51a52073a222c44500f144ae31a864aa2530e8c64344618c2e118430a510d924a44340fc4fe5862e3f92893c00d1d45449638a835495b32b642d650738b0a41ca5dccbb903f1448e2c1850ea2430b7c27a8013026a2a7c06291170b1607dc82e511f9dfe3e5a88ec48300f1446e2418010a23304d41a74acd80be2b326ebc62b0c5a01dc6eb50438e4a240c5b88b0b2085445e2b6849d1cba44566588353056e099242cc7df10b1444e7c987170c9613ec0f788f4a087410c3c38e8115be27144ca895f04f2293a888ca4d13f228a4505822315bd443e14783a0a21b0a3c1a8510b91ba2932884ca2906de282a883c3bb1e1144163a987150ab63bfa881c0770dc9440672e82df217543fe0078018a1fb081c4f850e9a0ba0b7c14190e8883715b487b8eff05ce106a87dca5113fa28b450f903b155242d287ccfa906a12a463e28a9095670e2455950f785ca09841aa50f589ae1b9a879c5cd0ba20042878c2df0e2d43be5b5908c9f571c747d550ed98522772875c72512062c2c68790e50f1143a672e834ca1cf0ec451450e58da6434a871c7190f5d438609983549cb329c42778e589ff73fec5d450df89a6135c33950dd85ca18c47968217001d436e13081dca1b31c2417290d4a00f29448699006a1af2cc44fe4ac58d562b145dd50d580ee01e403a904ca1a324144858b41108233b486844138826202a869c3b1144d43465dd8ca30d56054c37a869f0d4609dc3128c58a19f210434f50cd86de2eea863c7150e22431a582cb0514c53a9e3928ea71209432e16f837b1e09432621c905ca18f003c1088f2ca18b157c1aa50c3826617442b2502fa0660992796d02f001d3ba616f837b1dd23cb2569c07f15a542e638790b8a18332ec6514e098dc2282470489eaa17f27dc6318a26a17b40841d28a26a1770c1c180831f01a142e638a856b03fa34727aac7190e9e1ef47aa50b7a16a27c25d0cba110a542d61038d48a1671d7c83289ff18062842858d0651bea27fa857ca87144d42b64ac8e710f0942ae2968e8ea153286c1dd8c86a14f2954528901513f93ff67fe8a54830317440c08564a14b2a9c5858c45208d06060c08616a14716ec50b50a182b6347284fc74f0ace15ac2eb886ca13b31744f1509b93c62cc44ea4f1d944e3c744fb4df586de2842689caed128d32b65098cad144125ce38a8d13206520e66fa89c080e301c441c8972a133083407189aa955f2abc3925097874a28827a3cf47021e0c840df5095a10604c403a509383e20c02848c7cd0c2e06040dd508f8762284219ec365067942262b190890ad542368118306a1171d2c7628d0521130634811508787762872842c21b04d20b02841c00d026d420650e8a2b074a3fd283fc31906050a5615b82b1052941861eb819320c141f654d89e6a0bb0b7c82e507ba0ee294a83cc18f14e5321e52a89f9190e293283bc9f9149a28a450586ab0d8202ea5b6cb6d14192fce3e28bf2a0eb03cc50f50738b1201821f3c3e7071e034418b8300a0e3059c0b483068c6b10dc31a506f81c2276280ec38f1fd9190615f87aa8c6b190431a8675203941b61f683ef0c3141ae5098a390dc2280a834c727121628cc4f88aa72075419e3a787bb17e5418e8318a7aa0cb0d941af8a00a0c732245b8872513f22a64526506180fa062c436856ca0bf05740c58136a0bb3974183505b831601d427e8566a0b31df41c4838b086a018282bc8eb117a321c46050558ea62a7c20d85629d6b1d4c27e8eb4a0a7286c5298e95141541461c78c9b85c6326a827ca4f1a5227ea824ca1f2092295a700ca191c0227b2826c6e700e140ae50d8a55205627e2577ca1b15de282a825c6c914312c165828a86a0933a545075047948a40ec4fa401f803e24fa822c42d00ed410e56f8a26a08301fc1ea441b90da106c03c503f949e279c3698a9b19161e32577c6ab15dd40f6343871b054940ee1038a86a073175c81bc563206b13ec27e8078a0470294811503389f613f403b503185ca0aec817c26303b940b61e883d3001d321e56f8c871a5140ae22e8a0aa05327f45288a8114a9409e3928a54a04b064c0c585658aca1c342b443d980fa01fc1ec502382b204da80ece850d021a3c80e502193ee28645138cf71411034e087811102be034a80ed01d0dfe28d451989f1203f1b043d2501d946a1c8c482901b9102406630f8a32a02f294c4fd8a4f202b1b040414f879f0e27d2802c2672009404e3a785d70ad13c1618b8f04a02301fc03e83d6a01f)))) (q (q (ReplayFast.packedGroup 6 0x420c0088c50a227446c2424e59970a0d6417a888100463962888c1a5197916262e78589036e185a42ec05b10b944363848302a2170f3c2ec87b0a1cf2a044f74bdf97be239a872d0890d25436e49490d199123c8244bc89715bd42ae298850e87670ecc7074d8d8cb2363437950a988fe120422650a789ce119a1a0c6c90682298a852c3b104f142464ec89db10a6279a83dc58509ca1842747c5311d1d41de17290da9cbf064c72f504f856e0d3a62fc56318be15a2821c25f06993d967b289049ddb004477650398612087c814c01301a13fde27a850e9feb0e0c0f882df06013fce50b8ccf140d3f3619081b908153ef650c8853144d337616f8cdd00c13d76003877a9a2f3bfc68b4f0185ce44aa36dc6db08821962775c08701120f8a752c00d1d493af6003877c9b43243c3f8890516820dcc7ae875e8cbb00cc018865c982713d4294912294cb1d2c2c686930efa02d475e423b8d1e429c11d87530cea304c11d868f0cea1d4c532423b84761a3c8534cb3818a1a4a643cd2f11e123462388cb3120908ee11d867511a2304e34790a891a308ec6d043e780fa1744212423b8d1e0f9c11d8b4d0716164c09686c30d721aa433a88d1149a187c4fc8c8720760e8c6df88db21f2210460948d18e4a240c58586c31a1e29bc2d783a311a22cca1f3c68f07ce429a751c35f1f990f9e3478ea30cea0f9c85448dd8a622372751c3e71b4319d43478a649a23031c1844cef8c421962532c6c315aa36bc39248dd89ea299225ecf2b097a23c464288dc95ab286404189ec95472e145a08d1f15462b524b7cfbd19de230242ec4f5019a450a1b1c0b712dd08161028362833f067c42e488b89ea160c855463d8c7a18d23e6c78921ca1e122aed00d17510f9e2ae823b0c7e18f431986750d1e0f9c3e68dbf190d0f9e16f83e70d7a017424f84ab1d6a222c77443e786f60b7c02f805b050e374c42d83a307ce0f241e384f5043a436c82b844500211f3668886bd00ba127c25584a5214e1b0c6d090a70d8615943e68723121642944814d1185be0e0c143834d07463444853488b89ea3fda2aec23b0c7a18cc33a855d0d1e222a6e9c37d14d30a1c1a6488b8b4e1aa4853888b0d863a8c35e805d0916127c2558eb5226629a42b185af175224a46428b710e4a293481d89f894d3405c29f84e90e2a3fcc36187251a1e24146e98b4110821d741ab815312a617241a6825514d226b48684a6986ea1a8c34f84170c3e11f44e28a689d47017c1be828d050e216c1a690f90e2a0b940998445043644b416091269c2f249c2388cb390821a722aec23b0c7a18cc34786a9066619d42ae86c319661af402e849f0956129475a913320f6343c2d785650f9a1c9468789051682403446f8ca31dd6179c50347cd8f9a184429b909099670a3414382931965157652a8a5713fa15743924cb38b4e429c659888b0d8636fc1a8834d02660b948964dd3920a242c5a08aa70eb6413a6dfd0e714a9345e7cb8c00996740a47fa904322212b3e1e983d1001a0e8c1e883d3159d30ce88e9038959f073c7518a811d492a7e644830c895b003c13242cb8692120c2b6428987121d8a11dc68f214e0b2c33a82890e2608ec7c9868f026a29345678ff90ec644a477f423b8d1e0a241658675095a3fe43b183890d8608ec389911920ed12b636185870eee1f1c25685af21d512b654f907685131a3c2568a4d059618d432587e70b4e19d44928acf1ff21d8c14781ed1992216c3e9828911e92b3e4fc85870eee1f1c5828a28895b1a3c16586350c961f9c36185a70cea249461981ed03a61d8c3bb8ff90efa1f1c1c582dd00c21c942728903095a2c2c23f8d17159d30ce32587e7124a1b0c2d381f9051e1df4664885b0b0e1f4c89f8289924a07e4147885b09f6111414483c9078e0042582c2071a522aa47a14acf85ca0d541608133001d216e1738f008fcf3dec0fb8762851307e41448925221a04cc897448d9cba0d3a165c6750596295452b848d0c5618b44758be314a2187c3558b411082328c619856f08e23ad2246c33314aa123450786350c9607d4853455d94a21b0430f86ab12d62744482890b168221046768aa719462eec619869f1c2e196c0a9848f1965123652886c10c3e1aac4b589d10cea12345a0884119462eec3288c330d3e054c247880310b63be4582448d8cea2f8a165c6750a7e1b0c165855d0c3a1f9c2d78ba91252249c4958c85108233b45678963133229345298f932216340c35580950d3a1a7c37984b1091a103c23e81cb1b7d2b3e2d786c31ba51f9e38882df0d861f9c5298f930d5644ac54f83a30ade2b3c3c347e785be1b0c33a868f0e221c944818b0b0f0e0e8c89590768abb0b2c36183330c6a19d429f864b03ea15742d78ba91252249c4958c8516e221046768cc3149a27e4529910b04021aac30f8ffb0d3a1a7c37982990962123420787e68abb0b2c31a864b03de07dc16f8675227a294c355855d0e0e13f4889455d94a6450447a9139228223d416f856f222e15743ad8429123610ec642910aa27b1b0c33a823b2279450e7cb8516a2830b7c09a9117153d44f60f781f50d8644f427d84fd1f7a020c45e513d83ea07bc16f912b03ee1b0c89e85670ac604b40308481227f22f404188c0a27b19d42b790730e4624144818b4116162ea4651900c8597) (q (ReplayFast.packedGroup 6 0x4ae1af8f2f074a20c2055c1310c7a02ac388812b1e46406c1f6876304ce3a9c0f789730dc9099e098823b0c7a02ac388812b20360fb43b186bf09ea13ec38a90670e9e19d4391890b19da2a9c570805d046a15940ad877d0d5218fc4b9826703ba07ec34789f118c642ba1f6c6bb03da192a095c0ab09ea1c543838711026208ec82090670c7a1d3c7b087b5025610342318795169a18fc35c877107da0c1c2b28425018e272c266853c8f2b13ec388864b03de416c81983d488c71c447b0840d0e9e1c1c3da871520ce07d46b7864b0d721dc41f68424881b1d8c3b781f70c9504ae11d874f01561c1c3da83a3026213a483386750e46240c48787f10d1e408430f8c7a815704c411d90670c7a1d3c33a80ab0d7e3c8c831868f0256333459985630f2a11c420684630efa1aa4395890512162104676869d0c3e42fa231c11521422b5484b8462881b02ac791823b0e9e04c4347863d20c6419c33a840c82571a3c11d874f026218f40558f2320c6419c33a87630b221aec20681f7072e192c389812a881b2b5439589051216240c4878b85154e1fc4689840d0c3e42f2206ca7d18f613b484b8fb0825718ac1838235204615b2055c1310476419c31e874f0156333459985630d1e04ac20687050e121e641f6877102b60e5c003864b05ba3b9c23f81ef043609a4160909487db1df45a6863f07d918ce349885d169a2d6c3be440d8e9e2ccc08a90670c7a19d43da83a319c244741ea846305c20b8c03b840d0e56242c4818aa714fa254c7d844638cea1c5c84683570e562414487883d0fe2118a095c74f0ac62ccc66690670c7a19d43958905121e20f43f886330e0a1c243cc8ae100ba016c0ad812702560b743be863f1716121403f900518652e2e00b908522352b865a6877d0c960a3c1cd4633966604543a7856320ce1ed41d18ce11ade18cc38b80b11a3a0ba402e8c0e90e7017424246338c661df41ab8463867627b470e8a1087db056418340ab826208ec833863d0e9e1d8c35d868f01560e5c0fb864b0e0a1c4c315862d17161ed4183833107da02f403a40ab847604c4820863d0d1e1d8c35d858d0b26164483386750e562b544858aa701561c1432581df15c2289c81d89ee81570cac31e823b0e9e1ed46b784e70156417c2b684850277005c3158d0c815708ec3a787b5002a02ac242844d0ada14f4439818b027606fc231810ca0c7163488c50418e9e1ee42c38aa31e46418c38384fd18aa1ebc5b590411385418e2c387b9199941062688564a03713f427d903522053fae0ab81be9cb3006c72c4fb19466330c781ca33131226e462b4d6f80fa4102661c4411939120e03e8015090604dc2b64c4382b60182570c90314fa24145c28c1922562822551c5870f723d84666446198863ab21f6c29507a904c6347901702621a3c11d874f07da3c8c6b78aa30f82330c482846116821c1c66587af1d4e270a230c23b0d1e0fb40988aa30f821d3c56a8f230d7e19d4482890b121a2d044208ced16fe380c66585630ace118423884d102ae06e409b8015012a007c242848b180e2fa45dd86ab226e054c34e8bf904b6304431289950fb12a8e56a86bf0cea2b842748725120a242c5518b4119da30b45dd83dd1e22289a753c4fd0e2a134481a856503de43ba6b7c1310d1e36a433a8ad50e4a24145a08e9514050fb6098868f04761d3c33a8ad507da1c1c7b087b50f820e8c3928aa3920a2d043558f2f21ce289a1f6c23b02621a3c551874f0cea35bc3e087b10f56442c1d183ed0ade418a1f6c56708c2408c1f483ed221935be11d868f15c32b543a786750e4a24145a08841194615bc2b184710d563cbc5fc8a26954719d456a8da90c7a2b843828725120a2a8c5014ae18e9e1eac3e090651d4d20163e08d6e826319d4347813120d102ae0558ae10ada12742b3413182622014372807b0d1e1afc31e823b0e9e19d488c9145149e399604189fa900b1a3c09886bf04761d3c33a807d09a220143918905202e2d042688e6509d2406a732c74f1996158a402c63d0cea13d488c856d0ade163c08a9023026e145404a85310e462414485890d16e22d0455387eb1996259c4e68a4f149227ec4f38c9d0c3e3fac10089ab0b7a3a1c06f819b100914f629e8fb0826304c43479016826319d4098868f20d12b5656a86c114312e2e3898637060104c611d874f0c7a04c43ea87b11e064472098d14304761d3c31e867507b6451c3da87050e4a24145a0813119964462098c90d16fe242c553890516821a3c27a863d0cea05ac8238ccb14b630042b186930a62049c09884711d76007c5c58061093e120432581ef00e92e2e175890314fa242c6768905168209ac65181f70af615f432586a90eba45248a589c5132a27dc4f18a891cca2a6c3628b8aa29724144208bf98c3e2fe28a4c9b11109451e27a874f223a0f3c1e6858f0b1631428a2c56f1a31450e11d874f0c7a01f488c8f038ade3c0a89fc60f014504460c2818f022144f616b8400a2730ee4552513380ba12ac62f512fa16a2932896c74f07a601d4780c4fd1e0144ae85a89eaa25312742b65123a1fa0c32876ca3321fa43b288fc47306ca38e2846c7110c6e42342b3511d98021a4c0c59022a2333004811869292e3240c53e890b154e24141038970a22f156488f50839456292488889e698a3) (ReplayFast.packedGroup 6 0x37bc51b512b864e2c8a6f7d12b0f6e28843968def13e144ae1759097225542de5098799216d44ce3468746a16f42dc5105123894a139a88bce0f0be54456276843f1a6d441e18886550a4543ee3a58906a1d30b5c0f989b6a1cf14dc0d88614896b130425a86f89c0f31ec48a90cc8ffb117451a46d98db21ff234ac6230d2918ce0218e06827b004c09e440d881a18ca845c2e721151dd62c687748ed71dac1fe50d98ea644ea7f7c7531e012fee33c903a920f1f1c4838bfb162d3d1e18780e501c63fba710c08b1c41369e3158da69e07254c78149718cf625c2703c5311e8d00260188008985300d4614441b8ea6106a09ece0702793fe63a68ff89a671d4469946338e9618ca845c71321b1419616f91148eeb422c72d476b8eea1daa77bc2df1ded10362068c5e8aaf155c88b4445a06a11127fbc05f21d13cb61728f2c9dcb005c77240738e3a01ca2c4c7c10b1120162ea880499bb1d4c66e4ab38e9a2aca7c2c6291f093e3e2558f8e99d318b46744e7f89ea39fa672c71d19c93dee199910687db18b41f64aa38b9e2a8a72dc58d1fed099e3a5826690b71d4c42d4bf38e962fca72cc74b1cb51836170860c9adb1d347bd4d1d8e3a35b246ac2df11a90096149802484132a246088a7104121f624dbc321136d314e043808907c92d26393890f0fe2242c553890506b226244dc89531466406464e8a870882396257fc5bd033a17ba104c6cd0412196a4a6c6cd0036196a36ac6cb14e115a636a820d1735117651980ab129a314c68e87c50f8644cc22e8b490d860c7c57f8ecf0e0a1c247259065142e27b42dd82070ad1419653b892710820c7c3a58ecf0e0a1c1c2b1847117f21aa46bc8ebc973b322418f8a21216a27c48328ece96932e7418f8b48973b294487d867913f92d268738b9c88bb284c6298d1d129a1f1451c86c3220e29dc494892710d2322441e9123144e28241ac845d061a0bb43298b48a24734744a687c52266314c51c91070d8629dc4e3c929125e1fc46448a211406448c61b83fb01ae271a899ca1318a6253468e87c30f8a441c51c9001225f24a46448d2c9ba31dc46e880069a5b288461c89dc95ff253468e80ab0ec61dcc3b78d2d225e0c7c0fb8aff0c8d44be6968d1d129a1dbc3b987630f861d2c05581f70c8e19343888713201e0c0418380410e723ca42b689cb10da13342364d2d929a1d8c68e876f0f861f1462980ab225e44cc83a80f31a5a28444f691378cf22c12899c32703e6439c323512f98a634744a687c30f8a44ba68ec94d030244ca2b4c6791a0506063a585871a3a31543bb82930302354c2b4839aa267314c4a6874b226633343838bf318be39d4897513398a625343a580ab0b22164c5f98c5f169a2f14382873d0a7644be7708a12a25728c45108a0313ba319e76f8b771535314e4a687b70e96319c6294121904e0482881cc8b1bfd369e3228da70851391672781f504a6093c16a821e92c342d44fa494d815639144a6831912c2440a88ec49f0c89440e8818a36a21719e44fa51038156391485f894ca1cf1c1476750bf863225e451c8a330d9228c42dd8785124e21045a089891372254c5098c1f20321aac34f825b1bc230ee2778c3a9c9f07bc7274b9d83ea392c324842d173942be253864492f31c643df873e929b39144a68978989728cc51c853d13ba1b245becb7d153525365098c4b147202ac3e48e0906462532625c0ab0f9242ba4bcca37217e25e259bc53b189525e65098a33146228e45018b3712f2311285fce4501561c643df873f0cae280c75c836514253ae619290ed1d722eea84ad065162539167228a36a0b714e484a4e4594262884722905b216d41963829064a17b14e418f8746a0372944361901aa16f28cc51c8b37203542be38c8f32a12b0c9c3a34e45946e391451950658e12392a773cdc9124d2d565aa8c029c8b02ac84a8e45142628c45108a3907562e644948c891dce14ec18f87430e0a1c2472590b69dcf41945094e459426425405580f31dc214ec19387430e0e1c0c5188ee70ade3912770ca31144228e450189dd07563b846468b98a1430c7c767509594261e6638c8798a11b35bc3da50858c5619125aacb5512351e663cc906520d30c9c7675065a12e28c451089dd0a87150c82fcb771871416e05590218e321ef479949bf8f9214e44df501b8d56213a802cc8918713ec638c87bd0e79051e139814706753d8640682789db73b6c13c4e458ace045451c8a21212e2f4c1af8e449e5302940ac80d09dcf28dc51c8a210b762e82737c01509fa08d42b6456982b605842128569098a185a62fc74b1992099c003418198aa161c3a58e6f162e2ad4252818118bd3a9e6468ee09a5b03cc50c4d1d8e961f0c2c38c550eee001c24f84a5030244ca686c2911e9e343418040ab8d1602aa686c0a701a133863648a568bbf18b42ef4c5180ea01e403b8c5098a71c648718f290f5530ce18c8d2c985300ec03c90a6981f13d42c1852b0a1d2e2e3cc8a1295c30b84629497381d602ca418c929190a306a3ccc9f11df628823cac1d3007114f61dd8a1288c701f402e858508fe317a133c6b90b221dda098cf23221502ae34780ab026218f433a89f9149a28d4103903b11b623845a08d2120a6237461489e482631a3c05589f90476419c5148a1b0cea29348978aa92075))) (q (ReplayFast.packedGroup 6 0x403e1a28a0ea00f28ac1d8903e9f8b3cec131825f21b201da7c5c7530f8642b43bd4ee19d9a191424f80609db307dc8804ecd8c920a443224b658d862d9224cc1330ea6430c309849907cd0a263a987c30b0e3154144805107163e8c2528ab50c2e1844861853903752e2e03e8b8a9ca712ac35e476b8f8a1daa4b0ca1712c228926fec62d1f15371e82783529b5b18ac31680189af711b423584a109cd34d641f81e49727013c7df49cf8ada273c2b348fd8be62e4c5b040d582ca0352475c2e705ca22f447588fd226e2302684c8d917f533be2c98763169a371a66ec293074132e6729875e91c30f2c3df876b8ed601423cccb631bf902e605c87990e321efc32b8a3313e22fec5e588e11a4243b23ccc0b90e421e645198125146227c451c86790b7643f46814bcb864a3b3a591c1f5201d0a863a982a08fcf2f2c52841558bb244b205cc15519723374345862d0c561c44390879901721f9c6778b231a120c7c17d805f159a3ad479d84cf09093426316862b0e221c843cc82df0ea63f7c1808e63017a0e0c8a08435193219342528e2a964704d438c82df0ea6403c18e8b23070645042eb85d90f3e00341aa82ad056a092a677c62d0c5600d401c897f063a093a66eccb90c5a1c443908799017205543f381f519ba25fe316862b11f622f447e897f118133760fb87190e421e6416f8753026a450483285d905fe02cc85080ea99731c843cc80b902aa1f9c38c82df0ea6216438b84fd125a07bc3458c7c92df01744b74c7d8c8e1924254910112df016c35e492d89fa13ec47d88bd12de25fc47e42fb85be1d4c8a081351972419417d80b28feb39743a98061025a41920aac7210f3202e43f382df0fa21fd44969007179628c451089f1146e16ec355867902a92f2e5168a5713fa25fe355895d8d8219e45fd88d918c524b618e88590e0a31f247fcbfb13a91fd63e887f4912b0c7c41448598d1a0c74725482985be3974731830303ee031c03047f58d160c7c5e547e785be1d4c62f838722761fd43b785910b261d8c3f390bb1cc613f409a885b0e6e23fc12f87f9a0c219323fac3870ea635b45a686b90d7604b466e88ff1dee098c1eb819300fa10922f5c64b0c6a191a185c56f07be0f8c1ab85eb06161df2378c0e30a451bb67668a568db73bfc13246b7875a0b241f145e7887e33ba016c7f5182200b40f18232876704b41aa4009801234d2150c5d902470f4c3d740b98e421e6405c891b125228845188a03188e28e489d90cd146d02e651986c10e421e645198a210172048c3908799146228cc51c867913e2311c49787f1125a1fac34585bb140626244a983b30542277435486ed1dc241a44bf87050e0e15bc323864503d64152150c7210f3228c45198a39188e24bc3f88927108216ec6448869140626244a9833320321a7c1d88f43222a220415081cb04ea13bc42c825c876706942f986f107ca0f8c1b5836d076a0eca0aac2cf1ff5048e3908799146602e45108a39190a322451989b912a6406436d901b0cb102e65108a31140626244dc8953066614fc38c913b146e36b435b85b90b7a02e433c89f120d227740d281230de205542be857b1a4d05563fc895c82470dbc1f28891112a2d04676895d0bce1be205cca310b7a16e41b78869131226e44a980b913ba41a44f882cf18c6342447785e91682257205ccd7b06de069476c8d090592349c538857d1aea02e4414892102460552684c6f51a120f9235bd13b144228dc1b7871914621adc33c89f120d227740d290cd123e24843f587f11f8a17ca35bd13b1b5a288451b86b7017627c235bca31227628dc1b786b72132068c2be85ef0ffa233235bc2cd0d6e35f289dc7b722673324856c2671f4542661b790990d6a35ee26e857b0de635ec4ae5099844226e44a98803108a321443482ed1b66079284ac1a10bdd406e21f83b11e8d0a263a9877705121de27b0cc89179a309c186830f2132147a69ac3b11ec12e2e3a9807b0266159c2b6849d0f062b341a98d3509092ce629a8b3888bb284c22e85cf140642545c58a272036293a84ac7c318bd2e2e22e85af226642b44948c89146e34b45c5831f0a721a3484a513388ba173c51c50ff8a6a2f0a85fc1f51c9e42fa3ccc799146942fe129824f055e087a75cc1a5187230c465e47998f323ae485f4a8f81c22a3a85fca0317e628dc34590be8f3328cc3cc8a12973b2fec4f74959966227ba3ccc45d0b5e3ae45108a030f3228e44ac89290d1632245ce8d2c8f331e6451b87b718bd3ae60a38a349d2b0c8c8994b378a6a271e3458ba0801300247a141479466051c50947fd968243320a3c7fd138e173c2d7814717e61f0c3a585870eee1dec14982eb073605840b28b3697432e8439e4c4b86521d1a59bca2114720eac364878d125224bc64487f11aae27c459b8d2c828f1ff44e385cf0b5e0bac0a3906b0d1a26fc62541478bca14fc0a34ba1868a1d1a0a3ca211372254c51c8a3706b22e841d58bb312b2125c4938b41107a051a4e3ca330ffa271c75c85af142628e43648785124e2d045f98e95146d3ae65098bf30f7e1c6451b83650d16195c75c8978a16f003400890fe938f271c5094def8e3237ba4e3c9c70ff93b8629d80430d2213242f08191030e2b026f7c7b71ce9271e2d782eb144237bc51c83ab215a271c7704defa16e) (q (ReplayFast.packedGroup 6 0x70e3a9871b007213ec7dc83490ada107c15e40e981d2070c0ca4039807200ec337455b85ca402222ec75301aa11743b589a711d629a42ad4ad988923c32534c07f159a1c6c33f8d6b1ca6191c32281d3094e099456c49a78c5203522adc8eb01aa269c34282e501aa1d4c38d87e70dce0ae41aa855b2011269e06a845d0ed63fbc38d90d50d0a1c6c22382bc92270b7c56348eb88ba1d4c06a871b1e7623ac4d3891321aa1d4c4898f3b01aa1c6c33f8d6b0f2a375432484351f5123ae06a87110c5e18c447586870ce1269e06a89a709f61c6c79d90d508ba25fc38a87530cfe1f9c35f86e705720d341ab8a39146228dc75b8c44934f3cec3a980d50e36158c4d3908b201243524d3c71b083e19fc15e497f8f8a0142496c2cf1221244e03f807d09f6446c2b142bd8cde19a415e86e691d70354318862f0e221d4c79d856320aa00ec4e58f0c912b111c77247f98dce40f23fac6c314951f9e3a9866b042e07648708f988ce31d4c79d856320aa00ec01a89cb08d1169e33789a70cd1117606a867f0c521c6c22e87d11fde1cfc2d38d6b089239d41a388a903a631f419445a781aa19fc38d845d0fa21cfc7f786290ea639d42d3832905be2b1c27d86018cfe18a438d8c7d03de43522d3c45d01aa1c6c7f7867f0c52169c5668e530c8e19140f5842d21a9169e7f780d50cfe18a43a9871b058204cc85b8601042a37f42b1866f083e01da22ec0d50cfe18a43a9871b08ba01f403f8d6b0b9a11247d384cb0ce2169c7868f3b086a0d1c7d18dd48ce318a46778213206d173626884cd0cd1169e3a985911f4619c2256d03f1f3e191222ec0d50cfe18a438d82fb0ec63b34882842d21163ee217dc753058204b45a690590c890b062b284250936447206ac0d50172086e38c87bd0a6a2d3a0a3c4cd08c9035605c872101aa051c22e8a03035b1f2410d40d5817203543e481ad04370c6459c41ad817203540d683c707920e8c3e485351d2a2ce416085cd04350b7673c81ce85830f1c1e483a320da138c10dc011001e003475281cf0cf2415a108c753174d06b605c80d50f9214d474a87530d1626fc39e80410e1206b42e685d11d1213943018fa9080e0d341568281095906b629a87c90d161cf438487051d2a1d4c83d8fa9050a0d34096892500c2374c74240d581aa08440d680b91f160b044b7821b1cba1af476c828710b5086e05c81ad04223e2c3f3868b074614d4272843508ca10ec10d42c19f161a2c16f875305821c14388862d12fe428487f813505f60e0c0fb8dc70ff1086e5378929190a28cc6f289f0842306b406a8753017214d43458f8b0b4e084438282c105ba139421a846f0082086c3f342dd85be397453486bc8583191c32281ef03ee10d43fa421b84221c1c382868b0ea602e429a8895063e017402f858509ca10d472782dd1dc21914232821b0ac61aa464c85af21e60b0412a86c30f0a249c4208a330933187c34f42b78cf2318a108c68b05be1d4c05c90a121fe084400984fd026a3bfc17d421181723e2c16f875312fe1c5c49681ef18f906c65278a57145644dc4fd41ad81aa0b7c05c8535165e1c1442c40d5835a0e8c05c85350d163e2c06a81b104223294537856f124e12645a083d700fe0adc355875d06ae216c4bf8c65002e40c422688eb03da04b403084e5086a1192108ca51145a283c4fe836f059e244a0d8ca4f14ae27ec6708e7681ab02e47c5868b035a0e8c29a81b1146e28e4652856f09320f5c07582b70c020844173813510b6035405944998ba2061424c4ca5994a29ba475c7531b8e216c17280768c0301ec03f903303d6431a0d8c53500860c9c08883d700fe06c210ec6c104390ece8668090843b19e405d41b18a6a1a44021905b064e44fc74441ad817214d43458f8b036233740208c4b035a01fc74486090c023cec1d941ad99ba06c405c8f8b0d1608740d688eb216d33760d880b91f161a2c3a98cdd00f603ac10884fd05ce04d405980d51b8d08461088d478c5618b403b421180f601fc6a38077042207ac7964d478bca14fc21686451d9a1aa483990d90d7a16bc2458a390f9a401c4938b410eba1d6c0a98953137228841b8857e99bb02e40d88f8b0d161d4c0d690b70b9a3fbc30783470c1607ac4b786050c92375421a907700c1183e315862d00f1182e6a383468c0b25bc66e4347888a10b403c41ad9f161a2c3a985350ba204cc7f780e9032a06b4783873d0c16183c1f390c3086a42a423241b181723e2c34587530c0a06c403f83b3002a0b9c09a8dc71dfe0d541d0805d20e612141a343b38ea625fc63282e504c60d341aa83b3025a33743234ba785ce2e9a632d0451c6106c629a868b1f1606c410e8c649f17161c7c54c6598ca23ae2e68fef0ea625fc82788eb207e10b421a8643205e01e281fc6491c62249481f48eb8c8a191c216892511d60d32827d04f0c9219144b7910ea09f10b421a88eb00f20ecc323902fa0ee1af21d9c753124a0ecc8874c659f9e073c75291370121106e3648c2e8363174409981b11fde12644bf9073220a106c76646058d161d4c05c85350086416c19387c318ca01ec05186051fde03b40694c659f7e087c0f58dd518ca094a1a3c75304c60d1c817856aa07f0b941a64b059d4a024458281cea03741cc86c4fc58ea63f148928566850b1c1c3a982850acd) (ReplayFast.packedGroup 6 0x17bc0d0c1a12153066c70750999d7228a27aac5591f2e1d3c87b8f54a11b077c5fb4de589ea143c34985311d763792845c90b154e327283dc41f193141de2778880a0db1c740144bcf8e9e2f3c6a9877ca0c3017421988f8a0bf18bc3188076a0b72d045c282ef20b32eec50648f989ea143c47c8692a0af4444513473588821cd282ac4f50ace3aec349504f8eb6293a822c3af154940fe64d8c50a07b18b40f68646a06f2d34030877d051e191a81ac0cb061140c62eb874f025a05942b58dc71cde1212816c2e5001e098c816834c9c970c6c725502f94120d945274bcf8f762f3a811c6290b9a21b4322896f1dc14046317863100e90a9638e874f00fa062c4e7856d002e18bc20f82a4a00f03147994f5587a23d5403b403785ca00da1bec37d05a610027f7c629086237f47f787169feb13d43148dfd0c8a3b3438b8f8f21b23fbe17380389f3f08547ec4f27949227ec50e8f2713cd051e0a384f50a5e3f5a174c0a705d13e2e0488eed11923ae471c4f7f83460f827aac2e70aad3cce16f905d07060a0c1a9499b883e266a796c3a51e4f417c6954ee58dba4232075c4f5002a0b9c09a912d01d63cec28480b2837f06fc0514a93952635ea737c5d70bb2004266dc36f1971051e7378cdb0f7a13d43a7852f0d1610dc6e78ee50bae183c09a856d1396051a792c5331efd3c3661d8fc291b3236415b4f01801a004401a41bf837e057c0b185129cdf14bc78080ab19b61ef466e871909ea1d3c1de84371dca373c2c5851500fa35bc30790231cde1ed2780ccdb0f7a175c3458ee589ea14bc1de84371b9e162c78a84e708c93b662978b2e9d6f417c5414e85840e3c9a633ca1d145629244f38c6714193a0e2998f3690e70c747fa4427861e2ddc7e840cf89ea145c84480cf084e21ca6f2cd4506a137562978b2c9ab31d3c2eb8b9699c30f347d54cdd8f7e336e38c8c7d8d162ba25d3c7bf0e9e17641e790e2958f0b8c56349138f861cf222ecc3913cd06063e1818082d3173420f85a682ab1b9c08940e981aa1c6c3a9809302d201f42ec83d302660a847928f550f6e3c040aa82e5069e11741c28b8b01d1055609983d30bb201ec03e875302aa180427d82df0ace11745668cda82d30354342809302d2175c06a871b0fce244c00683d1042218a40e14b8b863e34023f3c63105ca003c81686df0fcd244e04981690bae1d4c06a871b0c5200e447285a71226004448b84190cd62d3e10a8e308ba31b7c03b8447133505a60b080930ea603544d381690d0a17420b4c0d50ea6024c4d3801309fa04d479d800d0ada1b7423f8d0702d1269e1e88ce48ba303542e8863101261c6c00786dd011d1746049875301aa1c6c31482b28897128c27342b380720acc0378ce500210ace36e844b0cd1058606a868501263d543a980d50b9e1ef45cb83d1205a0044006871b0c5200e2049c0d50c520584159819301aa024c03d807d0dce1c6c17285d08567035434281610ea6035438d86db209a01bc0e182b30e2a4312159c0d50ea6156c06a871b02c21b6c1594783876228aa36dc4d309ae19a22e8c6850fcd024e06a86850ba2024c0b080d50e360af456980d50ea6024c0b0871b209a04cc0c984472116180636d83548ba3035438d809302c21744159c06f0b4e41340e182111ab10a2615982af0cd5070e15a82b90cd5024e06a871b02c2135c049416181aa18a406a81c302c21a14144444f953627a2144c7c9089e03520b0c0d50d0a1e0c00b801301aa070c0b0807f00fa0a243a9871b1ad6074c1eb8dd50c0218143234901820e0102475c4e315b11e0e3c187f98d0a03523c1c1c301aa1d4c0b0903500fe1c6c6b585cd0ada04d403c844b0cd2132c10c871b0a6a11b411f874282c3070c06a81610e8b1f244a8444f8e363cca0b0c0d50d0a1d14172875301aa1c6c0b0844f21ba01ec09986e706a60764335444f85ca074c0ea866b06920d320b0c0d50e361d1415e81c30a6a005c009828901aa180430286470c8a07b4887844f20e60584309474581aa1a1406a871b11ca0af46ac849d8ea604d43fc8f3a88bb1e0c212805d0e890b2e111878683871d4c06a81c300fe0b2c388862f0c6201e409a8f3b0ada127422e8169959a16b4132816910b511760e1875305961c4406a86310c5e01e409a856d1e76127403f807d08ba3e8c42d8d9b07fa0f5a165c1c308ba0e8c06a88eb05961a1406a84e900fe01f438d808f0d7e37e451c878712522f3451885bb04810b2e16582e50ea6402406a442984c20d4a165c1c300fe035438d82cb09a21734266903c859711740e1903501aa1c6c16587530ac615b4566812d026a018403c842f089610a2475c45d2022070a165d0350ea623ac7dc82cb00f1070e4d381c28ff344a448041c381aa1a1422e87f90386035438d806f07921f4439e8349057a19ac2288b3983a62fd2534ca2d1c3a27f23fcc45d01aa1c6c3fc83c9078e41323fcc0d50d0a070c22e80d50e3601bc15e87f911cb13ec27e80388ff304cc3a980d512262e2c2b6841f211501be2d3806f11ca19aa0e1c0d50c520354342845d01aa0d2438d866b00de04cc0e14349857e1b9a0e1c0d508ba070c172875303b20d4c7d185910581070e38d88eb038613ec86a41c38e3623ac0e187531f720d242b690d5083e1fe415f82bb1d0523ae27e82e71f71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b413082e51ffd0df6298803d0e9e10dc0c481470b1a0be41318f970b1e15bc27a849d037a1c1419acecd0cea1eca0decd331e461b944e18561037a1ebc76687d50d1e0cbc1be42f984c616347cb8437149e187c36082f70f4a27ea17bc1f30d1e3b34326862d0c560094143885b11f5098e21b874f0e3a1a047fa418989ea159c79d812d11f1033e3a783d302663bfa01ec1470b5e10dc01e8a470312033c46e89e504c615bc7cb858b0b1a07dc52986ab05ee3e4c8288c9b14520d5c0d28ea10ec10bde766868f0d0203844fc8a4d056b3a145fd4263886e21740a384f50e9e1a4c65986a721123e4c529813b08e23b843558a4d03431a3c5fc89f911ce32145fd40cf828e00f40c48a1b1a860a5c523899912c616bc27a8a0b019e15bc7cb858d04d6294c1b2826313ca38440d0849084c710dc2988515016a32e2067c147086e175c27a874f0d26422423880cf002a121424f879f027e294c8298a4d0d5624740978bf8819f1d3c27a84370d26051c52d853113ca02d450d85d7019e419c84c4189828e00f45238d43086e176427a874f07a2062446e885d08ae0b7c4f281bd0d2632cc3538a97016a294c52686ab0c3e1b04131911114520dec3cb834c84c7207c5a088410d3e09546c5834c8313051c01e8d4307a210dc27a874f03123e5c2c585590aae097c17390f905f20cd47e94189828e00f46a183d1148e10dc27a874f14b61a4c6f28531016a3aec12a89e50ad611c413182e7152e371c52683570c3e1b0489881470b5e419c51481a5197a207c41088411126233c0c486a284c71d3c27a8a5b0a6210dc3498ebb0ad611c40a389e51a860f446f282b504c6095405a8a4711f2418447a8d452062107c17b8a4d0c3e1b041d98b2714c90ece3a790670efa28a435481a50d42207465e403d886e17642eb85af007a15bc7cb858b0b1a0ecc46e81f708ae15542b090511936009432686750e4624145a08ca3212229244698a2a8ac318ac31686291a8e073c68d88fa8aab07dc766864b0cea1a3c34086a90e4624145a0875b12e1115e2ac858b1f2e1d3c16f8f33200e0e0c6e3850908ad0ece01e8f9704d616342b785d90bae16bc1d985610aaa003414b8727120a24345a087eb1946259c4ce8a49215a279a2aac5d90bae15544dd911f1579155621b8d471d9a19d434786810aa9158601e858d0b1615bc21b84f50a623f5c28a80bf08ae351c6e786750d1e1556392845b920a2d04651897088af17642eb8e6f001e30a21d9c03d0ab2162c7cb84370e9e0ecc1e590f90aae0a0c14387130c950ece01e858d1f2e10dc2ec85d709ea116c393890516820ecc1e8825f04223f4c17cc5551f2e10dc1e88d471eaa3b3422b82f888b700f42c685d90bae1c9c4828b41066a0ece4dd83b308e50cd621b84f50a62145405f85550bb2051c1e88d471eaa373c17c868f08b6325c0df403d886e17642eb85af09ea1d3c52d86930a6200f442e8cb30d4e15848448471139604ec83d833508d23b843168d471e010cd633a868f0e46240c5e48a7d12162a9c4828841168225c481d86ab17762fe450c909d0dfe2a6c19a86a492e3293c4fd861f12e1158627a803d0bb2296c298843710ba06f465985d70e9e0b7c54b856107960dec474834d0f2e073c3f7d0151d491e5e6a382ad0e2e1e5c203456189ea00f416f8a970d4e296c29884371966217434980b50bb2175c2d7874f0fde0f446a38b4f0ac20d3c1aa82ff1576192a3f7ceed11921fbc0484b4f85be1c9c4828903121a2d045e48b7f21060f445dd8357205a0d3403b825505f210ec72a8d4d13c52a5e3148bc08d4f13d452d8531086e32cc42e8693016a17642eb9067081a2d346a38d6d1f1500f621b8693016a13d452d85310e9e3aec2b58471007a04ec54b8b4f179e187c53186c1120a240c4208a7d17f21a9c35589e7143a0cd454d4bcfa05e2862067c4f5086e1a4c52d85311d7615ac47c9061019e016c4b78485173e192c00b868f03f12a5e3a784f5086e1a4c52d85311d7615ac54b803d027641ec0a380b507a2299459382e71b8e0d5c5a7d05b16312c9e21b8de5055a098c12f869309ea296c29888f91a8a01dc0af84011b4e1a3c1974a65828e1f545324a978bb2175c737800d20c21212532c4370d2613d452d85311d761d3c1e88de505721eb454b81651e0d04ee38e8681204500f63a784f5086e1a4c52d85311d7615ac2eb8e590f2e00f43cf8485002a04ea3cfc6b9179d00f672c87970f3e10dc34984f514b614c475d85d90bae1d3c6fe803d1cde003401b86008fdf1c9c0d287ef121900f63a78e590f3e10dc6f282ad056a095427a869314b614c475d856b0bb21e6c3cb8dfd169e41ec83389cb08e202d40a38b27007a0b9c0618717169a18741968727120a242c4868a6510822a9c5bf804108d219d481d90570d4d2996347824b03be10dc4828b851082299453386a6807b13d452d85310e9e10dc3498ebb0ad611c42ec8e590f361e5c6fe8b4f0f3e379412a8b27055a0ad45599067016a051c6a28dd70efa1aa419690c30cea319401e8726a1871cac482890b121a21045538b7f007a40ec35190578d82415a81dc9e32076275201ec90d16fe24145c2868f049609440ef803d05e23a6c4eb4b27948a2adc30f8727164e1a9a6f2c2111bc92d3e34086291f0a2d3c7d350ad8bda) (ReplayFast.packedGroup 6 0x158c096886d1dc10fbe33b8a44842308441f7803d05f314fc51882f9146d0df62de8f1885f328cc4dc895314ba298c35586c1120a242c5a0884119da2a9c6518bbb17f21bd437985e70af615f413b84b118b10b464818a7d121633b448283a51a920c3c44080e301ca189431387db109229c410784db05a1084601e821120ce2882108c03d04220fbc51882f90b7200f451a8a5d142628cc4c489b912a61b0415cc72b1216240c5538a7d0bce38ca108c03d07de28cc51a80ad2032297401e83d10d8201fc391890b154e196c1be82b90422351c19a90fc86fb0f4403f803d0e9e1ed487e8705066b1a3c67782fa85f300f451a83ef05f20df451042f987de00f45198a3514ba1b0419a89b912a628d4391890b12062a9c53e8bc9150e10fc220833d05f10fbe05683b98e9e1c7467286df05763e121dbc71904c719fc13140ad815a17642eb803d216d0ece38e8383801a003c01d804f15b505de51089891372254c84b872b120629f45e4830d061e082c07180e5135605dc28f86cb09da38ca10fc35b1c1d02b601e874f015a087c06a87bf19c1087e01e8a35043e02b42d7837d807a14fc4a989b9146240645198a5d0d820cd4220843f20ce28dc53186ab120a242c5b88b41108233b46b48ca317761a74616857b04ee3162131c6290b4d087e0568d1d04c600f451a8a13146e1c9c355803d0dbe1c742ec85d70e9e24145a08d1f043e280a131c03d015a34743a7871d079a17642eb8a35024a28dc4f8867d0e4624145a08bbb06ae40b43148681038608442e8417f98da2752056c17f007a035436f87190bb2175c3a7867f0c523814131806f0cd63eac10a82170f6e38c4819845308a21c5c2e884351f0202b405880a70652427c08581630b59098e01e80d50dbe1c64131417f807a28d40bf803d14ba05fc01e85af14661b0419a8441087e298c4dc89531216240c5538a7d17922a1c17c8a211372254c19ec4ef208a3d1a19ac1771d9105fe0bf86df0e3a098e2ec85d70e9e087e3148f850d02085c2d39033088e3f820bfc03d146a00f410f817f146228845018a5d1692284a0bfc03d043e297401e8a03043e00f42d78723121a1fac41c89031792242c553890516820f443a7853f12a626245188a21146643343608a87193a110451b85e704c605fc17ccaad0a4105fe391890b154e1b042f3890d0fd633b44828841170a0be41b6817f155d0be636082f90dea237c5fc82cd09ba316217cc6a90d5a1abc3be8c1106ae008c61d421f8e3a1b7c10f82f91416286c51483591f0a07ec10a89f9074a24b217cc21f0dbe1c7401e8f8503f61c9c4818a7d061a425c50942d18d8a3bca10fc74f07a2087c38e85d90bae1a043f385d105ce2a5a131c7630ab22aca10fc7150abe2ae481941ed808609320dec0251f21051e196824a82771a3c7da403d9b5200f2067c0b51d7100f621b8147019e00f40de885d09ea1d3c09d80ab03da1c147708ecd1f2e158a0f6c0ab10ba13d43a785df03da3e5c2c581f71d9a19343158025207d07b627a874f0ace068488c413b8e3a04ec34086290bbe335c4c58038837b051c067803d09ea1d3c2c68b3320c606f40d08705081906f63a7858d1966418c808840c828f10dc067803d028e13d43a780eb0ade163c7cb858b0b1a09ac12f80ab1d9a1874382862d0c56314404a81bd149a258c4e48a471416294c50d90530d821aac1b2891b123a245448f8ac5190a33b4097887b0fd6096412d869d08e215b408a8aef1d0e2e444d58415193a19e40f641bd807a1d3c075858b1f2e033c12f80ab1d9a18b42c784f50c563144389858d028e087c2b681bd139e272c232807d0a6214244b9421f812a3b3431687050c3a097c2b780a50a2a14c413181f30c9a1aa4146821f0d7e1c9c482890b12062d045c28881154e29f4651904f1a26273450e89e70cee422c32d8a9b09da110489c421f8f561ed43ea83ef079a087c125426388b61c9a12fc6810c523b320f6ca1b141627244cc896315de0cf409583a3076e0ee412d87b50fbe1afc431880b05a2136c37c41bd899a107c4e741a19e46062c3da418986422f6a09bc05d090201d409b40eb89ea42ac82a40cf807a051c27a874f01d610dc890826310ba06f4067856304be11c47c98a4d14a61aac0d08ee0819f10dc16f874f1f2e162c0fb8383019e06240f6905d205a00442848c2884bf00f4075843704c61d3c89082df09ea158c2b386930266097c02f8383031207b4889425f826619b423f849f04be07bc70f425fa1b201dc46086710c3e1b0434787a51d4906f62c68b4d1ad906261e8904281d700f40a384f50e9e10dc0c4856f1f2e163413180eb14a629343558ca30c3e1b0448d891d190a04bc5fd869d13f211c4347856d1d9a04d47c940eb807a098c3a7843703123e5c27a80eb0a2a06f40f68135017e15b44e584cd08ca119c3478040837b10dc01e874f03120be435584f5007a1274075874f086e06240a382f904c6162c7cb856f037a1c247b680cf0cea1a3c3928acf120a2d043b28357069a40b412f8011185106f627a803d093a03ac3a7843703120be42c58f970ade37f4614862b066903ae01e82630e9e10dc0c4858d1f2e163c2b781470a6203ac0f6837d037a1aa43828709173e192c3478925051e2b3c1a640eb8a62004c07541ed80fe10dc30784451d9a)) (q (ReplayFast.packedGroup 6 0x25451a40ad82da05041df4095812a098c10f80ad026207746ac82a10c3e023c3a785cf1ab202ac231803d0d561b0417b87a5071e27c427183150b12018416b81f11f9a40e412542a1807a28ca0eec08f043e04c46ac8263007a0772098c0ad082a025410f82a10e9e00f404783470e0e10940988a20884b023c2e7874f0022003c09b441585421d3c01e808f012a1c741a3d0b7100a2882150c263007a02b420a412786f6221c77440ad812a098c10f83470e9e023c2e782a10bca00f485b80ad07963d5c3d787b10e0e13442b1858520e63ea46e9834d0506049a056c75701590d1e150871d1ab20d1a10fc21f007a023c3e08a20883f0b1c69e421f843e098c01e84158d5636ec15cc35f14250a167958d550de5087e13182b9050a12bc04787c1007a17944a98a331442297435586c114c624144858b4119da087a15cc09505720a121f3c6dd0e3a3e9a1dcce2119f50ae636e871d00fa3e9a142c08f007a02542e7874f05721b9485b83d302660a143da42b984c602541a18727120a2d04099808f0b9e1d3c5dd8ca306ae15bc15c87150acd0d0e38e834684c7105413183b88543023c2e7874f07a604cc1508285850a1c1c2c2856684c7023c2e783e720820f9c0478aa3012a1b9404785cf0e9e098c3d7858715461344809834318a90f9e1f3808f0b0e02542e7874f1ab244cc0068c5516d6159455a842487cf023c2e7874f04c61ebc2c3818b204a2ad41f34415811e1ee41dcc03d146d0b061678203077e0f8a04ac03d012a28d20eec75703b9025604a808f0b9e17943a7838305821d5c01e80ad079a1ebc3838a330cee2f8c355808f0b9e1d3c5a08841194644d45fc42f79426280c5b98d1e858300f416082f7146d0e0e38e86df0f550bde04785cf15461b7c82042c1812a023c2e7874f07a2269c3d787b10e0a1c1c3848263202e023c2e7807f093a0f443a78ce90d1e01dc20a901b085a0bda131c707011e173c2c38ccc8423284c52e8f5e812b00f404a8a3483bb17940564095807a023c2f287c10f72025405641278e0a17aa056c953146e28cc5108a5d0d561c9436089051216237c5a08aa71986388204ac08f0b9e0ee2047c03d012a0354314867f01d20e0c3a780ad0e32084422d808f174e049c38a88e503ba098c2b782c1022a28845098629083e1aac0954263807a025406a8383015a19fc108845b011e049c38a86290e3223940ee8ba701d2098c51086ab083d098e0568095007a0354108845b011e2e9c510803d012a03541c180ad0cfe084422d808f024e1c54314871911ca07740748262883f287420f89fb074a2e2c1678a0d06b224445c6893703f62a32131ca37142627c4013c35f135e009c3b041dd8c52084c0f5813b0c8e077425482870d79023e314867f0e32023c48b8262824f00f404a80d50e320e0c33f90230c5202b43a785630ada2b347298127215e018222dc719007a03a406a874f1ab21efc77244578d0e316a20fca1d074a3c9a1dbd071217504de00689cf15e2003409b8484870700f404a80d5015a1d3c3db90e3172e0e0c0c5867f0c52332413382c1004a2f121c1c383007a025406a80ad0e9e1edc5cb83b6870700f404a80d5015a341c3a787b7172e438c38c8665122e198c0c5873d08a2097c3b182c08017284c6e0800b1a590be65278ccf141108c64b08a4483b3076410c4177840e08c204ac03d146a00f404a817705f10d1e008838285773b3472942a58ffe30443ef82a501c63b8a0bbc177012a00f451b874f015a28c438e8211068e107c03e82ba883f00f451b874f015a1c7410890b7079e1ebc3148c090ade1a0481182c103fa1c544728e4f03de0c5c7948f40868f1aac50187271ea2284c4c489b912a61c741e581250f6a27c435f86dd0d5619f485b816b1fa905de01e817714690ae63a7813307a60d3a159c1ef11c905de01e809502ee0be210fce210de505de04a87d5007a02b43a7853f0e3a1ebc1d1841f0e9e02543ea80ad0e3a2e5c10882a1043d025683380950565053e0fa831b060102560a7803d012a254c4dc8989146228cc5098a2114ba1b0415c806b0b7205da19ac2cd10750b4688889e2812b053c05687271216240c5538a7d226600f43a78953137228cc5108a5d0d8232742f38bfb150e309c2208f0313e22a941d1868f012a36b419a83470c160b945a68771025a0d3a0a7d067029d0aee36e8fa6829f053c159c03d14690a9669e87d901c6255210fc6290e3a003400786810565053e01e8a210576284c84b82110e9e02b438e8ee5216e28c44c489b912a6193c39389051216240c4878b85107a33b453e87f1061e0c3406b81fb088a280c62f814f09d20b447c282590d6e1e7419f8197022a06520a7c1fb007a28840b58a311312254c314871d0e9e1c5c2ef82e300320a9435f814f13e20b3c70e82031de6305410f414f8c521a0c0a78cea854b1c7410880ad1fb63f64152444586b2306467b865306710aee38e821105760f4c899879d1f4d0bee31882131ad50aee38e80ad0e9e1ed436e82bb0e221a0417d91050ec50aee38e874f015a1ed436e849d1bfa1a0431490f1066a00e421684ac842300f410880d50dbe02b43a78ce505761c647c2441f92a626e451b8a1314420d7c3938905120636846dd883d14fa1ac4359833b08c20c3a108c03d042228d220ac07f1f8a) (q (ReplayFast.packedGroup 6 0x23245ac84730f7a1e0459b42b5925a0ad40e7492d91f23bb43de8aea922323e47768911125a1c643458b3c925b244447c8eed0f92003c00680111f9e1a2c4df874711920c8c75280e10e7a1c6c0e78207062221dc4098935016f02dc00c4923926a17146984911801e0044006852f003123ee2d884eb18e123e62f2800f0022003401d8035003214bc3458d7a91eb02d4114456187621582469c47f12652306644889307c5226627289a2910f165c289487b809e2d843c281cf0d7e044a431c5c50d9233cc3c2421f8a52165c52d40b79b5222da050c903161602842e487848143240c53e821f16162414436800d001e0044446804500560284188830d01c60f0453887db0c4e220428d87848143240c53e821f1616241443687030e1200340078011111a011401588630dfe189c43d8a710fb6038c1878dff074622ec3008115014202d405b801911921e142e285bb116e3bb42968e5690f72c2c459486390da2204275886314e20f04771851b0f1921b62768ed090c722644208881184613bc0e587da8d4f311435f85bb175e1e04006800f00222234015803b009e1c8438f864f022619d4391890300322f2478288c918ba35342768ae286a329242e786a686970d44387834a90bb16546d5485b9ab61002426cf1f1b09212638d86291c0a20ee760866e903f1c2438380cd1ae12076253830720e214342d2481b861a32244948b988fcf339c0bf8e4d13c51f564f48a2d18da287a246c7030e1212323cfce8900fa13240ddc6110c32058c0dd479b819628e23ccc7c90a6a3a523cbc4f70862145c012864a8f2326f401e89d08c7b18f460747758a56395a2d4c05b0b511da651689e91872287a3b2c0e914851ade35b89e6884b13ac2124761944a278461c8a168d6f1adc51545438cda292c5168a5713d2150c50f474f8c62404482f80791f311cbe69f8a568dcb436c5e946b794ae403486d8bd08d4f279c5158a57148206942da8b8f1a151a8651c803d1b0519c61a9834d03162592336cf091ef6423a332c3b11445198e52c8df512f5183e5e883b11a4a24a2305c753180100de3a68fa3006e0d3a2feca77211e1e1a2eeca2d1496283c50f8f09186e2ddc2ee442985ca10a22fcd09300c117ae29589128bbb28b41ac8edf14d241a44f4403785ce00da2ecc4370a5e0ef428c8711016a1924179c1df05e5175e2518711077917462ba90948b9f274c51b45a78e9a1de43bb838918e5162631388808ac30dbc76d4559953630c488845579e16032c3b98007086614622aacc63196e29da162c5cd0909067e1ef83e1058a067a250c447085a11a20f4c061169a35e2073c0e703d201842ac855681cf039c19080c7036a377a128c43508dd08ee2ee803d0bc107a60f882d70d1e26da0d7c4ab0b4903f601e823a81cf155c07e832100861a2412880e714e611242aa80bd01d9039e3448321008607a407e80e7031e06bc03a872f088e031c236846b09420e3c89e806081fb03f42af855684a3085416a825089c3112427084688abf40742acc43519d5155e02183210d1e39122aac32100861cbc236846b036a12841c78fdd00c1133601e85dd0f6112c600a80ec893b02dc17844918eee129430d447f8d1614bc7b64471840e213460d44678f861de43bb859b000d118e2f284630fa644ca231c5e5017211862c6881a881b287c5078359074a103222dc2df0606398c066829100c11116297850e884b17945218d910ae631c2036c20f1092212c3ed806d09da16e421e851e882b1c6c7c2440d889e27a4644889310450f0e1b782cf152a0f7a1dfc3db05d642ca1a3c03d14290cde1d88f21191209e217bca151a3e2812160ca1b14b2282a0cac79b0f3a06520eecf0f12da05945a641c78b1a165c50a85b5142d023e04781dd146a00f452a85af175224a45e68c8910d2294c87d833714160bdc29889e509aa31740708d4d09de3b8c18884370f2202d44e4896305e20b040e389ab14990bde2c6874b007a396c68287751d8a3fe40ac8b4c83bb023c2d7803d03ba43ec1a341dd85ee07720b7c17102de0c3a17bc5af007a0bdc1a3cc9314ad0bde73d82f6866f16343a584f507220cdc3be87050c5618e42ef8c9b0ed10cde2c6874b09ea0e44206877d087210c47288ec50c862d34828876903fa04b417090ee85ef16bc01e8a4b05ee00f452886c10cee187c531890b120624345538b0b17922dfc32c865b007a294430f86c10f4a19dc01e8a511b6627444d0896b124610dc2f384410a621e4455689e90f3202d478680f685ef00f4047862905ee283c58e82c085ef16343a584f5007a0e44206877d086239447628b4d0c863f9c0969088858318a434084370c920cdc3c8421f87863092047c08f14a6087c6d48a34843f00f43e98e591469023e01e808f0b5e087c52b82a1949e098e3618b82843f16bc01e821f0cee294457c87cc843f087c2d790eb007a36a451c421f8b5e00f43e98e592266317c10f86c11a1e28e2047c5af007a023c52b8c9314a5092e60a86fb09660b0210fc725120a240c4878b85107a2c2c53e87f117523c245168a1f141e1114186408f8c52023c51a81dd8b5e324c04ac03d1471023e3a5803d09ea39642c687d30bfa17e43ba84391d8a18f40969036807b00f40479021012900f604a803d0ff105060fb864682631a0c77a4095807a) (ReplayFast.packedGroup 6 0x296a1c2cb0b14fa2d2c28d8dfe868700547e942dd8dde2b9c49a42db9f2e3a3a15aca2d007a288a141c31b00861a3c0fa8e4b1c9e42fc5fa870905c610b401c427b9f2e4392130c02f00620c42127c78505561e22124c68d12f1073e3478b9e826f1d342d38b4d0b3a0e2c3bd412786321f243a3410f8d16234c21b847f18fa38ec2378609077a14643888b5681a31ddc32280c7894e2f1205bc6eb07c902866b787ad09ae1eba02bc4a90a1d00ee0508057002600443e180b7018e028405b80110f8600ec1c382df1646010402b8129014a2d341818d6d0e6e1ce42d284a3094e11ba063c2df070e1d341a9906500b6017c14385a51ad902de02b801105be0e1c27c80c519360c0c0fb8739193e144a050c05700221edc04980c71e763ad47288cb280af004416f838701420c0c39c8056814302dc6b686bb070e0b7c06880e9002200ec3a68f2920ca005c570873109fe2ac202bc03b070e0b7c5918041016e35b4008874d0606015c39b873103de190c31c80a10e2e108423540d1816e35b40088387169a1ae4066845b00ae1ce43218518816f00443db87c50f8600ec16f83870e9a1dbc0638c1d01a2327c2d088730b3e0a0c130804106020c1c40e80a10e721cc428380b71f7201f421190a681a30edc0ea8283014203440b383030c561cdc3988f1b0c89034605080d100c20c0c25387372109031e2c6809280770b7c1c3874d063e372c180830301d2031c05e803b05060184087877909561dea087c2df070e0c7c18180bd0602372c07480c700760754141874d0f8a1edc6c780b785be04e46e383d71961028603c807700ea043a01dc2df070e1d3401d409186a601c66e3804f83aa21d201dcfad0e6500665e68cd880230b7c1c3874d0ef21dec5a686bb02ba41c40f79064801f0e5c3bc400d8032073c008800d07663f3a006c10f224e1c9c4818b0b16ca043c89387270f02003436180a10032073c314904c801b043c893872712062c2c537800d0f021b9a006c00d001e004400c81cf00762b0c00c81cf001e0044006803b009e044c23983a307820244038837b11aa043c893872712062c2c38186a714f20d3477680b71b3604b431a8c13024d01c6008800f001a22ec1dd8011001a003c08791270e4e240c5858019039e00ec3c387890d7e16bc2e288b7049201c43838703026d0926008800f0e161c4409b42058d820ada00cc10f224e00643f74035920629f4103890b154e19ec32d8311061a05e4310865f04021fb407080e313561f6465482048033003c008800d0076013c01a8fcf008a00640e740458e3a058200cc10f224e1c9c4818a7d00320c341878bc9120a00d47e78011001e003401e8df1111a011456e8e371559058634186290cdd055614682da80571ae40034019803202441d683af006a3f3c0879127007a37c4275802b039e0b7458d402b806a3f3c008800f001a043c893803d1be213ac446804500561c9c4828903110229f45e486210c462b7453887db01c6441a05bc011001e003423988d50c0204e402d83850fe500d605b89031616006404883b102aa00d205bc10f0e4e449a00cc161016e3bb400c8fcf021e367c893416180321b0c7e7403595be073a00cc2b5021e449c39180190686073a00cc03512062f2401e8df1016e3bb41278a730022003c00681890a62006201ac9031792242c5538905170a013c01e8df1016e3bb41108011001e00344468035008a00ac31988c901ce0c842398161016a0bc417781df04f608ec124894107e62b741f883ff087e038c55687b110c230fa319c903179200f46f88cd91dd9093e66c88c882c329cc05b8011001e00340da8633003102de08791270022003c006888d006a011453980b71f9e00f46f884eb02c211cc15a8729120a240c5c2888114fa2f2416e81cf0c46093c0ef863d1192038462e849d0a463b8c2e389aa8c7b14dc5f742dd8e3a18740078011001a00ec02786830cdd0ad60879127001e0044006803b009e19d433b81cf0c521c74337424f816e3f3c08791270cee1ca4482803d1be213ac440810f224e19dc3948903179229f42758011001e003401a804f0d1e093c19088c901c2441a0b0c00f001a00440278035062a07d4347824e82ab003c008800d0f0200ec027868902a902de347810f224e1c9c4818b0b001e0044006803b10f6171405b410f856a3f3c48880910762003c00680110076043c752868b10920b72087c10f08e62444008800f001a00d418e868d1725043e15a8fcf1222024447c8eed0022003c006888d006a01140158a7302c21f0c4dd863d0ac20cdc05a88c9064e14e4087463d856a3f3c47c8eed02c21f0c4dd891101223a94125c3b1044629ba0b0c911012224b4752800f001a004416782b51f9e23e4776888d00560ec449b86c3117a232429c873d0cea05846f884eb0b8a1bbc49e8923125224ac49780e5179a33b43f8824b0a3d0586006800f002223e4776892d126e0ad47e786c3117a232429c873d0c7a058437088ba926f0ad47e789111d4a1c6c0e78679160924b615a8fcf125a1c6c0e786c9117a1cb4464492d85d60ad47e788f91dda003c0068011006a29cc36188bd11920c9c741853901a522f615a8fcf122202441d88b7c856b23e4776853511f23bb43de8011001e003415a88bd0e322cb215ac8f91dda1ef438c82b501c2)))) (q (q (ReplayFast.packedGroup 6 0x12cc32f441b947226dc20d8a32882b42c46dd4217842e1052173c2e505cd11863be864d05e70d5c179445383723d32201c4030ef110661c88ba50ef2059c5a6440389561014201816305f70a3403042c58e923dc4255877885630ac46ad42bd8e92032c7b883171f763d3c64f42b3807204c2144c5730fe5099e09f84370ede384c5a6424d9bf21f4211ac71b1b99076e13c836f1b0d064e0c9806e830328041d88a0e82b70c8c3e8413b8a660c9c04040b18a6a0562049c13b0b22161c2c9876308c2035438d803d01261d2c33f86290d76191481e815b11ca1c5c0c088e5007a02c420c8483057902c647282c500ea02c42b6418195a643d410c866a82d3102c20181851855056e3148cee827704ec23080d50e3600f40498b8b20d241aa0acc71b15a104ee09d87c302b213f423080d50e3600f4049874b0c522b1c38b80b10ad62ccc2678e5100ba1f5209dc15b02b2005423080d50e361d2c3bb867f0c52317c1338b4d0e7e0b1409d832882b7056427e846101aa00f43a58a910f8a1dec6668b17156a12a425281fd10122b644a885e082b32fcc23080d5046a05a438d803d01261d2c33f8159169a42e481b877d0c8e1c5c1598d5282b3118406a867f046a05a438d803d012604ec126801705121b6c6b581810aca07ec0ed879502b2056c336830720ea206c5184289807a11840b480d50cfe1c6c11a82bd0876024c3a5828905f6158a144c16908c2035411a82890cfe1c6c01e82bd0876024c3a5823b03fa0bee274800a851303543e18950849b19fc11a871b0e96093209dc46101aa19fc38d874b007a04ec126c8e50ad607f42b1815b0db633243e1823a827719fc38d81eb05f6084c454813b19f2114c3738289049908d6317863100e905a623080d50e3600f411a816900ba120403a863109361f5211ac4610ff105a60b4899b0e9e0b120b4c4d10dce08d403d905f02d12ab60b2828f05fe0e6a551c3271bb92a568718b9707060f4c0064a938be6331462e4a8d8f6e1c646ea4a7f86a6371c1324a739396327c35d8d9c814704dc05189ca94d31f0c09b4a658c9e28044f58a0f1d020ec473b4a59966227d24e7c9f1166228ca4e5c74d1f4111d623c847481f3208407c46338c6628ba4ddc4eb148526de29e8a389347288c1d58a14816702cc03a44cf817215ac2b384cf090a18bc6a049998f5a064c67a498b879e101a063c0c70eed25ce3a887190f7e3dd24b8c7af079e00320aec4ab004a05721d4c1b90a6e186a1aec3a707520d6c1ae41838e92060a41dc83b0cd123161d58b2b191a23124b6c31b1a2125962f790a90bd925861c8893d8f8e1dfa0d7c77b035e1de249bcdb50b7600f4507492d81c2248a129c629063a07d40988253051a07d479c48478d1642843828709028221841cc884688cf338c2ef402b8f86119c01585d4922318b40fc42e385c20b8c03a48f992220e5c1cc8b4d11f124463a487b90ba923e6639896c88e30b3c238481d903a1df246ac03d0f721692464cdc10a4517563bc877b0d7631ca060c0c100e9050635d81408ba7174c2ea48bd99c637f21b1c31f0a723e020cdc749120d03de07c80f703360d8a45dc7490f6e135e87184d70f59195e3e28656916f436c3c344cb8942111c27384cb1c09211e18f8846911b101420582b105b1218634581e88bab175400647d58cfe3b82173c2e700e9177631d85168ab33fbc7184425884a290a231c5290d41113616f8352889737845e8442b8a3e148c2d88986881b0c9446941c1864a2c520dfc6910382283c3b98a390a5e2e843e2842b0dae1d0c383840d008606fc03e844b1526143a206ca390a5e1a4421586d70382283c5d087c5145a1dcc52589e9089a118c206442b8382283c51c86910a5e2e843e28a2d0ee6292c193900f13d203842ee844d1cb63414219842b016a3aec2ac83a3006d113652581a501c226844b58a431b2213ac66c8c71116222e45e68575170a34843f888cf1dc6309c5ff9116838328e423f8ed881a714ec021869101a62b0400a81c100fa11346bd47738f8614d45d045a380761f52051c0e90b4621843db81250ade36446c180a3144228c463889dc81470c9c68080e90b4621843b987b7024a1d34834870901450f5e1a9834d03160f5a051c3270d22010c29d844b00fa01fc1eb80a31fd60d3a225c44b1d1121ee3648c4e89af135c791823a90eb338c804486190c204940748a21146215bc39689dd1b0631c2430c0e91b611fce2da8caa82bb0d3c6e9815d00c1030e06180748c17160c30547ef8ae631e46e247378c4238d2399c4f909ee01d43888731886e04ea353ce911edd18f627c84f700ea07bc7594635801a086486f46338b6a28c2304c709060118061e4834c8bf30f2400644ff94aa248c51f44fb8cd635ac373407989fa13ec03a40778f8a2cea01cc03900f212a4675407580ea01da03cc3151ac20e3c2fc40398d121c2417182e10e2600e42158cea80ef01e403b800c88e729544f28a3f143617142758db888b70e8c227442394fe1ca20c4c1b90a6e06221ffc5c514810fc63e08ce0828f07b40a3428185020b621dbc70d07e228443a6875314460edc1f88a110ea6288c3a88a2d122a2c2c4a243b7876e28aa1f8c3f114561d2476e8a2c87e31c9c38689051b5e2d04516803d14460ede651856f144215cc51283b38a52) (q (ReplayFast.packedGroup 6 0x1824508828b1b7a0c4a28ec9ef040e147240ec43701a9111627a844490130b9c54b47978e223a5a286c7130f2e0b8a1cbcc9f072e14322eec62d101114362d08c9f169a07dc28683070e260b8c218864a8a1b327c0fb85a1169a14342ee40298e9a29cc16f8029193e16343b781f7103a0c1c2eec64b07da2022014c2df0e9a29cc3ca8d6d169a1ae43e980cd103e41742ee802882472aa450589d7140227ac55e8ac10246283439389031792242c67680e11872334449a89ff0b5e283c38e875115360e8c3da86bf059e19f4616412395822af45548a0b13ae28040708c3913fe048c507818105b9048e3a6871d1586281c3dc83d10dba1b7c2e9812300192b0e07089eb07e6204c486896895832aa457b8a0a957b2aa45058a0515ee275c01e8a0f1e42280255dc0e902952aa6501832911a52a665548a9894cb1e045324ab9994a434c1d890c1173929965328a088dab21042a28bf8843b1aac10e46cd8d9a1b52559c01505cd0d961ab8365069a052a558c2bf20f10fde27583f695232a9c5fd499b93de288c2758b3087a31d4462487ab07a2174a43ac2e110e9262e3558204930332dc627494b923624a45d786d88fdf15cc27587ef0d2e2e42488c7531d89037e27585c701be1482411c57916891fe648284eb11011ef62bc8cd48eeb2c3439345eb99162f522e5c0f3029513062e58f52877f174c3d8436b8e3603546c18dc8868f1c6c51941b38366262a1a2c5391225052e0a58a12866f1ccc6e7414b86d628443ba89d9098227fc1a2894b136226043de8687068e28740a5852b1f620cdc50f414b86d613041a38a1d216227fc3ba89d91422052c50b83bf12421fc4411866d007a23ec50a4347868a1ef4343836b14221dd44ec814b0e3617ac1a38a168f7b1dd4260836b068a0ca436b436b868a0dac1a2871b0cfe1ea43ba84c1008219fc297843708d611bc224884a8f5314ac59e4775868a13044ff814b1bf228443ba8a1d19b642c405a80530453077c1144775868a099e70c853304cd13061a28b8b081a234c18c8a1113b2285c0a583478dca23ec1a3414b8296284c1a2894b1362260426087c30f7a1f2450e8a1f0cda28443d489ff0ac202d413c87751912285418786ef20de088c09d89ec8f53284c206814a89830d144a8814b942e130450f87f9029615ec2b887a88ff315f42ba87a98f522872260ca1714260d1401e8a150ae628743db8e188297284c1a2814b1422130450e86cf8f8a3862260ca17142615cc50a84f515e6284a1b5c3230dad052e3c08a1714260d1438d83db0d0a14bc39e87d10ff20d1450983db0f0204ec5c589ed13fe19b4167891106d6136c367814b125633b437c86a9027d0dae1a28a13027627b41678757129626c44c084c107c60f7c2f4836b151229c41018c8e8983224c4478c8916163d0c68582030981244661088931912309a47ac1d303f123962e48b5e868b0d1450948c38d162e7a425c4372246139c5cf864d00be24421a2c345109614bc46984370d1638ec2ebc46f08d6131c89184e70bae2e7a425c345081b14ac087434594320d144f686791096287c364913714221034020852f115210dc34587c508de380450e84d90d5632d245bc7c91151212e4ff803d142a22a43db87bf0f7a28745088a172162212a454c47f18f9212e2b9805319b6206e0ef88f4868b234c18e89ff064e27641918a1114321a341a28a170a563ec450f866d0d9222da1a2c6e5143e0d1401e8a1509d616c46388573143a1edc63e48098c5601d23fcc6e513b11ea60498a14838314ec0e0459d8a661d0a2c0c32711a50f5632a831087071d2448387b90e92160450d83830ba60f5427184e51c721ea450c871d0d0218a43d78bc5030a1aec63986150a52284a1eac3830b02286c2e987b90e921ea450c871d0d0218a43d783d5030a185c2ce859b0fe72d345e247a9807a28543d3c4eb1e210e0e2c08a1b007a285427587b90e921e9c1c187f88f4f160450d87f313da00f450a84eb0f721d243d38fab0ff11e9e3d487a71f3e1fe67888a188fe701ec03f8581143600f450a84eb0f721d244b489051e22220450c861d0e3a1a040378faa8b031ee43c088f9166e27fa260cd3d118616021a3c347143d0a7e260829f1a791f5617183068f2b34540f780c48f1f0ed46b241738b8205cc2f747838ba61eba107c84b041d1d8e360849888271a8c35286c70d8a104a1d4c7c1075100e601c8ef48e9f07bc03a45138a5a144c09c80be8e732fe42a0875a8cbb1edc3a4878e89f3031438b42098cba082219ec4ed067909ee27a827a884b1b9421241a1831a068216dc4f505b507762cb81dc827313dc74540c589ee04e203ac0c500e904a60948074817f02fc03a40bd817a01d209ac13500e9029e0538074815302a403a413989f201d2052c0a500e902be0578074802b005409c4013802604e2076c01301d90ae615c8a208b3303242cc8bd68cbf29042d88a488c6327cc73c8a3c8c5f1e0c52b45e193ee289c3f08a188adb292451581a513cd13f61d28b3e899f285c5128c6d13c112ce51b8a2f142627745108b3f1461126e30987390c2d120e51c8a330d921e1c4958ced13e20adc510441b943228f44fb89e3144e291416788c4856328cc87e841a82b7102c1588404810302040ad8aea849b00f4241824d1ccd120e01e902a8903) (ReplayFast.packedGroup 6 0x139445480d512de16aa03ec535020e010425381bb00fa0932083c21b010214d43a381070c22186c480836a820f0d143818107004a1752083c5350e8e086c1eb81070c2218642b7890112a21cf438287030f3e42f45e284c90361041e29a8747094e010471d81070c362bac29a87470436166c1a285a7201e052c3708a648b37086c29a81b10ade1d1c39e84c99572403a253c53506d50f5e29a874704360f5c23780411c76041c30d856f0b3625440d88ab9201e39d21ebc05d0a6a1d1c2538fe90c223bbc083836b8992093629a89511d11085e03f807b0bc502060df81e10a761a2c040824d137e085c515862f146e043c46984370f0e2834193892f13f606c43f8813f1fae1e5c5fa88eb1aae181a10bc68b010209344df81bf06d6234c193853b0d1626fc3558437021e06fc0f0868b0c621b840a58637028e373c5cf8e310c9213a438687150c0a07544ac83d70ce2085c513463787622c948664631886e043c0df81e10d162804532884f027e3f5c3cb8bf511d6181e0a586050e1a1c541a48f5886d7078451086ab07621e1c4938b4114ea280c850836b068d09362d18a30810306fc0f085e50b46020451b8a2f0d560a22040c53b0e4203540748b8b010209322a1ca59148908663328630837f150c50782190d161dcc0df42199472181c2a18a0f14ae1aac10c891b10d214ac31b8a2d06de0bb440d897a8c6f1f244e346079472168e23f88a908262f2c3e84219947208642d187c31151168e10c8a570a86283c8668a2d0f922cda2a1ca39081a086651c81bf0432104e45488d30fa20c641918041051508660df8a3911521a2c23f859d0fa106fe0df89fd043229440498a43044213ac86b42199472024c36789bb037e36442d186d704ce0ca20f0c6c303c2086c4668a3883c30784361865d0eae104c10c87d11c3228e210cc4130d86078410c83230dae28e2209c68b03c2197410c878b063a0c9c01e86370d86150c01e871b0d7e212c303856f115e15cc29786ab0f22255c4c68a0508260dbc2748efd12f5181e75b88fb10ce181a3c5c68b03c2086401e86370cba1c6c36186bf0dae1a844e987ef0f1641a439f879310e616c430389de8fdf078401e865d0c6e1b0c2a1c6ab0a851e2e01e86d713a61a8438d86bf20d221cc2d785b10f6a277c75b88668c6f086432e81e10d161fd438d803d0d7e3574512906913c228ec27580e10f16281c76c89d31946246c64486370ea21d823c5ca3b09d626444ad89c10e36104a10cc65d03c20864355878b0fea28943df8e1914611e2e0f086c30d161afc3c5879701291e2e32e821903c21b0c2a1c78b1486288c3df8e19145d086632e86c3043227f44fa803d13e616c435587ee843319740f0871b0d161afc1678543007a1aac426814b1f0a1e5c3a88765117a0862466c1e10d161afc3cbc71b0f2e3e12303c0e1034a328c48d891f1a4a1fac3034637979a18da439cc7110971aac3c589de8ecb1d4403f807b0476269a2a1c65d07b61d5c0f086c30d161fd435587d11c322fc429d878b0eca150a32ec6c30cba00f40498a568cbb078438d86c30d1619744dd86a109d614bc17c8a408cbb197442545a39716168a32ec1e10e361b0c34586bf0c5238147c284490f2e28e438d8d0703261972425c6bf0d16078438d8a410cbe38147c2843b0f2e173c28f88b110fa152c34b8d368f2f14bc7eb843716720312378c9e711f628aa209c6ab0d7e433448d891d101a32245e6812f0c3a189c34b8699184e19a4209843b0de11e2e2d887ee8c6f14843c58d248bc318a477a459d864a1672013c6ab004d0be63db873c83c31b04361860903c2143438c868b0f6e1cf429d89e30d86182401e8a3d0d7e0784286865d0746086c31b8ab683c31b0c304821b156e00f434586bf0eae212c3608a3d03c225cc40f814b05f2246c5e685e119b2278a2f0c6c10d86182434581e10f7e39a20f0c7970d86182410d8ab7007a212c51e81e111f6278a0f0c6c30c121c642f0906903c1178636186090e321a2c533831f178d07864fb86c50d8e26544e287970d86182410d8ab7007a212c38c86bf06de300c1e1891b122a24841d1886910661fc478e81a3033a202c4fb8995138a257c01e8a3d0bc20bb43a88c0d03c21ed423a8df30b5e152a425cab70ae61b0451e47e98fd2233240fc31912f120767538b2a8f2f1b045134783940a275c31bcc6b19b105a664f8025051a05a2304c6c114a114763a890f08a1b1b04527444594961fd453b427d86ea09f417643a18722056c1804313862e260a17dc71d0f8233843c141479402051c514862d0c561c442878515131e02d405282fb1cd61c4c38586a9004a12ac5a6806114560a1c1a9866285f71c140a38a290c5618b43888515017e0294287856f131e2804389870b03be18dc3a1832903e6327c51583a1129229fc0a541478c52289c33b8721088a28043148a270c5a18ac38884370a1e14544c780b5017e0c4c0fd820713de051c0ef8b1e828f1a3c0a3864d09560bea222c5dd0f2d0c4e4ed80e11c790c2618281f716a21454181843105c50c16182850d06110ad62d885bb05690a2e21b868b0a5e11bc23584c7109507c614581f112510a2e01e87cd145907c601e8a2d01aa289c6448bcd103a303c51285bb088a23747cb89db01c2353462e851d1db20c7434881f110e6))) (q (ReplayFast.packedGroup 6 0x1a0424686290112022c21b813f1d9a1aa47c784a71392078470c86d70f2e14bc1de85190e1a13d406286f905fa26f40ea88f111da26b44348b0b0bb2313c4e887b70f3a0d944e644a7827e1aa424681df0112022c33e8e7310a223c437e44198112022c33e86ab08311236246849b9392104e3408629082512363428eb31371120e07489bc80b30dbc02c8c5288db2e2c4e4445d8c5207a220fc9c113a216ec41c44138112022c33e841312d2077c485864719da35ca20dc71b167510661478968882719f44b48afb1ce50a1637a8285083d103640a8be287fb1f0c39f42b98e360ae21ebc7ad0f560f342e941938db6064a1b5c40705b225dc03f807b09990d468818b4a868b00f44c6431380be016c2d542b783e63a6204ac03d012a0adc52b4095807a06fc2b7803d012a294468d8a5485731f4422b4095807a0ae418980950b1a104c01c43138ade00f42c38a5718120c2e0df8a548613301c4b442b9807a0ae40df8a5513fa19f4813890516820c2415b8038861300f42b785871946295a15cc03d012a16342c1813b00710ade01e858d147104ce3a98133153909ee26d85b30bd9036e2e880db041109362988312844b0364188403994ae1aac01c417f9686371201cc2251bee29542b7872f147213d4349850f01fa093413d803904a21af438587130c5618b4149828702fe02941a9427b89ea1a4c322813f0c3a1c2c315862d14a2029453188d10ad500e602f8a391bee15bc39784f50a1e14c407e8693031a127c25280391cfe09ec2b181fd1d76134c4748e2a807309346fb8a390ade1cbc52b8a4b0af615cc52a89d112d6353c01c8a510cee298c30f890512162d044208aa7183e1a742f38c9d114212e423e403981fa1c2c324875309ea143c2988693031a29543278cd7007208843a79074849b28e46fb856f0e5e13d4287853101fa1a4c52b818d14aa1afc1268b9f0c9218243608251093e335c01c82210e4e010448284e1168207f438187530cd641240e9807483fb07f411d8562807313d434989fd172a00e47a88ebb1a9e15aa158c723051f2c0437e42518c8a3b3435e424d8c521822112ca57198e29520c6ca2d031a08946fb8a5714aa292c3938905121a2d045bf8dc5148629d4507875b0ade28e434988dd016a44444f44225831a1aac52b40fd8d0203f2111c795072e3de20ecc77f1b2606ee0668b4c831b06343e98a3903571e5421b83970a2e17740668b4d16b61dfa0c6c18d143e28b452a8a0f0e4e24145c28c1903be06343e98a0f20ea295451c8a1f145a088472c8a4303561a0c75941ab86b225ac4d08a510c1219dc5318f11120a242c27984f1170a33b455383351736008c3eb418d8fa61d345398a38817f02fc28a417f818a142484480a51aa21212093c28f02ca0182060ca2b13ce18bc3c380e11252248c6448a4118722aea059c1bf0d1600ac03b80b30182049c6c885cf194e28da093c535024d030634580b300ee0c64727802b010206fc06a80e90e8a052c424843b0182277429e8c7e81833b5c4f040b380ee030406a80e90166052a060c02b00ee06fc0608a370e8a36442e78ca6818300ac04081bf1b061b0c84d8a3301c2248c59889f2816703cc059895080ef01dc01581bf0d860304074814b14ee24a44938c89168228845de845c818306fc361802b00ee0304520892d13cd03060df8dd9037e00ac03b868b1752249c5a08a21194627c42b7892f0fe224ac6768041018214d436182cf0d562eec15b86f906ae0ae41a38a330762136487f862907c611b40cb84490936178c0c9818d00f60d2c0ec84fa8183173c1a88d91194d01f6272825080ef0204015c09300ee36440df807d0e9a1b0c0608ba9125624bc67687f1005628c451089f107620b3c185402b812601dc6c880c1005606fc5d48929124e24bc4348c8910fa1fc46c18a211372254c4c489f1140628bc1d8830d184e0b3c2a58c0d0406305423a40c180fa01dc04981bf0f8a0ff43b5838112fe1aec5a683a302c61b0c6c8878d111a24a41928c89035501f6015814b01e601de34587c3044a01f2015c0930076211c34580c10e0a1c2c3148077005606fc361814b0bfa106c4948c85173a360c6c887e681831a2c01d81bf0296211c0a0886107320304324842d05c60c0418c822281831a2c0a0886107320174060842d0c8a05fc126803b108e06ea126c31900ee1f1420c910c82ff1aa40df868b00761b0c0a5884700821c0c3b3807700fa132c20d8d831b22266c0bf86790aa90306345814103de21841cc884705c6030483f824c837719b40df81bb029509360df803b0296088e33681bba25e29ba094c89505c5041e065830881671f24079407d8a6a01f427281070e7a1c143818bc512a202cc45480d48167086c0df86c312a201f426c80b3144627cc51e8665059e19e454540b392a201f426c80b3145627ec52782cf0cf206ea059c5350e7a2544083807d09c613943a3822314ca10346c185c514420c7c38187090e0e1c143f3814b1cba191c32281ef03ee0bf42168061025212346e390790165088e4548c4f1442088c4f841bb93021bea083c1070a6a1d1c85e821b12a21cf4807821b0102299453486e10295041e354807d09ca14d410d810712a21cf462587090e063d7445486bd0562120c14382931509041e03e85350e7a312c38189510056) (q (ReplayFast.packedGroup 6 0x11c1d8888f122a00bc498860f180629d421385c5029a3c4c1fa4065868a2682031c063131a13ac0178033010a019429388b91a420982042c063131a13ac7178813121a3aa2033ce9903e6327a032c5c50b6206fc10d899080c7018c6d4898880c700f44d080310066018c45a8aa70cc1018e01e89a1132216ec01780330a490166316862b017d012e49b8a06809329243788a40807f011c00e869b007d011e06389c9010a01644de80d51b52021402c879100c601940248067008e012c49c8087011627040bb88fc80b303ec043808b09d603e406389c90a6a01644d480890ade11b44dc40899372031c4e4821b13a202244e6806300ca012403380470096021449c8059135221ec09d80b1124e0c744da8b41180626b207dc9a501f626e209dc0c711a6272207dc0c7139201642c089a88113031c4e48089012626f2044c9b9018e272402c89a901122a344e8408981f626944dc80c7139201644d485c5011219d42978f6d1aee038430789b481f726e406389c900b226a4193853301f62744044867508fe1d0a07dc0c7139226e4299805913521c643db8f368113018c032804900ce011c025808512720224045886281f327040bb8a928163031c4e480590f3226a2042c0fb0f0202144e0841f02ee2eac4654085818e272402c89a9010a02c44d6408581f61e0402c89a9018e2724343871b010a021c0c489b5137204ec3d489a5083e038407c88ce831303ec0c489cd018e272402c89a9010e0ec47e884271122223c0708815161626944d886ef0276120a0c4c0591352031c4e481890d0e1c6c15389b507fa270407d8087011605dc2f988d70fe2132a0c4c0fb00b226a406389c90112021c1938323134a26d41d883e321a2224a07dc0591352031c4e48087011627443c8821b138203ec4e687b7154626940bb84eb152503ee3c880c71392274410d89c10ae603ec4da805913521c6c47d9069134903ee4e880c713921efc06389c90e3601644d48dd51371031e03180650092019c023804b01f612341e481fb00b226a4044808b0d52031c4d6828f138a0854393890b120624344878ced14fa2dfc3f886f906221afc06b8365094e27044d28189136a133417e89d1139a1c742e98996851f1aa4044808b0cee0a3c53140c78d52138406389b481f7106c49c40c780b226a4063805913520224042808701161c9c158890d0cee2dfc4e280fb016a157a270c3c903f6022404384e113620e944608d4889c30b7c02c89a903ea1aa404280870116134c4e286830c5233ac72584a9134a41747c1872689a719dc36088de899b0f240fd84cb07622a7c44944cb8112021c1d883e289930e5c28b84390862001c3ea449b8e663f5a1e4c3c90d7e106c4e280890116321c37c86a9091b04fc4dc43c9883627141e48f8488db1ccc52d44498bba145a20dc67714c6242c67686c11c05100e34781f506021c4c5f282e28793019c03280630096011c02483c91272100c3d387908827205458c440387921c843c0871e87930f244d8871d1dba27421e4c0591352100c1d1848d136a0f1c1e483cb001a274420d89c50d1211240898d2f0d7e348a201c40308da104a20dc0890116106a246cbb11dd5104e3908059135202240438d2f0e3e224c467878107c61e444da84130e4e240c4868a7d16fe129c4d280430a6e334c5f7446d88061c741fc89d082bb0e04381870900a205743bc441b8d9219dc5818a6288072e245c3806700ca018c02580470092100c4e887910e3a1e9c49c4413938216c441c44038fd6021c0458403138205dc2f94403876226d420189cd0e4e24145a08b8508260d5c1bd875d135a1aa417681df0e0a01644d4868f0c8d104e1d889b500b226a42098321037244f44dc87070a5a32bc06486a6882702140438d991349100e38187090f8e0e042d3815d0ef50d965da81778b6216ec3c840d18d722582063c0e71349016606889c900c601940248067008e012c02c89390cf61c9448587ed00c601940248067008e012c02c893901a2272433d80c681a3018c032804900ce011c0258059127219e40bb80d111e10bf61b78c5282ef022404581e10df50346428806300ca012403380470096016449c80c7811202140bb40598826272406882fd0e1e1c4c11080870116078424681d70cfe38c40fc864300be016c02c89cd0126031c81b8403137a1f0c2b789d1138216d42f8405986ca26d406889ad0d560162201c7b7018d0d9624d82211bf201040688745051626e2068c0d108da0bf416f89b10112021c1b28403099626d220cc4310445100e068831706ca0bf416f89b10e1e10644e6839108360e8c1dd89d11ee21eec201441b8e1e0224045839108361de435482b088371eec4e886c30999034617e82df1362034420d89cd06ca13244da87bb13a21b0c1dd84cd94de32dc70144c985fa0b7c4d889a501a2106c4e684c913920d94044808709970e945bd83e28993022404987c50f6e1f0c4de89b513a223144e0441b81a20bf416f89b10112022c26481e10d561be4476841b161626d453b87bf13a1132620c89c881a303444e489a506ca31dc5bf84a7810a021c6cc436585fa088425340d185fa1c3c38982210112022c0f08365136a034420d86f7094f19d4094441b85fa0b7c4d889a5200a23c2068c6a90d56273433f80d086cb1a1420d42fd9372) (ReplayFast.packedGroup 6 0x1396063821b11761edc25c89c31331019e34785a1169a019a270c0c50a2d041e02f85a88117032c0458106899b3b8c1fa44cb8f8a0ca2076c0ed140112f633a8b9e8973031c11d800d0c82438a1f6c5190a2a327c1f680c489631ba479044ab81960c6c0fa8304894704040204247886e12ac25182471d31129e0fa8159063a33ac2858304891b1c447d980c488db07d43478e9885372ab432540018cee00040c8c61f0d9212f43c28929124e3214420865909722fe2000c67716de2ea45ef867705362c440be8191114e07cc3648bf9093233f43ae875b02a609c424785410276000423e429b8c3e1b2414d892b14de38fc151846d18590a6e3648ced154e1bd414d8c40817b18ac31680bc86571ccc70d429583c60dd45fb423f82a60a52086c10d021608fc19544838ea601e409a856a88ff1acc358813288eb291c7fe85b1007a28fa236d0cf11dd11a62a9854f05b615d40a2446582be0324197888c8243068c0ce8121026505763dd83cb02b9109651d8425144509e657281be818f11fc38d8a330e3206fc063827908ca13ac6c88ae488cb1c6406382791b2206fc38d8a3d08fe360c57244538b4602ca219c5a31405034e0df8d910f9a24a45e68d830a42035c03b832701a5109e1b68f7e868f167c64f8b170d761de2142c68b137d09e613c847f0e321e640594279818e11fc6c18719037e1c24382834712a628841d88279146e00241428a0284f31c640df847f018e28846ec83470f8644dc30789f10e5a3702004c279191200221a3c47f068d0a1642c80b280af06d409940478e0e3a4402b8060805f00bc023828481b7011c06d441f808e376a20dc02f008e4292205c02f008e1b321fec02f008e252a1fac047005e11d214fc047005e0a7a0edc047005e076a1aec02f06b903de02380f687b300bc4b24035805e011c01a406d805e011c03643c9805e011c2b0419f805e011c0cf40ad805e011c056433d808e0cf2152c02f008e0a921dbc02f18750e860238f608413011c104438d808e1f72016c04700590026017804700110e1601780471a4d0d960238884868b00bc0238c56867f00bc0238dfa84f3011c0178278862700bc023893a85fb00bc0238e4885b700bc6f942b5805e228a158c02f0d290ab6023802f1de10a9e0238c1e852f011c4d54295808e15fa147c02f1c1d0a36017804716cd0a0601787e284c300bc3ed4257805e1f7a126c02f0fb107ce017804714e107c60178047101506d6023802f1a79064601780471021062602387e482ef011c401404d808e01320a2c0470ffd04ee0238a888267011c6084129805e011c5874103808e00bc36c40fd805e011c12b40fb808e2a9207cc0e703e103b637289d681cf0ad451240c78e3611fc06a4095876e28a2044c3150805021e53b8a14810b01fc1ec885a801f0e441d0888d010a1c3c007406587220c5c04a403381ce0c5c032803d010e02241c88033012b1d243dd81af0ef206d4042408980ca021c073831701de0224393890d0fd600f42e783db012a02bc509837b05be0f2c3a8834d016210040cb85ef146102c61568280815f00f46d840959b62025448687eb12062f244828b410b9e360c51b8be906d214844a981a7146102564828b410b9e0252044c08701ce0c5c0dc85370f821c9c044890506ae0e3c5a084e5075215bc04ac75f146d022601e888d02b602142028313052a174c30a408781960c5c2988087012a0e3a032c065011214c416d838d010d0226032808910be02bc393890b154e039c4fe8bfb14a2039c18b87210f362fb407e8128815f1c8401c4065811201941c680af0a62021a032c08900ca02be3938d91192228e2032c3170a62032c0328fe5012b10cc28a808b8c1a0312044c0e7037214dc04580af00be139405884530b5e085c16c809500ca022204ac3170e4e240c04a8b0b06f610041d18789147102c601980af0916022c07382eb07b615bc2ca8727120a02545a0887d066628dc05f8a39008e360c5a2875b12a637645178f9b028a1532019c7c7006502be29b838f010e022c18b8727105202564818b0b147226dc3778a2e811714dc0dc80af0116222c3938903161602c4076800d09c6184c07c80c71ace025207cc1b9015e14dc0458317105103b61c7816b018e0b7c09940c78e4e240c4828a13008e00bc53e8b0b107a14fc51c8dff1e960eec0638a76816302bc0dc85370116222c51c8047005e0c5c1c780b1052e1c9c4818a7d1616241441e853f142637fc1dd8a7702f6031e5b48801070a20b463d869906720cfc0a28eac815f16bc64980ae817f19f44f840b1878e39b41568400815f222c51c408780ca3c12019c39101ce0c5c0dc80330e1e021a045c4e50b0a184a044c1b901963c14126838d032212c465780ed015d018e17187150a62018a043c779010b102c146888c80cb0b8c38a806381962afa019c1b901ce0c5c3e383a0806310b43158681088e2ff4232810308d100be0178031120500be754802f006329f4130402f80c62654342871b005e261401887a9131100c6017898500c6265401887bf1c322622018c02f130a26244c889a10b76018c4ca86850e3600c4019859d10de25d2017c031005e02144c8831110ee204c01780330a4a0fcc2dd8064810b018c4ca86850e36179410d8535122626844ce808512fa2cbc08780b2810b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c05c80c71aee114a05cc0c71e6902be4f380e10092295c51586b70dda03046d483ff0c1d0126063803d0436086452480af0cbe13ac09f804920d209244f38c711455012601e821b015e04fc527868b13f602e43df8049146e041e0638ecf0a76086c01e843708d604ac08081070a2a3e3c285413f8ade173c095c52f094502be09580c720d228dc0958b8b043602ba095c12b0f7e1a2c10d8a49007a086406389e70ada04fc32f826f09d63b6429780411526136421b846e84df086c09587bf007a173c024413f843600f409f85cf0dae14bc09587bf09360ca209fc21b007a04ac3df80488257386451b40b9807a0864345821b1492031c103873d0a76279c5478cd8815f031c09f843712660a2c297825f008204047298518815b0b8479840ab8eae02ac0568d91015e012c05980c7017219fc811862901d2178442c8ceb12de0b8c21785ad217102be05580ad1b2203a40a58ecb037d02b605780ab8eae168c05580970a5e30ca055c097015633746c840ab812e031c0558323126502ae01e84f501e6052c3a980ab0ab6031c314867f0ab102ae1e8803d01e6052c04b84f50ea606fc06385af20161b4c1038c2f074637f405584f905ce10c471888d3064a1cec1a140ab8ea61c4c0954097812e02b448d80e7219a012a04bc0ab04de1d5c4e9856f012e022c020868b086e14bc1de871104cd09be0568a7a84a7215c0f940ad815607846448869012e0f4410c80e70d5602b42b789d30ae615dc2bc825300960dbc05d86750bb1094e3ab80ab012e0f444ad808b0082158412986750cf213dc21b852f0c52099a129c09707a2039c05582190b86171c35582cf03c235f41b88133036a038477140ad894a025c1e880e70d56328c48e8ced040a13dc16784b512421fc448a883310d202ac10c895b09d6171c12980ef1716012c1b783c319b60f941d68c0d029202b41fa855084a702ac04b83d101ce1aac651891d19da081427b86290d161d5c0208db1086e14bc13340978156086404b84f709d6187c406812f8d56239c48d8738812f025c0fa8687018e2c4c129845f17e9025e0f086870c9e0884073804b0d560dbc866891b123a21a4644812f1f1a3d6c57682810d3a1a8c32986250c4e09bc18881e5012e093441f428183be02ac0f0821901ce1d5c23c854108f6151c30e862717ea191c4b784a900c209ac0f2883f049a025c15640ab81561d5c01e87d0825718ac09a8d168157031c2a483d1050204ac27b861f007a0864055814b01ce0e94252912b07ee27822a4c281025613dc07380ab1df6052a27bc4a514890f4625289f4850306fc0f080ab02961aac42780e6825700f410c864f03c202ac0a586ab01ce399c1d28f2f0256213448d891d0a92047416782c910423224097801f0d461a7412d8625061a083e140820e81571aac05580c707a22ba407443d1818e16bc6c8821907a2129452284eb15d2187c4e98b90894b16ec2d881bf007a0862055c0ab094a16ec0df44a5815600f42d882188157039c0558757094a36442d180e8894b1a1433a80c70b5e1d443d586bf0d561a44248ca4513ea236482343d18ea22a52055c5af07a2364434280aa87a3039c0a5803d043213ac33f8a4509220f447038a068923187c52243d1807a19d46d880e7018e1aac3608ea31db227d21a2c90512061cdc53e8344875319ec01a872887370c5c81a418788723aaa023c76d0ee2165c0b2829300c212442528611030e12a428784f7018a011c1cd8fcb1ee239821cdc611030e059403083a9019603fc1cd889907a2245c64c442987da02d4388870d0a0e192c3be81df06ae3d94392413d8b3e327c2c6874d1f4604f421440598e2201622d4c3711ec636ea25bccfb096e3882165c40b1de508a60639068843328bc0edc5a903b6288c3e487c50f7e168a0edc0c70e42076c0df821b0432281434590a1045201045178d39086e175a133cecd0c8a11bc5fe86bc8453031c10c8a051db228ba10cca2f0b52076c0df87b714820dbc10c85a903b606fc3db90cd1481086648d88691eb6206c17641db83c20f6c2d482670f021f440ed82190452076c4f9826714820f6c1b18a050cca0b2a114c1db07b61e04020822900ee1096345852f08d508a60ed8781016608a42958f8103b60f6c0878328845308a44ef43c9924a2ee2114c3db04ce1e042128a4083b7099c52083db12ae16cc50286650792076c05a8229145d16ce063906913be099c5208781063a3b6487f84031476173c6c88357034a3282133c5a904ce16cc346831d03ea374420145b38b520f6c133803b13461f0c51d8b99125e1fc44f98d2b108e277a133c0c704ce41a42d487c314761b944ef42678b6628f43c085a90f860f6c03b828b04ce01022d9c5b30b521f0c51d80c70dca41a44ef45b3a26e27ca2d4c8a9145d169e1478cfa8b3b0b7c79f459b8d8e0fd20d0c7bb0e921dec3bc8b4d0b4228d20aec749007a057487c834d03422aca2c3c71d0dbe3e122c2ce610a2d16066418d7f0ba115fe58b893c84930c8c124456193be16c44f0455f8b5e15946c84557913a07c2235c43708d611bc2638f151a96373a2aaca0914ce342461644d7818e135a045c533063e022a29ec8a10265149654c8bfa80c7031c2978f7d00c6155a251c43711a60ef43458d4b0a321ccc251450b8e222e7a284c7b71151) (q (ReplayFast.packedGroup 6 0x3622047c03f0d0218a40378dcf0a6210dc07f8ceb173e097c7c7832b1d7612d45fa844719ae3d9c1338113038608e46af84d1069601141a4403f81fe1a043148b9f086e097c7c7832b096a01bc0af8703011e18a401f868102be1c0c0c983a300de373c298843701fe33ac5cf825f1f1e0cac75d80b50a5e3f8c3548ee103d215943aa87a31f3e3e9c1e7818b18cd057e01f83a301fe10dc67584b50d0218a45cf825f1f1e0cac174806f1b9e14c475d852f1fc61aa438b871d1c4a044c06180611dc207a473f855f03ba085c484832e822703fc340843717ea111c1338239022500fe07f843719d612d43408629173e097c7c7832b05d2057c07f86810c522e7c21b825f1f1e0cac25a806f0e0600fc047c05d12de030c3a581fd19ad00fe340862900de373c298843701fe33ac5cf825f1f1e0cac75d80b5044214bc7f18bf503be1aa40308ee103d20e7c245808f007a062c5298a0d13ce292450e8a410cbe313427580e110d616041b0803e8317062c48d890883172dc404ac7270581023e38187550abe1f2c01c856503ba023c5698d3b176613ec04a82370809057e340862900de373c298843701fe33ac5cf825f1f1e0cac75d84b50a5e3f8c5fa81df0d521c5c38e815f00c23b840f48e7f0abe062a0afc0ff0d0218a45cf843704be3e3c19584b500de373c2978fe317ea25bc0e180c302be1dec13387d3048a090c200418b83ba0cbc134818a865f279c52b80e106a1085e48d891519122c2c3c4844e83fb173424341c382ca009419541239d76049c1a940eb8b5e36443a98f9701d504060e1826481ff1a04314806f1b9e14c4020843704be2fd45cf826701fe2d3464f85170186075c83686810c5201bc6e7852f173e03fc5a6843704be327c28b80cd0d7214c402082671fc62fd40ef808502461f4c4e58100810b033419780c303ae24940af81271d76327c232876706a6021483a848503fa157c649847281ff085c07f426780de3f8c21b86810c522e7c2508cd7098a448a10bc681086e2fd40f7806f04be18a45cf8f8f12de145c7708cd700e903fe340862900de373c298843704be2e7c7188f8f12de1612037c43704be1a043148b9f00de03fc3838733086e097c3408bf50c7a23d47c286bf0c5219bc21d892509ea1c3427481df173e1aa429785290a62085c35c835513ca099c07084fe86ab14a43408629086e2fd4399863d0e0e097c47a866f0a6210ec1aa426788ea279428f80e11172348454d83a3095a286c61b8a29162e068210bc52f0a6214a435f843b09ea1c543868217122e099c1ab835514a6362450589492212180450d435589ea13a439389031792147c29180e10ac1099e27a84e904ce1c9c6dd890314922f24215426794a636240298a0a842f13a471388f30071077650d8a1f0ff6285a0c5c1951b12282c4a48a1a81ff3e3c28c406f8a061c1c39984370d022fd431e89250e2a1c340ef8629173e03fc06486b908c2010475d88c700de0d5448381dd0246040605a8b1f205503fe28180b50e661a0421b8bf50c7a249427a87150e1a1c1c0ef8629173e1aa407f826700820404767806f031503fe10b821b01fd085e39987070d0218f428184f5018a1c54386806f082a03fe28187070e6610dc12f868117ea18f447a8f85159213d40628629173e1b9c4b78251042e398403e80ff10b9105605a8681086e2fd4492825f11ea077c3148b9f0d52161c4b782511cc22ff423780ff0316174c42e418b8316065451f8a4714162e0453682f0832b1c9c6dd890506ae2d041a689088317294c58f8a0c80df140c28380b50e6610dc12f868117ea18f447a8f8515921c340ef8629173e1aa40c9806f057e062c237804101921b9c1e783d3032a294c5158a0d143a0d646264195882a0b020c5c18503162ac435f89250d5213645fe84e7024e18541a9819520563edc4fe84a313d912d6316873083d707ac3418c0489471b844f5449b897e1b1c0f944919f56174a23dc0a109c911e6020842485171d5c0d8828b0a5e10dc1cb87950a1d118636b84cb1c31088e21c8222841b08341d6830c88bf243c3f8890314fa0ebc0b783e0853b19dc5fb42338dd6102c0b8c3df02e20f92010c29d07c9007600e80210465114e4ef8ec7142902f605e8fde87ef0fdc0d844319466289c22989e30a12086c522803d147a293c2b9843088a737bc083c68b020d10c6527821b148a06943f480ab0bdd0ffe384870f07ad0c2618489f687a3145c05a846081932d3406483ec8577293c0bf8a4482e724343f58903161605ca0edccd913b5051e0a3852f1441051e3ab8a2105d604ac21b868b028e0aec461400987ee0024295821b037e1aac1ff81db1cae0f4405a866287ff39c451385c50d562ea45728cab0daa249a1fbc21b037e1b0c31b43d18a56031c2c18c0f0ea613d448881391bfa04d2004c0d51466288410d81bf12a60ec46c18008877b095c452438f990a04ba1a1c9d509fa27ba192c0c720d22d544ac41438132050c08f42e1880633ac21a838e855b29144fa867903c21aac2484281818e2f2a137c357011106c602480c70a6a1a2c489413f8da2080c61740c18bd637fa057c4df009a22b2040c323018e14bc5d14049946e02bc024852f0dae126c06085a3021e020419440af8092031c0579069179606c2057c049015e03042978a368183) (ReplayFast.packedGroup 6 0x11451d822f01a1026604c8a23030a141c280850507d906163dd870d0729026604c8795140902a605a80cb2222277a04cc219147e026450a870d0e2a04f403e81850efa0e241c583571f4a02a48464185921633b4354803f147a081425a89f2827b168409e40d1843228fc53180d082b71c94085c7fd120903d60cc80dd01e902a610c8a3f0cea19dc22e8a3c814f397421c864b03de0bfc2704045945e029c51e86c1043228fc531852912ae0114054803513e5011610c8a3f0cee01145118a6312162a9c4818a7d120a255c583865b08820cf444041058d1e0ada043c5291996296a037c795043d01160438a430336290403780871486086451f8045140a057c7ca886708262902043c08714821aac0824087810e086451f8045140a1f1c0ad877f0afe0d5c51787770e1a061a043c07d0d52041452089031616042c35f89070e9a021a082c219147e011450285e5020a19dc0894105843228fc392890516821944082875c82db0a8c0c5410b821629040b6810b1482061450a83bb02c106160cd8a42820b28bc08280d082170614085418b8d3e1a8c312848f0976052629e847c82171aac0a48045140a290c3e083ff077e042c4828b41108220545dd82f710ce0d5c6f1834d147a09543b141858d56086451f80010225042e10c8a3f14c6042c4b48a3d042a27ca0b6c74d120d05260a48a430746058610c83f9147d05561e385f882930e8c1e583cf079a2854006814909c605540adc597145d05561e685d30f82185c1f48aca829301145028a41102a21c4482830d03f6042e10c8a3f12d2298c4f98a3d0e3a3f62084c9870621035e10c8a3f0cf6034601f8a3c808b034417583db008a290c0858a3d0222052410c8a3f008a290c0858a3d02221c944818a7d066637fc08480d7062e06e45f38a2e8293086451f8725121633b44828b4112ae1b0c3558bbb194630b446f815304ee124c1b2410b843228fc0228a430d92298c4818b0b12ae390450a88e9075227ca022c0d102160112037c06f1479042e06886ab043228fc085861f147a044439287b3120a24345a08b7f0eba2fa41ab8155062e05240ad815f8e3a1f041f8880502be0f5a0a4c35702c217944ab8197036e052405a830703ee0184245823e829305244ef415b843228fc06881110e4a24345bf86ab120a2d043ae835702aa0c5c18a890314fa1ecc2b787c102b61afc3d08bbf11bd056e38e87c102da0fac0ad82d3077d05b64ef87c11ed2101a0adc8791f0905560b087c1060205540fa81b902b5058638e87c10e1e0ffc1f8880502bf1b74006415593be0c0418181f5016a056c0cb8149930e03d2085c219147e03444ab83db0216044e0538a3c8223086451f867d13e6043618a82e082171aac531867709a61b04482890b0f661e945a08ced154e124c3ae8be90dea15a40a9838c81a329043e38219147e241c008870f1f2a042c0fb81f501a227cc02e8fe50212240c4b4410b80220e4410c8a3f06020c5c0848af481a3018463980d0821329f422940bd83ea02f41414105843228fc5318905168219dc4ab86c90eb6237c080c493047d02a630e868f066d02661d2835900fa243c3f883e1120a2e14177814919ee09d460c883d067232040e4816d01323652053c03f145d01f610c8dea80e708643928a3e808b00f43c08867142a0f2c17d804500df00f410c8a3f0d5619dc3c087b31e2228bc2b784e908c6296a022ca51007a28f2018c03f1471002e01f86810c5200f438e806f0f4601cc1e783d3001629840fa8ef508ce10d421682e30e2e02a41838007052625bc1ce400b807e18a438e8681032601bc03983d3079e06143ce82bf074600c4005821b065a029c0fd81611f7e116422a861880171e0401f86a1007a01f410c800b087601140fd830d10ee204c5188cd913b901f601f87810d4201f4047c43b001501f601f810080631a04314806f00e60f4c1e78185031e1b743d183a3006201f4084871d00860f4c314810503d60ba438b407d8e3a41a4340862900e60f3c01e81930f3a1e8c0c78185008601f401f87810d420f4c36e82bf022235ec047866703da0554323407d807e1a0431490e70a6e01f408581670fe616aa018c043007a00fc3408ce3021202a420e8421094200c4769853709cd04263c0803f0d421c7483480430d0204240858537011e2fd42288101808a07ec053cb291469023e0ef823702c210ec5098ded120a2e145a3804b1832039a037c6290d021c743c0803f1fb219a47cf8fa70d42084c223818f030a0f3c1e980a70152040403790690086023a080c43b007e18a408040a78e3a3e7c7d383d3079e1a04314866908761e0401f86a1014e0406141800a814f1c747cf8fa707a60f3c0c2818f0d0218a43348fd9007e01bc83480a7146a1c9c6568a36814f010c38e9069088e084c34086290e921c5c053808f8212043411b845117e901be38e866908760f3c1e987810d42002a01fc0ff096a10dc67586810c5201bc6e785310a5e3f8c5fa81df04be2e7c3548f8f065602d475d803f011e030c17388091dc207a42af8039022604041ab8dc314a63134506410186960d3c381810082271a04314806f1b9e14bc21b80ff19d6097c5cf8f8f065612d404780c303d200fc77084831fc6202401c85311d76157c35483a30f1224a44938c8916e22d0483e875b0e4e))) (q (ReplayFast.packedGroup 6 0x734434887d0a9a152c04e8175082e095c4158143013e047a088c4eb1ed61482084c5e51396042418585b50006024c23a410982061edc51440d78296286a054c5dd0089027e1b682ee80fb0b3c33b894d07ca05c40d1828f0595011628b84c90872190c75e40218cee1b2c6604011a0ee0a5a001c011000619940b04003800628140228a1505be0082022ca2f013e29040018a05043228fc0228a3b0022288c4ab835f00fa277c25589f30e4e36ec06b8109092e33fa03ecbb1150500865178003140a00445118045147601f44868b7f0152000c502809f148228bc0108a43142a01f44828b410242147408883571cba1d7c21c8c3c822300840088219221a0c1c0fa81110661048604f8a4100062814517807d121e1fc44828b410e261c4410c80451476004451185dd0222277c5418a150226145c2b7875f06ae32fa089c5dd0c764322088c5311d2d033e38883970872112204fc003140a027c50a80cf000e122c1ab8219147e011451d80111446255c3938109874a2414481890f107a29f43f88c3706720cec1f083df04da027409040cf9f2a290c06787130e120b8c08480111446086451f8727120629f44c38c368213011420c810913e607d44b68b4d035e1df4325842f11a9042610c8a3f008a28ec0088a23074a255c16789691502242c481890f147a33b453e87f11a921f846108c1503f6080c1ad828f1de61afc7c240cf843228fc06789df029e27cc33e872b14863e5406789df029e27cc0088a23120629f485a8a3d0e3a18a438b8795145d033e0228a3b0022288c08489f303ea033c18341098022288c0228a3b043228fc1d28fc0813f08640228011000628141c38029145d008601080c481370b3c0d28fc11c520d5c1ae86fd186a17d204cc77d06ae3aaa001c1130022288c10c8a3f008a28ec4ab80030cee298c36086af0d5a242c4818ced154e29f464e8f11082215a45fd8db3011a027c04d830f155e0ebc1b683dd051e1bea046c24d107e04cc0f2836d0539000e0088a23043228fc0228a3b12ae19dc5318f110d82134c04689051216137426d8003013621046768aaf17f20cd41b68148811b187c33b8a630d82134c482890b09ba136c4208aa717f21a7c64e8a87081e11f40e583bc8023011451d8219147e004451e808d14821c9c4828b410d5600fc371408d808a02342ed80d1145d02360088a3d00a2290c0468219192628fa046c045002228f42d78d9100a31d243dd8d1d0e3a2e5c4b840118132023452080110c9e04243a683810f760f2c0288779193e167c2d0828702b9042652180450432042451f40118022026610c8a3f0132187c6c18a6a81a31d243dd83470205004650a808d1482086451f8011008a03440818a430213364413141038e921eec1ca40d1993e019c1c986bb030603ca046c219008a28fc0088a0507b628ec4ab8727120a240c4868b4114fa2dfc3f5808d1aea0424068810301de15bc3ad875f0bde17b41ba816f092a107a084c4ef09da16e42de851b01f60c42081c08d09d2086451f8727121a2dfc4818a2f1d7e034627784ed179229f40228a3b12ae277c0848a9b0e6a081c10580fb076e3f0c749408d84323c4451f407389ba358a032ca9112150046008811101a1004610c8a3f008a28ec0398a41002228540328be117a901961c88219147e01145218f951ee21eec1628779072e169439186bb02ce058c4818fed14fa0dac03283a31536277a008c0731482086451f8045147600443dd808d148501ce10c8a3f008a0bac51d895700e624144858903168229f45e4816d030e088418a88e903ea28543fb810310da05dc42281e7030a189c2c4825b1b060744182820b0bba0acc51e41858fee040c09983b70309061e10c8a3f00e6240c53e89f30066261c0c38d83062200fc1038a3c830f086451f8033130e01140398903179229f44828a3b06fa10ac4aa886d1b923b8c2ab8442830b0df43fb8103054905b62bd86b10f65040e35983671b75034651e8099843219dc51f402181a2288c10c8a3f008a02645208727120a2d040818a75140a1d741ab8903179213a44ab8a3b038a05b40108521015a032c4c3410381321aac52040218e4e24145a085b90b7a040c010416d843228fc04c8c0914810086393890f0fe22414420857d0af617a42d4813310aa06d4010875902da0f8c14f8299031505b6155816c804300842fb41038fee0d7c4298f2f0bee15ec35983a702760a32068c219147e011404c8a410e4e24144208b411476255c08185b90b7a034450a87f7054e2fa465186ab036a1b1c12c818a81a31c1c3868715013229040688103030a086451f80450e4e24345bf8905168228ec1e5859d21960dec0ea89df060e02d465e85e9194506162d78219147e0114393890510822d0451d8957140a20546ba8a1507961ed435f8ca30d5619440ca82550315040e1ed8219147e011404c8a410e4e240c5e484e9038a28ec4ab8521020628143938903179214845b88d69121a1fac53e8905170a2d041be8c5d01c621b413e8261054a20dc7614103930e032c18b860c81a3086451f804501322904393890317922c2c4828b4116e21c1c27487111476255c5218e271b3e2d8c26081851ad2148428f86bf020628f4189843b140a11fc339875d130e074c1ab839a813302640688a42830b2c2c332878881a3) (q (ReplayFast.packedGroup 6 0xac327809f00922db42b9814709d60c940134097812e027404540978116035402487b700c6025a06ac08b007a03a4001409d813a022c01e800300c6002c0248b6d01aa051a074ca2101ab002c0a583a500c600ac2b98a03078627c2047c33f011d022e005814b001203cc031c0c72142018a03bc03d0005018e03b868b00c6031c18e8ed91ee6100c0fa80d51ba2022a03bc0e90082018c07c828b013a01da07cc02b0016052c02480f9007a000c088834281f300242d1807681d3018c015800b0296289c4f18f2d13ed023e23485710a9d009e024802b0ae6002c0a580270685022e004800b0296425c25940638012002c0a5806301d2022c02485cf1442214c48d8c89171634b2045c0631716002c0748d83018e19fc314814101f207a41cc808b0f6e1d2422b8875011e20ea045c08b080604aa07cc0c70e860be404540e9807a024c0318009057202ca045c1bf0056002c0a5831f1b820302031c4a701fd00ae004800b0296289401580ef011627d43b08c89112626bc02480630f6e027470c80091461034e04e804881170024063806301161edc6ea8a308117002402480ab00c600f400184eb005603bc00584ce80c700240df800b029628941d5802b01de29bc4948c890ec100ae00480c713c241a4004806313c200ac0454063811600244f08063001227d40458a250016052c3908a0701a6291474f809f0615034e00489e10a660024045800b0296031c33f82f901e5022e0048a250092034c045889113ea002c4d7814a81a7002411489e0811700244f08a310016052c40a808b140d027e327809c8013002404f80d3140614d40638b2e81a700241fb8a20813f06c4004800b029628844f8809f1406086c0df88151122355a04fc00913e200240d8821b0016052c510835f037e027c48c83631465027e510835f0756254c69689dd10e232245a0883d112624a4797885304e62da43c7809e801300240638ed90012086c0df81b10016052c0638f250cda36a400186ef1252249c64488151641027e24b819e801314ac0d8821b037e043c01f800914c9027600580c70e921edc23d403b92520ff46224019948a442c823400b8076002c0248019020e06fc0558ba9124e2d042d181588017006404f803b0016031c04987c511c21dac0f08003037e36441d1878d125232242758a9b21362fac6f490188033027c01d8019013a002c0638a27028e28944f78049173a149455383a3125622ec62381be813f027404f8a21024a027e297803b013a002c06980490126000c07480e7144e187c07c8327013e276a07cc0930006027407484eb0016289c01d80e7018e1d043db827881d3031c1918b1481a7006404e800b0102051a01dc0190016031c0d880090f9200ec09283231c2900ee00581b10032002445b800b01d2360c4e74019813a00ec00c8a210a56043c500403b8032086c0df800b018e0a140d68a09140614ac3d48e0d0cea27ac1038d030b5e17140018e571d76182a00cc09d0016031c00c8a271402289401d80490d56288476c80f9173a034c001401983c2031c08381bf0286024c01d8003140e313c0e089290032275a0a1c107086601240558107037e2ea44938b41028605660748149145d050e18c88d2825714bc059410780161d443df83cb09ad034e74e88da8147094c12e409d87b6002c390809d061610c4390809d061600f410d80a301a6041c346800b0a5e04ac46984370e66091c4c941078e420274185803d0006086c05180d30092002c156857311f6041c23c82cf0cf21c8404e830b0146034c024800b011608742aa41078016041c4ea40d38ea21edc53940a380160f6c390809d061610c410d80c701a622ec3db83a3014614944f840d3807a086c6d88a311b06000c06380490b9e0444638814313e102761ed800b0f020ec40ae80490362024c01d90011b2224a45e6809d1b0614840698dc0813b0f6c0ae80490362058404987811b22000c199872109d6056404e41618076002c53280670255057635583b114de0ec4005815d01d228bc80c8eb082bb249c5a0875b02b315bc005812a82932e045184111970232ec5fd402b9bde00aa005c03f0015027e070811080a733644ea400b81d20524510800b0362014c0df86330c1e02cc063809e80a7002c024814900761edc02980979cce0ca411a4053801601243db80a28017052451080e90006031c3ab800b00a6086c51885cf03c21aac5c0891d19da318c4f88d83012e31c40a1d06913b9014e3ab80e9037e014c2e78633194d014e0a48a21037e03a40018143029228841d8800b03c21e1c35586371256280c676815918c627c2005c15d1406014c4f886750eae0524510872103c2433431b891b061621a47c681df0c52191c324896f0c0a12a403082870ea2002c21682e70699057602989f102922884074800302b2050c5188b8112362e2c5e68d83012e0902029c757029228840748003018e08840298a0300ee428410d89dd1462173c47d4053829228841b786750eae254c07487210c52092c185821b1462173c6018053123a24840ef81e3045633b43f8864718420f941ef86a903460eb40f0828f0df1052609280e90006031c5e580b30e8a27744708a3119b201244038b808287086c0df83b10a72370416e4121882e095a04fd0691b8102765e8860f0896323c4948927045a) (ReplayFast.packedGroup 6 0x1b430f86ab012e1abc3608749004e034404f8437033a060c2988058833b10dc03681cf0c9631a405981df08e1060e055808b030615bc47d418381560694050877d06ae03fc27588fb15262dd42ba83af075a0a3a07ec303060e07d405c40ef807e009a002c005004d030601689cb0ef2060c7d14005800a06fa051c2a30145001600280ab0d5203041c08511030a16d401f8ba912523214033806d17f602ca060c1c10182001435480fd02e205bc3be8391162e10e428b819d02e2035c0778ebb031e16bc76a8b6081fb02ac2da8e228183035c1cb878100ce03ca002c0a1013e1aac04b81c3011600fc0368c17124e001438680c102de1d3406b83ab1d7e15bc1cb8c9f011e09ac1ac86ad01f9001604b8781000a035c04e81a0800b025c0e28397011e019c00241c5812e1e04354809d0eed070e35580970f02070c047809d0355070e3558097013e02ac0d28781013a068406b83ab06b2225c0e0c03f00d906c60c381b080e30c0c1808f2900e106fe3558096837340a405641b38c561c5a0d8c18300c101c6038844c833b022c2988b7880af068c0ce805681fb20f443e8339190203f412d84f1067d06be3dc871d09221eba0d3c0650097043c504807709d6187c535808e8093226c0718260801b06bc48687eb12062f244828b4116e2003450383db128e01dc0258cd907e606c450680491b8a35a43af827f034d00360d9800d035d06ce1e683cf192a06cc1f3810e836701dc27587c1128e06cc4828903036200345a08a7d141a0e8c1e68c950ba612bc186888115360d140fd861d13ae28240dc871d0dba19cc65184c718c106ce392808e805f126c01741b181a2280a006c19b0f820f6c03b800d044206c43d886bf00ca28240878a0d12162a9c676890510822d044a386ab20b2328c2b48499185a054c13885770719019601f8a02801b28344858ced120a2d043e0808f128e27ac33e80650f621afc01a8a090dbe1b7482c800d185a0d5c161815c80cb27ac03b8903179224145a087c10b5e174c66889d703720194504905906ae101c15785868363174c03b84eb0b5e0b540d98321036106ce2e983cd0f8201dc27585af081206e40d8c9d718ba204c48681af8e4e023a0d6c6f5092a1bea023c0471f5d05a62cb816882d7016c0b540458f2a0112000c6ab000105663dd815883431d34539419f8a7e1692009c53f0025005629f8014832f14fc67141958a7e1222001c56b0005064e2b18002831f159c0014135826a000a0c6c58b0005062e2c78002830f164c001412d825a000a0c2c58d0005060e2c8800282eb160c001407980f2000a0b8c4f5000505be3a58002805b1d4c001401d803a00b209fc3c1027d011e0238f0e82d31dbc0b4416b85263432022c3970089058601f846a80530e1c014415d8f8206ca0acc3910589052e2988598828f1eec15e41438d1e43a205ec31b017905065db80a0827b0b9409e41318c5204c2095c3ef0155044652e8026821f297c04741078cee196a04ac2a1012d00260048094810b002404240ff801211d207cc009034103b6004818c8073002401c4029801200a2074c0091b7d039e004908081ab00247ce40d3801240aa063c0091ff1030600488e28173002419840b3801227e2055c009148d02860048962813f0024514409d80121f4a04bc00914a5024e0048b08811f0024505408b80122792040c0090e3d01b60048a4c809328342b98a06807b13ac746880f105e1532015ca45149e15cc7de4027801228d200dc53108d5002e1cb81d880130024013801b018e2f2c34580090436207c3c086a100560124081856f0016092401e80030296031c4a989dd1b6227c46e08a03139e31740288629116222e436d823b170a21f4690816b08ee38b4266854a8057002c0a580ab13ba280c0458c5c804f006c0df80b30016052c004868b0172031c5e58657009202ac6e083508037006c004800b004e1d1470c86d70f7e0c8c18c85ca804f14bc0048027064600ac01e80030436018e275854280570024297802700160c64191814b1c1206fa013c0c71785006e00d82810011006e00d80410bca1094004800b0296386436b87bf063203ca00dc0810013002c0a580c70e4200240158063004e006c50080e700da276c0708a211baa0d44185803d00061edc1f9804901172054458401b8116002c0a583a5011e3224186872100360c2c01e800309d6024c40686550861024e01584a519e1022e005814b074a022c0478c89061a07ec4348359004e1a1c049832713660bb2049c72100360c2c01386870016052c1d2808f19120c340fd803d000613ac0158bcd018e10ac21d8b5d0cdd023e015800b02960024390801b061600f4001808b06b20e9401380c710fe224c45f891b06723b7c17a842707be0b341648afd00921edc3a480a10972129427589990d7e024c551893f01fa0fd412d828f0ae2023c1c2843d0985024e390801b0616002c015808b02960d6401e800312362bf4069406d8452009a00dc02b0116002c0a58359074a009c1108721094a2f540608929124e24bc11680e501c6323c41e88150fe2006c19c80490396024c00184eb179a01b2045c0630016052c1d280270056031c390808b061600f483487828117018c013802b018e41a40764027804e022a036c3a100d9009e04b803f0862018c005803d0006)))) (q (q (ReplayFast.packedGroup 6 0x19dc4818bc9128210fc56e8aff008e242c553861f003a00f44a18208818727dc00ec969121a1fac4818bc912161fb4482887d059e19f42d883f3008e2f645d685ed18ea379c26e88270039026621b8007013a069c3a4809880a7020c04e8009007e068403b876f0e4e24144858903121a2a9c5e48b7f018613a42d880c9213a2fec02940c9886e14c406440c3807e10dc03b8a5b0a2e14c405a870105a1020e004803f0006291455b808313e902a642a8132813b00fc003800301da02740d080090d8629943708a19142e19dc6878da30b5e071c054407d874e382a02ec261049a01f469a40578bde17b413d84dd00ad01662c48e3711ee095c2a9882b023d011e0d1857517b100de71b824c8007000c2cb8529008e2f5a001c037061603a4001852d0b2e29bc4948869086e052c5a68058806f000c0038037141e14b410f843702962d343888c69085100de001852d000e087c01f84370036052c5a6871118d210a4532400b95f22512001c003013e03a418584b10115000e29480070b2e000c10f8437001204e406285190082398475d816100ba19d43958903161629f4005894508b600da001c59702de05c428788871d76000a054c1710185002e3368b0b14fa29bc3b440078016001c2cf80a8813728943938c6f03b501be66c89d88053289c5228a1913ee026c4f1400b8052002a001c0031ca2063a005c00b0e4e01bc06d8903161606144a280ec81b7240c58580db0cda29bc07640db8e9a036a067c3d3002901160dd80448153001c1c387950d7210e4067829b0a2d002e014800b061500a61cb87950e9223e402280a9005203345a68ebd0efa10e414d400b8f2a027c1d88a6f125e1fc410f8781013e02ac014809d01ae002c1ab80071032088c04540db813a1dea061c16f0eee1dec1498193031e2ad462140a39e921e1415a8786810b391c3c2810901ad018e16b82931f99008633c86770165005e175803f0012005c010808501e61c9c4858903121a33b45538b0b17922dfc3f5801f014600e45d4806300024032051c6a9014641d452589fd14a227a430480c70cf622ac64e86ad0c3e179c0c2844107e6037c2d880da81471b0c5d490a3018e313c0c240858042002400b803f00ce0212043c17502e20eca042c0630d821aac73240638d56293a010c009002e010401f843700421794294806702c219d4392890b120633b4585806314a2257c4fb8a4f0d8636ec45588df189e04043d940638e4a242c5538ced0c3e1b046c640218e4e240c585802114a2402c5d440218d82298c4868b7f003e242c5538ced0c3e0bac0798063149627f44f480210cf6041c2f386f501c2089c07b406392062c2c4858aa7120a210430f8b6114de126434e80c302fa12ec13581070416028a00bc2eb007e002421b80a1000a01b404580b306161b0433c801700c6019c05580ff03222d8c6818ffb1252089c4108c850bce038407b40638616001404b81c30a2e14640b88529051202aa00bc009016600fc0368005086e02d4031806703860ecc38880c51cc225bc00b864a80cf087c386890680c719e4185808b015603fc5b18d031ff624a411388211d35005e00b8009124a0c2c01f806d0d82001402e805b02ce05940fc81d700ce025c06981230e1a00b41d9828900c5019e360830b01161df4496816e802f002402084370c7e18e414881611c6214a428180171cc20174042896e801310dc399868f0036002410f8067065602d404381cf14c2192435c81df024e03ac047808b01fe0414081830b175224a443482f0820b02ac04f810500ee13ac62e88252221041604f80ab013a0c2c0d0877b01ae20740b740eb8012019c1958087086e1a3c32481df14c202d401f8733043e2c7c08240c3975203ac851408780121c2c03384b5065618ac0618b4d0efa0d5c34784370c9a077c39980a9016a00fc10f8087189a04160d38095821e28245078a071f121caa043c70b0012019c25a832b0c56030c5a687330152006c10f868f086e023c04580ab01fe0f444328b0b17922ea4185804399b201da004c03f00361ccc0ce8043010e0ecc19580391d761b0c004861d0e160254002806d012e02ac0df857316c6385c001409580721c9c4818b0b17524034000900a801300fc00d819d010e0cac75d80b500861ccc1d980390d1e10dc0e78bdd04a2127c2af8ba9012a24a44938b7116821d6c3938009015615cc0168002810f010c082808714ae04140ba803f0086070c0438a4f0b8a098a082c19d0086070c2b784370379021e02181c30ade05d474881050d521ecc33b8086838715bc04b830b037e329c2e28174837b06f40828727007224144818b4116162ea480685bb01d63fca0dec56f007206fc35481bd0e4d06fe04b80ff194d06f601c890512062d04585875b0ab906763478733086e11b453087130bba145c0de8e52808701dc01f819d0086021c27581be810f00fc39987270d56241415d8b41010d06fe7888043807e006c0ce807700da022c30f84eb01c2372440688b1025e369200dc68f007e010c00d41a58f4e035a0cec077012e1e9c5274183805a04d40c740ef869e1c540c74005800a009a02cc5190a1e02d4388870d0f2a192c3be82f3011d001600285290d5200fc21b806d0d56187c04b86c10b2e087c5a987110f8e067404f40058d520014185807701de) (q (ReplayFast.packedGroup 6 0x2d04676801d03e61944039813a801b03fc110801100ee0034051895b148a04ac4f08a630076241448589030e6e00745a08b85154e29f43288177028a04ec42280f703ca127412b40f7841636cc18880dd0815028e0088077007a004403b85731a35004601c80f70072088407f83db00ba1c9c482890b12062a9c5858a7d1792028c7218a45025627846d980e11e9213541888d810caa0042051c727121a1fac4818b0b120a2d0402e8d750ca2205c05189e320163d245d783d90af624e2051c72712062c2c4858ced0cee1b2458880730782028a081cbad07e6379c5ec40ff81fe03be0778049202a015a07fc0ef07b603fc006810312b6291409589f51f0e298c540840d120629f4082c31102f204a401a410381de03fc03b8573061203bc07f810180ee15cc0108d1881ff00e407f895b1c8629141d489f481ff03fc7408d9e81ff03ec3648d9e81f727dc4b4867d027e0074481829516162ebc40b816d127103e6004805a81df03cc07740f79d02367c50340a382760e3405186fa81e7002409240f19622015a077c01b01de044439140ef81b62412075c07700ae1c0448240db81b6280a073c72700ae257c07340e988fe04cc2bb875a81cf2dc420d40db80b6205450940d792062c2c851904b0f0903462b98bac80570c4c45981b48007000c0154039800600e2064c0030dd9031e001850c8187000c31740c1800641f204cc0032005025e001896e812b000c07340938006421a042c00312cd020e001809680cf000c51540638006279a02dc003146d015e0018a4e80a7000c52440518006295a024c00313f500f601e8a44808b0dcc411403d8d5605fa01dc6b50aee1eca01bcb710075003e0db800e803b0ddc5a28151155d003e1bf801c8007000c007806700a1003e01b8051007a0124022874d001e035c059830b00a6391a028c00f004d00de001805101a200dc185805101560124059800307b61b0c0298ba9010a16d40c24053925232145fd81c080a300dc0134049801e011e0048026807b003c001839101f100760aa8406801f000c00e819b007a000c00e803702b23dc43dd80770f02011c0cf8163001e1a840248a3119be426a024c037003a000c7b88ad702b201dc023819f0092059c1c880ad00b600f43dd8d1d00a21c7416c8e5f0c690126389863920e1011e001801d006e1eec0d5403d8006007401b815915ae3dc43dd8077062a00f4023819f00c2018c0b540478006007401b8f710722059c7f6403d80062b5c7b8814702d100de00e800301a21e0435080370e4e007403b800301a2066c081856f0f021a8402885af146224343f5827b00ba240c5e489050c9e147c6d285891c6e0124221401d803a1c9c4858aa7007a27f45fd803114a100f600e80091471007602b801d0066000a00ecaf9188e00f404a816f008e27d404c89691216240c5538b0b003229bc00e86290746031c0d88681010640f41e48646807b1fec04a8057008e000c0a181b10126240c5858053018e007601e8ba914de16bc1d1801c8133281c3708a16812b02542da8c92812b011c3fa877480af1c9c4818b0b188e015a046c8ff13c5015e0238a31008e02340d580450e161d340b7876700ae24a45b884bd0e5501161cb8003072201143be408d808e000c01f8017012900763b7801c80fb27ac74087a51411016666889e080af2ea42da8053888a285a007c003062e003a023c053008e28e2029c003120e002c0b7404780ce000a01bcf11146500a634f859b0d49000e00180270006288402380031466014c01481a7006e1c9c4828b851a2624343f5890314fa242c5538ced00ee08340888a331b9238dc3608bfb09e6015c19a8db30ae2023201bc0031442000c51880290e921ee42ea835700ee04dc0298047034e000c4a9811114261c9c55783a5120a240c487883d14fa1fc419c833b186e39f41fd825b022e03c401b40478052000c510807d1462254c393890d0fd6240c5e48a7d120a21f4314871d0c9e01dc3c086a10b62011c61383f30a3e038c21d86810cde07ec6a4805880fb00a43a481af07461ee409b85d506ae01dc1c1864f0f02000c350807c806f20f419d811b0e4e243c3f883e1035200dc41a407d92a6288439389051206243c41e8e370b1229f43f8807d1a9101c616f80b900e1014e04c8052815f28cc4f89019203d02766e48a4480af28cc4a981110d8209ec543833501f616dc02b4099800600a447c80770e4e240c5e4890b154e28c43a48cd91282277421d80bd13e22fec519871d0c521a0441d81970bbd01f603e87e10676047410740838e26365c173405d8282251a029c003004d00f64e580c1030e2d32014c003004e000c5108003047a28e2011c1ad015e1bea00ec74d169a1dc409680ee800f40a47948ef6800b01e40c140038006027c01f806d000a00244ae80b28007000c01f8a2714c6242c55380091739000e0038003013a01dc0d3801d007a002401f84370e921c9c482890b121a243c5c28ced154e1fac3f88aed00a60d6460c82ef016a0fb42988e3700521b0433b8a870c3e3c4419a802309e60172014c9f70cfa00a2029c1a5143100f601f87a71489007621b809d000e069c029801d0e2203147d28c69027a077c7bb8510803b014c041809d001200fc1998007034e01dc04c856f193e09ac0618727121a1fac2d885ed09ba) (ReplayFast.packedGroup 6 0x43401980770e4e24144858903121a2d046768bc916fe007c27580231b761d6c2bc8577142627744f8836701be03a433e813b005d008e005807709d618a438e86a90c8e07bc41d843b11910076005800300460434019801d147100e60dc800a803b02fc00e8a12804700fc001401d803a2772001c0030086008c031807709d6015c33b80e10e52241448180391101010e03280038006010c1088a208087002c00180430cee19f44fb86ab15560222021c725120a2d0400580af04de2eea01cca7d1792441a001c0390006002403e89051682332c021800b086e0ecc24686a9120a2d047978a27076613a402a40438072002403e890b19da2864508898b13d900e60058003006600242948041007219d40b040398016008c004803300ee1c94482890b120624345a08aa714fa2f245bf803b15aa2fa404684eb01be007c5dd858910da0da415240038072008c001806300ae19dc39589031792010c0294039804601dc3938905009a1c9c482802300ee15cc0018b4110fa371457e827f0e4e240c4868bc916fe00e400f86b509d616c44a08bad0ff2152c84e840f0c460cfa001c00300cb012c00580bd0129000e025805d004601dc0018a63120a240c5a08a7d170208c2012c00b086e032c2988e970a32031424680250159017605e800a8007008c03b8b4300050136275809c807301bc50b403180120122011c023006200e45288a63120a21045a086770d561d6c5fc861f0a8a29aa01cc0311472021c01c40319dba00c2025c033001500c60188725142628644818b0b01ae21ec04340318cee286200ec4231d8d0046175800b80160074013400b80160194008400b8016007402d400b80161ff458c400b8016004401f8a20803b00fc008c01d004e007403680310022012c00e806d0016027c041807709d6013448d8869191220347c681df0c3a309c10680a1010610dc324864b0d1e1aa405980bb05621b2c0f8404d803a004402580830016433404f401d809a007402d404d803a0134519401d8022007402b80eb14c50076026801d0cfa00244fb401d8022012c0ad801c809b0044025804d003b002c0338a270cee298c48288410022012c40a890b154e2d04328894f003a01dc01d813310aa1b0435584990ad236cc12e404d8216298a008c00b0022020c047809f00da0c2c3648636806300240104011801600440288a0f14a225ac516867714c60dbc482890b1206243c22f8b4517ee00745a08ced154e29f43f8865114ea083435a805d028a04ec6d9884303e6079410384811de500460058031144200441a080e6806300c4008804d0682257c20d8b71001201f2026c00b009a00c202ec0b70466053409d404d8002289a018c00b018603c2008c00b14120604588400b8016009c01f800b00da004400dc07709d62cc402380b2802f031428940118016009c01f800b004e002c1858011011e006c00b800b00da017443d84eb1dcd006e00480d28023002c013803f001602ac185808f0142020c03686c9002202cc0108c451252249c4958c85168233b41008d750ca201cc09983b71b910046005808f004e006c00b400b801600c4008815f0ea2013406d8b18806300c4026805a806301ac0348031001501a6034800b007e1c9c482890b12062d045c28ced161629f43288aed02f63d2447281f313e219f400e813b0d6a1ecc24986c30de501a6034806b80ca002a034c00b007e04942098a12809b00fc00540118016004401ec03f00b500460088077001600fc01bc727120a2d040a44011801601940058039002200fc51840118e4e24145c28aed006d003640b81f3154204ea005c00b00ae00440318a6312062f2453e890b154e19dc1ed803d0666003403b84eb01be030463d812901c20f546c0403d8016015c53180eb0016008e02b8a6312062c2c064805101261e1a008c00b01dd003600580570cee0214064805114c62c44687890b02fa0f042e48aa703e2179c6d9825709de3c42005c0d901460ccc00685e507b600444af803d09d6002c52887c10796037403e89f7120a242c481867d052a21f44408ced14fa2f2401d801d009a04ec44f80f700d201ac2e1802280d7257c026889f00d20624444882d028a27dc27580e500d60f14187830d01c607fc08f81210aa503964af813b13ee19f4011406989d601a42e380e50f9e149a07bc95f02661afc15487b10b5e1b1431386250d2e24e412681190aa5037600880091465002e005803d801a00440438a32802300f43608a63120a2d04328867700761ef45c28aed028a242c5538db30021008e0f982c7004500f603b8001007a28e2051c0a301b328240258001141d028e1ed80a300fa24144818b85102a29f45768a1913da081c0828a808147028c53189050012036a051c413143101f64b48a6313ed017603b817102ea00b428980811bf900f6043800d801a015c531890b154e00f45fd8048807b003407c401185b63c42006c0ff07b600340088a0712b6291409589f51f0e2784531840d052a2a04482890b120600745a08aa714fa0c4406e80d90252306c6d9862104ae051435a875b09263eda008c00d01fe00444a381a7021e28244eb8a0f13d61c94131807d040e240c2e085bf0dfe29f411282fc802300340088077007a00340808011807203ec39380210d92098c588805d120a242c2e085bf0782))) (q (ReplayFast.packedGroup 5 0x162007c00d00060ccc4f085730205001600180010ea201dc006804d008602541e580f30142010405880111e52027c0298089009e357c03f807b000a1f0400784070f62005403086030bfe17ec0ca8eaf1d11004600180f300021d441e580a1016202540218077000a1f040ae840702ae004c00a80c500ea0224748899f00c1001600180f30002025408a80770e4a2414485887d154e034400c40018002016c01f800100a2015c00280c316210016000800301e6012402b8051000a081c2e28098800b005c0014001800a0044000872512062c2c01f802314dd00460088005800a28e2008c3db0e4a240c585890b19da24145a0800306661b0c79e88e51ace2eec651802b02a6220c0084005807e000639289031616242c553800d000601340258a6f17520e8c00085af0102010c07985bb0b8a00640168055025a001401c8079036604d2002c1750009012e392890b154e33b448288411682000c199896b14a21aac30487b30eba2a1c24c8bf91e7a054c77c848f0151000600090d2807b0034001804d03320ebc07a83e106ae02d40574005805a05c405b8dfd0c56001201bc05f007a01aa00bc171010202dc056809d017a145a006c00d004a016a006c025001a19d401b8003009a18a4046400d801a17940258003009a1aac00b895314421c94482890b168233b43ae8357014e27c425b8f16806f00342f2804b006e1aac02e80631442254c4f88a330e4e24144858b4119da00d436583b880c700dc00bc6ab001a000c031852d0f6615bc00b8519087201ba01bc05d00390036012803700e2331c038804b00ee03b4012872718162414481827f16822c2c4a98f49146205cc0068373144101c60018071009a18a401280bb0cea023633e808d13e102ee355802500060134025807701da1c8c6db89531216240c1ab815319da2c2c05389f1017628c205ec18d031601f401e80608177012c2dd8b991442093c1da83710b4d02de026802d02e21c5a038c025006e0094025807701da012c51980231621002e038800a800f001c00540af81fa002a056c1130015029e0a7800a8147029c00540a18b3a002a04fc0ad001502762ee800a812b2cd4005407580ea002a049c44d0015023e098800a811b392c00540899fee002a03ed05d001501ce06a800a80df3974005406b9cc6002a034cef70015019e675800a80cb033400540638196002a02aca7900150046008837880a70c1c005404d85be002a021c37b001500f60fb800a806707bc005402f83ea002a011c3b11441007633b8fc68007007401e8002802f002c06580ad002d0076001801d007e32b4393401d8016000c00e803f0d02) (q (ReplayFast.packedGroup 4 0x2cc0108d29071e0012004c001008d001e0008007010e009a003c007000202ac036830b0d9200940458c45125232247f880090165001e0008026800b20c43c24003810600060078003017e0002001c005001a000c0058751005e023c033800f095201bc03e8097000d002e007800301e61c9c4818a7d0015003e01f8004801700344ee8a211e4228e2002c00102220004004801c80030004007805a80030004001804d000a2a5c006875100ee003c0088729120a2d040cb8bbb06ae02bc0058f2900d2023a008c00f0002000c02680050ea2003402180950796057c1a68f29013e02243b28264801f00fc002c00500b600140638057010a1c8c01a8030800b000c000875100ee003c002800d0e4a24145a08bbb06ae01340578f290126095448787f1121a2dfc420801f13ba288480c804506e200f43558028801f00140068003009a003c0088711015a027405785170b2a01ba008c00f00060014392890516820044004801280230d5c037875d0b2a1aa4051400f800200140068725121a1fac5bf89031792241443e8b7100ee026c00f80451e8a00ec0c4882d001e00442d8812f1489004e0018001001a02e401b875100ee0134057807300ca00cc0098091019e0292009c75100ee01341a6834f04ca029403d80148023000403b800d1f92) (ReplayFast.packedGroup 1 0x2009c01f800100da000c000801a80070004001806d06161b24003861f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473314 : (runProg 6 (evenMask 217) (s2473314,get4 s2473314 0) p2473314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h25 h27 h28 h42 h43 h44 h50 h53 h56 h58 h59 h61 h64 h91 h100 h107 h114 h120 h122
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473314 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z902,Z4050,Z902,Z902⟩,Z1634,Z2469⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),Z1883,(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,(R Z1317 u122 122),Z2144,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1511,(R Z2354 u42 42),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,(R Z4091 u42 42),Z951,Z951⟩,(R u65 Z1681 65),(R u57 Z2502 57)⟩,⟨⟨(R Z391 u25 25),Z3661,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u7 Z1122 7),(R u70 Z1944 70),(R u53 Z2723 53)⟩,⟨⟨(R Z602 u5 5),Z3879,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1418,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3052⟩,⟨⟨Z752,Z3977,Z752,Z752⟩,Z1533,Z2374,Z3251⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3489,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z988,Z4138,Z988,Z988⟩,(R u43 Z1763 43),(R u114 Z2583 114)⟩,⟨⟨Z453,Z3739,Z453,Z453⟩,Z1158,(R u7 Z1978 7),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u6 Z635 6),Z3904,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1455,Z2278,(R Z3101 u122 122)⟩,⟨⟨Z790,Z3999,Z790,Z790⟩,(R u27 Z1552 27),Z2392,Z3300⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3546,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1035,(R u100 Z1842 100),(R Z2620 u59 59)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3792,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u121 Z1251 121),(R u100 Z2038 100),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,Z2317,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z847,Z4024,Z847,Z847⟩,(R (R Z1610 u28 28) u64 64),(R Z2433 u107 107),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4057,Z911,Z911⟩,Z1638,Z2475⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3610,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),(R (R Z1904 u69 69) u117 117),(R u100 Z2683 100)⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,(R Z1321 u122 122),Z2156,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z723 71),(R Z3957 u42 42),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2359,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z4099,Z963,Z963⟩,Z1687,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z403 65),Z3683,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2753⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,(R Z1422 u91 91),(R u100 Z2260 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z761,Z3981,Z761,Z761⟩,Z1537,Z2379,Z3257⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4145,Z998,Z998⟩,(R u100 Z1778 100),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,(R u56 Z1172 56),(R u71 Z1993 71),(R u56 Z2811 56)⟩,⟨⟨(R u6 Z644 6),Z3908,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,Z2291,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1563,(R u43 Z2399 43),Z3309⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3566,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1055 u69 69) u117 117),(R u100 Z1848 100),Z2641⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3806,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1263 u91 91),Z2064,(R u56 Z2860 56)⟩,⟨⟨(R u70 Z679 70),Z3936,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,Z2326,Z3187⟩,⟨⟨Z873,Z4031,Z873,Z873⟩,Z1616,Z2439,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4077,Z925,Z925⟩,(R u1 Z1655 1),Z2482⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),(R u6 Z1915 6),(R u100 Z2693 100)⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2165,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z730 71),Z3963,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,Z2363,Z3240⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3463,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z976 u28 28),(R Z4115 u42 42),(R Z976 u28 28),(R Z976 u28 28)⟩,(R u114 Z1727 114),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z411 65),Z3718,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u7 Z1962 7),(R u53 Z2761 53)⟩,⟨⟨Z619,Z3895,Z619,Z619⟩,(R Z1426 u91 91),(R u100 Z2264 100),Z3085⟩,⟨⟨Z772,Z3987,Z772,Z772⟩,(R u27 Z1541 27),(R u43 Z2383 43),Z3261⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,(R u100 Z1827 100),Z2604⟩,⟨⟨Z469,Z3761,Z469,Z469⟩,Z1184,(R u71 Z2000 71),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z651 6),Z3914,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1478,(R Z2301 u61 61),(R u121 Z3144 121)⟩,⟨⟨(R Z814 u25 25),Z4013,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1575,Z2412,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3574,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1065 6),Z1852,Z2645⟩,⟨⟨Z528,Z3828,Z528,Z528⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R u57 Z2081 57),(R u56 Z2878 56)⟩,⟨⟨(R u7 Z694 7),Z3941,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1496,Z2331,Z3199⟩,⟨⟨Z882,(R Z4037 u42 42),Z882,Z882⟩,Z1621,(R Z2459 u64 64),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z945 u91 91),Z4084,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u65 Z1670 65),Z2486⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R u70 Z1935 70),(R u53 Z2713 53)⟩,⟨⟨Z593,Z3875,Z593,Z593⟩,Z1414,(R Z2169 u122 122),(R u121 Z3026 121)⟩,⟨⟨Z745,Z3973,Z745,Z745⟩,Z1526,Z2368,Z3244⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3471,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,(R Z4122 u42 42),Z980,Z980⟩,(R u114 Z1736 114),(R u114 Z2574 114)⟩,⟨⟨Z433,Z3724,Z433,Z433⟩,(R u71 Z1152 71),(R u7 Z1971 7),(R u114 Z2796 114)⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1450 u25 25) u61 61),Z2268,Z3097⟩,⟨⟨Z784,(R Z3993 u42 42),Z784,Z784⟩,(R u27 Z1546 27),(R u43 Z2387 43),Z3293⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3521,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u53 Z1019 53),(R u100 Z1834 100),(R Z2615 u59 59)⟩,⟨⟨(R u27 Z477 27),Z3784,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1212 u120 120),Z2011,(R u53 Z2821 53)⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,Z2306,Z3178⟩,⟨⟨(R u65 Z830 65),Z4018,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u91 91),Z2424,Z3318⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3579,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1073 6),(R u53 Z1866 53),(R u56 Z2654 56)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3835,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1303,(R u121 Z2100 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3945,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1502,Z2339,(R Z3206 u122 122)⟩,⟨⟨Z892,Z4045,Z892,Z892⟩,Z1628,Z2464,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z903 27),(R Z4052 u42 42),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1635,Z2470⟩,⟨⟨Z315,Z3598,Z315,Z315⟩,(R u70 Z1089 70),Z1889,(R u114 Z2677 114)⟩,⟨⟨Z568,Z3858,Z568,Z568⟩,(R Z1318 u122 122),Z2147,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2356,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4093,Z952,Z952⟩,(R u65 Z1682 65),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z396 65),Z3663,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R u70 Z1946 70),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R Z606 u5 5),Z3880,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1419,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z755,Z3978,Z755,Z755⟩,Z1534,Z2376,Z3252⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3491,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z989,Z4139,Z989,Z989⟩,(R Z1769 u36 36),(R u114 Z2586 114)⟩,⟨⟨Z454,Z3742,Z454,Z454⟩,Z1163,Z1979,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u6 Z638 6),Z3905,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,Z2280,(R Z3102 u122 122)⟩,⟨⟨Z791,Z4000,Z791,Z791⟩,(R u27 Z1553 27),(R u43 Z2393 43),Z3302⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3547,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1041,(R u100 Z1845 100),Z2626⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3801,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u121 Z1252 121),(R u100 Z2042 100),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u70 Z674 70),Z3933,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,Z2323,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z856,Z4026,Z856,Z856⟩,(R (R Z1612 u28 28) u64 64),(R Z2434 u107 107),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z913 27),Z4060,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1639,Z2477⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3611,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),Z1905,(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨Z575,Z3862,Z575,Z575⟩,(R u27 Z1339 27),Z2158,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z726 71),(R Z3958 u42 42),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2360,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨Z964,Z4100,Z964,Z964⟩,(R u100 Z1721 100),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u65 Z405 65),Z3689,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R u70 Z1951 70),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,(R Z1423 u91 91),Z2261,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z763,Z3982,Z763,Z763⟩,Z1538,Z2380,Z3258⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3505,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4146,Z999,Z999⟩,Z1784,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z463,Z3758,Z463,Z463⟩,(R u56 Z1176 56),(R u71 Z1994 71),(R u56 Z2812 56)⟩,⟨⟨(R u6 Z647 6),Z3911,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1475,(R Z2297 u61 61),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z804 1),Z4010,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,(R u43 Z2401 43),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3569,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,(R u100 Z1849 100),Z2642⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3823,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1269,(R u57 (R u43 Z2076 43) 57),(R u56 Z2863 56)⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,Z1492,Z2327,Z3192⟩,⟨⟨(R u114 Z875 114),Z4032,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1618,Z2450,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3401,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z4079 u42 42),Z928,Z928⟩,(R u1 Z1656 1),Z2483⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),(R u6 Z1920 6),(R u53 Z2704 53)⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z732 71),Z3964,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,Z2365,Z3241⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3465,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z977 u28 28),(R Z4117 u42 42),(R Z977 u28 28),(R Z977 u28 28)⟩,(R u100 Z1730 100),(R u114 Z2568 114)⟩,⟨⟨Z417,Z3719,Z417,Z417⟩,(R u71 Z1146 71),(R u7 Z1965 7),(R u53 Z2762 53)⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,Z1428,Z2265,Z3087⟩,⟨⟨Z775,Z3988,Z775,Z775⟩,Z1543,Z2384,Z3262⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4165,Z1003,Z1003⟩,(R u100 Z1829 100),Z2607⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,Z1191,(R u71 Z2002 71),(R u53 Z2817 53)⟩,⟨⟨(R u6 Z653 6),(R Z3917 u42 42),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1479,(R Z2302 u61 61),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z821 65),Z4014,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2416,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3575,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1067 6),Z1857,Z2646⟩,⟨⟨Z538,Z3829,Z538,Z538⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2083 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1497,Z2332,Z3200⟩,⟨⟨(R u114 Z884 114),Z4039,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1622,(R (R Z2460 u44 44) u64 64),Z3341⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R Z948 u91 91),Z4087,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1673 65),Z2487⟩,⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),(R u70 Z1938 70),(R u53 Z2719 53)⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,Z1415,(R u43 Z2183 43),(R u121 Z3027 121)⟩,⟨⟨Z746,Z3974,Z746,Z746⟩,Z1528,Z2369,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4132,Z982,Z982⟩,Z1746,(R u114 Z2577 114)⟩,⟨⟨(R Z443 u42 42),Z3733,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u71 Z1153 71),(R u7 Z1973 7),(R u114 Z2797 114)⟩,⟨⟨(R Z630 u69 69),Z3901,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1451 u25 25) u61 61),(R u100 Z2269 100),Z3098⟩,⟨⟨Z786,(R Z3994 u42 42),Z786,Z786⟩,(R u27 Z1547 27),(R u43 Z2388 43),Z3294⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3524,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u53 Z1022 53),(R u100 Z1835 100),(R Z2616 u59 59)⟩,⟨⟨(R u43 Z478 43),Z3786,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1213 u120 120),(R u56 Z2019 56),Z2823⟩,⟨⟨(R u70 Z667 70),Z3923,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1483,Z2309,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4019,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1587,(R Z2429 u107 107),Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3589,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1074 6),(R u53 Z1869 53),Z2656⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3837,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1307,(R u121 Z2107 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3946,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,Z2343,(R Z3207 u122 122)⟩,⟨⟨Z898,Z4046,Z898,Z898⟩,Z1629,Z2465,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4054,Z905,Z905⟩,Z1636,Z2471⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3602,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),(R (R Z1901 u69 69) u117 117),(R u100 Z2681 100)⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,(R Z1319 u122 122),Z2148,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z720 71),Z3953,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2357,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z955,Z4094,Z955,Z955⟩,(R u65 Z1684 65),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u65 Z399 65),Z3665,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R u70 Z1947 70),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1420,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z758,Z3979,Z758,Z758⟩,(R u27 Z1535 27),Z2377,Z3255⟩⟩,⟨⟨⟨Z188,Z3495,Z188,Z188⟩,⟨Z991,Z4141,Z991,Z991⟩,(R u100 Z1773 100),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z457,Z3746,Z457,Z457⟩,Z1168,(R u71 Z1988 71),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u6 Z641 6),Z3906,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,Z2281,Z3103⟩,⟨⟨Z792,Z4003,Z792,Z792⟩,Z1558,(R u43 Z2394 43),Z3303⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3563,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1053 u69 69) u117 117),(R u100 Z1846 100),Z2632⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3803,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u121 Z1260 121),(R u100 Z2048 100),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u70 Z676 70),Z3934,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,Z2324,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z868 u50 50),Z4029,(R Z868 u50 50),(R Z868 u50 50)⟩,(R (R Z1613 u28 28) u64 64),Z2435,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z916 27),Z4061,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1640,Z2480⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1099 70),(R u6 Z1909 6),(R u114 Z2688 114)⟩,⟨⟨Z576,Z3863,Z576,Z576⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2161,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z727 71),Z3961,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,Z2361,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z972 u28 28),Z4101,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u114 (R u100 Z1722 100) 114),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u65 Z408 65),Z3696,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),Z1952,(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,(R Z1424 u91 91),Z2262,Z3083⟩,⟨⟨Z769,Z3983,Z769,Z769⟩,(R u27 Z1539 27),Z2381,Z3259⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4155,Z1000,Z1000⟩,(R Z1798 u107 107),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z466,Z3759,Z466,Z466⟩,(R u56 Z1178 56),(R u71 Z1997 71),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z648 6),Z3912,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1476,(R Z2299 u61 61),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z808 1),Z4011,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1569,Z2410,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3570,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1060 6),(R u100 Z1850 100),Z2643⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3826,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u57 (R u43 Z2078 43) 57),(R u56 Z2871 56)⟩,⟨⟨(R u7 Z688 7),Z3938,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1493,Z2328,Z3193⟩,⟨⟨(R u114 Z878 114),Z4034,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1619,(R (R Z2456 u44 44) u64 64),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4081,Z931,Z931⟩,(R u1 Z1658 1),Z2484⟩,⟨⟨Z368,Z3617,Z368,Z368⟩,Z1105,(R u6 Z1921 6),(R u53 Z2706 53)⟩,⟨⟨Z580,Z3873,Z580,Z580⟩,Z1412,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z735,Z3967,Z735,Z735⟩,Z1523,Z2366,Z3242⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,(R Z4120 u42 42),Z978,Z978⟩,(R u114 (R u100 Z1731 100) 114),(R u114 Z2570 114)⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,(R u71 Z1148 71),(R u7 Z1967 7),(R u56 Z2767 56)⟩,⟨⟨Z625,Z3897,Z625,Z625⟩,Z1430,(R u100 Z2266 100),Z3088⟩,⟨⟨Z777,Z3989,Z777,Z777⟩,Z1544,Z2385,Z3263⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3517,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4166,Z1004,Z1004⟩,(R u100 Z1832 100),Z2610⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,Z1194,(R u71 Z2003 71),(R u53 Z2819 53)⟩,⟨⟨Z656,(R Z3918 u42 42),Z656,Z656⟩,Z1480,Z2304,(R Z3155 u117 117)⟩,⟨⟨(R u65 Z824 65),Z4015,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1581 u91 91),Z2418,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3577,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1069 6),(R u53 Z1860 53),Z2647⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3830,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1296,(R u121 Z2096 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3943,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,Z2333,Z3204⟩,⟨⟨(R u114 Z886 114),Z4040,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1624,(R (R Z2461 u44 44) u64 64),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z949 u91 91),Z4088,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1675 65),Z2488⟩,⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R u70 Z1940 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,Z1416,(R u43 Z2185 43),(R u121 Z3036 121)⟩,⟨⟨Z749,Z3975,Z749,Z749⟩,Z1531,Z2371,Z3246⟩⟩,⟨⟨⟨Z141,Z3483,Z141,Z141⟩,⟨Z983,Z4134,Z983,Z983⟩,(R u43 Z1757 43),(R u114 Z2579 114)⟩,⟨⟨Z450,Z3735,Z450,Z450⟩,(R u71 Z1155 71),(R u7 Z1976 7),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z631 u69 69),Z3902,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1453 u25 25) u61 61),(R Z2272 u107 107),(R Z3099 u122 122)⟩,⟨⟨Z787,Z3997,Z787,Z787⟩,Z1549,(R u43 Z2389 43),Z3296⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3525,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1025 u5 5),(R u100 Z1837 100),(R Z2618 u59 59)⟩,⟨⟨(R u27 Z480 27),Z3787,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1215 u120 120),(R u56 Z2025 56),Z2849⟩,⟨⟨(R u70 Z668 70),Z3924,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1484,Z2311,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z840,(R Z4021 u42 42),Z840,Z840⟩,Z1589,(R Z2430 u107 107),Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3591,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1076 6),(R Z1874 u5 5),(R u56 Z2665 56)⟩,⟨⟨Z557,Z3840,Z557,Z557⟩,Z1309,(R u121 Z2109 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3947,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,Z2345,(R Z3209 u122 122)⟩,⟨⟨Z899,Z4047,Z899,Z899⟩,Z1631,Z2467,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z907 27),Z4055,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1637,Z2473⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3608,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),(R (R Z1902 u69 69) u117 117),Z2682⟩,⟨⟨Z570,Z3860,Z570,Z570⟩,(R Z1320 u122 122),Z2150,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z721 71),Z3954,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2358,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z4096,Z957,Z957⟩,(R u65 Z1685 65),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u65 Z402 65),Z3670,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,Z1421,(R (R u43 Z2196 43) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z760,Z3980,Z760,Z760⟩,Z1536,Z2378,Z3256⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z4144,Z992,Z992⟩,(R u100 Z1775 100),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z459,Z3749,Z459,Z459⟩,(R u56 Z1170 56),(R u71 Z1991 71),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u6 Z642 6),Z3907,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,Z2287,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z795 1),Z4004,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1562,(R u43 Z2395 43),Z3306⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3564,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1847 100),Z2639⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,(R u121 Z1261 121),(R Z2061 u120 120),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u70 Z677 70),Z3935,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,Z2325,Z3186⟩,⟨⟨(R Z871 u50 50),Z4030,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1614,Z2437,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4062,Z921,Z921⟩,(R u1 Z1653 1),Z2481⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3614,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),(R u6 Z1914 6),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z577,Z3864,Z577,Z577⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R Z2164 u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2362,Z3239⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3458,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u28 28),(R Z4114 u42 42),(R Z973 u28 28),(R Z973 u28 28)⟩,(R u114 Z1725 114),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z409 65),Z3716,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1142 71),Z1958,(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,(R Z1425 u91 91),(R u100 Z2263 100),Z3084⟩,⟨⟨Z771,Z3984,Z771,Z771⟩,(R u27 Z1540 27),Z2382,Z3260⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,(R u100 Z1826 100),Z2594⟩,⟨⟨Z468,Z3760,Z468,Z468⟩,(R u56 Z1181 56),(R u71 Z1999 71),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z650 6),Z3913,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1477,(R Z2300 u61 61),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z811 1),Z4012,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1570,Z2411,Z3313⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3572,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1063 6),(R u100 Z1851 100),Z2644⟩,⟨⟨Z527,Z3827,Z527,Z527⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u57 (R u43 Z2080 43) 57),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z691 7),Z3940,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1494,Z2329,Z3198⟩,⟨⟨(R u114 Z880 114),Z4035,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1620,(R (R Z2458 u44 44) u64 64),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z4082,Z937,Z937⟩,(R u1 Z1659 1),Z2485⟩,⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R u6 Z1925 6),(R u53 Z2712 53)⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,Z1413,(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,Z1525,Z2367,Z3243⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,(R Z4121 u42 42),Z979,Z979⟩,(R u114 (R u100 Z1733 100) 114),(R u114 Z2571 114)⟩,⟨⟨Z424,Z3722,Z424,Z424⟩,(R u71 Z1150 71),(R u7 Z1968 7),(R u56 Z2768 56)⟩,⟨⟨(R Z627 u69 69),Z3898,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1431,(R u100 Z2267 100),Z3096⟩,⟨⟨Z781,Z3990,Z781,Z781⟩,(R u27 Z1545 27),Z2386,Z3291⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3519,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u53 Z1013 53),Z4167,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1833 100),Z2613⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,Z1200,(R u71 Z2004 71),(R u53 Z2820 53)⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2305,Z3158⟩,⟨⟨(R u65 Z826 65),Z4016,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1585 u91 91),Z2422,Z3317⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3578,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1071 6),(R u53 Z1864 53),(R u56 Z2652 56)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3833,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1301,(R u121 Z2098 121),(R u56 Z2882 56)⟩,⟨⟨(R u7 Z701 7),Z3944,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2337,(R Z3205 u122 122)⟩,⟨⟨(R u114 Z889 114),Z4042,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1626,Z2462,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z950 u91 91),Z4089,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1679 65),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u1 Z383 1),Z3651,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R u70 Z1941 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R Z601 u5 5),Z3878,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z751,Z3976,Z751,Z751⟩,Z1532,Z2372,Z3247⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3488,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z985,Z4137,Z985,Z985⟩,(R u43 Z1760 43),(R u114 Z2580 114)⟩,⟨⟨Z451,Z3737,Z451,Z451⟩,(R u71 Z1156 71),(R u7 Z1977 7),Z2806⟩,⟨⟨Z633,Z3903,Z633,Z633⟩,(R (R Z1454 u25 25) u61 61),Z2276,(R Z3100 u122 122)⟩,⟨⟨Z789,Z3998,Z789,Z789⟩,Z1550,Z2390,Z3297⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3545,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,(R u100 Z1840 100),(R Z2619 u59 59)⟩,⟨⟨(R u43 Z481 43),Z3789,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1249 121),(R Z2033 u36 36),Z2850⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,Z2315,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4023,Z845,Z845⟩,(R (R Z1609 u28 28) u64 64),(R Z2431 u107 107),Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3593,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1077 6),Z1880,(R u114 Z2675 114)⟩,⟨⟨Z564,Z3841,Z564,Z564⟩,Z1312,(R Z2112 u107 107),(R u57 Z2926 57)⟩,⟨⟨Z709,Z3948,Z709,Z709⟩,Z1510,(R Z2351 u42 42),(R Z3210 u122 122)⟩,⟨⟨(R u27 Z900 27),Z4049,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1633,Z2468,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473314 ok2473314)
