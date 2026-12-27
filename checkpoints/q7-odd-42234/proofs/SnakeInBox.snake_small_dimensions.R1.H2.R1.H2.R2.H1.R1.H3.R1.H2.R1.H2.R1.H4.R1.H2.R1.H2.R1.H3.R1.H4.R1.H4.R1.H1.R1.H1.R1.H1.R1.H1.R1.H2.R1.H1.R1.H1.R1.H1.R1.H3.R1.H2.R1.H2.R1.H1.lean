import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1657385142991847472) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 12617996332616565440534)) (node (node (lf 385031) (lf 3227907) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260897) (lf 1135028616763703452)) (node (node (lf 7822230218758660702340) (lf 3195179) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839556) (lf 13134568224772871192612)) (node (node (lf 4093878299) (lf 3490133) (lf 4093878299) (lf 4093878299)) (node (lf 4228177943) (lf 138555109113976) (lf 4228177943) (lf 4228177943)) (lf 8707854109071898132676) (lf 130307900137643))) (node (node (node (lf 1597603) (lf 206716307046456) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 10201636888) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 136903762043033)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 6376054863)) (node (node (lf 963853893275631750) (lf 3408183) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 797232803100295312) (lf 12483084346) (lf 797232803100295312) (lf 797232803100295312)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 14832345237) (lf 3440993) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 16040714439) (lf 59930565189677))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 14630821978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 121510733373595)) (node (node (lf 10134659219) (lf 3162391) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 193520355377184)) (node (node (lf 119309428007063) (lf 3506497) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824099) (lf 15301640264) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 7047274569)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 5839151171) (lf 139104127590605))) (node (node (node (lf 368669) (lf 7449862207) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 11274616839) (lf 26940786663461) (lf 26940786663461)) (lf 4362592287) (lf 8389369941)) (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 128653061865496) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 15772442819)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740181) (lf 136353804124246) (lf 101716973740181) (lf 101716973740181)) (lf 7315497035) (lf 16644907236)) (node (node (lf 4362346521) (lf 3391859) (lf 4362346521) (lf 4362346521)) (lf 11584834534455804051482) (lf 121510599237781) (lf 7449960551)))) (node (node (node (node (lf 286739) (lf 679987) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 35738222026797) (lf 135804250415255)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96716463925156082222497824) (lf 6376087639)) (node (node (lf 1677910035) (lf 3326251) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 128108474425509)) (node (node (lf 6241394717) (lf 3424599) (lf 6241394717) (lf 6241394717)) (lf 1396146674166186006) (lf 6376005711) (lf 1071986469458690250))) (node (node (node (lf 172037) (lf 141303956299961) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 136354006220952)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 589841) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695649) (lf 122610177982670)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (node (lf 434227) (lf 12885491776) (lf 434227) (lf 434227)) (lf 12101424440460528091144) (lf 61029808136231)) (node (node (lf 2214846487) (lf 3539297) (lf 2214846487) (lf 2214846487)) (lf 66524816023605) (lf 663631) (lf 7315693645))) (node (node (node (lf 1122313) (lf 208915598770236) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 1089638) (lf 3154452519) (lf 3154452519)) (lf 139100905971869) (lf 999920078253801626)) (node (node (lf 12013723795) (lf 3375385) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 16912449608) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 57731273269289)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 102157552558725185994768402) (lf 1067481769849749676))) (node (node (node (lf 1417361) (lf 7382745150) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 12482723847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 516155) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 3178789) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 102265856147496) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 59930430972003)) (node (node (lf 120409073885339) (lf 3260747) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 61030211084363)) (node (node (lf 106113677893785) (lf 3539315) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 120960776315028) (lf 7449927727)))) (node (node (node (node (lf 1204357) (lf 1859763) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1105925) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 1108007568621101254)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 16912449543) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 6376054863)) (node (node (lf 5838659603) (lf 3309873) (lf 5838659603) (lf 5838659603)) (node (lf 3288703017) (lf 136351522422836) (lf 3288703017) (lf 3288703017)) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 10805813403) (lf 3359067) (lf 10805813403) (lf 10805813403)) (lf 4362543157) (lf 6375989319) (lf 1071985919098699946))) (node (node (node (lf 1220741) (lf 141303956185305) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 12885991488) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 51133398278171)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 14362001425) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 1004422578034032798)) (node (node (lf 31338296188937) (lf 3522875) (lf 31338296188937) (lf 31338296188937)) (node (lf 483379) (lf 125357211287616) (lf 483379) (lf 483379)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 4228112411) (lf 3391845) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 663625) (lf 68726792429645))) (node (node (node (lf 79791760605864921497911300) (lf 141304224653533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912532515) (lf 16644087928) (lf 6912532515) (lf 6912532515)) (lf 9298023808194401632412) (lf 6241869909)) (node (node (lf 29138736029715) (lf 3490073) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 14227914836) (lf 33538661720085) (lf 33538661720085)) (lf 129207314768067) (lf 66527500738633)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424494424216) (lf 46734814781461) (lf 7449960551))) (node (node (node (lf 1679493) (lf 17249042680) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678565896) (lf 589831) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 516127) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 3227943) (lf 117108525670547) (lf 117108525670547)) (node (lf 91277957943850287122169894) (lf 117659019165736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111747289283) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3162451) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 128658162139236) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 864779649611399312) (lf 3424633) (lf 864779649611399312) (lf 864779649611399312)) (lf 103916399583387) (lf 1761367) (lf 7449976913)))) (node (node (node (node (lf 1335431) (lf 2039929) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 1187845) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977645) (lf 9076798002144061472918)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 11274616849) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 778271)) (node (node (lf 118207768879251) (lf 3473717) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 116560715481146) (lf 97318524526761) (lf 97318524526761)) (lf 118211393151171) (lf 1062977070778040516)) (node (node (lf 10805813397) (lf 3178845) (lf 10805813397) (lf 10805813397)) (lf 4362543145) (lf 13893198023) (lf 7315742797))) (node (node (node (lf 73735) (lf 1153058410315186392) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 14228168788) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 12765570287955624935450)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 6241787937)) (node (node (lf 10330428900450345582600) (lf 3350935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 138551351017536) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 66527500755045)) (node (node (lf 6375858207) (lf 3539301) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 6107603027) (lf 130307900350669))) (node (node (node (lf 368657) (lf 140754468831452) (lf 368657) (lf 368657)) (node (lf 92370185240710) (lf 1105937) (lf 92370185240710) (lf 92370185240710)) (lf 4362592315) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 46734143692867) (lf 106993846205060452603936802)) (node (node (lf 50031738740763) (lf 3375433) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 119861129461846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 8121032745)) (node (node (lf 4362346527) (lf 3457393) (lf 4362346527) (lf 4362346527)) (lf 34638710399003) (lf 1531270608053633044) (lf 7449927759))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 14362001415) (lf 128105521160357) (lf 128105521160357)) (lf 105015844126878) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3457321) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 954875284410613892) (lf 59930162274341)) (node (node (lf 981886983952621714) (lf 3375445) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228325399) (lf 16643981414) (lf 4228325399) (lf 4228325399)) (lf 14832771277) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3539321) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 1540282755446358086) (lf 7449747505))))) (node (node (node (node (node (lf 548869) (lf 1657384043480219696) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 135804653084887)) (node (node (lf 647175) (lf 3260675) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356228129) (lf 1135028616763637916)) (node (node (lf 7822230220957683957892) (lf 3244331) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 12080185396) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 6241361947) (lf 3539285) (lf 6241361947) (lf 6241361947)) (lf 11437260579666500304918) (lf 1695823) (lf 131407411962027))) (node (node (node (lf 873787397950718084) (lf 206716307046456) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 11274616837) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 136903762026649)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 6376054815)) (node (node (lf 963857191877664902) (lf 3424567) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 864788446912544912) (lf 128655343566906) (lf 864788446912544912) (lf 864788446912544912)) (lf 40136939708425) (lf 61029808365639)) (node (node (lf 14832607389) (lf 3473761) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 16040845519) (lf 68726792478797))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 122610245001371)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 193520221159456)) (node (node (lf 119307817394325) (lf 3522881) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824083) (lf 835656) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 7047274537)) (node (node (lf 14966595743) (lf 3506535) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 5839151123) (lf 139104127590573))) (node (node (node (lf 630829) (lf 901214) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 11275395112) (lf 22542605918217) (lf 22542605918217)) (lf 532543) (lf 6241820701)) (node (node (lf 83417800140907063963435012) (lf 3244321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 15772442787)) (node (node (lf 120407194837147) (lf 3539273) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995733) (lf 138552827412566) (lf 103915996995733) (lf 103915996995733)) (lf 5436448837) (lf 15638233256)) (node (node (lf 87045020344130017658339344) (lf 3424627) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584825526706189451290) (lf 119311307415701) (lf 7449960527)))) (node (node (node (node (lf 548883) (lf 203416228479026) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 35738222026781) (lf 135804653068487)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 6376087631)) (node (node (lf 2080579607) (lf 3359023) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 125356405981236) (lf 35737416622121) (lf 35737416622121)) (lf 56630151028807) (lf 130307497681093)) (node (node (lf 4093878293) (lf 3473751) (lf 4093878293) (lf 4093878293)) (lf 1396149973103722518) (lf 7449747535) (lf 1071986469458690218))) (node (node (node (lf 303109) (lf 136905775456473) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 12482723845) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 136354006204568)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 1187912) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197630113) (lf 122610177982622)) (node (node (lf 13745439023113) (lf 3359035) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 116561118134336) (lf 3959857203) (lf 3959857203)) (lf 12101532526851584983048) (lf 13208364209916567371846)) (node (node (lf 4228128799) (lf 3195235) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 5436448841) (lf 7315693613))) (node (node (node (lf 40134926082057) (lf 208915598639164) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 15704342533) (lf 56628003282983) (lf 56628003282983)) (lf 7084401006900703232156) (lf 120960977551514)) (node (node (lf 12013756563) (lf 3408153) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 3227973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 117661971955796) (lf 29140480991253) (lf 29140480991253)) (lf 120410416439491) (lf 8121032805)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 1744981) (lf 1135037413930401964))) (node (node (node (lf 1679505) (lf 7382745150) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 12483354682) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228341807) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 3195173) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 105564391079976) (lf 4228243495) (lf 4228243495)) (lf 97926090784102505085681668) (lf 57731139264549)) (node (node (lf 102815008776339) (lf 3293515) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 136354072559706) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 59930565173291)) (node (node (lf 725166411895472272) (lf 3252619) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559963) (lf 118761551593620) (lf 16040935630)))) (node (node (node (node (lf 1335429) (lf 16510632114) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1089543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 999917878962077846)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 16912539772) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421881) (lf 778327)) (node (node (lf 5838725143) (lf 3375413) (lf 5838725143) (lf 5838725143)) (node (lf 4362477613) (lf 138550545711156) (lf 4362477613) (lf 4362477613)) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 10537361557) (lf 3391835) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 7449731143) (lf 1941613))) (node (node (node (lf 1351813) (lf 141303956185273) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 589829) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 52232909905995)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 14362484822) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 6376104017)) (node (node (lf 10330428900450345598996) (lf 3178813) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417827) (lf 12885737536) (lf 417827) (lf 417827)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 6375596059) (lf 3424613) (lf 6375596059) (lf 6375596059)) (lf 66524816023593) (lf 14027440272) (lf 68726792429613))) (node (node (node (lf 684626317392527492) (lf 141304224653501) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6912598055) (lf 16912449541) (lf 6912598055) (lf 6912598055)) (lf 9298010295745849426076) (lf 6241869901)) (node (node (lf 46730922074131) (lf 3522841) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 105563317338136) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 1318945) (lf 3375473) (lf 1318945) (lf 1318945)) (lf 1116998273120665752) (lf 51132995510293) (lf 909419))) (node (node (node (lf 1417373) (lf 141304157634752) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 1105992) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405487) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 3375401) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 119858042454056) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 59930430971973)) (node (node (lf 837756402579759250) (lf 3195219) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 13355938164705535475754)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 52232641470535) (lf 7449976881)))) (node (node (node (node (lf 1597575) (lf 25233924200) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 1108007568553853078)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 11275477032) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 6376087639)) (node (node (lf 118208171548823) (lf 3506485) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 117660227125306) (lf 106114751783085) (lf 106114751783085)) (lf 113263053914246) (lf 1062977070778040484)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (lf 4362543129) (lf 14966972619) (lf 7315742765))) (node (node (node (lf 188423) (lf 1153058410315186360) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 14362001413) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 12765570287405265141786)) (node (node (lf 5570224147) (lf 3195157) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 193520355475536)) (node (node (lf 88520954929301) (lf 3375425) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 14227767368) (lf 12550840499) (lf 12550840499)) (lf 12175328513094859710530) (lf 57731273498697)) (node (node (lf 86441664369572614550798358) (lf 3359079) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288703129) (lf 5704933443) (lf 130307900350637))) (node (node (node (lf 630801) (lf 140754468831420) (lf 630801) (lf 630801)) (node (lf 95668787273862) (lf 1187975) (lf 95668787273862) (lf 95668787273862)) (lf 35738356244511) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 15772459235)) (node (node (lf 50031738707987) (lf 3408201) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 125358687682646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448843) (lf 7047028777)) (node (node (lf 35736342732825) (lf 3482023) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115755) (lf 12544200348022960848916) (lf 7449927727))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 14362402902) (lf 128104447385737) (lf 128104447385737)) (lf 1581121) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3506473) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 1026932878448541828) (lf 13134568226422340206660)) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 4228276263) (lf 16912449638) (lf 4228276263) (lf 4228276263)) (lf 14832738501) (lf 131407546245291)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 855787295844221098) (lf 1540282755446358038) (lf 1657385143260479568))))) (node (node (node (node (node (lf 155655) (lf 811091) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 122610110881943)) (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 835591) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356162593) (lf 1135028616360984732)) (node (node (lf 7822230220957885309060) (lf 3260715) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 47833655337027) (lf 130307766132963)) (node (node (lf 2214830101) (lf 3359063) (lf 2214830101) (lf 2214830101)) (lf 1396149973103820838) (lf 5436465227) (lf 131407411765419))) (node (node (node (lf 1089541) (lf 141303956300009) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 11275378728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810909) (lf 136354006221012)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 12885426193) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 122610245099727)) (node (node (lf 963857191810515078) (lf 3473719) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864788446912512144) (lf 136351925076026) (lf 864788446912512144) (lf 864788446912512144)) (lf 44535120437257) (lf 61029808365607)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 8781650092566125297862) (lf 68726792478765))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 15301910628) (lf 2751782947) (lf 2751782947)) (lf 139101174472861) (lf 122060556427466)) (node (node (lf 12013707411) (lf 3227927) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 1859683)) (node (node (lf 119307280490633) (lf 3547567) (lf 119307280490633) (lf 119307280490633)) (node (lf 837768498751226002) (lf 15704342600) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 6107586627) (lf 1135037413930598604))) (node (node (node (lf 9887797121271134814212) (lf 901182) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 12080021511) (lf 26940786663433) (lf 26940786663433)) (lf 4362592303) (lf 8389369933)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 1053967672365564066)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (lf 6241787981) (lf 16644907176)) (node (node (lf 106113677910173) (lf 3473779) (lf 106113677910173) (lf 106113677910173)) (lf 11584834533905444192282) (lf 121510330671253) (lf 7449960495)))) (node (node (node (node (lf 548899) (lf 2023651) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 3383707) (lf 15235080355) (lf 15235080355)) (lf 68723839311931) (lf 122609976533143)) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 16643981319) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238779568160) (lf 778331)) (node (node (lf 47830836387863) (lf 3178801) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 12080431156) (lf 3288719401) (lf 3288719401)) (lf 56630687899719) (lf 130307497681061)) (node (node (lf 6241361941) (lf 3490135) (lf 6241361941) (lf 6241361941)) (lf 1396149972701069334) (lf 6375989323) (lf 1071986469458493610))) (node (node (node (lf 565253) (lf 136905775456441) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 12483338298) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 1794139)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 14227767313) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 122610177917086)) (node (node (lf 18143619768329) (lf 3391803) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 117660629778496) (lf 3557187619) (lf 3557187619)) (lf 12101532530700077023240) (lf 13208364209916567371814)) (node (node (lf 6375612447) (lf 3309923) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 5436448841) (lf 8389501005))) (node (node (node (lf 79790579942186610048679940) (lf 1711436585126035516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 15704563818) (lf 6912548903) (lf 6912548903)) (lf 9298023808194401697964) (lf 122060489179290)) (node (node (lf 801725406134829203) (lf 3424537) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 15235326147) (lf 6778806307)) (node (node (lf 7969822190145161576596) (lf 3293509) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286629) (lf 119860995244116) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 7047258185)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (lf 864792845361676440) (lf 51132995625029) (lf 1135037413527748780))) (node (node (node (lf 1286277) (lf 7382745150) (lf 1286277) (lf 1286277)) (node (lf 89464347826474012186542088) (lf 12885426183) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228341791) (lf 105181121517887267174711324)) (node (node (lf 117108257235091) (lf 3227941) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 11274879016) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 138553095848026) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 61030076801099)) (node (node (lf 864779649745649808) (lf 3375481) (lf 864779649745649808) (lf 864779649745649808)) (lf 103916399648939) (lf 120960574849172) (lf 16040935598)))) (node (node (node (node (lf 1597573) (lf 16712130775) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1106053) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 1108007568621101206)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744829) (lf 6376054815)) (node (node (lf 84023517438318590189256710) (lf 3391797) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362477609) (lf 105565599039546) (lf 4362477609) (lf 4362477609)) (lf 98531217785703672605851654) (lf 128108474179749)) (node (node (lf 12684861595) (lf 3440987) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 7449862223) (lf 7315742821))) (node (node (node (lf 1613957) (lf 141303956054201) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 1089608) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 12765570287955625001034)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 6376103969)) (node (node (lf 10330428896601853558792) (lf 3277117) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417811) (lf 128655746220096) (lf 417811) (lf 417811)) (lf 58829979639883) (lf 1908841)) (node (node (lf 4228112407) (lf 3457381) (lf 4228112407) (lf 4228112407)) (lf 66524816023577) (lf 14027423888) (lf 110016824868412175078228012))) (node (node (node (lf 756683911430455428) (lf 141304224522429) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808193998979228) (lf 8389369947)) (node (node (lf 29139004465171) (lf 3162395) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 10201137176) (lf 12684992677) (lf 12684992677)) (lf 1017924579749298371) (lf 7181459523)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 35736342749209) (lf 3408241) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 1531274456545771588) (lf 7449960527))) (node (node (node (lf 1679517) (lf 17249042624) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 14227767303) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405471) (lf 139103053766861)) (node (node (lf 99516339658901) (lf 3408169) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 59930430971941)) (node (node (lf 981871590655615122) (lf 3227987) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228325427) (lf 138553766936676) (lf 4228325427) (lf 4228325427)) (lf 15906480331) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3473785) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 52232641470487) (lf 7449944145)))) (node (node (node (node (lf 1335443) (lf 206716307046456) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 136903762043093)) (node (node (lf 1187857) (lf 3293449) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 6376087631)) (node (node (lf 118208171532435) (lf 3522869) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 119859250413626) (lf 106114751783081) (lf 106114751783081)) (lf 117661100425350) (lf 1044961022799544484)) (node (node (lf 14832378013) (lf 3375457) (lf 14832378013) (lf 14832378013)) (lf 8120705081) (lf 16040714443) (lf 68726792478821))) (node (node (node (lf 319495) (lf 1153058410315055288) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 14362386518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 122610379350219)) (node (node (lf 5570256915) (lf 3227925) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 835601) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 193520355475488)) (node (node (lf 101715094462613) (lf 3408193) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170915) (lf 14362001480) (lf 12148170915) (lf 12148170915)) (lf 12175328519692063694914) (lf 57731273498665)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 5704933395) (lf 139104127639757))) (node (node (node (lf 237573) (lf 140754468700348) (lf 237573) (lf 237573)) (node (lf 95668720124038) (lf 10200743943) (lf 95668720124038) (lf 95668720124038)) (lf 4362592315) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 3522847) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 125354526933016) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 15369789635)) (node (node (lf 10404224882845128286226) (lf 3424585) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 14362132566) (lf 103916265447603) (lf 103916265447603)) (lf 5167996997) (lf 66527500509225)) (node (node (lf 2214830105) (lf 3506545) (lf 2214830105) (lf 2214830105)) (lf 34638576115739) (lf 1531274456545656852) (lf 909391))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 14630469639) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260921) (lf 1135028616763703500)) (node (node (lf 6641530511650192507012) (lf 3522857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 1026937276495052932) (lf 13134568226422340206628)) (node (node (lf 2214830107) (lf 3424597) (lf 2214830107) (lf 2214830107)) (node (lf 4228276247) (lf 136355146301546) (lf 4228276247) (lf 4228276247)) (lf 15906480325) (lf 130307900334283)) (node (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 1540278906820018198) (lf 1657385143260479536))))) (node (node (node (node (node (lf 548871) (lf 811059) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 35738222026805) (lf 135804250415303)) (node (node (lf 9961593105864873607174) (lf 3326211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 1106022) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738221944865) (lf 1826911)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 128108474425541)) (node (node (lf 4093911069) (lf 3408215) (lf 4093911069) (lf 4093911069)) (lf 1396149973103820822) (lf 5436465223) (lf 129207851638955))) (node (node (node (lf 73733) (lf 141303956299993) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95507501207548606221221916) (lf 1117012018962530456)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 12886089792) (lf 129205167055019) (lf 129205167055019)) (lf 141300197695665) (lf 122610245099679)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 12101532530700077023300) (lf 56631493189671)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 5436465225) (lf 8389501029))) (node (node (node (lf 1630343) (lf 208915598770268) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 835589) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 122060556427418)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 6644359235) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3178821) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 16643981384) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 6107586579) (lf 1135037413930598572))) (node (node (node (lf 1286289) (lf 770110) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 12080701492) (lf 26940786647049) (lf 26940786647049)) (lf 4362592287) (lf 8389369885)) (node (node (lf 83418980840616371454885892) (lf 3522851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 1876069)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 14630568026) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 1925227)) (node (node (lf 106113677910169) (lf 3506547) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559987) (lf 120960776315076) (lf 7449927759)))) (node (node (node (node (lf 9518817198302440767492) (lf 2023603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 57349) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 135804653068439)) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238511067168) (lf 6376087583)) (node (node (lf 5838675991) (lf 3211569) (lf 5838675991) (lf 5838675991)) (node (lf 4362477615) (lf 128654940913716) (lf 4362477615) (lf 4362477615)) (lf 56630687883331) (lf 125909316706469)) (node (node (lf 6241624093) (lf 3539287) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 7449731147) (lf 1062978719843958954))) (node (node (node (lf 1122437) (lf 136905775325369) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 12885426181) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 52233044189259)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 14228267092) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545776) (lf 122609909481630)) (node (node (lf 31338296188951) (lf 3440955) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 119859653066816) (lf 3557187603) (lf 3557187603)) (lf 12101532530700077006856) (lf 13208337187768711561254)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 663629) (lf 8389500973))) (node (node (node (lf 79791760533807327459983364) (lf 1711436585126035516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 16643981317) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401697948) (lf 1810525)) (node (node (lf 1220629) (lf 3473689) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 125358553464916) (lf 31339638464533) (lf 31339638464533)) (lf 129207314800843) (lf 7047258153)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (lf 1116998273120764056) (lf 51132995624981) (lf 1957999))) (node (node (node (lf 1417349) (lf 141304224751809) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582280) (lf 12886007872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 516143) (lf 121510733455565)) (node (node (lf 99516339626131) (lf 3309861) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 97926681115943859833552900) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3457357) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 15301656676) (lf 828761849185206420) (lf 828761849185206420)) (lf 100344827939109294114947140) (lf 61030076801067)) (node (node (lf 864779649745617040) (lf 3408249) (lf 864779649745617040) (lf 864779649745617040)) (lf 103916399648923) (lf 990910679573102740) (lf 16040706222)))) (node (node (node (node (lf 1204359) (lf 16645021910) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 139269) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 1108004270018969750)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 10201735192) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744825) (lf 778319)) (node (node (lf 87421443301523) (lf 3424565) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 12482838586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217821735768159698950) (lf 130307497435301)) (node (node (lf 14832345243) (lf 3490139) (lf 14832345243) (lf 14832345243)) (lf 8120639541) (lf 14966989007) (lf 8389501035))) (node (node (node (lf 1105927) (lf 136904835801273) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 14227767301) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 12765570287955625000986)) (node (node (lf 5570207763) (lf 3522835) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 6376005665)) (node (node (lf 10330428900450345598984) (lf 3309885) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 136352327729216) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 7047274597)) (node (node (lf 6375596055) (lf 3506533) (lf 6375596055) (lf 6375596055)) (lf 66524279021593) (lf 5839167571) (lf 139104127639781))) (node (node (node (lf 237585) (lf 139104127525053) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 1187847) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 6241869853)) (node (node (lf 46731190509587) (lf 3195163) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3342663) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 138552693194836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398221003) (lf 8121032777)) (node (node (lf 2214846489) (lf 3441009) (lf 2214846489) (lf 2214846489)) (lf 34638710399019) (lf 1531274456545771540) (lf 909415))) (node (node (node (lf 1679533) (lf 17249009856) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 14228185172) (lf 128104984289445) (lf 128104984289445)) (lf 105565935485086) (lf 139103053766813)) (node (node (lf 117108525703317) (lf 3424553) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 11275124776) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 57731139018789)) (node (node (lf 981886983952629915) (lf 3277139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228325415) (lf 15704342630) (lf 4228325415) (lf 4228325415)) (lf 14027432133) (lf 131407546245347)) (node (node (lf 3422855203) (lf 3506553) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 47834326425623) (lf 7449944113)))) (node (node (node (node (lf 1597587) (lf 25233924152) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 10200743941) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311917) (lf 119311441764505)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 12080783412) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 6376087583)) (node (node (lf 711652314142883974) (lf 3359031) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751766697) (lf 125356808634426) (lf 106114751766697) (lf 106114751766697)) (lf 117661570228358) (lf 1062975421309026468)) (node (node (lf 12684861589) (lf 3408225) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 14966972615) (lf 59930565189709))) (node (node (node (lf 581639) (lf 1121531562716496056) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 14630469637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 122610379350171)) (node (node (lf 82814444134824463330082835) (lf 3277077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 1187942) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 1585318752055590944)) (node (node (lf 88520954929289) (lf 3440961) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170899) (lf 14630469704) (lf 12148170899) (lf 12148170899)) (lf 113813212455107) (lf 8121032807)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 6107619411) (lf 139104127639725))) (node (node (node (lf 368645) (lf 139104060407996) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 10201653272) (lf 1384489) (lf 1384489)) (lf 4362592303) (lf 6241820749)) (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 10201382936) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 15369789603)) (node (node (lf 10404368998033204142098) (lf 3457353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973740197) (lf 128657222615126) (lf 101716973740197) (lf 101716973740197)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 4362346525) (lf 3359091) (lf 4362346525) (lf 4362346525)) (lf 11584834534455804051498) (lf 121510599237829) (lf 909359))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260913) (lf 995415378645057692)) (node (node (lf 7822122132367603810436) (lf 3162411) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 102266661453876) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 13134550210374361710628)) (node (node (lf 1946378261) (lf 3473749) (lf 1946378261) (lf 1946378261)) (node (lf 3422871575) (lf 138554169589866) (lf 3422871575) (lf 3422871575)) (lf 15906611405) (lf 130307900334251)) (node (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 1540282755446259734) (lf 1657385143260282928))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f630c8a3b020e349c5178c3d07022054016802b004e185c41e88391466140c1e38735144630fc1364c3d902a33d45138329005a00a40138c9f187a28dc48a891b111622444658981193204e2699c02d0052009c0f0813911962334445888d12f624fc2ee848d0c9e1984202885d14a534b63438d2588c6219a30cca3b102a041c0168029004e1864696861d146e28cc2318a2f10de34945294d2d8c32115c51d8815020e00b40158029004e34b4517886f14a634c451b86610bba25ec4be89811116223444888cb11ea281448d81391096211c0e984050f4e290c699883f095a1cd43af830904e2288a699c02b00520ef4513837d06ad34c640a8a11005a009c60986170d0e140c2cf8a330b6214a44ae888d13421aec32785e71a5f132428d4d2d88c6186651d8815020e00b401480271a4e28bc4378a530c32187451b8a331a4b19842d885dd12f6222c4ad899f0a52349435d4d2b8d0e186a30cc815005a00a40138a330b62327c51b86610bba25ec445895b133e14a435d85030d0e1862694c32906ad349e51d8815020e00b401480271466078409c88cd119e223444789a112be16c436085291a4b1a1c691c5030c353486220885c91fb224c47e4d1f8fce218a68ec9f311ed31de63b8c1a9a3711041b54c4d805a00ac6264d199736245a68bcb9b12f934563eb8d138d8e1caa688c6c70e5d343e6608a369a1b1b1c3eb87370e59340e6818a269a171fa44324d098a5228ca683c68d1a0b1f5c4314d03805600a4013813906b633cc4654d018602026a67fc97d19fb1b0c67dc88d134133e6679893c99ef1a5c360858b8b16218a67ac3bd107933ce5018914989700ac0148c4a99e300b4013873518b533be3a28820987b20540158029187a20f2676c95b19d7280c4d84ce993ee339e4d388d0993f205464f4ce5902a304a671cc1f133933863f087329277247c506893a99bf22344f84cdd93f6235266dc405091933664f889f3127d335e043815f115a235e4fe88d699ab021c456887f11ae1a340af4cd38f4e1cdc60c4cd18d26219a667c45710cd333621b83fc99970da438f4cc98d36219a663c7df10c933060168029198133164fa8bf10e59330e27b8078998316dc2ec4cbf881a212a65ec91904da23e644788f8942f1a942a7864c941f13c42f3405d8f8601e2000cc6d035e017450b8001141e11a4237815d11ae21fc65dc8ad010e32e634b8cb2996f0f1c41d4cb58cc21772659c7dd10c532c63f38caf8d2e218a656c8d713fa230a655c68710c532a64258ca793de32965018a009947187441f4ca18c3a20f2616c02d005230b264fcc8b182532761de883a99372ecc4894c998bba1ad44334c978fae32564d8872d1927222c4de4c918d1a219a647c6870c293236353861a99171a1c4334c898aa2193248ec8931239320e641897a990f0d5c642c9151907222c640c9ef103d31fe221807898fb20844f78a03122a0d5a63dc891130131e6437883c98ef176463ac9b513b625fa639c35718e32604637c9a7123531b662f8a4698d7256c634ca0312f5319e1e0883e98cb2f8c48c4c638d9e31863f0872a98bf1f5c4324c558d8e315262ec02d004e28cc41089f5111e257c62dc5b10a5d31663958c57983e27b262ac02d00561bfc5fc882098a727c4628c9f313ad313e32a884a989b1b1c37f48f193d623c2625cc3d107531261ef8c47912a24aa622c5f90b26218a621c32b188300ac0148356985730ac47c4c3f8a5630e447d4c3d877a0d5c5134c3b8fba219261cc89112c130de3db885a986b14442fc85950e5530ce3e7886c98631f3c432495593d62552617c6cf101530b62dc85d89857223c4fa8820985320845fbcbf71229309e22084b6984b236c482c9d11209308e195841306a530861948393049a0d5c3978913183f28344dd4c1d8af601e260dc4e70dfd306636386fc982f1eb43d78064982b10f403c4bff8ae62ffa609c61d0c290b7e16f8292982325944fd8946981f1c7438d857d09f13036154879098171b243ca877298131b243ce8770938f28344e34c0782d205c40b78c0700460a7415180790a82026a603c16902de15142a580790532026a602c575059a01e2601c5750c9530064dd8a0d11e52ffe2ba885897fb0fbc3234bfb85320ffa5fcc9b117ef280c4f74bf5822604445f74bf3924a2fc64ed89c097df09441298ba39746003a5f6c0cf0bad2fae10a871e97d30ff45f3c1cf0c8d2f960b8864697c7223c4da4be1821e0e1a5efc24d07092f665ec898497bb222c48a835497b721f40074bd9912a25e25ebc71f0e321d7c11e4bbb801e088c5dd4bd58cea01e25e9c43b17592f461a0834300452f3e3c5879105b215d403c4bcd915a2f2e0328bc990fe22825e3c7d10e592f1643c800e97871b842a8878e97831e445dfc6e10dc6008a5dec00f177701945dcc87913f6227a5dbc385176b27b45d9ca0d123d2ec63a586fc975f26ec3954bad8f7e1ef403c4bab867610ac1fe4ba988d221925d3c41d10912e962a584d49747021c43e89fd11592e8643f8b9f915a021a5cec847173722345024b99899a132c3c44b978e7e20725cac74b10392e4e07c85ea97232e3c5c68b32971f0e7440f4b8d8e7e206a5c5c73f16192e261cb839d16012e1e5c28b730e6e2de25c2c74b0e7e2dba5c1c0310186064c0b9808900f1) (q (ReplayFast.packedGroup 6 0x37465658dcf8f3a2122628cc511555373652b8a19013a034c06e8bbc9b8b118c1c34dc38cce211a628c8851536139c5578623152e012c26d84e51b822acc37c86f704422a7c10c821f1402278410a8ac30d9216c46e18dc718a237141b58acb1b9710dc5518dc98662202a628c3bd18a207845534dc7864e202a6e2c80b10920c9c202836a9b87188c54b8ab314ae286404e88090b86003c43c887b113e01940ee839f021e04dc46488cd112a223448f89d7071209844014c51871e0ef4553810f062a04dc4018c51119922164428abe9b83187455584e7155d36fe3a68aaa9b7b1d445554dbb8d921e543a586fa9b731e5437d487d93fa21f25edc5b1179b1f4c3fd487f90fe13845ed4baf979a021a484c4e71555222614984bd0aba1a5c34689090a7222244b640e79172039a442cac30d921e543e8888491d714a429348858e6e097c4d8821514ae286405580a7013a1bec5d78ac7103627b44f889f7112a223444889bb13ae2344396872b0ff61ff412181f30976158c2908587057609fc6dc838f153e08941df88e911d623bc54b887b10fe22146d2887911322534007805109d6034c09a4baf8e6e2aac2738aaf0c3a2acc28685b10ff6274c5068bae9b73097c4bd891514ae286405580a7013a206c4f689f1112a223448f89bb13ae1cb439587fb0ffa090c25d85630a42161c13f838f1b7221fc43e88a11292003c03284eb065e035c2de8355031e175a6dcc2e114ae0274456890f12a6021c18b851308c2044c6dbc329070d36d63ba87730ac214e26d9c7e11a8136c60ec8461091d36be1e082889b5b16dc5594dab81b60d526d4c9bb112a27b440d4da7880e12326d2ca5714320274084810b17dd368e1d4832b080e0d4a6d0c6870c8d367e44f80649b3b115c4324d8f8d0e1a346c74d9b9b02212a5cecb9d13e136662db8d9781be175a6cac7511b27139c37d4ba1974222826c8c3af103d363e3228ab69b1b21946c5c45707f52f1643d8bc49b13115c20284b29b0f14342fc4d85973a25f26c1c9f718f6175a6c0ca051aff22344f8881e9afb211c6a8cd51140124ae20e884a8a6f037c1aa428f8df62e744d9415b93be24ac1f0880b017a057a0abc28f052218dc31a815702b614dc2998bbc97732ee4007496598ca1bf227fc9fb12c9113e265857109fd11362278073089935ee064811e98ff111463f4d7997fe154a6bbc57b09f135d66ba8aed0e9e2d026bac75b0e9a2bd26b8cd6d0f821f0c6b84d73946a1d245244d7197aa01e46b7c44510b935b642c885b08862f526b5c3ab009604e26b4c73b0e7a2bb26b3c68d16d5359632686450c36031c33b81729ac706fc0e584b297ab19dc5ea4d618a3213526afc44106d923d647a89149abb187c30b4d5b8d0e35663e788629aaf11642464d558752207a6a9cbf9103535464458d4f93de206a6a6ccdf1035352e4ed895e9a931e4c38c4d4788d233426a2cc6913dd350e16a80789a83118c4324d37878620f2698c3c31075325663485dc91ef23dc523837918bd23de64a88f69a13281442348f5940623d247bca4f11ee289c0008a1f020e28ec3108d09102a00b40158029004e185c41f85030e6a28cc295895b111624546944d098002287c3108107079228bc40a8d2d0c2926264f98988993f28344c248f791ee32563498d3698db16c44be8cfb0d7525862318cd091ef28ec40a8001143e0f0c310883d107e041c47b8a2f10de294c6988a371a6625ec4458c9f146523de51d88150002287c1e18621107e1cd440a81070056009c2318c6d14460c5413888f711f62234448893f12c2219c684848e98db1cd43af8c6d1486291c1c086c70fae32546264d3f983e26ba69eca47189a290a69dc6cf0e7e34e6286872a990f1b6c4094c5d805600a41948c868b1716242c540018002293c1d18a470e7e317269bc8630fae291a69ac02d004e1d5c62d4d33805a00a465a4d27867610ac1b54d23908621c2684c02d004e1a1c35b861b0a06342245ac087111222d2681c7f90d810006087800099ff104c1f04cf18b621b02676c6931a0914a64dd8a0d12b104be408878a800328ec0838001025e14a4519838f102a00b4013883b0e6a33c451383ab14461d7c6768a4699e30e3c40a883b0e6a0e6c5178cf11466187451b802d0052009c67f85dd12f6222c4ad8c5a99ff193c3308d2114a533b652185b1189a33b42974cf1871e205441e45298a52187451b8a3319e20e6c5174cf1805a00a44378a530cc216c461fccff0bb930f64bd8a03133d14a640a802d00520e6c517886f14a614a451b86610bba25ec445899f0c33323c35e4529871e205401680271826185c343883f0a061cd451985b10a561b0467d895c800328ec00081070c3230f430e8a37146614a461f8463145d30fe678897b1302222c448891b187d33c650c802d005600a401285dd0c9e1984529885d10b21014220844508861e4c513807906b61f042ec89191486201444789b50e01312e40485d8987f205464f883b18960ef461f4c9f92b633c261fc329144d14a630e8a37146634cc5178815005a00a40138c3f193e17744bd888b12b6219c34386b71a4614a264fc02b0052193c3308a5310ba10142208431144e28ac1ad832b1933245c1f0888d125d30fe0168029004e04e4465888b12f61774327866114a6217420284411a05) (ReplayFast.packedGroup 6 0x12c1d881388913085405480a706de0dcc1938405073211641c38385020e09840a4848903c22a5a37bc89f154e056c56380e7111624841c788d5153e0f0454d86f7154611641988385049a2afa37bc15b158e2b0c073888b1242227c55388d5153e0f0c54b83c115361e541c789d51196085419d8b9b1566043c5da80cf06e22ee437b83150c4e2aaa5dccac30f2a1b24202843715961d3c37d887b1b9d2e6e073888b1242056c563889f154e235454f83c3152e0f0454d895b1b822aac3aa804b18b5235641b838f042a02ac053822115360a0c121832911a3118c1c2489f82b62b1c44f83c7077a2a6c1108a9e913f039c44589bd042a2b0c364888515361d3c56180e711162754447c7950fa61fec2d88aaa911b139c62d48858156029c13f828904861cd45e38abe90f72e6c4d9479f8b621fea313c5b11005056e073888b13de056a2abc73910350d9e1ce882084cf115c23484b308622a8a0edc7351035056e10a81db02b62a6a0edc0ab014e206c39a8289071e207a0adc7531035039e56186c9136228044428a9b04422a7c6288ac70ea6189c46a80e7080a0d9c0ad8aa708822b2c3ce86fb1be221320adcac313c228044428a9b18a22b1c0ad88d501ce099c54b8221153e10143a9838f104227d4447895f13e2223449f8219043e26c43648dcf159610dc55185571aae1b2452b8a19013a076c555804b0f3d099e2028753071e20844f8888d127e27b444a891f04422a7c3648dd107762a9c1ae8405071e0854133843710122a8c22c85f7870a098e130848a81cf3144563815b110a2a6c3a988d5071e20844fa888f12be27b444a891f0c4e088454f8219043e28044f089b1042a2b0c3648a57143202740738a9701f20eec1b88aa715560c9c19d8dc71546170c2df845917722adc1c38385159617dc13186711bde14aa073cc51158e056c4428a9b0ea623541c7882113ee224446889ed112a247c31385cb04422a7c10c89e1042a2b0c3648a571432227c1b883271b8e17042e1810f0712003c6e9826310f204dc43d818501cd227e6288ac702b6221454d875311aa0e3c41089f711222344067810f1ba51e7e6f0800f10f221ec44f80650f3e379627286fa9bc3136c282852a97731b243ce86fb1b9e136c5dc8de09bc717045e24de18d921e7421086fb108e15a40324dd3871e2ed609a804b155523563138c51158e056c2f8888515361d4c1108a9f042a2ed454b83b7104227b44fb88951122247c46888d506d60dcc19380cf021e0e2413181349b9711641c348d5880a08544428a9b04422a7c0ad85f10c4e2ed454b8c51158e1d4c50088d5088210dc5538aa3076637825dac0a9014e022452d80f906de052419f81248aaf170c2ab48d59ba22b0a313c15b110a2a6c1108a9f13c225ec10a8ac3155e189c4848dd28c4f2b0c10a89b1110a2a6c1108a9f18a22b1c0ad86c913c22abc2db8dc711aa2b2c2f882670c4d235655786c91bc9155e19c880a84cf051c6e5837082b7221454d8c51158e1d4c1108a9f0432087c4d8897b15861b2450c809d1566099c1c785570c3e0eec6f18aaf154e1e4c3ce879f0df237ac56589ed13e22254446893f176a193c328866300ca227c42f887b080a10dc46a8aa306621164692869902b52ed652b8a19013a17742ea80b70b76003c43c887b113e01940ef818b08c612322abcab304ce314456388851536086410f8221140226c410a8ac30d92155c5578bb5159637963ce8de49baf19844234dcd8c9e217a5dac9b118a2221454d82151402088410f82191566099c2ab8aaf153e25ec54b8a9b158e1d4c56186e71556139c6eb864f176a11041e94bb580d601a46e64557952e2a6c5638a9f07a61d4c6f589ed112a26ec555804b158637b42ab85e30bc236ec27284db1769155e3a98ac30d920dc42ab8acb0f3a211c37d8df18c9e37be26b85ec8aaf1d4c56186c90aae135c2ef86fb1bcf1e4c42f4557811a01ac2f68de70ce2155a6f6c405088237426f5c38f104137a60f08d569bcf296c50e8811067a0cfc01184d50a062afc6e1c24d0e5d2ed61c78a57143202742f680cf104627dc44888d102722ed40ee8bbc976b0e3c084813484cf221454d8c51158e1d4c10c821f140226c456186c914ae286404e826715961e7437d84d71bc62a5c1db8bb51556012c27284db1b86208c423806513ee193c44f88910bda21ec46880cf10f204d4084800e9bcb36545554de38c3e2ed65558d95155d099e4428a9b18a22b1c3a98221153e086410f89b112f608545618a57143202741338a970c3e2aac55784e71bb62ed406785dd0bb2198c6efc5bb0b7a2ef25dac0a9014e05241b9836f020e110421b8327154e2a8c1d0845910422ed41c34267910a2a6c6288ac70ea6088454f89b1042a1b9c56183b704ce377c2028441086e2a9c5518de183c2208c4f8888d08b224fc2464ddf80d601a41b985e11b9b1f2442f4267824e1d4c1108a9f0432087c10a8aaf1bb210142208aa71bb6099c52d8a1d019e37341b784b91bbb0cf419f80229bb71b243cf84e90df5099e3a983b703c2208c4f889f7111a224449f88d10922099c09c4dd980ce28741b58373067e03fa6ebc6c90df617742ea879f1bad31464428a9b13622b0c3648c5115561d546dc4dd78b7637326eac91f141a23226e9c6c90b6e371c2ec80cf06dd))) (q (q (ReplayFast.packedGroup 6 0x27044f78a0313c21f5c39f8a57013a28643678bb90e5a21940dc869706f6202c2dd85bd17dd056e70c815b12be3b3a4d8c7870805257e4088eb3011601a450e8a5b08ae11a42318aa3154e10c41fe83fb02e208445df82ac82b7257c4098e651d66186c0838e1912f602ac054808914b60c9c6bd814115561d5c40d89ef13da280c50689b1123e056c19d8a9f072e0e1c22b8463154e10c4256415b8c36041c0648a5b011235ec0a08edd00422aac3ab83270156029c5518d65068a15440ad8abb08d20e1c1c683a104862a6c76fc23904fd3b761938a1d14b62f440118aa3067a2a7c1cb8edb88d20e1a75dc08900ce393e065817292bf140c7598e19155e39940448067157e1cfc5c689f513b6257c4e088131d76007c267864d155605cc2d8852709ce2aec7278ed98f6e39e276bc6c70f4e364a76ac7a7108d3b463e7878a9d9b012c54d497b92f62afa735c4e70bb9383e50e8a5b1bba204a4bdce0f12f62b2c7358e650c9e3b443088503015602a43eb881b13de27d450189db14022704425873110ca2ea4202824d08ae118c5518a9b1d9a2a9c769c3c509593ade5018eb69da325ec5658e6b01160234406880f0fde1f5c768881a9c1f25ec5658e6b1cca02a4053808b011a1854406880f157e1fbc3eb8ed1103a0e3c1d18e0e9da33acc32789ef140628047418847109621945d48ac30f26101422b8aa31c231e2432083fc92f739ac7598e6514ae02a4053809d1432193c3388aaf103627bc4fa8a0313b625ec4e08e110c26140c55f87d70e561cc440286d110ca34142eb84710d2e033c5f7814b01a62a5a708c1071cd6206c4f68a0d123e02ac0548abf0fae3b44432845708d2118c5518aa71da610c454f84ad1d9a0ca41e28e1107113b4e05580a9086e12b41dd8ecc9da302ac054838f073a0e5c5538a9f088236742564ecf98be2afa766c08914b6047c6bd80c707f93af60f086c29d672adc3278ebd1d662b1a765c50d0bf21cac763cbf113153b161a288129d7b3af47638ab70d1a3b145538ec990ce099e05580a904cd3b1e75e886f154e3b162318c91156d3b0e3d38847140a27cc4f88ec18e96206a75fc7d31a813af6033806b0d053aee52d808d0a353ae619d8c869d6f28044234eb58d1a3492759caab1d631a3471b4eaf93b62762756c68d17713aae34d8bb89d531434753c5b10a4d3a965e882aa9d471d5c750c81b1a8a175274fc33f10253a7640d8e9b8e8a2aaa637c68d10c526064c08c6f06a93926724871e9d331e547494e97821e0e6c6fb84631c2a0e1a613c0ab01520ef46134e95976625e20adcac30f2a056c749c6c90df93a461c087309d1f0e1c5fa8384915f22bc0434c5998b2206a746cd511d053a163ab8e851c553a2e3f088629d1311a44334cfd83c233f2743c9a10d853a1667d8822934b269c4d24e838f2e211a740c01f02e22ed273fc7950df939f6653884e9cf7041c1c34e798aa22f0c1fc864c9cef02a405383c30c46395a73ace710d7939ce209884a9ce3327c4ce4e6f849a0e22650c815194139b65ca87a7173939ae3ab8aaa9cd3307c4ff4e678112296c09e80c1023d39963438e3a9cc728344e94e6197562a8a72fc7ef0f11397619d83fc9cb7115c20284ac9cb302a4053838f072e0e8c54f8a970c3e395e07c81529cab207c5634e53973a2072728cca5133d393e6318ac29c9b0ca41a94e47819e391a725c0f306e1392611c87648903120435e4e4789ae17aa372c6e5102539161108c189c87134428d47838f06100a720c6211a6d38fe11c82889c7b35643c44e3b9a0a2afa71cc7930df538de3ab8e359c5633ec40d4e3383c21af2718c0df06ad38be3638e2d849a1cb2715c5b10d75324e126880b0e5a324c4f04e2993e6248a713c9f3137d3896110835318ca306a711cccf0965388606f8c839906175a70fc0df1b06208270ec7d7157d386e22e88669c3301ac033868491232604313889113b9385e0348a1d040a08f270ac98d134e249a372c01d003e1b92709c98714062782708c24d15352f662db850d09ce17e45ec85d49c1f054454b4e0d903e35146e84e0b876a078440f86bd19f733ec4f84e09880a212a703c42b08f138162db80df112a3742701c50d1555380639a8abf049a37fe18a826e9bfb023404486ae930b327c4f6489592f2043c44a89850bf537ee18a87fc9bf3139c2ea4df7821e17ea6fac5b70ba9326e64d83869be719c43224ded87de05ca6a9c7511aa6306a44fc441154d18962f886249117227c6df888a9bd70f0441d4de18d261aea6e8c5b70bad222e56186c901ce1bf44d8888b13aa37445554dd3836e1b026e8cbdb158537266a986fc9b8f1d2c6abc82317f21bf262dcdbd158d314622e886497731f4c4314bb58aaa19325cdc45d1921250e642835a91ab02ac05387350ea60a2454d489f8f2a2b0a449c8931285221656186f78fa61226349886281cf2b0c364821501ce222c4658921127a26f40ad8ac7113e2a9c37b88851536088454f848906760dbc1b580cf080a10dc46a8acb15661e745da8b9b152d2ed63118aaf155616dc27386610bb2345c42644898d9208544428a9b04422a7c5538aa30912033c46a8ab3176a2a5c3118aaf155616dc27385d912f222544ef8dc8976b2a9c54d8aa30912033c46a8ab317370ec40878bb491ab18845558a9703c2) (ReplayFast.packedGroup 6 0x4ca7bfc3c70856349c13b84ae9ef30f1c7bac8150c4220f279acf350ff5248e7be8815078e2cec4378b570b623dfc5828f750c422b5c1ca892316a13dd67bc8b5097a335243fd4923960a2cec2d8881514ee2abc51c8f790c4220c456b8053124620043fd8f1706121e4c3d38b53050e0a245a786db0402321c11b8bd704ba2f441818b9892470ca45568a3714ea275c4ea89f31406245c49189bf14022194431846f08e21a5c04388ad13fa3dd44508243050a08541ab835301b6108c60b80651f0319944234f79902a3de45a7875f1e993de63d387fb13ae27cc4df8f789eff21bc5ab83c706763d2c6938b4f042a1e9c3fd89d713e626cc37e86c510253df63eb8b509ef71b1c5a74f799a2a140c7bbcf4910c521f643e800e929b266c4a64f7587121cc408385031a56218a5e4c31700ca2f24487412f825e0fea4a5c9eb1295301e6378b4d14ee2abc51c87930f2a2d4c7ba82a119562f543228c070c8d3dd61fd8bc317a13dce17182e107093dc615383fa9edf10147b6c0cf06a925264fe89489ed72d5c7b4c43110b53d9e3ca8b529ecb030c0c981029ec7080c1204f61841608241fd4f5f8caa211a7aec10f15ad3d6e5018a0110913d6616483fa9eaf0ffc1a082ac9eab0944369872c9ea715d43e54f518d1a3a2a7a7c2a907f53d3640a883e9e9708e46934f498d0e18427a3c1bd032207aa7a2c64f1d053ce679c872a9e871d7c41d4f41880a212279fc7a71091398e3fd89bb9cc626ea79ec54d09a93cee2df8b4c9e7320142fe4f378ffa3cd64248f33994a2752798c40307f606545e747c7885612b23e2c7c500ee1f1a797c317010e22ac486495193f62542796c6c70fae1cb2795c74f1bf53ca61988f2788d20f82792c07500e61f22791c67110ba3c86323864505b206545ff80789827072c0e78c129e3f1d14286881b130a17fa76eca051342199c76e884a8d4711c435188669e3b2fdc1a94f1b8cf619e403c4e0b8d1a382a78cc07500ee112a78bc5b10fa21d043cb87fa9e2b0dbc1b5819f01fd3c4e591840d1669303e6078f11806a1c72787c9e110153c362738b3e9e1708b438d4d01808a3402784c031006a17aa783c5b91bf13c1630e85e89e07072c30d4f018d8e1b245bb4eff832a192a455c9fb11553bf626585549a7f1cac69f86fa9c27202c70985f89df700c401a85ec9de30cac1a94c758baa31d437f4c6b8e6e139c2938c6b0ba93bbe0ad8ebb99da2afa74acac31c871e744234e19862a200a4afc7370df525764ae89f31342257a6eec10f0bf9362650e8a5b1bb933f63d38cfc92fb27cc4be4cfd89ce36142ea4bbf8ff626d675b89d492bf1a4c715489f98ea1bea447c9f31365056e732808914b62acc0ad8ac7102a3bbc310888f0c36227c6bd8812913f2acc732815b158e3acc4478eef19fa39947598ab31c32056c5638815111e186c55f88110d8a041c7778aab0c422a5c3388aaf143a296c3278bbf0db6030455d8dc10e76257c44f8c1b042a26d454f832901be0e541c38e950bb926d65598e6502b62b1c40a888f0c36041c7778621152e38641b8836f080a110421b838f154e2a8c0f08ef0913f26bc4da8a0d13b6247c4bf85dd0baa037c4048a9f070e0e3c1cd889f06d933f640a861b0c42022452d808d00d6270408f488f94b60234721850302b62b1c7598ab3102a39940458a1d14b602344098cfd0c9a3aec1fc8bd10676132454f8abf111e1fbc3c8488f9566056c5638eef0c422a5c1ca8eb31c3219c455780df102a204c1938aab15861f8436785b10e821cac4de89bb1406283448a89d306ae1fec44782150f261c7c55d4cfd9d662acc70c815b158e205440985031dde2aac3108a97015602a4045808900d2287452d808d00d6193c267855517a22a8c2d88ef91b12215c42887b7157611e46e0874d0966149c5538cfd12b93be63e78ba89def27cc4664eef9cca3acc559815b158e386440a86110a0618543388aaf1dde2a9c767c4631d9d3bce3eb87309ddf022452d808d00d621bc613883d10722a7c1e483c70e6a2a5c08f8d7b1536037c4e088130d8a1b6c55d8abf0442308270cce1902b62b1c559806700d618743424e1995962acc0ad8ac7102a399403480670c9e18540838e191dde2a7c7798ef708a62a8c7398a0513e6248c19480ab0152022c044846908f23bac1c38aa7071e12b277bc64f1d66056c5638e651566205430a81070c2202ac0548a1d14b62f4426784c90c9a17ac1f783f51cce12b45538ef588c63baa779c15b158e399455988150c22296c0468e4310253bbe7598e1902b62b1c7328ab3102a18540448a5b1cee047c6bd88150c2a031c046806b1d9e115c2348eef15453bc6198848d12760e1a777ce810806204c776c7870c993bae194892b07223842774c8090bad3b9e3d38d151cd2211a772c9f312b93b8e6c088469dc3115c73d4edd830e1af2752c6cf0fc238b2708ca051c520e1a0adc15b156524a64a289289b13204c3c4878b0aa2083c75249c1803e031c5da497b820e36da0adcabf1d66056c4bd8aab0b621d5c338861f152e193c40d89ef13e2280c4f98a0113421b0c0f08aa71596206405580a910e21f5c4258d8910c9056e045808d155e38640ad880d101e2afc3f787d713822b0c4328eb308ae11a42318aa3154e099c21888511c2127065c689f513b6)) (q (ReplayFast.packedGroup 6 0x277e52689de93b728d44ed49d1945227424d6ca21135926ae52489aa934f29144d3499b944a266a4cbca2d132d264e52089928137287404d4991943a26424c6ca1b131901060178040806f284c01b4939804a24e24f9c0331ec527ae1798d7a80ab00bc02a4053805e014a027c09f009d013604f804c80a3027c028404f8072013a026c0390099014601c80508137285404d401b8036026a00cc0190135005e00b809a804729ec01149e994ee008a4f3ca6f00452796549802293c72a3c01149df9516008a4edca73004527465338022935b297c01149ab950e008a4d3ca830045266e5318022932f29ac011499394fe008a4c8ca5b0045263652c802281230244011408f811e008a023c047004501160228022808301040114037806e008a49cca110045024e04980228087010c011406592720192007c939001d021e4cd808692d7266c4b5489d93362272452c9d11149221e4e8888691072744441496993a225a2454c9eb115122064f5888091db27ac47648c593d6231245ec9eb1179226e4f5889a8db327f436c48b393fa22ca4b3c9fd12cd24064fe8900917727f445d48b193f622c247fc9fb11fd23064fd88c0921727cc485497794063c3a4baca03132524b6501892c91cf283447342f1941a0bc24a2ca0d132107fe4a281fe837725140dd40bf928a02fa498c9451261234e4a288d292e7269c4cb4971934e26322b7c9db0add202e4f4880a92df279c405490b93c6202a473c9df101523764f2880a8db326ac36c48b7935a1b622e4c9770b9122ce4b985c8916325c42e448a992ea17222b7c96f0add0bc648582f083ff239c0ff41bb91ba06ea05fc8b7017d021e4598086914b22c4043406591520192451c8a300c9221e4528064801f221c00748839106003a440c881001d30363718c0c9dcf1cdc7734e258eaa389269fc6c71a7d38061cc8e0097eb00ec5fa4bef807a2fba372c0cb0dc93b5e3a08ed69c3f0ebc70f4879805621e269dc7d11a7533863678ce0996f1d7c65b4ccd86763332722c73d1c8931761cb8c5c822b00ec08a41e38142078a072c02901c90c5e0518316844b00ac11242278056089a12ac03d04a9144e01f85128a2f00fc28b4515807e1452276c02d09d913ae01684ea809f009c027404d804e0132028c02700a1038e01480e29ec70b247b14c13902a304a7b4c86f1ed13d2e1de8d269af702ac7cf4d7787723d2a613c86f184d34be0238d2e8b6b00d46bb45b3808635ea056c0ad0b651476023851c8a3f011c28f451b808e146a27ec03509f901560208054864b02b42da40fd806203f2080c031020103fe01880fe820700c4081432181560c8216fc0ab064907be05481ee83e302a40f840538082014a159c2b305bd07ae05481ea823f010c08f41238086048a090c0430241096e022825a824b010c09244f9806a13e2082c03102090c8e055832283db02a40f64259808a096212ec04504b913ee01a84fa8a0300d428042418066090211fc033047d08f6019823c9e8f02a47a34f6580623d9277ec5711df9113e01a844e9f431d7c41f48798d8e1b44369800f044e21e44fd88e89f3f0b1c1914f9d83c20e9c2464f9b83461a147ccc07708a93e5e5a98f958fa621927c6c54f0c8930be11a807893c3280c4f08c2e978333445a548cd919a2d4453b8aaf08e611d404d84571472219466888670f9e1f845a5868d16a62d342a78a1707ee05c45e049cd93b627324ecc9d9103d3d6e2378864982f08dc1444c078f02192a48bc9f3122d27c611b871a9393280c4e448cd919a2cec3a08b50915b064425848a19f1e1f8c04388ad13fa22847c687a50f4601924eccf5b13dd247e0e483fc922b16fc5a548cd919a2d5459d89f1078a2b5c1dc8b051b2227b4506891f13ea276c4ec89ef140624541c78c0704be3df460b4f93975a216a5d0c2a107f528060c6884a915722ac04349f1919a2d5459d881b13da283448f89f113e626844fa89db13b227bc5018a01180e2ab451b8a750b623e4c5828329072e3df43fd880106123dcc25784b50862074c5ab86c10d2e3e247c78ba09f27301c21584af06123df44004f6b859a0ab260bc32915ae11ec5568a370b621fec4008793057e3dcc18b890f13fa22847b58f87182d3e460e986c289df14b429784bb09dd3e3e333842510953e364248847084a108c33280649f170bbc17683849f1311c4691c69910cd2e865d08c16980f233459d8d23078a2b5c1dc8b05093e129c6034f8781b610941aa4c0796aa36444f889f3134227d44ed89d9155a28dc53a8aaf147221c42d88f7d18de20043fd8b4d057e1e4c6038b4f10be193c5ea8e2b0d8608dc16d81ad0d2e07741508b5310ca1e642378bae9b9b06341aa4d23919a2d5459d8d2316ae10c42d8881b13ea27c44ed89f313b226847be87fb10021e4c18484ad03a637343614d23919a348a453c0651336229a7c2c8050df53e0e6a689d69eff1e5c4244f798caa2d32796c9d913b6268a466c8cd169626fe7be848893670ca40878395071238542ff49238676204a466c3c7102a248c41d8aaf14722cec7be8923078e26cc5ab88151e862d3c7bc8ad71efe2d4458285b1119926ce218885b10ba12bc25882d30afe067403c48cd872a1b1c3d387fb13ae27544f98a03136623344df8a010dfa3cb4424884710ca218c1a886b50702) (ReplayFast.packedGroup 6 0x216c5a787930f7e08843a9909086170cac22e8407061530a63388efb213230a41d683a5158e2cdc8078f210d0e2ee2614d0990ce2217442c82d9080a3bec1ea8fd90d0e3c8c323864500d602345638b83185217b455d87b71df93f6684c867110ba101442c8efb07aa219c22e8fd9213a30a484f8d710f6e2ee4561509f8ce23bec55d900917722dc2614c2210ea630a4778509d9772403a541c79309ae15f4381875315053f66338885d10b20b643c98efb154e2cdc2258f21032a067c32585ed0b36135c77e881f0f6e27bc5988fd919d6426e1108702a13319c477d8a9b1e421a1c433845d15d640245dc8af89d9340e47649097a06a2dea84ac7df173d424e3eb8b7a9d930cac3168ec9155e28e45778aad14ea423434386990d2e1a4c5a58f210cea2f5484b9093169e35c43e18b2b08ba101c84a8865127e24f448b892d06aa0f841ef80b302fe335e1748cd686170d541f0848b1f3a1234059817d0616039445e88aea12f20541c783ab107a188456b5093955e28e484686871e4219dc33a9093127e42545d6905716a5425651c8aaf10b6101463f8b2b08ba4102790c85d1e422162849c22114722abc44789171de2101442d885d0f2619dc5d6874f21233a4c5a9508d94722abc70d8b2b17722d4c803cffd0cea19dc8034ec987aa19c442e885905b23bfc035908d1e0a3b245c18da09dff19c442e885905b23bec7918eff0f6e1f0403c8195033e192c2f6908f8b363bf2846c67110ba216416c83d500ce2acc225826719a13bfe338885d10b20b6477d8f231dfe067c03c8bff0c96030c7da4eff85b219c477d85ed0afa13ec03c84cb1dfd3b2616c8efb0c3a3c142f3819f0afa112c7648078a1171b443698ba2a1131b5c43e8b9f08d61f94432508784423fda842c4c90c35420e331865f179542061d6903f865640fa83fc35720fb20142e886fea0f7194c5e55079903a41de3ae8b3aa07340e47445075842e08746ef50739a96233a632cc6506ad0f6632885b906560eac06f8d9712f2260c4a2891d0c6e0f641aa5071875631ce06f8c731b2d41be2dd85bd178937e62dc86511bf141b6343810719c941ae3c98626a0a7414c4bb90698b8e2202833c5b11605419625d8516a0c7386c575506196da417e3468e88a0bb187440a8838a0b72af45428bae9c8f088472350598a421aea723cceb19e61bfc7238356a0af1f4c5d450558fc22ea2829c6d50b8a25da828c1e30d85413e12582471745413630f85e6a09720743ae8b48a093194c823c5ab0d75411610a871aa0871c7438c82d70479410618a848aa07f103c81ec21d06a540ee5b68d0716f540e6346903796ce40d63eb8ba89af31edc6bc8f1b10b140ce2d88b3ea06316c45a24d798f861b6c42d82d505961c7c3c5878f09ea16746bc502f8b622d0a816c6bb187a17520abc92f132a055c1ef502b88d23f82814c6db0f6e216442d87190af6068c33f50279ce238aa812cd0516cd408e06f86510bad40866828b7aa03f1f4c80ec6cf1d95406e27a84d4a0333f9440f5017861a200280ac46d08d62eba809c3ad103d404670d8b2ea01f2944563900916f93ffe3118ffea01b16c4296500b814a028436050099ffa19ec33c9007975a31fc42d500588ae4002801cb5b0d122d9255bcab70036005c00c899292770c5449d50019fc6219a7ffc3c910793ff642c885d088a2eb27fdc8c5115d003e36686cb0d8e00fc2ea8dd109ce03640074ff983c6221c472400f8a2a003c4ab4ff7865631a4679897706ae3bc436586cd01c203642078bc51b3e3fd632f8ff389d217527f8c6c712ed3fbe46f81e29fdb16e432886bb0d7a162c45288e503c605f40c286370bae25f44ca4feb92ce14ea7f4c6bd19ee197c5d74fe79fce0ecc1d48ae69fcf2bac1d68b009fcb0e841cb8ae69fc71a343498b589fc30cc41c24fdf85361e327eec65516d53f6e7dc84d10c2d3f663a78aea9faf0aa47984fd5949e2a345628ae30d7a1aec0ee81d71fa716bc2d48bae9fa32d7c5ae87d10ee53f3e07d843f06d93f3608785fe9f970e8c1d08acc9f9307240ba4fc7876e012c1384fc5811a02243564fc3838607aa7e0ce8916493efe04c859b1f7b1e4450a82aa9f77167c2cd84d49f73011c0218616978f1b3c5e34fb19d123ec27dbc7d10ee13ed60e481729f67222c55d4fb19a4a2c527d7c9df134e3eb636486fa9e2300cc7884fab8b62012c2964fa98b461ab47d3c0950fdd3e962d187ef1f4702543574f9f806600c41b74f638dc61aae19e88128d531aac04b86a89e1f024c04786ae9af71b844094d15867a204c103836a98ab0db41b9833d047d0156053805495270e641cd8acc951f1e5c3d38b709507294456380789407280c541884695172a1c34185e6950f17ac0d085e6950721242098655161129fe19082d3058e1e2a53dc4cb09e229ba531c01d067e298a53bcd19109129ce019803106e529be3c48a150f9928461018a1094d71d6440e4a678442308a531c0f306de0db416a823e94bf15442a4863d14b713ec2f34a039406211a52cc22106a5295622c8399091529062a884d4942b1e24166879094230b2411e493b866211641cc824d070a24ec2454a0d97321b6c27b85530f11280e32a8b1c93fb1cdc68a49fb8e723152011ca3d004527a651c89e893cf28c44f349e594aa27924f1ca5113c5)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc361426985ca0ba4176826907ca09ac0af875d11b2226c02750e7865633cc62087531fee439c01c803d04d93fde04f80a304e1174623490e510ce219466886870d2e1a648758ff70ba224645f1891b18f62d1c877c4e70eaa17544028c1a8ba32b14546832b06ae036406f85d112423fea843c2e505da09aa2e8cff7158a2a345638a51149e33ac2e89086a1d72b145468a4f0656193c331865f0c8e05548758913188e0f841f2840f21db0ba45d750eb958a2a34527903f21d3420c84a50e588f60cac316802b0442085c10e8ff7103e27bc4fb8c6919e6269484f90a721c64304441886108da11ac7f490db03c6037c85d858b1a3e1f8c35d865f20ea229c45bc9770bb2130445b50bb903e27bc63490baa1c7284c52b8d711501220e40f88670d2e1a6443289ef19e6427c4968c69042e00ac1958883125a31a410e8217044200ac195865f210641d44538b9f12ee1f943f482e9116e13041ef83510bb1429e50d809d1ae22ae2441d0d9110616ec2ea90a5898225da441c8831102236c457815f21c53fde5288ac71ae22dca380c32b15322a6c5118a2514c22bec6b88af5103e27bc6758cf3214a0d5c7fb85d1900a174438087931ad9429640f89ef125a2a6c5128d7115ea29845118a99214e086c85290c0a1c70ba41f250c1903e27bc679909f18d2218c43286990d2e11ac85dc8ab115e2e7c6cf908309ba436444045f7a15e18b486090bb0d0e1a6434b85f7166e2a9c5528a6d145e207c4f790e310c2439c86590e4a1cf33cc675832b04421d4c83f8ff6a1cb207c4f78cf3213e24b4195885b10b2101432783e107be436466b50e3903e27bc679903f213e27dc4d28c69145e29b4552832b10ca11ac45588af173e237c6cf908309ba4364440821706ae037c0f186c30b562ca286cc5bd01b2320a26ec5bb09ba17522fbc45d080e42bc86085f721b23bc22fbc62d215e430485d86990d2e1a4c22e88650656101c85c85f7103e437e1958a8d158a437c4898bb3188e0e1c7fd80b907c1437e195909f06aa036486f45f793da27e45d988930bed437e5468ac51ff6437c4904ffb870e3e2c7fd8114a1bf24b41f08cd707bd43462ea86c509ae1c7a85dc32b10ce11b4235845d166e2a9c5528a6d145e207c4f789f719d633cc4d2909f207e3fa486d81e301be43441aa90bb21bb101442e50db91be2384455908321af162c35d50d1945e29b455280df06ae085c86850c1865618b454c8a6115f62bac22e8407103e219443389ef0d321a5c679892d213e0d541f083df01b2335a857d0af07264302866c85717aa0b4c25750c1a15e2ea486b90db1d121a1c34c86970d2621848608e1d06560f54866885d080a3bc44898c4721c9433686687930c9e437451e8f751442037c8388357100a24645f18d730df9437632790cd0dce1e4c6b790dd01be41c41ab880512322f8c6ba86fca1bb2eb43e787d316be19d45ea8bad216a2b82860c32b10b6216486084050886193c777891317aa2ecc62380251426286c1f083df05d2229445788c7070e0e1405c8115048a22042dd9070a1b742bc5d490d706560f5486d8e890d0e218487190dd125e24fc86f885d080a43961f081550c8d437e33b90df080e4102871c85b080a3bc4679893d2082434a870c4e70e05437e5188bad218d437644789171de2101420390bb10b9435e11090d7219a216c42c84431dde2f543eb8a48a1af08841ea8e890d0e436c34c90cb21ad436e03380691dde112c42e50cba19e432c3e18bd51e41432e8678f210cee432a86bd0d310b6101443090d721b333cc49e9040a1af216c202821d042e0cac316909f06aa036418a87d30fbe122c49e892d07c20f7c612c15f184a0a5286acbb91669434642d8859080a193c86850d38fae2cca868c0df06aa246c63d89a51b2e177435e86bb20de07742b18d9ea19b433c8668abb0f6e1f4c56150cf948a1edc3e98a4ca19b35bc6b890cb975a43263e98b70a18f1f4c59a50c58f3e276a861c621144135be33b8d6ea183216c42c840508863bbc1aa8bd501be42fe51e8a211eeb0f247ba50bd8ffa1fec1868fd2a1771e4c33b8a3117aa2eb43e18b3516621b24110874f0df91b562dd86d5121542be54d8a25215e1a1c3498af1102a3c84327867521760e3c41e883b0c421cd45668aed01be0e9c5758d71214a31fc57a885b09ce16c43c985dd0ff63abc4bf50bb9536289485786870d262bc47908bd50cee19d419583d517521f3c43090a515d6101c85a8acd2173037c7ce90b799f20d5285ac8150c421854308811b023205cc3268599099e15547dc90b3975a42c6371829f0f1542be4319063214b289454d87d3214942b62db85faa157101c854c1d90919429e2078a2515360cac11182b515ea0f7c6b8845d15d542968038af8a13f0cac2088ec981c20d52614d0391d9230a484f50a38036005c022509f9d12412e57e8b81075a412c4f68bb306562ea4430909ea1430d540bf83e0916722cc4bb509f95fa2e041d68385213b09345bd5089a1321b5484450998ee615843ba509191ae240414a83e3211b02cc0af500f8db61eec38f4f23809614ba185c9ef13f233cc4968893061530a66148f2316a93f663d485af0ff53c8e57783ad14ea2ab451c8aaf211a1a1c34c869720f23c844f789f917aa33ac679892d11260c2c59584431ae2) (ReplayFast.packedGroup 6 0x2f0440f8afb102a1874782905d0bce1844067873509ae140c1aa8aed1232352c2934bc1865627bc679892d1de20f7c43282c321d9001e1c98006915302cc072476f8032278a003cbc10c5a0cac20990a122222f7450289ff122e311c6208ef1207e0d541f083df19a22194433821701660ba434c815f11b2236c45e890501ca0a543f0876f121622a40038abd22452f7643380059ce6193c40c832b08261a4c62480051562205430e8f05214e033c5ee4c4991ee326c62040058d32104c4248c491ce61994850832b2242221c002803b11b60e1c0af8921125a0f82850c32b08264282888c62d0656104c8888a0513fe245c66f8c4718823bc481f835507c20f7c668886510ce085c05982e90d32057c46c88db117a241407282950ede242c45480072246364456251118c5a39cc327911110ce449c62e8a4ea24f442c890881f15192f0688f90af074a0eac5958ad71eea2f02857c32b082642bc850cf8f140a27fc48b8c47214142be4338a75155a28dc316832b0d2644848918b4b194a42bc56b51259f1e34647c351238d2e1a641958413224228144ff8917188e0d541f083df10ca034466b51218d2e1a642098e73109219946248bcb198e2e7a624c32b1891447e5568a370c5a2d541d6881f22170cac20989ef194a33cc4968e731f1e0f8443386650d32442a88eca09134a1af2823c665208d21ee43d8848a23702c42e185faa2272f2c8898b9ea233033c2f4511791c22e7c0f185a70d81445630e862315b1444e34b8ddb0b1619947fc86c08ed71dac14a40018052009c0008134a2230cac2098ac5155a027c052881f13de27d46798d4b06aa033c2f684d715521d74297510f925e39cc3328f8f08d611b419584131de240fc88582171796229c1f18b9f120e1a5c14a88a110c5441e22e846b08da207c4f78cf3207e2f2c5cf8697220d443627a85e6a2170cac81f8355110e02cc46d815e8b93002400685c8a20f26844709107173d44266429080a20f162c0f186c0a20b06ac35e508981ae11a48445103865628144ff89171216311c1f083df03fa1dbc14a8061043a057c06c8358989340fc15c8c491225422619584130cc239cc4ff8c4707c20f7c432886705d2422487e51018ede0a52844c6611ce627fc43386970d322194209832b188e0f7c17483e114122694502891712fa32943168d3321fe422454c8a61114a2e7c46d815f01c20d642eb81f521cd42261c99088a1af03841ac508992fa43fc433869910ca0ba4668891706563bc484f903f06aa085c06f9089215e435a87ec6970d3219847398a0519be43f480c8afaa1fb18b43308e73140a245c4be832b082634cc87e83ad151a2b145cf88d721fe057c07083590bae085c87350ff8b7a03642eb50fd8cc239cc502897d1a6628244d28cdf122e0cac209881f1de2427c81f8355151a2b1410b80d920cd43ee35085fa988b1a8462250f98b2617e287ac6a11a3d435e53c8ab120cd422654a8a5d20cf0f5c6edc69721ad0f5e4558ddb173d035e1ea903907ae2a7c58980d71dfe2c1206bcb1315ce035c588846920ce42241cc8b00a0cf419c43350b58d922c3a833ca9f14521a1c3498b071e42193c5ea9089160242d456781e110ca43d442d8405091a25044d290670d8543de3eb8b0ca1eb1efc879c7d3161d42d654f8a291e422f5433b867507aa3be485a5089953e28a480390419f2a2c3a7f3c64f21b921fe42e885b0f862f5206bcb13153a29945138ae721e641043a9881b13de27d44f68c6911f22ecc43288670b2a1a6443f8fe72112086410f80d705da3f82865c5030a4d035e4558b9f2106439c64185d509d213846cf80d710f9422654e8a65144e421c5cf9089160521fe57390f310fe2c4a295c4e70a5521fe3a98865153e28a443f87e5200e2c3a43fc81b10ce1a6443f5041953e28a45738b0b1ae22c047f3881f13f2224c43288670d0e432c42d8405208143ce5898a9f145211b4235845d160235c45858753103621fe4f78ceb139221fa878c8ab173e420c87890e7190543c606e80d31bb7367c26e887c90ff2a7c5148d7116162a74532862d1ada401c3c98b0f0d921f4c6dd8ddb0ee22ee4270858d0a72259c5cf4337a12e239c37f833710fd425e36686cb10f90f5e1eb9096a1d7420c6cb90e78b7616f443e46b99236339c63d89191a962f8c06f804b09ce43bc6b586b90a5d439626b871ca1c71b6c38d50db98be2dea866c209055543066798cd116c642be40a8621214f24841c38867191f041c6474fe99a8e2d8a6d1c8831b4530a640f89ef19e640fc84f89f7134a085c44190c108da11ac4308fe887af30a41eb90388e03013c13645d1880e42e21ebd0af07ae17447f28afa8ba30f5c1c790af075a0e9459b85d10e022192844c75509ce33ac63490ef0e061eac84145d188ae17444318701958e29446b78d6d175a17de3e98b7c8ba32b1c52886871e4243346b643d7a15e0cac31685f708f61c0487285d1103e27bc4fa89f719e6272447c89a51882427c81f8ef106ae101406c80df21ce429c871826908da11ac1eb8fe90d2e1a4c43088ab173e237c6cf908303c6422436185ab168230dc5268d7102b621727f4d0db03c63fa2134c32b103e27bc679835701be036481f909f188227dc4d289f511f224b443288670d321a5c13488ab173e237c6cf908303c6)) (q (ReplayFast.packedGroup 6 0x21941f083e508220ba4452907881070cac1aa83e107be03640d98cd681030cac64c808110ce218c236846b08ba020c54c8a6115e62bec57785b90ca22ee43ee8f7912ce3fb41d78e208107219c235846d10c609a41d58083146e2ab453a8b55169a364484489ef13ee33cc4d287dd1b563de45e58fd30ca61aea041c86707b20a345b586630cbe020a134c86710c609a451b8aad14ea2d545a683ad0eb21f7440e8f7913de33cc84090eb0cae41ea875d12f16a909a643382690ca2198c32f8a3f14fa2ad45b583ad2026337c883426990ce1174235846d10c60cac1348b6b151a2b145dc87dd1ef243a64b38fed8b723fb44d0899f12fa242c4ba85d50c6a13042ae853a84d3404c89689f7134a402a040c68d0d321a5c51f8a7d156a2bcc5a68b6b01024224809910904d227dc235845d1ef22694452908320f323948284c99a0f2326474448b78f6e217a041c0df0756219c235846d10c60cac6c8908913de27dc6348cf3134a310c1ab900b0442085c89888a70106347c3f19075116d40662088dcc9933193c195868719322bec577864702aa29845118a990d2e1a64234886521be24bc66f9018a1bf0f941f082b705d23f568418b9e99331acc34b8fd50756326451b8aad14ea2d54844901313de27d46798eaf1b561d6486f8c5f16a1437e4308f790ff633a62b68bca99330eac35a80df1932027c562813919d2404a64cc3ab0d2e1a64343864f0c5a0cac0408a4f151a191c0aa846910ca1f7c5cf9083081e326481f4fd58d2e1a64343864f06563f545568a7516aa0eb4844901313de27b4323892d176605542348ba91fc23e2c1f287d3048a2e7c48082949fab18b47ea8ac5075a404c23489ed17663f841268abc9fab1a4c34b86991faa293c546846907262ea486f840f21d141e6744832b0d321a5c34990791532288c5308afb15de3f9440f8469175243644f789ed18d233cc5d98ffb1fc23e2c06f8d97173e0d5c0f990e6a0f31a5c34c862d065641e41d590eb155a29d45aa8d91211211a45d489ef13da33cc4968bb31b560e1c7f08f8b021209145cf88d712021f4c0af829507c943ae23491351751020634b8699226211ac04050798d261a5c34c832b21d62ab453a8b55075a11a45d4907913de27b4895ccf317663fec1c38fe11f16002400580b1017609345cf835712ee1f4c11086d8a1d744ac34986970d3218b41958fd5149e2a3423483931752437c2038411081e1f7c4558fd311be078c838c6c3134225f471490ff1ff53f56195901313da2ecc23482691b4700ec01e838c84d30eb480989ef19e6310c6d18268851b0eac433846b08da218c19580df226644e45278a8d0fba3de446b8fd5081e087481f9071122616f48738c47051a0f8c030815e9fab2a3452783ab01be44cc0938fd5134225f448b90eb2277085c1ab51398756037c8998d91226227dc4d28ddaa26f1edc38f4dab865610446d545d18656174289ac62d0756037c89980810fae2de2441c90111ae0cac1108217052a439c87583e512f2057c473800b0db1020606f83ab0d2e1a641958d91226227bc0408cf311060d5a899c0a50142027c36181391dee2682833c32b18d233cc87f903f06ae085c833513181be0eac1958d91211227bc4fb8c6919e6339c6218357042e43c401d8039026944be71b8b3aa25b219c22e846d075a4224884901313de27dc67989a518861af435d81e311c216bc5e5512b814a02845628c298d8633ec8094269875a30a41345109875a207c5fb909ea1130eb488450519fa64142839c41510920ae41ef4fef8fbe405a7bcc46d08d62e7a06bc5a70a1214b2003c00701ae3fbc58290891ef23a2432786870d261ad43598b07102a1874672905d1e0a184441e85e7020e1cd40678503071e04f426b8acf160604cc83985269ef33fbc5828f79140a38a474486870d262c1c40a861d19ca20f4083838f1db70cc476d512988ba449a7bccf791d1142260039088a21f219c235846d1096211c35d8ddb082a159c5d7508996222b9c7f28469103e27b45d98fe1049a2c325dbc747049a2edc40e4fef95ce3fbc1cf8fef15ce42241cc8b0108d22b3c5888cd11eea2c1a844cfe51fdf198454e8a65144e2b9c7f78b1108d242245028ca512fa38a4668886510ce30ec5838699221e2b3c19883871fc23e2c0848245173e22bc8738881160613642ea5127881a44860f0848ca21f20543108331214d4226234908910cd43b654f8017003600644e850898cc23de64258417082a211c23488650d2e1a6454e8a65144e3de27f7c661153a2994513881f13de27dc65289a51096211c6ed8415082e3fbc43288670d323de63ef8f78a073376c455911311be159c8284fef953a2994513846d08d63de65cf87ad179535fe3308f78800f001c81c4d67a016376c35e88ab030a3fba2add12501a21a346ed86bb173e2f2c43e855b0b8a18d2642cb6b1b022ad453e8a3f190a35fc8874c498cc239cc5028cdf103e359c4334bdd9b0239ca0d7c1af0172057a47ac21d207e0afc47a8270800f422431680d708d2001c5778bdd1892219a64dc019133531261c7869315e23f946508afa97bb219c8508a6115320cac20986990d2e2f7450289ff122e311c1aa83e107be21940598cd697bb1a4c57886970d321a1c8508a6114462a6419584131ce6212432786650d66) (ReplayFast.packedGroup 6 0x1a3434b869316c6430440a8621213e2ea4853892d0105220e3108f4c87b3220c5b686510d1a11ec5648a9107b130961218d0c978316dc2fc4b838b62288e3eb87fa910718b423d8a5315922a441958e890d321a5c349888315ca11a41c98ba921821f7c81f909f173e3f4c841875d20e1220e34986970d32294c5648a91144621943ef87d30fae2e7c45a8957169216c43ad8b8312b633cc49688829707012c5e04a238d2e1a645298ac9152211ac4308f79169216c43ad8b8291eb0cac43788f51446117420383a5062a122c49f893d122e24b41aa8ef1207e0f844338865187605fc10b81b30d1a1f7c3e98a7d156a42445cf4a239656288c5974bdd9c562ca2511c6510d1a29b455283d98656219c4318bb908da11ac1ec87dd21d22e7a47ac8f50c5a0cac74486870d321a5c3498a2308ba101c1d2831510ca122c3ef87d3127e24f448b892d207e0d5477883e107be02cc0bf82171849288e1958b2b145e2a945368ad3165a20543108469175218543ef8393020e22ac5cf90a7070e237c6798927207e427c4d2908320a123d61d5862d065623d44338cd110ca30ec34c87df0fa61f5c5ee89171dca40fc6d58c41144617445a84a2396562a945368b291156367c7e9875b14452f76497893f19ae2cac5178aa514da2ca445a8b9f009616c43ad8957110624646a58bc19e4614b426c85169107037c1d5832b213e40fc441835691eb11b4235845d165628bc5528a6d165216c43ad88f50d2e21847bc8b8397061d6c2d880df075626844eb88010622420c36181dd20ce2f2c4ad8a2291eb1d6c2d8804b0756218c3ee8f7911ea2e0e48b8ee51706288e2718f2291eb1d6c2d889a113ae38ac841831111ea200a32bc657144641825c1c3ab1b5640fc5e54a23801a0cac511845d080e0e9418a886709161a1c7f1893f19ca38a473d4a23800e003443783d5165e22ce3468fb090e7075c5d7465788d2436c2348865001a0f543e786570ce23bec4338cd10d0e445432286470bd2179c2b884cb010203dc0768b8302e601a404b808f21663bf232bc671000e003443781270cae219c668868710e62cb232bc6710cae219c0aa8da090e73c1404086468ab722cc322400d800e0034421887314462bec1c984130656156c2348b551892198473989ff188e0f841ef88651782219a2adcac5151a293c57d847b08260cac8258b6b1fba1a346488e7308da11ac50289ff1412245c4a289a518460d5481f82170ab6359a5e0c2e921f9288e7f2800d17ba29845118a9908d2219c61d8699103e428420989ef194a39cc424866517812f760068bdd190a11a4648911f16992f763308bdc990b0034744868d2096321440f8a3f156a442a825c4692142172c2349110a0331c7c809ca110f1d3fde7158b469fdb23fc14a4e2196fa1b245b94cd788ba32662038f9c988716c471581890d811e662d687990ff530a6371881291cb10146f3400d801a3a22459c1c90c951d760f188a511c91b6636085650d790a3626b8f228103064c06180fc801b020419583d50d0e1a340068afb17022dac5288ac70ce21914323815508d221941468657166e1f4c5be85490aa231fc42f88b7175a13ec0c985ec8caf0cac2038f9d07c224b449e428d8d1a2dac3498b610d0e2b8c1c9861f051a244c134cbb3070a09345bc400da09609a41d7881f13de33cc6d58c4313ea3abc49686970d321a3434380810656003454c8a6115e619c4323815515da195c43283e507c20adc1748405080e2e7c043885f179624443c985ab062e1d5c401465794c22a6434b869908d611744308087122216c43ab86538ff6200415f8316801b09a41d7881f13de33cc6d58c4313ee339c4fa8d4b11f21a4c34b86990d1a0204844846910ca003453e8ab50eb21f5c3ef8fd3115e255459f804b0a5a4194297400d875e24b4343832b0ce2191c0aa83e507c20034050809f02720d44554875d1fed003617486930d2e1a6434685cb0eb21f4c2088b9f12020a54004800d03fa22ca208c03f00724034538428d8ce23bec2f385e90c8e19140678193018605cc265857106aa025c04484050aaa2eb442f42698102001c43882690c9e1a4c34b86990d1a0cac1468fe314fa2ad45798adb0c3e0eb480985e913de27b42348ba9019e33cc5d98ffb070e0e141ab8f8b0012002c05d824d04420c2e5cf89770fa61b62146c64f0d261a1c19583d50c8e19140aa830b075a404c14689ef152a2ac4679892d0c3e179c2f48f290ae2033c5c1840506ae217c11087c315710c2e343864702aa191477d869307aa2a6c7f28af1159a207c30f89ef0bce17a44968f29099615c407b80ed080a05cc42f8097175a1552146c32b075a404c4f68bb3051a0eb480989ef19e60c2c49690890d0e193c32381550d2e1a642e5832b08d221941f282e9173e22ec48087d3052a002410b80e506ad0c2e195901884d31a4c34b86990d1a0cac185826914fa2bcc1d6901313de27b4234912b175109a61348afd075a404c4f68bb308d242747f0426986161a1c338864702aa09a2185c0a5014230a454c42698d2e1a641958269144629847f2881f13de27b44fb892d176626945d48f8b1e5222942038411081e41e2134c32b075a404c4f68bb304d20a3601d803d071109a61d6901313de33cc62189f7134a24b484486970d32172c195830b08d2))) (q (q (ReplayFast.packedGroup 6 0x409e8138d86a38330f435e51bf8b6e139c63685d497b32f64522495d947a46b4327806d00e2210c3428f09002a00440098623135a28d44ae8a450f4e1a4c7288e2aa09f1cbc086904e92bb204401a801500260044019871d0ebe1cd44d5899b0a1a012c2d8895d0a5946f63af9090a377139c4ed4c7198e217528dcc4e9235f13845de51ada35e46b28dbc961147946ce00a8013002232fc4cb833b125627428d7cefb147200440098015235e27943308a3d1022284c01a803308f646cc42391b58f261e9c38f8a44a3671a4c33085b7140a28244be8989134a37446fb86a309121f7c6b351b191ce27fa8d7d1ad10de468c42e51ad947a258451851ab83da06f48cf8646a03b1cd400a80130022291486787b71356407452651a98b36192a8d3ca29234b0cec4cb51a3802600448d0c44108620d1250ec61d1e11249e50e8015002600440878387124e25c46fb90ad0b7e27a477f8992a0c34184246519f838607b2749c2231d2546763dd87b900f1466e12686d107120444440519981f20db28cbc5290a59465628785111745464e223844900f1307642d8859088e112460e4d4390b6216438d81a31a85464677f867110ba216421c843b0afa01e28c7c5b9204546360b4864aa31726f43965189901e0ff420182cb08a9461e1fe82cb0805325e39b86c71c8a093464b5185881a24ea8c1c7fb18a620728c0ce5d08020bf47b5517f84721c6a708c463065238445d3517d9e56448e67589d49d331b248918e98a2f7223c48b86fd22f3201c1a951758aba13aa8b8c2390f761ee41b5836f033e01e25ddc21b17753b9e2118c4d8f6621224a4c6cd065a25da23fc7a70d8e1cdc3eb886522e225243958d3f1dce26f4713802d0ad233ac65289d71832212488a87fd031e0b04453847f122224dc18b8e4508d2109a4a4c7d710ca218c39b86c70f4e00fc8ba859122f2275c4ea888f1c4e329460c86fb189a343442384bb1292254c28985f322f525262b481f3129221f427585bd22f70dec4855173807e45ca8bcc7d710c616448ba803f10ca45c40dc87370d8e1e9c88a87fb116a255c8bc86fb17c6281c3598846a2f3164425d86930a2545d63eb88630a1a140c3eb87370d0e45d488a8ab113ae223c66f8ed7155a206c5629177902a187430851758fae1cdc3d3879f007e1f5c39b86c70f4e275c4ea888f194a306437d8c4d108e212443282c109ca063c8b891739796459a8b8c7d70e6e1e9c17582e31a1a45be4dd87fca2db2ecc4738387070a1b44084810b17dd45ae1dd8d26a2d3071408f51678b2245960dc8b9ea2c70e1c17583888a0b170428285fc998717a42f581a3198530567e78c149f7b20447de51618032006c021515f8c2e167c697515d8b4234ba8adc4d70bcd4566052809f0a5e2aa28abc69d10c545562dc8636a233088488c8356a2a7037c6c88bf797ee0d528a8c1f5056a0a528a7c1f9044d45363ab881aa297261440f514985a20c828a3c7a70ff5451632d865d2029450e4ff89450c6924c64988a0aa28331ec4b74537874e14da89fcb2b16a244f622e8c5ea2730b642255135899213ea899d12f173d44c63a78e98866f042419b512fa12e239a896c7e110c93a661108e98a25731c42ec512590c62ee43eb8b76a2472f8c46e511f9d5e1fea88ac0a501462002888c46b198d01763e0805ca217223c37e510993aa1fea883ca3d156635c45ac5103807e00ec2fe50fd912e013a875c4e90f52426a874c72b100a17e286fd0b32182367c86bc6650f5a211a860c667082e212a439c5b11c56411c360866710e542ce20a90af8f5e2122850c4d71be939467288846a1230014848509d86620e1c7fd85bd016202e486f8c82a12340d458650898da6091c39650818bce41ee26590798ae213ea838c64720cf02042f650659ca21b0a831c89b1145418644989a887b30f6429350518d7606b4361504b8b5e15ac3fd4c858a0a321281fc0cf0bd9368e0588114995b187c2f4490585c609ba3b5c6710bd107f60fe876a801b245c1aa40078f5a1fea002c00508d221943eb8af6800b001c006800508d23244209832b195a219c34c86970d2640fc3308e73140a329471488651b46241454a8ab1102a18841c990a6920b0cac4ff8c4707be0ba41f08a05122e241404388a5173e241c46d91030b7a439c0af821721ad40fe6488b4d072642ba7bcc4f90e3d32b6209832b10ce32b43308e7b1a3334647394cad875632b41959125192228dc53a91229cf70eac29b4cd79a320d52656caad0cc2037c8994c858b8217e2002c00d000e001474448f599e6429a002c6930d321a34209832b11ea11a41c98005214228144ff89171c52311c1aa838707c202cc08a8cad035d312618887af0ff92416014802b06b123d634c868d08260cac1d5912508d2001450289ff122e311c1aa8c23207e0f841ef80d1042e057c46d890510ca1f7c3e982948caf02947e943d9993e2562003c00d0656001c1ec8afd153229844378aeb08ba101c47a8aef0cae1a3434b869315e220542e88acd0c420e448538cf3125a427c04188648ba30e9c2e848f5801a0f6457e83d511ea1a1c346869315e62bc4338861d19ca191c2f481c5018e020407b817291eb0f64003800d15fa195e437906287b3003419580070cae23d45488ac916ae0f6459c845d080e0e942e88ae51c36) (ReplayFast.packedGroup 6 0x433c522871d116e1cd452691830d662ee2069c0d901a647765148a21077629ca8edc015002600448dd51d9802a004c0088131073a278a8ebcb9f23ab11bc7c588649e23286c509802510c20bbc76e8f110d79474e00a80130022193c33091d19df627a28e7c6710bd947360f089aca3931a1c7d851b3a0a614e28b7cca50dda211a895c5d306ad1bb663489770dda1752875c3570df21772861c1dd0d8541ae00a8013002204c4832c81f13c53c460d58bae9da33b444324d578ea608846ab49b5839e07241ff495d806a00c400a8013002217b4338868d132504c60988a29067623d6516801500260044448d035135504c64ae80150026004444889e5026221bc4da8a210c42296441988f5146929660368031005e054c0a78981823607b247ac95d143a28e40088013002a22444f281310b6226d45108621192a21bc51885f1101e0c9c4088a1b14263c4441f8a45071e0f2c4cd8221062a118c4c080d901c223d41a9841914b226bc4dc8ceb1766224c4ea8387091e20040d48c8f8fba3fea52cc2211436284c01290eb14b2306a632c6cb0d9a2f1247ac80f064e23d24c0c221064e31944c049b58262257450e8a39102226d46478831146a3c442738a44991f0044009801513b626d40088013002a22444f2813112ba287451c886f1462078406f83a7192a2044038803309ce16c45228c8f1ef227743c990cf0ff526d60088013002a22444f2813112ba287451c886f1462078406f83a7192a204401a8071006628d42d889b5148a3de438e8793219e20c43fd8c8f13b926d6193895d143a28e40088013002a22444f2813110de28c41d380df146a32544da883510623f9c4cd86b984421ae41ab4fe780de00bc019828505120bd419149b592ba287451c80110026005444889e50262037c4378a3103c20c9c1d38a350b6230fc32f8663192a203c50d8a13004a323c4db89b50436088c6cf906f0bb2118c63490a6991f203c67389a50266323c3604c95802a004c00888110e6a3c44522874d13b504c64ae880f026220e400a8011002618844d6883b143a28e44088f11148a0e3c06f889113ca28d42738fe7130228941e38a3103c20c9c2d88c3f0c9e217420284632171260651a8327044235cc4da4131802a004c0088131148a1d7c4cd8981146225744d5889113ca20440198071143a3de43db8a4d0fa21b3c3c98735062a09348b7872c930325742f88015002600440988a450ebe266c4c089ab11222794408803300e228747bc87b7149a1f443678a350e6a28e485f8c9509c6037c1938a1b142600948d1824d10ba1cb432789bd138631a46798ce70bae0d541ab8d6b030e41d264ac95d143a28e42f890bf01be00540098011026229144d5889113ca204401980711ef21edc52687d10d9e1d7c4cd87352346093442e872d0c9e32544de4981802a004c00883a5075642fc4f34131946a1cd40088013002a22444f2895d143a28e42f883271436284c01284e7130242fc06f906513561b1c098864f0cc6197c42c885d0f26101437d89b7137231ec48e85d906b216f42dd8bba826316c42ee897f18d2352c4cf852f02621b0a832ca3512ba287451c85f1130242fc06f84e70e6a00440098015112227947f389ab0d8e1bec3c991a310b526d62738c1b06ae20148954981946226044ae880f071e0e9c861883c930328d44ae8a1d1472139c39a80110026005444889e5064e26d44d586c720ca26b406f8fe70df61e4c42c885b0c9e10144c085dc9fcf0c9c4db89b918f624741aa8fe70bb941964078cb58c4231c61e5883c936b28c451a895d143a28e439a80110026005444889e5064e266c1108315136a26e4675891d13aa0d4c202906b10b526d611084e7064e426c60d8793100a216442d864f080a31c41a94891802a004c00889db239222444ae8a1d147200c401789b5148a46cc4198661196a037c510815303a61e9c2d89065108d46ce8e4880f107a0054009801112ba287451c89b5148a139c44889ab0ec63b5c1e589b7135a31ec06f91b2a397025c28d51c78fae3cda4dac0150026004444889ab0e6a16c48e3801512ba287451c8661102200cc0388f790f2626d28e4c8910e6a257450e8a39102200540098071002200cc3108a35135a037c3308cb5148a3de43c989ab0b6226d48e3c811002a00cc038895d143a3de43c98a22996b0054009801109ce17744bf8be31dae26aa5deca250ebe471a448c95d101e0054009801111220e3c41f8621072a26b2448c8111e2229144ae8a1d147228d42738891123631ec5de8cb4a367257450e8cb51471389640285d8977b28d44488917140a24645f188111e2229144ae8a1d1472139c40783271436284c00a8013004a004406f80d901c22884310883f07920f2c518899b083a46cc6b9909b1c4a19a43d98a598d961b345de489190223c44522895d143a28e44078327002a004c008889101be2884310883f07920f2c518899b083a2962448c8111e2229144ae8a1d1472139c193802f002a004c008803306aa0d5c20e822113ce28941e38289061219842ee87a70e9a224253bca7706a9295618a8a54a38f291423f89aaa38b143463151ad878628824aeca3d235a193c4ae8a49002a004c0088a390d26276c813c5b7204d257651e8011002600544ae89e50d2646b43278671132628d42df91c39356)) (q (ReplayFast.packedGroup 6 0x19a44234ea3897a14e274cc9290711374e34a91049a5b044c2fd4d2397660e22213c887126a109a662c51b0c35325639f8a48986719144c9474f8e9e3a62539c8e713d929ae12683a1198a29aa4aec42b07f5231e3e886cf1925189617c8320890f116c855413188da348a096c3af22a5002e1938015002600448ec906b13da2ecc6968387101e30cc243810714e6008c30d800b0352140c312838513ea352c64a8c3b1d4604b48068a3480170c9c8ec906b13da2ecc696838713ee26940988a35187616c46e9800a8263049c6198327002a004c008813123b241ac4f68bb31a5a0e1c083880f14e6008c30a89f7134a46d451a862b0b622574360400b864e476483589ed176634b41c38a7313ea3abc0058c951436284c08a8ffb118e28d445285b11ee62002751ca210026005400889e71436284c018802f03a61d740a48249078a2892539cd2d19a118968ec906b13ee18940c3818f134a3a8a312d1b500260054008848713ce468c19391d920d627dc67389ef19e618948628a3921d60d545148a7307720eec4cd89ad0272012c51a50eb81c203748ee50c5802a004c00891d920d627dc4d28035006217b432788e5a3ce1b0a312d1d920d634b44f7892d19e606140be801500260044193835514520f848d24487802a004c00891e71a5a476483589f9112627d475791b5192a121c327862510062394245462580da121c327847b0022005400991d1132646ac09891d920d627dc4d290c51472286c01290eb2106230c4f68bb3064e34b41c38107001600c40178f73234e1b040ec81e114420454312814aa34f121c32780150026004409889e323b241ac4fb89a5218a28e450d802521d6420c19389ed176634b41c389f9112646d464a8a13036e1ad45cf848d0b2a10146f39182890f005400980110262278c8ec906b13ee26948628a3921d60c9c4f68bb31a5a0e1c083838513de33cc634800b192a204450d8a13006a00c4017802500661b0c35d81d3035a07840ef8a21029247847b98315090e28941df89d106a607cc1eb85950d22460c08a8793234e230a8f0d1d920d627b45d989f51d5e325419388111436284c01a8025006620044018f8b0b2a1e4c5cf91a78e3e2f2c3d48a44a1d734b48ec906b13f2224c18991a7091543168da80350062005400980111e1217b4338864f13261b0c35d81e10d124782696c015002600448ec906b13ee26948da846f08c611a423889e7132e0cec4e890c50c9e34b44f4895d23b534b68ec906b13de33cc67589ed236a204450d8a13006a00cc87587dd173e22ac6968a45219e1c7a696c00b064e286c50980251a5a425c3d587a911ce367c87380e104360d5a875d0c50c9e476483589f7134a27b44fa8eaf13de33cc6348ceb192a0c9c4088a1b142600d4012803323d61c7c5228ddb1fb22e7c4558d2d0f5643ac0708d9ea3d7476483589f51d5e32543c987fb23d316c451a50c5a36a468c8ec906b13da27bc6758a1b14263bec42f8a390f2643146968cbaa18b46d442f8793002a004c00891d920d627d47578c95219e43128f3c5b113b534b60058c95064e284c01291e8986700540098011236a20443438bb913be30cc696885123ce38f2696d1b5002600540088d2d13ce468c34391d920d627b45dc89df13de33ac0058c95064e286c50980251df628e442f88b70f262914645846f08d211c44cb833b13a2218c3ee8b9f23d3425c47386fd0436439a619c68710ce00540098011236a1a1c8ec906b13da2ee44ef8c330f6e29143c989ef19d6002c64a83271436284c012846f08d211c44cb833b13a232ac3ee8b9f115e425c47386fd0df612fc10d88809867005400980110d0e2ee44ef91b51022216c42c91a323ce28c43c484631865479e00a80710b3618f42a951d9a36a005400980110262278c1c791d9072e279c51491a314e5469e00a80130022102420c91a6a3a3005400980110c9e19448e851b5802a004c00891b513c932ce3508cb2a36b46d400a8013002204c44f18c9523a635f28f2c41313b13a8e51a85b10d85002e64a80150026004409889e300160e3c1ce839713ce28a45398405234627948da80d39aa22122005c0150026004400581110212008c51080d306bb27a4185c61f1e11034e0058109144202c405d810701a6005400980110262278c83589ef19e60c9c0368031005e320c32786510cc2264c4f2885d080a468c1aa91ab14520d740a4400b802a004c008832701a641ac4f68bb3070e458c00589db002a004c008813113c641ac4f78c690b620c2c51c85bd09ce3a8c2ec864f0cc203644f28a291a42478e2318a308617005400980110262278c83589f7134a00d401885ed0c9e1aec4ae8e6d13c9002e00a8013002241ac4fb89a513ea3abc4f78c95102200d40188033148a1c7c3c98a350b62002c3fd89e90bda193c43086ba8017204401a8033148a1c7c3c980150026004409889e30016002464a83271436284c2de918308e21f743eb830aa3c3288430f8022a3bf2f2c0db8b9ea36b204401a80332369034e00a8013002204c44f1887110ee468c069838f072e29cc51440d3826221c400a8013002200d4018906b13ee269406989e90bda257432791db9c56276a069c0150026004409889e320d627bc634887110ee468c4088035006616f406985d91906193c42f91db0f26) (ReplayFast.packedGroup 6 0x205441e883910260f1c39a87050d8a266c522822112ca0d5a06bc43110de21743278f690f26004c008801500663d2c4e883290016035c01190bf102a18741ca8a39146a037c40986c5113e20ec1e3899b1ae61ae486789ab049a1cb42d88e628d73037c35c489f8d8a1e4c39a8705148a139c44f85dc81af10c4437885d0c9e004c008801500663d2c4e880d714420f243118a3917b228d206bc6930652002c00a801300220e5408787e313d2468c4c985bf0bf6261c4c78929070e25d487540718026004400a88f500de294403889e901ae3bea31dc9870a0b32944ba81359096101488240d78026004400a80331e9627447848623135a0e5430e8a3d0d26043c51a83290c9e237c31d899b1ae6035c4d08a05208e376c4258cd10912108c78840d780961a4c0878a1b1426009477b8e291dca262409a91a50712458c06b85fb0a0a02dc1228ba28c7700bc01983c7050a090c31d8e2a91bf1a4c00a801300222ef400a80130022237c4d54947826a37541c448df849a1bb628689b28c6734144d540718026004400a803311ea01bc5288f4b13a21bb44d683950c6629142e5884300da01c433086850fc6008c40a894711be276a4a3c06f14a220540058015002601c400886870d1a264c3228c870c8e15548b485990c35237e3308013002200540198f4b13a20ca40058a1b1426009446f8bb31f12218c7c58e2b133e32944508c8713bd237e330899d1c551f8e3498e048ddb18cc522806f14a211ec50981270cc21bb43108a35147a16dc3498f8919a211bc3f18979133a359c2eb47e3993e361c52446ed80de29441e480130022005401988f51e9627441948031005e053c0a9810703a6079c09288151f4228d44cd89ab0b620e4c12686c30c770e245d9899c8c6718cc5f18a070f4e375a319ca3509ce1e9c3a686fb100a198467e406f91ea002c018803300de28a42158370817f1f4c605406f91ea0054009801100de266c05f8a450c6618ec4f2466d8fc622aa31dca49072e18ec40e89ed176627d45f889ef194a0ca450d8035002a004c0128011006609341c28bc708de277c36d871f0f26211c424842508461f5c8c188630e6215948b94633802a004c008899b0c6618ee3a38a488c670ca41cb8015002600444cd80bf0c76291440c881d13de18cc3c986ec8c67272452284310cda1bb44e4863312ed1bb601a80330eca1c82319ca45002a004c00887b7219e2144526877110c614c43198687186519b6522800b186e216c52690cf0ee621941458d8a8c77291401a80330d8a1c7c38e8793219e1cd48f49182817f0f5405f863b133224cc46f82210ea60e5c194847b103a27bc4fa89ed13ee33ac67988f9176626941ab8353031610a403182bd058a09c46ab909b0d9640e43768fc709ce14940f186c30d821a3433646ed928e225c02780df09d518ee0088013002a27941108753072e0ca450d8a13004a20744f789ed19e625d45d9835706a640e43768d57100a1b343658bc50166036405889e922c6468c45589930d1a218c2c7863a8ddb062c23d8a1b004a0b1421489370f52229a05fc2210ea60e5c19483d51436009440e89ef13da27e46758ca519e62ecc773835706a610944728d9f19ba40e437680d102ba02fc40287a71aad40e62388387036e219a472c7b1213621162b488468ddb08843a98845072e20744f78ca51dce00941948cf306a6109450d88470f62228c45e89ed06ae27dc4d28bb308f6284c37680e50162458c81c46ed99d641f43764845872e08841948753103a27bc6798353084a0d5c6528ee713ee26944f68bb319d611ec50d8a13004a21146ab909b0d9a1b2c2b48bc50162458c889406f80de474c47240bf8652284c012897712921b2c5e2810901a202fa857c423215d4696238810b070d325627285650a4d261640f89850bf923960378397006a00540098011006639b45228a350eae20744f78ca51d06211c4ef879305e31b6c38f406f84be23d400a80130022279403789ad0022004c00a89e5072e0f5423d8c95103a27dc4d282f111ca27a28d1c0350062473a882c68d10ce43ae31b845702aa0ff2472c0150026004477d864f0ce2264c34691da85e30e5c64a881d13ee269467389ef19e631a44f683291436009406f915306ae0b0447282f10cc6197c30442f19f120b046ed82f1112e24cc86281dd0851431636181390b620142178cbb31436284c012906f115607cc0fa846f1ee63e2c17848e581be286c0128e1f0bb2063c2b486098852221c49a406f872e01bc24ccc95103901be00983c511ea10c41cb83291032002c0378031005e00cc4f68bb30c1205244728499063a12ac1fd82ad186e43143b08284a18b004c12e48e5802623d4218800b005e00cc13f8243070a115c1fd82fb04b918264fb89a513da2ecc1e288f508620e5c1948819001601bc036802f002a004c0088033020e0e1c1c4845704860ff41fd828504fe0714179812502ea0ab404d86a50a9e1914327860903a62392304c00b006200bc0a98609190e1d8284ec4691436284c012881f13de27b44968bb319a204c44328c3b213940763638e1297b31a4c01a801500260044019885d10b6193c80e883b101a1c745ec89aaa03b16dc34991bf2039249e516846906621a4c49350ab806200bc00883c91eea054c0a781e7024941ae40a8812a01b))))) (q (q (q (ReplayFast.packedGroup 6 0x2447b58d8c9b170f946b9c1fb04a92eee20e884e89c313a42708bba9acf19c442f8f6f0bd9351612590870e59043608685fb035a04ca68cc21b065a0d5a66acd450bb1294668c8c22947b327c44a4a398d1217e251ac6a70c29116e2df869b1b0d06ee327892a82b3056422d81ba94631f5c4004a2d8d3e219a514cfe310c528961718864944321c42584a1d88ae44b250dc4db0d961bfa509c1e10265249e33080711012365a44ac5bf0d1217ea2e9c6611be9126632282498b461e2201ac1ab035a219a019c315083a3cda018cca5127900be6528ba6804b0bac170848a802b1b6c89b4013866a16f44bb401189ce38946ca400b802a004c008824913c600d451888950ba600945148031005e00cc5c789ed13f22ecc449800b080a122c2468309062a074c0f08a2514420efc0a4827f020e090c1c5400b804a28a4005803100660dc2124c0150022004c0128a29001600c4019836f078626b424c883506e2174c52889e5086e09244938a3c84930094514800b006200cc1b880110026005452889e5086e28b419880351462118c1b783c3135a0f044cd84050ba6286c5098a1d147228d40f0804b1bd224fc49e8ef71c5224b409b81391fc240e41f08c3b10ce042406e824919a9294601a8a3108c600540088013004a28a4005803100660dbc1e189ad06e210142e981e114a1336e08790ac94a3359c24644998022004c00a802514521264198899719b627942e980351462002c018803308c60dbc1b891d3080a212c5028a0b19be224c40f848d14a207848d64cdb801600c40198cd9886e0dc224cc0351462118c24c85d3804a28a4005838f1f3d12660128a29006a28c40058031002a004c0088033093238a4494893f13f2207c66d4499802a004c0088cd9127e337c2e9849913c5174e66c8025145200d4518800b00620054009801100660dbc1e083c3133626b47848a351ae6174c51c4d6b8cb2212a2e9c04b1282269449f8ee51dee078409c85b11e46174c3614d67927a32948e9884a99b729441b783710786101489089ac99b30e1c0838025145200d4518800b006200bc00a8013002200cc1b88405091a074c0a591cc986716e432c85d6804b00d45188025236d2f6618a8a598b6220021aec41920790c2e20c83530576122a04dc1ff08320a5a036c6611ce5009601a8a310722026c510830b14720054009801100da18844f18025103d01b601a809b14420d7408d806d005e00c40a5919f0c2a026c510835d023600d40178031029606f40e081d3061628e45188391001600540098011102a278c231909d103e265c4fc83fd1126336a522c61f0bd50d7604d8a21002a004c0088a4506b9009601a8a3108c617c404d83911f12219461d8bd9006a28c41c889ed17660ca47c589ef19e6118c04d8a1b142600947fd8b9f01b2420c20c8354948b00d451884630136288419483911436284c00a8013004a0044522862117b2278c40f89ed13f22ecc4498f8910ce219461d86b51f1612345cf8419210529160088013002a00d4518846300da07b404d8a2106520e44018802f0296041c1c38921125227e443388650d0e419467580350136288452c8329001600540098011102a0f2c409861113361b1428189770fa6277c6438a451356088439e907d18412f662f88a210652286c50980150026004431089e3103e43644f68bb31f12323c4324bbda0c60132526c8ed044d0e0e2c8872a84c70ca41c88a051416245c714889306a6098c1c14a4991e209524d9c30508ed266648b8e2911260d4c1c2826112cb107424548f586520e442308113070d237e20d8ec89197207c66c848c8d431a8428485f891930e4422c8da6913f1b2c44047e3837e0492132c46318bd035e367896e8137005400980110136278c1a38035024e0f3c1948a31072200bc01981e11b2227b44fb89f91766339c44980d713ca22541c2848f04860c2413f899b04ca04e406f89e923463bec4c9864f1c1518663448df681af005400980110136278c01a8a311b2227e4449841d08c63e7204dc0351462118c04d4071883a037c3308070813700d451880110026005404d89e5083a07841948391217212344f4893f143a38a45f08a3c8137004400a80130fc6008c04d8a35112a287451c80df006a28c40f083290722035c85c810b0212101420c841b0c32217432785b1113e1b0a30cca31002a004c0088831106a3f9c4cd83151ad6123c6738940813700d451883910022005400987e30046287451c8895065242e420d841901be20540f080d7020e042c084809b0c32227e194803514620e4450d8a13004a26844d4897d122e38a44498357070a30ec24781f3061e0f5a04dca1b1426005400980250022194484189930c2e18542cf86a701360b7461d8b9e912b00d48f140d78022005400987e30046287451c80df006a28c40f08329072204cc06b88c88fc700d45188329002a004c00887e313d2468c4c985bf0d123a5a3f1c10f006a28c40f083290722286c01280df0b6e04cc46588c918d233cc5d98c9f1b320d541c39163215a17f432f8663083245ca06bcbb31b8901c61aa8917140a24aa037c5b91b321a6c44a403591ea0044009801500e22794218806f14a221bc42e8f6900663d2c4e880350062035c85589ad0bd60e5432787930652002c00a8013002228e406f87e30046) (q (ReplayFast.packedGroup 6 0x61c5d75165839a047a465cd8110961ad44655161867a0cfc712513790ca30ec01a82e5173d4486016802b0e0543ae00983331101433e5ca8bf91b7542fe07980fb02e925a68d486468a7714ec4b488daa1572a5c00c801b002e26b280ec3292039428e1948391070942762d7865f1bc1421e0cf80fca0cb2b9c5868b0112762bfa831c0ab014e0a0c41b827e983b0c4c5d7400b8016307281ec00b232130560058c14a013002c8c950078016458202ec00b00b93ff6005919c9f27002c7c94fe7801640227edc00b22e1350e0058d429987002c6614f2180163c8243fc00b10fd3f5e00590069adb002c6b64fc78016428a7dcc00b1ff935e60058d789e63002c7eb409180160242787c00b1e1d023e005808e8087002c02140938016024a022c00b00893c760058fb8808f002c0234f1b80163f6a78ac00b1e3538d60058f309b33002c78a4d71801635c263fc00b18fd2f560058bd4980b002c6024bd780162f5a03cc00b00f12f3e0058bce975b002c5d64bd380162f4a671ce650c991ac60d1819707fd129e4d58f1d0d62269c71a89db207a217425389e31c4a188c4378023135a279c28685b103c21a4c4fe8ce30d81129e0058e35207a21746cc86b118c217b40228fc71356269c4ed873b0f260244020855713de33ac60c82151fce01cc07d89d11c8a266c1418285094e0c8a7f3c00b13561ac44d3855713ea3abc4ed873b1b321e4c4c88bad1fce277a81ec00b1c6a36643588c610bda276c023880f13563c744d380431322067c1b18bad01fa277c6ae86230046278c69d8c570aad3f1e78e86b11c6a366481e86231062318442e85ed033e3f1a829d11f13e940f635887609e3b1ac471a8d990bce31862be84fa8d63002c71a8d9901261edc3e089df0aaa3c744f18e250046276c63086b10c8a264c4d585bf0d12407e3a0901e98c3002c71a8f1d13c6276c71280231b321edc4ef899100ba1f0c0228091008216c481e85ed09ae26ac3a086cf0a1a23ac630503d9022178c07d819f10ba21bc41a883106460a1c82146b18016024c6cc87b70f8215544c8805d1c6a203c0478fb90bd2064c32586b09e3b276c6cc8f1d0f6e277c3c9881b13ea3abc4d58fe78fa21e7a7e3c36301f938d671a89da9f5f29cc40d4e35801636644c88f1b0f86269c33889930c9e1d3471a80230b7e1a248e14e358016203c02180470c3638943438e3513c53666005880f0086011c6cc864f1f8e278c78e881b13ee26947d780230c361a1c8ed4fc79c4a3ebc0114e258016203c7124faf93b6366433889930d1216fc32791c29b33217c8d089e71b32264c6e2846310d31a344344f9f8ae2154a78ec73f13553666005885f2342279c0478d990d0e371474bc46310d5389630e8fb89b33191c5fe8c2f832a05ca448c2af05b50f763ac874b133608e44d342b3801622441ee886f0882023c0488d99132e11e41598e971dbe389442f8c2f1df21e2a617c00b13c6024404989910d8a204436d836d170e26ac3f781a10fae1e345358573185e266a76fc2c905553a5e0058d99132e11044488043008e0dac4078d471d1234ac0114da78e7e3532159c89108823a5c1b5800b11220f7443789e3088202444c88da71d2e0b5c1b682b3134e08e402e8321033212b26ccc89108820cec693836d0016023c4c88d9910be068476f84571c093b7e005833b199a0fec0ba82c917a9366619d8da71b321f4c4ef489180160f7422080910776125c448899706763b7c1fd885f1b4e3daa76fc00b0676333404789911dbe065c0ba83fb17aa0b241b84edf8016023c0d080ff0ce2264c0ba8ede87bb002c220809107ba3c741dc832105a6216a78ec00b07ba110404889911a42216c6d382d30afe0c8403c87c9034208e41b94e0d89ce3a821eec44110ba002c22083dd096e193c4c88f1d1f26023c022804110b601742bf87c905ae09fc1b583731336203c06781eb028603e467a8fb913d2278c01183a11c190f7622083bd07ba278a78ec4411e3a12dc1de89e31a420f761ee885a9e3b11040ce885c9dbf333476f4f118d36218a784c19d03d53bee0cb81749dbf417c4cb4ec9872e0ca478e881c8ac70ee476f43398b124592159c9df0fa61e4c01b898d12721b9c364874b0f8a2ee443281b91d9220748c189ef13ea162c67589c91d5e1bf437d877118161ff40fa8563097a0b9c45a8087173e22bc4b6890710fa14e4159833920a53b264ef87d310ca11a42318397132e279c4e8833b0862366274bc33b132e11a46d3876c87bb369c1ee833b132e3896234876d9f2a277a1eec00b10ae15fc6d389df0f26264401b898d12720f7402e8079134e0b5c364874b0fa60dac1c7881d230627bc67589c91f5e1bf46058771177221946cc858b0ac607d417384bd0372265c45a88af07b625b48d943dd90ae193c6d389df0cf619dc0cb81a113d2264c8c0836d0b721a344cb838f103e27bc4f6897522aa18d443388630eda0f744734da780161e4c3db87bf13222eb46d38e0b93ce37146a04e059b8a21926f4c36d06e20f0411f4da78016112404780911b4e278c1de886f10ba06740d084b106da375619d84789b4f269c3a5881b134e1d2c4f78ceb1b4e22444cb4dc58fae26aa6d3c4490676369c1dc823f06e206840c9885d092e33326d3c33b134e349c7e7821513d246ec3814d998016) (ReplayFast.packedGroup 6 0x1b6c5618d3b15551386044808b011a399403582470db61b742aa8645156e1c1456386df132201a41568811101a351454b84e1103e0a5c4f78aaf194a146c32a861b1096030406384050bda10043878aa306e239cc87644e18e0a0e8c56342978cb21b6c5618705158e207c8f989ee848f39943828ac7011602240468abb18b6370437186e1157e26442ab80af13de31a46798247071e0a5c8768a39155e13845598d45152e037c6198ab717ca2a8c195841306a935164068119198928063d8884689c31c14563855713de31a46798ca51dce35140708a57013a28647bb84e114013dde67586c50f4e1bea6a2c5b714ae027450c8d191ba217643358669235d28e6046808b011237043718d450e0a2b1c55d8abf0aae27b464f86e1132239942f680c30182191c55b8e7f14722aca73fc6e1101a331251cc5bf1c0628e26e1c80d0d8a1cac281861b1c062aca6a2c06b23e10a5e55d8705158e370455f855713de31a437086e31322316c03582971eee299e37086e313222aec3828ac7157e155c4f78c69052e091c652881100d22abc533823f06e2101479f4a678e0a2b1c2ab89ef18d20a5c6528e6510862044045808900d2019c04683b9140208541b8840508a22f946b58ab694031c14563855713de33ac3628a00848f2aec3828ac7157e155c4f78c6919d61b84371899110221b14123829706de085437f84d70bda2abc500cc1b15550a5e732808b0112023406780c301e6191c5578c33156d091e55d8705158e2afc2ab89f517e223e44f78cf319d627e437086e3132202bc3b386c501160224034808d21da090473f87b10f663ecc54d83ad14ce088437f8d451402091c25d8dc2848f286404e88a314ae0a5c1238880940333cc652842514020d6a14bca57013a28644518d9f110223fc196829703fd3ece05580a701163aee12e827e9cff1c145638abf0aae27d45f889ef194a33ac37086e3132202bc73286c514ae02ac053809d0116022450c808d108e372437d8e450446086c26b8569153609fc121872f09762f146cf866b0cba2abc55b85ed0186191a6e0cc5b15761c1456386c51586039c3ce8dc898b72aec3828c5a973b19845ce428f8f4e0a3a6dfcca5184b1964423470580d602343828abb0db61b742aa8ac3157e3bbc3f08c249b5b16dc7654c259b1e218a382cdbf1b5a2afc3828aab0c3a2abc6128a9f0d8a47f477787930f4e2b2c42f8c27086e2a9c5518e1d18a1309637387051dde1b1405580a700d20d1c6128e7f0dc636b455f82410c3a37045558aaf0df61bfc76b879304422b2c54d8859106a20c41444e7f9586039c73f4dad9d762aca612caab00d63bbc38286e71b5a3ddc55789b71872139c6128a970c422acc2d885270a1a2afa612c06b1dde1b9c6d68f77155e139c4db8c39135e307c1a385b11e462a6c55f8c2515861e548ff4c25957e1b9c38280690dc6090461290629eef47c42f64dad936e30e463d89af183e0d1c37387050d8a01a47d986e3157e09045558dad0c3a188c5598a970a1a16c4397852d0486012c8318a9a9b5b019c1a38aab019e2abc08284e70c4236b42ec47059dde01ac3828aaf0bce133427d8eef0e0a2abc2f384cd0bd22034362808b0112023403586db0dbe2afc28d8ac30aaa264455587410fa2030c060864b0c2e2adc55985bf0d123b2a382cf7715761b143828aab0e9a387489152018cc23a0a8ffc74d0d8a47f63eb91229b271d346c947059eee2aec3828eef0116022404687a70f2a2b2c561886f0dc61b8455389911c3a314455188630d0e1a345f28ab6a3f71d043cf4f778db62b0c55f86dd101a02343f0851b09123dda8fcc1710c9547de18a85b11002296e4eb8e271c591c16777880d1072296c36d87050e0e2afc56188591556179c5658aaf23eb3c5c33089d523e732947414a5b9dde01a403591f3159621643e486e123ea296c55751f59576203441c8eef23e62b2c42c87931c3a1cd43628aab224716c427387fb22461bea8f9cabb08fe2afa7bbcf77156547c626684faa3df133463051ed92ee24845f051eb8192204a8f0c5f123d60e3c05480a70116022404685b70cc2320c067814b020e04942fd8895018e1a1c8f051eb8152029c04491e6a2770cb489d4e9d9d3a2afa8f4c46f0fbe21aa897cb9f14ae2864088837d225d479e0a881530182049274ece9b0d263a744f68aab23c714343eb90e8a3c3191c55b51dd8c8a2ada6e9c69314ae027450c855713de27dc66f8ca5134a3b74423848921ea33443d987b10fd2374c5d751db81f217a28ecc6ff100e0d5a3e3c0ab01521f1a8e9c7b909e61e242d084d4a3a311145d651cd886e470e19d83faa37f1e543b85079973241e28ddcea5164546de0d085b5236b007c07f51b385521e3a663c36f06d6067c66351ad86760dac21ac433086a01e28d5c33d0dbe0dbc1b5871b0e3a067c2be8cc785b201e22c9c7571685145634988630bf2164c28a46398caa1a3431c42e385c6331a8d4c84710961eb420b8d9ea09f203c1fe840303460b2c03c45ff983e327c87485f90bfe1f9c40285c10b86413a874cc1f193e43a28d3c42f234705a40d24d938f2a364a8d0c6df0e3d467e30e85e6a33b15fc0d18078a0d317148345193867646628c8c43910b545c65d6844910b9411e2f6871706e137963d88de48b4f411c35d86bd0b4e))) (q (q (ReplayFast.packedGroup 6 0x3a52730ca57013a28644328c3b157e30643f482c1175d18e608687890f1618e490588671d12115c73050f1994a0cdc76a8aca9bcf099c5638337159637663308ec28c7305540458089011a14c431c91fd156d37565028cdf129b453455543379d9e2a9c777844110be099c563894d155e02a47678aa7088202ac6ec84ad071e207c4f78c6907722a6c6ea8a9714ae02740338a19066e379c10f8219242e0dc407f80c307fa2a8c5d4813121e1485e40f89ed176627bc6348a57013a2864193833b234a2a8c5d490f1a2221f748784de78f26099c563894d155e02a47678aa7088202ac6ec84ad071e207c4f78ceb0e96438455543379d9e2a9c3c98267158e253455780a9088202ac6ec84ad071e207c4f68bb313de33ac3a583b91baa2a5c3738a57013a01a450c821506be08fc6e48203100a201c1fd8f8915462ea423491110fba0e1c19b8b9e9bb337541338ac7129a3b3c55384411dde379c3c98d21092e37643a58215242237226f3cecf154e110490a4dd5929a2abc7678aa708823bbc1338ac7015602a41dd84ad0e9637541b680cf1bce099c563881b13de31a467580111555375604580891ba925367678aa70882484c90b8ecf04ce2b1c2e5874b103627bc67589f51d5e2fc455f86c70fae30644fe872d0ffa1fec7ec84bb05c20aec13083170b6213ac4a68910a42f099c5638ecf154e1d2c40d89ef19d6110490992110df54856777885ea4273bbc6f352118d8e2afa703c0ab0152022c04484b51c0e12da907c01f01f9099e55f8ecf154e11fc565886f04ce317a906c10d1025399634985b70cc239942fc520b8116022404686870d1a2adc8fe8646a4130afc1628490a40f15b42b386c2a40b1a64901c46710cd47fe8a58240a3fb154487c51f38d8e1cb2493c3a7124d47866378ab69b9f1e743648dcf0dfa477e202821506d546be3d58d9ea2a720ac2f3514b8156029c1448201050d44be14482870402090287cc08900ce43e400e82a902e543e60458069132205c41555063899e146a7e6c7df100138564b08ab297c31a4c5f08e151f993f160c4848c9f67033c1aa80f9153d3dde32e865b179529ee27a8a7a9e73143479c4eb38fde1e2a74ac3fb08d22a8a73fc39721d9399675b89869c7716dc7504e038842374e335884a9b8719a427185d49b8302a4053806702a605440608102983b0c3c60e4dbf8e321c7c13c87649863115c6184d8f8fbe3d6a6b3c7af10920af43fe4d4f8b2a43e2622cc9f1889352611983709a8b135c6a44c959536206c11c8735051132066df89ee98b70d044c84c4b881a212261ac5890b2a1fea533c5510c89222e2db8c9f0bf6295c04e886310ce1f7c3ee81b5225d04360868abe8e0b1e546e4410d821a38ea2fec3af22a6037c62544e183ae1af2086c6870bfa138455d8705158e1ce40868aaf101a1b14046881b13de33ac5558c1b1472222c3084a3989a2146a445c5fd021a138455d8705011a039c31586e30dc235144c845fd89c22aec3828ac70e72043455786c514ae027450c8ab30b6e206c4f789f513da33ac6348d4b17e2327c61a8aab18363654273850d1b0e0b0c6fa85d90e561cbc2fe8c95031a0bb48ef477d857e122a086c4e100d647c4086424790362fe437f410d8112022c0468247156e138477785ed1576179c44586e30dc2264407990ed01da2a5c3828ac7075e033c55f855713de33cc68c89f719ce27b464f89f517e20304057873914ae027450c877d1cfe2acc2df810d0d1217e48ca87e91b851df67e28247848e2b2c2708eef0bda2aec2f3888b0dc61b844c880ed152e1c14563808d0116022407990ed075e2afc2ab89f9112627bc67980c31022192c3be87871ace217c1958405154610c42018aa708ae3e724c2c6711d6524266d48d3a89c313840ad806b011a1b6c36e85551586363c5dc44e18db613843828ac7157e2b0c40d89f517e2471455544e1957e1c1474d8ac6848f091c3828ac702b62afc2708abb15561d1451c881a89c31c14563824702b6193c6e9429782e21002123c2471cca01ac14b8aaf0bce47c42f384cd0e0a2b1c406808d157e146c74d8611103628e45594297852e033c7328705158e022c044808d00d6138436d86dd157e15543228ab71d36158c61944e18cc20a5c0678705158e2aec6de84e10bae158e6348d4e89c31c1456382971cca19842e58abb1b7a3534502808b011202342dc8847156e1e743238ac314ce3d9214bc2470e0a2b1c40886c50bd22abc33084e1152e0a5c1c783af076e2a7c54d836d06de101410a8239157636f44258a67140a2b0c447879d0df90a5e73282470bd22abc3308705158e022c044808d00d6158c55985b7103e27bc63485d5130a242436d82970aaa4772484c909155d261636e890992122aea2b1c705158e32044068e65048e1844268861509c22a5c2f48aaf0cc2022c044808d18d232944c28991018e191c55b85b9052e211c2ea8d9715761e743798a9f14ce2b0a270ce650152091c2f48aaf0cc21c14563880d014e054c0a5838f020e138455f881f13de32942b18ab30c2213444c889858dbe1b8c74a8aba8ac71c1456385b71c062612270c2470e0a2b1c08c8ab322964782123c705158e091c36f84e11566316c05580a7011609741d0839d072e2a6c5538563153d316e40f8a3993ea2fc43828ac7157e) (ReplayFast.packedGroup 6 0x39861938e5b872a38c25c1c08d011602246d790ed000a2aec3af8327005e2abc20e8ba7140a245c5c1838f079601c454b4b83864e02ac0538289042a0e441a94a8380ce36bc08180a9014e02241e5888b9b822a0c0a4402f800a2aec5c18ac7005e022c3af80ab014e222c143914b04b9222e0028abb0ebe0f1c553888b1a49396612e82869b5f001455d875f0156029c6d74e238d0e333a703c0f91bcf0efc1b74b83957e3a6c555881b13ea3abc5c14dbd81f218a26d7c2391b5d369620988489b1708e41dc836a9b1337f4322402f805e2a6c3ad8aaa91173bbc343869315663c1430e8f4d1cce3392135c2c1057a09aa017c02f158e2a6c1d0881d13ea3abc4f78ca51086295c05580a9013a28644238f8910921994333840510e2222c6c78b9f17960c4420f8803154e1acc7114c4d9d322712511c5b113ae288a31cc24d065216c40258d1d1c523b94137826d07123c8c296830d042e12ec2858638805f2a6c70e8aab0b6200bc54b8eef0ff612244eb8ab3051b3b94146919e805f023404580891cee43b43118aab0152029c2d8802f154e0f240a88107157e1f5c3fd89d71c520ca41c98e6e805f386401789d4950718840924a1b840608fa472c43710bd2386067837291ab0aa43c5489f98d233ac44f48bb8cc21e9c44fcf850ba91e761948388851f139c330828e8e0b43e4323463994ae027450c810b02122e8a133c6cd03e61bf2073c74b0d921c12002c267158e36f431c89ef19e60234045808901ce43b41338ac70f3a2a5c1d788bb1536088400288051012355c1a9840524261e9c5654005811a022c04480e721da22ec54d82210c7227bc6528ceb14ae027450c800515963e3c77388e51292228c44f832f1102286c555489f943202741338ac7011a022c04480e721da1e7454b83af0c7227bc652800515963b9c7c78ceb11762a6c47288a3129208846798a5706ae25dc068889e800b3bbc1338ac7011a022c04480e721da22ec0028aa3153608843ce8a97075e18e44f78cf319d63b3c553806900ce10c446a83571c62033c557885f150617b246acecf154e099c563808d0116022407390ed11760014551843115361e7454b83af100e484c6ab48bb84ce2b1c45d863913de0234045808901ce43b419588e10d8e25dc4f688d50f3a2a5c67983af1b5604c45d9892d14ae02742348e8917520e1c7f0868d1f161f846d28b9f097e235c4808247035e45441f248e184ce2b1c31c89ed117623543ce8a9713de33cc046808b0112039c87683af1b5604c4195825f176624b452b809d08d23a245d483871fc21a347c58b9f115e235c47881af1b15235634b8e8891772a8c65c8267158e0234045808901ce43b43ce8a970c7227bc65288bb15963b9c7c789ed1766027450c88e10f622f2c46a494d8fd2219417591f291ab0ebc52b809d11a923867c783af14ae027450c88470cca2f2c46ac329234a475a45dc25f011a022c04480e721da099c563879d152e0ebc31c89ed176627d475789ef19e63b3c5538eef08620ca48d288d5019e037c0688aaf2426222c47087fd1176088c15e835291c318e44f68bb3011a022c04480e721da0ca41338ac70f3a2a5c1d791a513de33ac52b809d14323e2c5cf85ed212e398246ac63913da2ecc046808b0112039c876832904ce2b1c3ce8a97075e46944fb89a519ce27d475789ef19e63b3c52b809d14320d5c1aa82232426222c45d87fd10063e2c7e988af030e063c44d90c49177295c04e8f731e5d222e2d487dd23051e767678aa7011a022c04480e721da1e744458329155e049c31c89f7134a27b45d989ef19e633ac1338ac714ae027450c83971f1222ec1e28a9b04420d5c07080d920fa25dc84b88c311c204540f1916319ee2e7a45dc267158e0234045808901ce43b41cb8ecf154e0ca431c89ed176627bc67980ab0152029c45d821504422a6c13f8243070a0e2422b8107095a3dbc0a4488b955e1a4c31c888b13d91e76046808b0112039c8768267158e0e5c3ce863913da2ecc4f78cf3011a022c04480e721da099c5638ecf154e02ac05480a7065222ec10a8221153609fc12183850712115c08384ad029210147d948bb865202ac05480a71d920d5c20280cf095a3b840a4479d8f3a187c559869304ce2b1c31c89ed193e2aac64285cb024e27dc4d28bb313de33cc046808b0112039c8768ecf154e295c04e8a19078a2a6c11083291d920d5c0c5911b01ca22e445d8bc5048a0e142378471222d1e7631c89ed176627bc679808d0116022407390ed04ce2b1c7678aa71d3a2acc0ad8e5906521e741e2911915351e7605580a9014e05440a981071f66396c1c34639811a022c04480e721da099c5638d91152e206c0738267158e3b3c55386e700d21cd43a98a9b078a47fc46a40e784ce2b1c07389ef12990cde20a8c4c81cf099c56386391b7a0cdc5658ac30f3a1b246f38aaf21e2193c6758267158e372437d80e722b518e68788ecf154e099c5638337159621c43a587a71c0e18e41c787cf23061acc43146399d9e2a9c6f38aaf0112022c0468337159643c432a8ab70c9e25d4675810d00ce18e43c98d890f22192c32290f91bfa007c0b9833b1026180c2f392111cc3135c37d4d89994a0cdc5658793109210147c48089011602348788655156e199c3328ceb0aa21e046c48e6108ae)) (q (ReplayFast.packedGroup 6 0x23404587ef241a3bbc0028abb021a023440a878b141a37f43824a5790de2162131c263110b3bbc3c980ab158616c44424263814e0274045808d04c621bc565802f0f2e18e45614263814e022c04682630c731fbc5cc4263813a16c40028abb014e135c55f82630e82149c297850d156620547ba8cb71d9a2a5a131cac31dca275c1318f17159502765638639013928668609014909f1a3432a86ba813b2b1c04e8a9f0b6245344fb8cdf134a286452b8acb005e1e5c3d687af1586213c3498b8294af001455d8441116e098a50cc64f1bc2056a04ecac7013a387431c84891596056c42f84311535098e561826303090276563802f14ae027450c914d13de27d466f8ca51d5e3e3c2d887ad0f5e1d5c65c884f1b3e1a644558aa385c63f3254dcba9154523ee77e864491170434045808d0fde1e2c90587888c731d5c2d880ab15861e4c8a689f51d5e2f32053c10d000a2aec05387190b6202ac56187930c72056c442cabf0e821b3c3e8808b011202343fd89d513921dc45dc85310d0e1a348ee4639821a001455d80a70e3202ac44240a98b621d043e88e632389029e0028abb0e6a029c55980a9158e1d7c54d8abf0a1a16c452b809d14321a4c3eb90e9133a274c4ac8c430d8220043fd852d0a4e0c3418a83110ad6012c5e59117035621aa0c2c6f7156502ae0028abb0f261edc0c240a9957e029c5598735103627b434991e2814f17c40ad8735000a2aec0458089011a16c40558ac70ebe467c54d8abf014e24fc4d089d7015243b41c98639157e0934046808b011243b419485b1000a2aec4458793005e2b2c3db8ac30fa21fea445c08d011602248768aaf000a2aec086806917ae1c7c00e8215035a222c54b41ad809632f471840a9957e2a6c2f8815b233e2abc0028abb0b62043452b809d143209340548a97073e012c5dd8aa7184e2b2c01787ad0f5e19843c98e2b0d861c7c0d681dd042a2f2c13688fb187214b42858b9f0fb6405a5ddc39f14ae027450c831503c238644008db10d8648243ec87c78fb63f52054c0a90c732a9c18a8a3081530f0c3eb88651752115c3e38aa2814f17c40ad80ab158e467c557800515762afc3af8a9b0e6a02a4053897d1c4e18e45dd838f049a0e641cf8aa7152e309c3108acb02a619843eb80cf0e5a20142eb4bbb8e6a02ac563800515761d7c2f8815b233e18e47138e291a3a25f42f8815b233e2abc0028abb157e1d7c54d8735021a09345dd8a97009638041368aa7042a309c38f8acb0f2600ba5ddc00515761d7c54d8abf049a1cd405480a7078618840a98151019e041c1c4838b100e202419884570e5e176455185230f8e380455346399c522afc54d88150152029c045808900ce023487683930652093431c8389152e041c310814b0206185c00f851a815702ac66f914c830b00bc56540ab903216c42f8815b030a1e4c055887710b22b2c3cb87ad0f5e2eec56140ab830a1e4c0558acb0f2e2b0c3d787ad0b6202ac5658bbb8be22e0e0ad810d01160224046884f0d0e1a3455b864524163aca427ccb91342295c04e8a191dba1b044318bcb006a4252055c5f102b6022c04682630fde02aa131c5f102b6022c0448067011a01ac5618bb90d1a1a1c55b86470c8a217c2aa8431003e05ca0c2c9d70b621cd470e87fa8157001455d810d011601a43db878b116e1c7c1018431055500be0178c95158d00be5c18daf15362aac3ad802f155e2eec55986610b6202ac4d08de0815716c45c18daf15362eec55980ab077a00bc55785b704c6198452b809d143225f44c485d71b86033c1b68405109e281c5048eaf134a189c3fd8e2b0d860c441728d4f0d2a06145d74bdb8eb62f6a5ddcbbb192b37546c240ab815636145028cdf1caa098c553920d102a3852055cb83005e2abc3308847071e2a9c0028abb0156029c5028cdf1b822b1c1d98c949b832a9c6d7839915352e0e5c1802f155e19844238a09134a28144be8e17071e0234045808921da00bc5578661072a2a5c6e0862115562acc6fa869320b2399270bc08d011602248768397158d36160178dd7155d34263308d84970700bc55786611a120234045808921da00bc5578b83156616dc55f83291cca242c391c72309112e0e5c18bbb958e098c086906a970700bc5578a558cc23b8a131c02f155e19840458089011a098c5638a5521da0e5c7714a55805e2abc3308005157602ac0538847140a337c40f881b071e0e8439a8e3f153521362098a7684c70c9c0178aaf0cc2022c044808d04c6007400f80c50686032419f8aa321da104c4268a05122e295454b8a8381be0e541aa4a55800a2aec08680a9014e01a40a4814b079620dc11e8c0e84c7098c19d8aa31c3a2ea2511c40d14a9098e5418a9b04c62a5c0178aaf011a022c04490ed17062aac55f874914452e0e1d580df064e198452b809d143225f448b8d970bba39847c3907509c62aaa131c08d01160224876802f155e19844458aa7177628144be826291170f244454263805e019c0818a831c2e0234045808921da2a6c5578661000a2aec08680a9014e222c1e48aa7083a2eec131814b0c4220dc55990a10e39098e083846304c5222e03381030152029c044888a950700bc5578661000a2aec05580a701160224046875f1b5e43b45c18aa7078e0a2410a8847140a245c7308a83152d) (ReplayFast.packedGroup 6 0x12bc258831f033a01e2241c7e50cd912063f086cf157d11f634986610906212c23e881f13ee26942408cd088fb11f466844838cc21a4c5028a0919be269440f8cd109061af28a5c43f087a01e2674cf05233e067c2be8078974f191c32281690a9201e24b2c41d127e28144b2848d174e24ac15f9137031233a28a2c7631a6133e62458cf906a5448e21c8ba0a2330e8c1ce8ad2a22f216c42c86791fd943e6220880f06d6216c69082d70afe1f22878c86f1fb543ae6528c4ea18b08ac1b54f7793de32948888f77218a43363ee9156a18b11b48599145115646a27bbd11113de3294859886718761a7c4558b9f1eee46a2012c45900490a961528018a1430e5c5834a738d9e29ca84ac401038e05d283ac655220941ae217842d00f1418e42f905b887610e403c505990ba216421d805c8a6714cc5d7504f9fc6349281ec50d0d362cfa3bec2c50ef940b61cc8333048a234280ec29d07f5406e80d8af50e8e2dba80dc7390ea62bda002c00523a1405e002919ca02b00148274cc7800a331a804c0052359401e00291aa801700140054ffd800a40f27f6c00520110176002805c9fcf00147fe4f93800a3e4a7edc0051fcd3f5e0028fda9a8700146a14cc3800a330a790c0051e4121fe002887e9dff001477f4fd5800a3f5a6b6c0051ad93ee60028fb89af300146bc4f31800a3cc200cc0050031005e00280168037001400d4f15800a3c5271ac0051c6935c60028d7098ff001463f4bd5800a2f52602c0051809014e002805280f3001403c4bcf800a2f3a5d6c00517592f4e0028bd29fa70b142134efb88020fec0e38efa9f9b16ec2de8bee9f8f1ce41118c19058a0d4a7dfc6c70e721bea7d9c0050ce619bc03c4f8581f206742f44a7394e62e5a60ac0f918293dbe36e86df13c53c6e002900910b63bbe16b83708edf001400d876e9dc3001478a87ca9dbf15f42bf85ec9daf001411c917f0e3a15f46634025873a009440e4435800a10d260ac00523320dbc60a8ecf85aa068c2284ecd85b20b5c1b94c5581ea0eec62a4ecb903627dc4d289ef194a1a4c2db866109123e3c35e8e1f1bb6219c01a82ef0eb93a9e0028bad0f15326e002801b19353a760cb8d849d37030408f491f839e247a74cc66f0c953a563c7878905fe0aaa749c0050032005c00d89969d1f1e243c686e31cef0bf41554e6f800a19d433b90091f25399e002917110b13996002886f1fad398e6768b069cc309343a4872e9cab166426785529c9b00842a682ac9c7f0d0c1a089d09b0b07146c24e1d839e071c3234e1982d2100270bcb0b08fe2c4a70ac6cf0ee1384620f8313091500964fc889313da2ecc4f7892d194a10341988cbf189642cc7f083e107be15b40c187971b3e00940fd8fec9c1f04740474e018396033208bc117011d37f68488afe9bdb0cc457f4dd58ae615526e5c3911b9537062db8dafa362211a6cccb1f04422ba26c9cb0115fe10348324d8980e61a126c2c0c702e5355e3a684e71d4d34ee5828b0d1dae2c0a680c005002e401a4afc6c712bd338e227864d0c8a065c65ec57b0d092fd60f091c11b2d284e06f83a7142514460cf845481370e4419485b70e6e1b1c80e880b11ba25dc65e85110a1e24745f8898708b2117c23090ad115e021c0888bf51102241c8f9821b0fa2026c1a94cbd8b6e384c40585110a1e24a474743d98b6e1cdc28684e70b620f646c34ca9800a006400d801713c9325e1818185800a061264acd7f108d316e56f80711665003e2db800e984f1e9c64b48c78e86231a5e6c25f21211ae61d586b88a7f1b8429f4bbb8f423a4a3f6c80d1e351fae002819300f11a063f580990fd919f633e80750d012e0e40390ea8eab1d34891428f8e9a0a3a35cc7550d7129ae3a38a6a959700fc8ca4ac7868e4242561c02b20e92afe3a28eca8a7f14fc8e949098e8a242255dc3911c212ace1d68d568ebb02843ae4a7b899a29ea557ca4720b52aae36491be80e30e9c038435d874a0d72553c5a31f7d2a7e3a091c495371b246c94339814a0ce254bc03f22cd12f637191b2857312f48ba41fd857207f2506c6dd2035264617d90cc930b1664831470b8e1647ba475c2031dbd222e0639168910b001400c8017003626aa382c0050032005c00d89e68c7303b40664263800a34020c2c0191f8d056e6548822821b08f438f40a791a6260a04ec43110b90236067836c800b0014555408b803a08cc6cc406b87223932033c0cf0bb900be4d28e2a800b2afc3eb8741011a029c697809d000a2aec442802f00d6261442c887710be13d42d884d700d22acc30e80671e0901a6349850d0a4e43a44ac4067821a01a403388150c2e204c70780c118b6112a044c341102500be70e8acb005e2b0c44288631dde222a035c0a700d613e4265801f155e22142d884d7021a022c044808d030a2adc1318ac3005e2b2c90a863910262afc0ad8eef102a36220adc02f159622142d8809d014e135c56388770156056c42c46398112019c6f68ce284c7022c04680a7110a01ac31c84f8830b1a342dc8651205902ae3ab8d3b0a1a23aa04ec0a7000a2aec034806b013a098c27c870501561c443e58ac310de41740c24705813a3bbc3828ac3005e295c565402f8f2e00ba382c263021a022c034808d0fde1c143c5820f13220d0c1554705814e0274131806b09f2)))) (q (q (q (ReplayFast.packedGroup 6 0x23ec23c52ffa1224bde5748aff162e2c8458d8ad10ddb093434986ec91f7008447d8aa7039e006a23cd2cf25a61c1c93b92f7039e11e297ec63d0f124bee2d187eea5f3177c2da52f7a59e4b4c383927707d6115c2da85df24e211e40e5851b0c2649e27f4ce731fd14bd62448b1a9b27364c58952f386d60dcc19f80fe976f0e845db52f190263d8c19f808e91f7007c2a888fa9ae321bc6b852ef9c562cea976cb3d16be47d45ae52cf9c464b3a975c80f067a0cfc78e52cf87d64b3c00f84cb11f54ba67418b0ea5cf06840d18370a59f0fac97085df0ce6115c938851b259e49e2938c09724e13cce5be8b81168e2de48d68f331e2d4b965bf8b4916c62a7c5bd52e3a2964852970c5b507d54b7e1098090a5bb2c645638b04a5b7168c00d52d98826103458052d7819a023a96ad14b06e54b4e71183eb0af641ec27d801f11f54b461f5857b09f54b3e96686131dfa072c93852cd8c26361432652cb964e2ce45bd893b15f923ee47d864ca593025c0e38efd0c993b162bd85009d1f21bc7ba4e779fda3b1247dc197038e05ca1f5c45707d623ec73b8e8f0e0e4b2427a8c8b24ee2f945d3809305423aca964ce23258b4ad432252c3886a0dc2747ce23259139de74783eb1c3a23ec3838e2324ee115c3238f8d02e601cc73b8ed09f1b3e3400b5079a56a4b1427c4e8fa58623ec70e92c920f2007c00b85a31d1d41e61f588fb1c3a41ec325817300ea01cc8f88e949d1f41e474784faa59341ec32252c391f60c1483c92c2a51f2dcc9478b80a58f20741d18adc9d1f01dc74752c580ee3a52961c3051fbe3a3a960cbe52546191295fc0170b3647e28d6cb2516fa2e048d68b10a57b452c725c33f1c954aee42586611efe2d4a949d2bb25262c1a95dc329158e2c8c92c8b21118e2ba2949caff161e2c14573929316194ae630d86110c42222a958cb5516fa4ac45c051bb964246ec57452b7864a169295ac571099613e2959d14b06e14ac65a391f516f1287e0008a1ea55f496458d8df715a14ab65968b29153e2cca955c32b080e0f82954d269254a2b1c58c92a796462c5c8fa8b20a54b2c345818b0f23ea2c1292acb35225a2cca47dc8fb07d648440b8925525473bf42658092a5430f1c3b1529f9b322bfa47dce1d08f2388c04c88faa53b2dfc3f08b7aa5370efc1b6529997120e4459b5297904a204a94ac1951b0949ce0619272a5270cc42db88c6a3630ca48d84db996ea36e45bf528f88fe2de2942c07500ee11421f5c3eb1c3a0064942928ea5231b7c38a9282a51f0fac77e9254a51b2de4592905516f94a2e43a883ca4ff2a3c93f8b74a5132c7c943d05716e14a163719276a5070d0418092818546084a93fc79516fd49f688c881ca4f72d4c75f8b2aa4f3219c43287d7247d49de18282fd0f1549d657d8bcd164949ce0c9817287d7025c1f59271813211e2937c75f24db4244935cb1b19da2c82731ce63161949a68488b2699ff0cac67f40ab8b6202aa933cb0d160e2c3c54f8b0299ab335440d52658d9e1cb2931cb2116662c3464c8adea4c32d4c3678b50a4bf1f4492ec6cf14d5496e63f885ea4b32c6c2db8b18a4af19845a752559c4619128e2cb7116b62dbc8e28b40a4a73f9440e525187764662927cb7d225a2de2926d0c910c948de40d8b789d972dec5428b7916a22c345ae847d1d950fae1a0809907d625a41fb92370dbe1c542a0c75f0a8148de91b86870b36492e25e9124a4930f04862524787820daa91bc021246e1912922c69316c5490e91f847f24831a4c5ad523f8d262d7291ec50d16bd48ee5ae86f716ed48e65b18ced16f53c067808b710d9e2dba911cb7116de3a9457a454184b6084a1f5c341012e1d8436f87150a8225a427b83f707d605a4109807924460b6c18f87648a83388c01086450a8213e291bc54109f548d63498b60a4670c7c16d523190be21642188876a45f2ee45bf522da2622bba915ccab0c8945b60b4819f0801422e8b688e708de422a912c2a1244a01e40b4864d0c961a1c6679014a44b0a9c154880d00ea152491287890f7215fc5d6864b02de05c400d8885195248a623f89a6a44b152415086a5244a2e9c913c57f0f1148962a482a10552285c35285a102e22e9c049857b09a9386621a8e18a4470c0423b5221838a031c092521f97522c9a90ecb7b0cb22d9a90dc1531f42015290cc221074a09b262bc73918ae47ca90bc3430805485611c83b906e533be1d78ceea427185c30a859f1471336619d8cd8a42325a477e864aa41b19c443f88590f6e01740ca819f12d2192c77e85eca41737d42ea85b916b1315e62b8820a3ff204c19e833f008d47f6408836ea3df047430d51e3845a303a6a2ceaf1a961fec6a28526a3bb187c8ed51d78c3e470407c85e90af63c547f691d3846a0dca5dec1df03c22ef28e8c8990099470607c8a44a37f1e5c01951b393de27d46528eaf1f1e42bc85e517da2621e548be51b18826369449883e0a35b104c7bf51ab8bd62a1c07e4f6b84223daa8cec5d115bd46564d286c091db23b4451517f8aa23a528bac01b002e006401150eb881a449c875893c86470a1c14282cf064545c663085eca2d30b3c19051678476331c38f515b8c9619140e486ae957f15fc4378abf096612bc0ce83c900f20b347a383fe957f15fc16980790d620bcc190466d878e) (ReplayFast.packedGroup 6 0x2ca22e9c5d3246e206c5be8b4716aa2d843f086cf1b59174e4f78c6910c63ccc3f08b7b16ba174c5a84f3396fe2d7c2e98b528f0b218c43392d10fc24d62155d31905561d8409f8735263a4b143c28f3327134d3440d53878b3e146a9a6d1cb13ea3abc82a886508d22c8c9a68b168f0b21c49bf84f722961d9413e878524214e165bd938394c6317a962d37925894e063cb87fca6ff472c9becba926f74c8c432531d8e6a4c729bcc68726ef3a245dc8b22a6eb2c8c5638b0ea6e7031c0215369a47e4cda9b2cb270cc22c629accb21269f1174599531985564c6298ed28d153f472c40d89f517e22ea45918b17153e2c8298cc0971dfa156a989cc9f1d124aba226d30f0fa6104698c8c5125e90aae20887610e2a1c1c09f87350eca3e3427b8499089a0aac438827d2626204c98e93670c8d4cfe592903516f14c760c88e4ea627205c3c286470c0617a40cc80791f860c7c1e284ae8f0b49cc6568f4684fb288413e84b28557126404a936126261fbc43888170c8e1e2c40981c3041e0aac18f84b2889b4dcc28d933f0d5e1e14407844d263a0314064801726d235740f7531d868a4d3c107820b263a0be416d935900f2187c98bc0f70bd11e1640993650c06005c2f482ff01e24c5c03c878505f20b6a99fc51b26e6191c93985e926de187c445861b101e4d9400b8167267d4d961529364a6df4dbc7d85373812e4c4c5c844998a9e12629b8c29b06370c6c16d42a5854a48f2124c54f04914dbe91f92790fae4c6422e936d8d262c6a9b5d31324e54da617f8643034a4cfe03c829b06320b6a208c4110ec21c5438384d70e6a1d947c684f7267e4d9e343933aa67f452c20286450c8e153c0aa9313032a49cc9488cbb08a617a416e831d10260ac416588170f16187c3e78c9700a609fc1c788cb1bda206c4f789f5194a33cc4968d4b17e231048ac9367267e218a9b3cb2714c60f8299fc849109615b443281b90cce1a5c6cf9173155e22ac01e8730a5bf356498e5079872e2fda7c6d2b509f241e43c4878f05fe01d400e933f012e1fba65dc1951c9d2e468e48646889b203c19e833f25e24d92208c44d250a1d8438a870709ae1cd43b284f90822203c19e833f25e2024c9b2441184be113494284051026205c9b092df01e6379c1b785e9071e180c3238f8d032a0b7422882b105961e2c3e7841111972ea45924411972227bc4fa89f7194a3abc6a58ce7143e487c8ac8849109615b433388a7179624447d8841122b21acc4008317119606e465d52df985e25a496f536581224d3a9b1c647252a184a9b0c09726261a9c32353479f4a191296fd23d054a0b2c9a3523d8f16325c96f87ee953f2a7c58d452796ee2d14818923d0a4d4d7e1ef81b102bd4d7658b8ea916414d6e5818ea916194d6602983cf04fd4d5e5ae8df715bd4d564638acc857f200415f87faa6a70f8c1f082e705294d4620e8b14a69f1dbc00c8e9319521c1449c898d004931066208a26915b0654456534d9e2e2c829a5cb511696361c59d534980e6059c9a3c09105554d163308b4aa68712bc25983c51e8d0896476822497ef2fdc40e525b90b2496c43b53418182010a99fc173054a168c3245325969e4c945ab531785fe152498e878b05364c5a17fc78905fe1e3a99ecba9163d4cee43193398fae4cde7448b20a66b2e2440e5229802e32a4442801924514cce14d932f01214cc63c6809905554cbe12b8212a65b0e5c1aa532b802e32a44428019134e1e9c7df5313812a1fbc98953298f4e3692993c23506d54c9623f8b50a647118c58a532188260f8a98fc61701823c7298ec6e3054a1e2a98dc6e3053e1e3a989c16302da4c4c03c531989122cb298bc079055603c404853158c8a07243255313a162023a6f6c3291bd94c46590923f1c362cca987cb5f25a233420e4c1c924e5298e2348b268fc7054c53187e3029d4c2e2348b22a5d32c946a38b60a0ab2c9c5bd905516fd11e623c8b1ea5c341ec27d857b0c894b6e593845d16714b46591845d16694a4600b81728c1f3d1c259447988b22cc209fc45708f204fc307926790ca472e3eb87d316ed25ee9338e6925d11db640a923887d70ef41b6413f88f20fac2bd813f25a21c1c38a8f7926023eca09fc13f08f2115c96887070eda204c40a92788edb0d0c1a0876c8c7345dc40a930b0c2d04fe23c83eb08ae04fc26587610e2a25ec5ea843910fe21dc24d82db07ee18e2740c797166925ee3b083eb0af611e409f84cb09ea115c34281690c73322c326460f899a132c3c7927717320fdc32681cf25b5182e1cb8b0a87cf0a843c7413f88f20fac2bd864f08ae1cd497c92e10bca19c47d9876510e24b44383871526024b0c93c860f239611d4216831f05b60f9c1fb829d1026182c12e813f21b625ec927413f896e09fc784813f0c7201024bdc38f103a27bc4f68867194a2ecc34392e912f6184a307c7150e0e11e41f5857b01320bdc948809107ce05c40668e810c1e204a986c69316bd4c2e3528d00a61311dc964c1cf2591182e4c2860b0c994c16896923ea3974c148e58476a60f222c30952d790221b8c96b530588ee072c0e78612a6072df45a38b7916c22e047418e69153d4b0e19d92c2a60349dc150878b0f1e4b4e2a787eea59f38ec4f448fb8f2e1f4401943e787e60f9c16d447987d64b4c38392cf24ee)) (q (ReplayFast.packedGroup 6 0x3d661a08f58a47b07340664c9784ae09f4227813f09ae2f943228647174e4dac2a7816f0542325c91e83fb068238fc4f1809113560e5c972523d854205bc5f28bfd05aa48f43719184a5cb4cac5fc8b96992f09f412b8ba705421c1c3c587150c8a153c64b82db1da30be43f74c9784ae09f4322854f0c8e05bc5d382a10e0e1e2c64b871517ca2ff421692e513ce1c1c2318ed084af095c3b045d397661e7212bc27d2716113c09f92310e0e0d04409871509ae1cd43b2836727261a1c847864b0ab605a403c84f704ae4a0435285d284af095c40b86a503094e4e32286470ae24e460b4807886cf0d0439a829d25ca0fec1218405085a0d9c9c7cb89103a27d45f891cb10ca4c64932938d88c62cd21b3cb7d06ce2e029c5c27d25821a1c84791f926df26ac74589dea6d709f45d3843910bd4d861a18812a6b70d0c31952e5853a084a294cea90a524b9298cc4631665492e4e487729eb30aa4201444f84fa04fc19d844f249615ec2f28fb3086a3d64961524b889e09f419d931926b6492c2f1861d106e20ac83d92e106de204c8fc82071e1d492e22785e901e6476c13e931926b641ec27d92e11d324d849258f0ea6c32054352851b1116185a925d31904fa113c9ad92e10d0e41ec925524d9662118c926535b86761c1c38a84f7102620b4804531984fa113c98c85e326b61d82928c33b085649429aec3f11ab21e329adc715269b13dc961531984fa113c09f88e50bd203ec0799318a68b349459a53198ec20cec39a871509ee402421a8079071e0fec150829d13c6276c4f289ab13be16c43e887972305113e2da844ea60b27d45f88c6289fb0dc40a3836a889f113c27e52ff8cc22d4a975d1cb09114b7e7138bc6a5b3350459a5281a5020062227c27d0e0e04fc22791f9263a45f625e80931f471e2417f87ee86cf3dfc5028e2719be2f1c5bc83671665113e19d8571089e10d438a83fb1cba4b0c0b887eb05420a74951447988f2493247dd09126ea2c7c5748aff162a1f4c8be46e581323e8a13ec27d11f60aac83d84fb00ea01dc2bd86e4a5ab04ec2564fb5a472490c89246e5a4da187441586450c96156c7d28fb50d5e007499886e4a4db4c542f451858122024c0479228a2e72dec858c26516713e3623f8b1e94af2b1c58548fb89fa0aae13e870711f60aac338920d10be13dc94b8a57106217a4942819f018a126403c84a726d642c432387cf0d0e2ea474b8b14855723ec13e87150e0e3de42da92b500ea21641559296927733b458d45279dca389c2938c63178e389c93e824d0a1a2bc247dc27d0ebe015438a870709ae1cd47c684f711f6193c97c85e51f660ac449d918524da20549c2917307923dd40a9814f094a12ac08c82db1e3a0a7c848937523764af67348e82a2e742445158aa1162e2ba45908aff15a216c412687d71e46256c4ac8ca5183e3e3c423886310ca1cc43d6846f22e546163af8d93158e32ee5908265162924ee49d8cbb077a4b5265dd18526fd2f868e58ba89277203c416836e91f73e3427b827d0ebe1c1c5f088fb127632ec94285e8927724ec311861d25fd24ee2f4849926d6191c343851b127620549b092df263d2e467168ae6927712649b5864700aa1abc0e181cd25fe0f240a848fb97c23e3427b827d0ebe1c1c39a8b9120aa23ec56392d9161a2b9c49d8b00a50b4c549088efd22c3025c9394cbb8c3a49ba47dcae916422bfc58a88fb16452e4624c851b1722205430e8f0526c2185c40988750b6604f441e4b919722188c97f4b91893217a49b58b9097c33e3427b827d0ebe1c5465d83bd257a452c1b9836b01f20c9c8b0833d132e276c4d5899b004626b42868469073e2f8265dcf8d04fa1c1c9428e5f0e2a48442ad931525d632ec2f4883706e5397e17f84991cbd4a1613e87070e2a3e3427b875f130a4a1477e859b22ee1132975c7072422204c939882b0bd14a162a79185101e20ac40a882d0bd20dac07d936b08a2191c1658fa50f15461674f8f6323093e3613e87150e0e3de42da8f8d00ea4ad42da875f0e2a1c1c1559285260a4ad41558715077a4c541b7528580ea0aac3af928525d64c16409881525254bae155931506e149f65a28ea515d946164cd899713ce26ac8c289e49fd33cbc5a84fc3a68a2d8a797c66116f538261b8836b078603fa155c64b0ab6393a13ec2ab04fa19c42da4d638d0e449213ed33f05564be42bd864f0ec21c54383813f09ae1cd42da87650ce617947d9825f056221c47f48e0908f60c7c13e84051ac62c9c5488ac916f62d243eb8e370b621a5c34c881b13ea3abc40091111e5d358e39a8d519aa2212a13ec27d095e0f140f58fc3012e358c28d86129c13382440d89ef194a4c3c90fcb2716f644f459c4e09a5d60dc46f382cb24fa337c9a68a050f1638243e7921e9fd3206c9b789ef13ea4b8c6528d4b1d52212c9828b1b1fd22c1a987c84b25b22bfc4958b14a60b4d6c209935c9d532dec5b18ea91691496696c935115fd0aae98c87610556216442f925909ee31fc43b5259a56a4c726c3c81b13da327c9878d8724b24c1459685b71655361e2409305162e2c8458d86931b0d12065968b3309022ca2982c45d260a386a98ed1cb24554c663b082ab0e0e3e3427b925aa58b2c945bc913d166d48de1458ed09e67314458044818d2612026d6cb1708ba) (ReplayFast.packedGroup 6 0xfc4323864d0ae640529dac9db012626ac4ef8cc5121324248ba53b38a8a19143278d5087e305a403c82ad07e2024417985450c8a135432785032686206c4f789f5194a2fc42278b7b18c62dfa9d8c765015608dc38f4d6196f62dfc5a48ca913ca24242a58d6116c54eb632790d8a72f193c2988644a6b7472c5c4881d13de2724432938d26321b3c3cb8772a5f305c45f2918707fa19347d981a30ae61a1296fc0ab0e3d0aae50882ab04794b660e592d88edf005c3b752d9834203327b8d2771ee1331600d8d0119894b36211884a9b7b179c6de85eca58b08ec9615255a30e3eca91dc2d51f65362603b8d889e4f19342b984351b0f39742008d5b85fa0ab265ec393065209340d64715988a2aba16fd25510ca43cc16f912d157a2a14523896516f50b7e5608a89149625945bf42ab85aa0ffa13ec6dd0dbe010a12bc01b02de193209fcb3712c22d82055c27d04ae15ec055850082072cdc20e8b108157095c65e827d027e0aac6ad84c9015619dc265864d1b0a22442bd8d6d0ebe007c0b9809505be00840de809717aa1c543838fa3055e0b6c7f681031cee0154415814b17c24bda448c8150c3502ae09f82ab003e095c65e86770996356c3268173012a025c5ea80210e2a1c1c13e857b0c9e135c39a88911e4e3e8c0558d8724693c9e12b857b0e0e1c5409f82ab0042132c65e8bd5003e19dc6ad864d02e6025c04a88911b0a0554264827d0c364b34407862b09fa3c9a448cc7f0eca3e8c18f88909e4f37b439a8fa310ee216c20292c5103627bc4968f271b672c8c5908db3162913f67f684fc9d0f2bc45ae8b5f049a499265ec13f0556132c6ad864d04ae065c13e8cbc8a4f16c459d413f8e2a1c1c13e8d5b04ae15ec32784d70e6a04fc3af8f7900aa4ad4264864d032e05bc03c83e725b235b421c81ed10fe209441888332572479c29386930a81149e91d8b3d165a2b6429385b103c23a1a967d1cb1a8104fe38a870704fa356c12b857b027e2f5433b843910fe21dc18d92b509f20c941f384c90d0219342d2816f003504fe13e8d5b04ae15ec327813f09ae1cd496f807902d2068c358901507fa0d041a1864d254615442a782a725f23c74047876f00324b3c8ba52df84fa095c2bd8d88889f211c3cb844ea5b3065c3425281a6d62192266c24d15dd113e587892b16690d9e11a836e84fb0d9c6ad82570af64a0489a91770ce219cc227827d003e132c266864d02e6025c7d18fb4889f0d9c6ad82570af64a0489a91770ce204fc7da8fb3089e0a845e1528186ce095c3388fb30ce6177c6ad857b0c9e04fc39a87070e2a13d4192827d25a21a049d681710c8205bc9cb851d24724d6c2d2809106360a641a0928107f6090c202923b1096472c50292df25b14e5e40a93af068240729adc6810a3a1694981c88519da45d2746d2c306760b249cb45298d8e34e21b3c3670ec1113e3388fb325a22044371918702e246121b3c2570ce23ecc2ef8d5b0c9e04fc26b87350e0e1c5427a827d089e4b441b393ad02e2277c9d793031d1a14a2968c3e7054219042a792d1230e4d6c1ff53af808e010c30953ad8c9a4b448c3834325454eae165878ea75341ac1ff4d6d90de35b271dc4b3106612b2055c0ab16aa2d845bc9027168d02ae0558e3b1c6e2cf2055cb5316762d2c0558b50a74f2d846768b7897f710e45fd4d5b9ac64e9c6ad8b98a74f095c09f827d0af613e42bd863f202a4be47d992d1230e0d0c78752d186820a74201425784ae132c9688644a74b47d458c4c2f90be2164325855b252e0fbc617539da4fe4e729d1c6a50d4e006a31cc61d0c714ab69568b34a73b2dfc5a48b57273a2dd2968c25709961a1c26682a522493e761fd82f3095d0c6e835831b00f13c4e5bf8b3515c22c3c78992d11f394e8623491b0a73f1e549cec6c90fa61d529cdc46316014e66582822115dd4e5e21a83faa72b1a1c2a0534390e24d0a9c5c42d06370a6418d536b88c62cda7b0c39d07422baa4d8cd2516711506433886326321f849a242a58ab6126417f801a84af095c13e82a513623d84322864725824e4c5fe8efd07e20b5404c92e10e0e150295fcced16b546265bb8ced16bd407638388129ec30a946b149b1854a09f409f8d6325824e4c1a0901c854b09f44d88f6117ca19143238ba726d62ff40b783f105aa153c8c486e3054946262a780910fde1e2c38391849ec326c412b827d027e4e2c7b0843b0872216403c8825106215c48fc8f0f9e3a3c3a7b0c9b1027e09f49c58f61272e41ec7b0c13f04fa4e2c12b844f0e0e126497292b526b615c43218403190e41ac150882b2312067c66149b184fa04fc7a7885f13622f945d3809101260a843f7812e992f0fe43c749b1827e09f47a789b120f64e5a4d8c13f04fa3d3c12b87070932397c95a864307fa0d0c712808f0d5d095e12b827d027e325c9c58f61257e26c48fc864b0122024c1f887ef0f193d867b0813f04fa095c64b938b272a26c442f9397a3f246129cac257093204fc13e8c9726564e2e25e86431eb126c6408864313613d3e1a08f4e9ec3325c12b827d027e1c1c38a84991ec24afe9728571247b4b943218f5909321a1c9ad840305420a9c03c819f0c6648f495f535b86860fb40488eb29ec33d84995c6871f46190c9ad83fc9ec30d041548f6104254b9632583f10f1d))) (q (q (ReplayFast.packedGroup 6 0x64c7934a9fa3962a7c40d89f50c8e19147578191130a1ff418484ad078a18ac98342af8206076c79c91cb089e1cd4157885910be35942528445093e4de442f8647089e1cd46c28db30bce17b4040861f153d36ce22787351eca2a7c322898526c6186c315880d029209ec38f4d65975236ca157c67517aa449411b86870e3e2a7c40686dd0dbe499c9b78c7f063e0b6c1578099012a28e42aa8d64a6df11a46d94f39a3962ea479c41db8206076c02e867702d21edc6d0cda122494d6e57c8e2d16ed4d0e3498b2ca67319ac3348d9ea5031b6c2a88ecb14ce09de32681971fcd040e13b8b790fae040c4654fd784721b6c7eb871ea4bb1c4c3dc8cc6a47b03d41b9503f986a16444eb8e2718c53ce65908ae924ba2c8a13bc2770206113c39a876504724e2436d900f0e3e1e4c7f392371e724e1411c900f0db61c7c40d87b90f2627bc65288471896193c5d4933921a61a1c94092e29e732c9c58b8b19173a4532497cca51bad09de91e81030e6a09dc6f686db103611a443290f7212627bc6528cdf082636943c9892e84ef040c6f682769d2314347488f3884ef1cd40818aff072e20744f78cf316421f5c43186870eca48f436d844f04ee2c6481f871f201e1ee47d98f270fd617b281fc215046e0d5c7d9903e84ef040c59087d70e6a2bfc1cb881d10ca118c58a8457164e27bc652923d04ee36fe3c98dd684ef1cd43b286db089e36fc38f821504ee3b242028871095d48f608187352479419e7938fb320cd48f65f0923ca66b0e5c581532b872e2c1291ed1cb164e2c5c5918aff0f2e48f296cce9f135548de07d8d60925f24bc91b83dea337104c19583de920b1b4c8cd424b84962412968cbeb06ad4a063f5864693c70e84574444f8e2202aa081c1db0e26040c3dc8fe713c6113a88fc40501a5388e22b927893c705a419d843525ce301c200444f83b6040c7f387bb0f7205a43c98735089e2de45c08b470fae278c940906b174e192c3c0854f275226d4239876e93c7193c4238a070b62447a227c1690f261cd44f1844f174e192c3c08e232751113e39a864f103627bc6528847089e0e5c58949e38f262e244f18f6f0d0e2e9a958c6871edf219c43187d72631278e327844f903a27bc652884716f62d243eb8f6e8207040c0ed87651aee113c3e585750afe4e54322444f867610cc166844e8b1310b416683fa8207358c0ed81030f9615d42bf864482071d9408181db00ee10b416982cd0b12278a70aceaf1e2d278e4f18e14a49f27243b84e15a6864ea2539c6cf0fa23a0c4318daf140a281c2dd85bd1c4e3abc5e38c3510ca11c45f74589820610b40ed82cd04f20b4c03987650e221e4c39a858914e6472c70a8b49162648f61cb8f6f8b62460a539c5ed0bce03f41e2814310e212da2c4c7650206076c3c98735119a3dbc5298ac916f62dfc5a48b1323960e5c1949183229a218c62f8a730b1227d40dc8fcd17e22f1a7b7c1db05a6040c3c98765085a1cd470a91cb0c8e36749a14e158c9e35f2081c1db0f261cd49ca8102889f0fec16fc45724cd040e7b791731092040c7b7844f0c9e19142988b89103a27bc66f89c923960b7c9c68e1526313dbe5028cdf2396219499a936a9e4f3ecc32343f18cc22cea0edc0ab03b60fc436d871f1d963c9c5ea88b7087601e42a491f922f93c9e36d82d526024b4445b4e4988722f521f8c1db2396392440883f11ede05c49188bd51b3a461a1f8ce492396076c9188bd50872367440883fd02e21b7c36e936f0d0e0fc2724c1db01561c7c3b2823717aa48c25f9c6871d15278e22b924e8903115c14b42f1849a3a941948bf311a10a5e433923f225a4c3213cc343052d09ce472823b17a9076e05582730db612040ed82f1049209e493b81cf0edd120636d8341097a0aa424085490a9e1e2c11880790fde05a493b8f5885e33b2c79389e283b709cc36d80ab1c9209cc36d81db1c4609e61248fa30aa2190c31e85491eb248f499541db83b609cc36d80ab05e23b2c793827913ca45f45bd82a9046215243eb8ba700f2219422b86b084f302ac13982f113de329436d8ecb1e4e45f413c85490a9e0aa4118878b174e01e43f792770d613c9e1a1817125f22f94326930124ee15242a7807925b2005a13cc0ab1d962744049809122fa26ac3f785490fae1e2c43282a11422115c5d3807904f2193c0d1819d125628844f34ecb8aa213543c489098b423e8a240c4bd0552084c2a7878b06061fba139c2731d96358c19d91cb09020cec4844ecb84e602ac7244d619f6617b24bdc33b02e23c9c5f2427384e6358c40891cb12f612062408f6e92f72044484d1cb07e212066ce92f887e31b7c36e880d04fa024c4d589df008e023c04889db0c362422139d1cb1ac636743b280ab0e6a0fc41a083431b7e1c7c11b827704e612044f192b12765120624086470c9a15cc43880790d62068c14584af26b645ca240c3430682203c340816902de0fe41f78079060e35849da85450036191426a85830a32193c7d992791d9625ec892934318ba06e4231938f271a2a942408fcd16550fc63b280ab07e24ec438f822d25622f944f193b38c8e19140b4854500f14ac67d992b087e31d9434080ab0e6a4ec496f8215045a09dc13983f108060fec183817102d205bc2028079276e4ecc6b053b79d9227421f8c81325f2) (ReplayFast.packedGroup 6 0x2d7a355c6df0d55290611d91fd1d9a1c7a077c44f1fce03bc9c14451811e024c0488bb4841b0cf468a8813041a50621b3c1030ec647fc39a836718ee3c0495f91892472472ca338d3927fd0d9e08183c106ce41ec97080ab0c8a13c43e685e51d990d9e0818c77078248dc5208367230a1b8c19e8f630456492441585e70cde3ecc8a58cc726664c6c969845086cf0abc19f80f306ce3eca520ca410a96147a940c4ad10e947fe8ff905523fe1cd4539d28114662aa459d8b17168a0fc43cb833114e54a068e5928117c24e92940cba91645465e8cb872aa3ff040c754844f25ea479e36d881528d24a0497888130c4247fc2d988909d8f3b1c398408b867a022a077c1030db61d7c02a844f101e20b441592811b66497438f82331d2a153c2a4933d00f20254048940301de059c8f3812301994bd63eb903525e94e0e36d871f1d9608ec1198e950a9e4cf474f8090a67b1fbca1e4ea9a7061f1e23f87d726791a465ba8b5716c616dc3638ac91522294c5a484e70a1a16c41ec8ea918d61a4434a895b12b233ac60f8c1b0df614a416187c6a523005c948547788fe2d045a792572482409c5ad547596e21bdc5ad547398ee4da23f1c0f90786188c3f14c77902a1874a34497192e225ba470c4e718ee0c9c47389af12f2306c47085d898ef139c1b6836b019e085463b420184020112a34d4690c2934e669c8c091379519ea339471a7d2218aa37cb2b16325194628546d803e047aa35c469163151a630889851d39519e3f08b44a8cb1f845a9541b8f82506aa31c39316213a763228e9d0c99518611b82da9017224c405545f9c4e1cc26e0c6611b8151763e182310e3d516e11d871e9997332c42f54599e4a217a2a5c097003e152c0b9864ca763065403c45698ad24ec2a2bcb0b0d8e2c324e0c0c7138219342b98646a8ab299c6c48276a8a70b245e142778aa2299c13b917ea8a308dc807544f90221c241b5543d8db650f43c54fd787723f5a7dbc6cf1f6d51363398fb31fce403c164878aa897153c50a54498a9e29ba228cbcf059611424b5c96b062d511e0c585d6a88b2dbc7f48ed4a44f15249135443863e12b2749d0ed08263a4aa20c6470bda071c939543f8c8e49cc2f6543d91d61c7a9f2cabd27ca2aa2948c0190036269a92ac63f24a925ee6c4897a86ff1cbc1bf88e6976b4a4400d8bb4a8773b2457f42a58dc215441524eed82e23bb413c54398dc61e2c1078812a46f01cc91b436186c235eaa1bc80f06d950d608c8042a8672fc475787db23e60b843fe54318f52367c68c835720de1be42ec50518fb61fc48288b9ea85f1ea46ef542d8ce2217442c84371fda15f42ba9315a62a17b2a15c40f05763bc24b5c96b1221237e40488dea8532eb433b942797a62172a12caff075e2b42a11c2a104f150865ea8851063e12baa0fc2fb04120972a0ec1cd0d5d506e33a8858a8330b54168827e810730ec04154178a92416aa0acbad10bd0c663df89eb06323a9c3c794138b3a1fba9f7c3b908822f5411a831f27de0dac19e825d06020bec257885105b5504626b8702a81f05a46038e18a81b0ee4220867117aa19dc979c23525e539be7378e66a8173b347d954099f66179aa03c3971b6d084e15482128207040c3b05405967244f459354038332066c1b6540195a244f456953ff88fe2d8a05bc0b701c94ff61a08400a7f7115c43653f986521b1c11083931d4a4fde83f89bca7eb0bf41fe53f38656239a4e3c9c7135d41fe6758cf320fe25da9f8c01d01fd4fbe1dc823504fd4fb65ea863d0c7e4fae21c82a107ce2044200434b869633529f4c69316794f9e05280a10d854f96052809f1562143429653e3a0d64ed26f2cde5100a370a9f0c34b0bb1286619b8a189bbf17742ea80e11bbd4f7e219823506760daa9eec8471b4a4d92470c21511c145fe01086e122fd08a6114829f05b54f6e026852ea7b31b842a88a14a7af2c8465f8b32a5f319844f44e0186864be47008016a7ab38642a4878e9c330cec70c8078a7a74c6443253d198621e2a9e7c0dd02654f368c38f26a79705c41a192f9142e100c9e4c6a7054e005a798c6e306823cc29e3c34325f14f167d98ba6a78748dc03c53c1809e09c29dfc33b086a4ed29dec0a10146123a9ddd091163d326e00b8c9aa773161c39553b79fda217a9dac3fd07f605a49cb53b3820e04ca520c6e11481108634b8699173e2f2c333842110954ec62b686faa72f0a8403c4fc593f2224c4f78ca508423f144254845994a33ac3d888451f7d4e3e01f803d0e5d4e265ea8ba6a6df15242c04dd3884a374a500c665140138e639a84d71c7202aa50dc2c914354d8e27487b10df54a3684181df0d85459e2c68ea29e671a4c5784dcf99d632946e745f38b2217cc26285129c8738b457a4c09939232947219397181136ce03b91669b0b0ecc1da8acc855f03cc2f641db9b0a36ca081c44f02060abc3db86db0e3e076c3b2822d046e3a545ea854924b536ce11d8bd5116d361616a87b70db608cc7f685491d29359658c8c511655346e81887fa953f3ccc57f42af83b64a340ed8103089e0abc54f8d1b00ba1f0433b937f25c6064c9bc86469a3708e438f881126fe0ee468d4a9f83b63ce2157d1cb03b6040c22787351e720abc3c9805d0f821f0c33b8d6518fe472c6b2937724ce1a1c22b8a9f0bda)) (q (ReplayFast.packedGroup 6 0x1d546d64d698782491c407883a98eb193c06580ef1ad231d46b7cbd51ada0b4c16b867518fe0f1ca108e15050135a67808cfd9b66472c5f08b19153f2c8c58b8a738f2a1d524e8c46924f1249e7ae8b4a81972a7c0658cfd18ee0f1c1de881501de4aa436d94551482204c6078d89040a08f2065c0cb124e41540658c77124e2a7c1e08a731ad1249e63b91e719f9032e54f892710ea032a493cb571ade2c4a065cc7719fa03bc40a88390c422a7c1c7862d124e1b6ca2a8813181e032c10a8205132e274497c8a50924f3704493946e953f2a7c96990549ea71c647a984d4a5a72a7c8e58beb19fa31dc07792d325c22a7e63b8cfd153e479ea2a8a410b6a479a970ca9f1e9a18840298f1314e729cc953c7410e862bb2789d00704720a24142831d04b92a7e54f9055153e47fc5f092a6953f31dc40a8cfd01de1b6ca2a8813181e08141a280cb8196032450b851b1121249e6e08661261e281450389ff1412282c4be89cd134a224c6998ddb0f0a3c4c34c86cf0fc22a7c9708b15124e2b42970c86518a24fcc2358aa514da16ec5cf896721ce0a446da52d398ee205407792cb90ea20ea95fcba91635378e2e18de2a00f08cc8035249a1ee12228ffcb5128d6317a8dfd1cb18a146f65678ae1237e2b328cecea907362b3a8c4c21506e545161198c0ea24f4ad487cc2ff11d61e3a872c21521c943a636e8718a14f06740e84fa788b22b4a754c391072a2b4a6b7cb39164e101c6b78ae507964b2a6e0cb2116a22ccc5868fa715bd33f67548b7b16a22dbc7f48cfc801f291c5ae923f0b6e37042fc8ddb001d33f65a1828f851e201467e4d69902a0e3c5bd8fe926b24f5c6b48ca50c420f0c6f690a6801b00344b2506585aa01e27eac0c3032603fa7d3c32b00e1345e68b89269ad32c845bd8b3326b22b7c9eb8031224d31d669c9091163e35a463a4ed1887e0684a1b4beb97522c82077c10301de2fac77f8671106217a432385e7032602ac5d6928498d714342d88c6a9d3b2c2c3ca8b0e9a7719d45ea8fed05ae216a5f5c0ef02062fac6b8875f089e1cd469d881528d220c443f8d151e4210145ea82d5201e34e4832909115d22c545918dfd87320bc269dcd710ebe1cd469d8d390fae424458d8ae9162e2c5428686930b620c5487489d3100134ee6b8844f1a2a209422687b72705345643f941b1fd92fae5f580ef020637f440a8d15148251a43278bd5106e20c431080531d3a34ea766cb51161a46745994e9d97aa19d46b68c7f063e0b5ca10827f1c2b12dc93881c104c534560818dfd102a2fac39a8a4128d2193c3108d151a7137f607781030e6a4da40348dcb963e351c5ad4d3b9a7636ce5988b1f16162d3c56e8d6f88ba174269dcd3b16422d445868adf16664d642e84d6581be078461f4d3b8fae35940298d3b162e2c0c6d68ad50ba22ca269dc7d70d8e139c3aa879310b650641218d0d137a31a42ee8a9f01be50021b1cd6d10de3f543c98f0123961d52034cd6f0fae0d8c69d947109ce16c40348c51163535be6b6886f1faa1e4c8e58d3b0d8e1d54a384d3b99da2d2a69cd091164134569dd8c758d8e42446fe8b1915d22c5c94f8ad109ce1ae44048c7497d71d8c5f58c77a5ea4da20a2c3c11ada21bc690940d27de43e45ea8d37028a3b325f5c103078203bc40a8a4128d219d433b8bd50c423fb49794bb58d260f621b1cced165906b66b6886f077a35bc2208d2121f22f548a282d71d9a0d8c1b540ef81de06b4a39810291770c5467c4363818a03fa0d6c0ef16422dec1b18b0d16a2040c7f48e73140a223c4be81ad237a2dba0d6c73503590d8e0778b2117c203bc590846902060d8c22791e724f10d8e0778b7b16a21cd45b79445140a223c4be81ad9686139c45d40ef82064bd463b810306c61d7c07781ad24d1295e5d48afe835b03bc6f6810325ea20541b1875f089e1cd495490911bfa4b7436d87d715d22c5c9b29469072609342d88621177e2b443c98beb03591f1e3af8ac686c7040c1b18c770f8d285605585e68f8f1f1c208cced16c50d8e50a8a0d08220d8a506ca0d273a11fc92b436382061cd41b18a41902a191c32289852571285607792691f1a11fc52b4a0da4fe4e74423847f140e2d0470a8b708d230c0412e41738c9a2854065817308a3025c7d344118206193c07787351b120d8c1b3881528d220dc418862108a21a4450689851122041c2088b2716ae2b9459c8b1325b61742208cded1f1a4c3c502888f1c52104423f8dcb166128363718e9d112228e42d093308d230d9c8bf86e3230a2054a3486210d22153c4c2857323de01e4784922903460c7425b4691902a51a43108e9d0c9a22440cb8f471472114c93884b088a32054a34862100a60d9c8bf881308a2461474a80c90a9726144484451841e0814a1c820b0f1e1674768827e882334ec58543678afe1f321b1d4770d2103be08191ff06ce113c91b8c7701de0d8c1de844c86c70d9c22791ff02060d8c406880f105636cca04436386ce47fc2279237020631dc07791cb0d56114415785e70bda191ca20943f1062188c7a3808f0dba204c1b184b10821114608191ff06ce1aac227923718ee03bc39a875f239641543378fb30476290407985e1107a21d48a58451289e152c38f851f0f2628342988bb51f6e272c4e48e2713aa3c5c93e4bb58912) (ReplayFast.packedGroup 6 0x3e007802316b62d745a592d727fe0d8c59e4cd7896e11d47844023801e4b5c40c9247004635c45b18b4b25da345476b4023801e4b5c6b88b4b1f8620649238023160d24be66b884a828b45046cb40239ae22d8c5ae8a79156228ec0118b5f0d9e1e5c8fa8e83140a281c4ff8e27139a3f445dc927905ce1a6434b88af12aa0ca44738fcd0be63382011cd15028a1b6c5ae87d706820d0c9c18022828b388c9f1400f801e4b5c1de8819248e0cec215836d019e24bc0a28ced264a2dbc5bd8fe90f4e34246e843d98cda215a007d2eb125e4b5c732932507b219842db8ced161a2dbc19487a722de375c4c3899f140a25f400743d9925e4c945bd8b75248a0f645a449bf8a9e192a497d2eb137e4b5c40c92471a2a41ac6b886db19da2dec7f4923f252a49e42448457276a0d0c6e28b4326a638ac3c9892f133d4e0e2a893531fce05a4655864ca6b305a47f353538aa239e47d28788a693258459c533d96de2dd45a091f516e14cce8e593faa66305c477693310c994c26958864ca27f0cec21b913f2846448c0489308a27f2f5447287bd227d4cc62a4843498071f341b38c02a5fb154472f8ecb05fe4bf46715309811e11da4ddc6df0dba277c4f2899b13ce26ac3e88797137502a60548b2884271b6c19d8233042526ee3a191b7137637ea8bec46324f13b5e71193be9c330f0c1514d158db61ee42a482ff1f46397c97e853f0c9a05c48be4be78ebe0f0476b42a3867610d4804836d047603d403c42998f723862139c33b1a2a10dc99882a310a219d433b8bd504e63824804817104f220cc666829926121c82151c43711ca01743e087c302d23864666902905462f9c23b53318db61edc13993218e3e02ac38d52d7a5ae2cb41328b5ca6032f5415083e726024c4632083fe94b31d0452c530fa30e0ab222fc45f061e123a97ac5b1183a2002979c8971b3e013c10e82709f5714347d552f18e324ba63c98bbea5c321fca0d905aa5b33074449848ea51b198c0ee86bc890b26844eb8801061e121434c8697173e4a3460e448593ae268424286c0a5af1a4c7b7448590d612144004e4990b2392442d4e179c2e2c32969c55104ad4ae62a88790a55336241b352999a4a2cb294ac86710c6115c3e78f30a5274ffc5ad528588fe2cc2923c06925d10bd611c9007035b0a2414282f504b901a60348687248e4cda0a2cd711cca05140d65247a42601a2914d1c900d13cae8db8aea94b71cdc52d8f2aa4271a1c682520d91d61e2a4edc017003600644ed4e1387963d0a287c5c10a1e384a8f3c0e10cc6175a450c7ab044630623f2c7e5114146a685991a89d231d147484c6b8b6e31aa55fc0a1157d215e42b8f6898ab10fc62a51d78f7e4faa294c73b0a5146de3a18ea4a33b1b8496b5181877e475a674c49119d135e69068d78a21f402c88751678f5650c22d3d00b0b4d42f688a90bc9ea71b747a94e77a0b639da89fd40f00f138060b88e00a26f028c89b50b9874e42e289dc7372865449e24894209f3b11cc7ce4d878676361a5dec01b24512afe0138bbc90af215c55f4f1b80ee3c6a62ac07318a9438e39c894ca0530cec8c05017868e2f32065c6d301953e7e36d944c9d1b01dc7464f5d8bca4a12790c81525712136195884c9dc335e48144ecd82d24d22751c32b264133a616c8ce89cdf20349094e4d8afe3b8271fc3ad2275385623d919c9b831b7ca2e4db38ce2179a6d6c55d22cd35be1a392989ad302647264d318aba3a8a67ec5e5236d2ed619d8e3e8fb7132c7cf449185b2405a127c0a1014612420edc7b721c505ce34a81d90d79032e3ed824f0e590236059935280d303bc06580691cca2ed440a8cfd1cde076c7b194690c4220d4520864f10aa21440b98d3116322c545688b17163e265c0f084e70b620cfc0464d31819601a473280ef19fa076c5da88151ec639bc520885510a205cc89f8a410c9e2054a3488350c4240d45998b4316de4b6456f84e70b6220440f0808d811a30fa67ec0ef019601a45da88151cca51a463a86211b6633f45908b19162a2b4457f8b170fae1b1c2d881e101be139c3aa8c3f0f26193c322864710be4a542a541738dc2299c2a8917f102619dc0b94cfd819601a47328bb5102a51a43108469206a3b325dac0cb00d2399498880cb00d203bc63a89d116322c6c58b8bb5163d31d636d87b70e32449c38d4a9f880e01aa0edc6db0f6e076c38d409b96ee29cc5a14069813629040658069089b21bc22644fd8aea1f2204dc09b00d2032c4288bd50cea03bc54f823b09f92a7e78091cb17c22c6454f8b1e91f72cd45398b2890832cd423ccb2d0d263a2c599409b81962f5403488510cea21bc0778479013621049ba90911a722c5457f8ae905e30e443a182f0908308dc27ec71b0e421b7427c409b91f60f2c4418be114562a845908b1914d22c7c58d8b1515fe1a4c04d447980d2032c4288bd510de03bc27e8479046e42445908b1515fe2ba459192a715260bc223cc4790e3513f606580691e0221bc67e406981963c8406580ef0cea19dc5ea806910fe017416a8d4308f31c8436e85b480d3032c33a80ef08f201a41e18d311a76210440784fc80d301a47ba8d6f252501a647d83cb107620548e58ba916422c7c39b806888f3032c33a80ef18ea34ec7f68d69035a3fb442d87931e0249ec23c91cb10ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab4835827893cf20540448813067608f438d844f17ad1f2e2bf87ca8087011c021861a935b27044d68045001e20544f386870d4a1a9c4d58bbc93cf26b44e0800f102a26ac50649ad938201140078815190e022436d8d150686279c35286a714fe300c23989ad003620dc7874c03801e270440a80891a2a321c1a189e70d4e011453f83c90b661b6c12b8c29089e20dc30b8f1d130a4e8c7658d09054e300a53fc00f138220540448d15190e0d0c4f386a70d4a011453f845708e6006c7024a7f801e270440a80891a2a321c1a189e70d4e1a94022906b0db6095c6148a7f054e02441ff85510c7e342253fc7ef003629fc7878831095d30a63528c8706760d0c68a86db0112410c4d692b5054e3e8c6848c038d623f9a4f3c00f13ce29024e0c04504ae215c22b8e6524cd095e12b8687138244924f8cb1306522c4c72d8ae49383003c40a80450d4e1a9434389c1135627c45decbbd08e60a9c9e591850dc215445fdcd590f212fce363875493e3003c40a89ab008a0f1c4e08c871f421d7c36d83430c423454029906b035a08dc03c8169135a11cc15383fe935b1a9c35293a31952276c44292f909f21d042d88dc525e1095e0078045138227c404d800f078e29044e08815196e3e843af80890c42014c12b84730936396212bc00f102a02246c493c704ae047c2a5861b0c9a011c0b489ad09921a142bf871884af025c04a816f011e095c1568573275127c60078045138220544d589f1141b003c6718045102a29049548a0d230a4f2c0b8847508e6285c6624a0d935a3b2a4f8c00f102a26ac02289c1190e0d0c5208d1513cf1a140b4864d0a96154402149c1878e21bc6b68431013a3dd45ea9127063e335a42bc86f10ae0272044c6df011126ee9fa8400935b134c26889ac8d730ca435c49ad9e4219324d5c341185121fe12081ac86c7184430a898506c50bc61e1888284fb0f2c4414273a88a2dea038c75f07820bd2022d229001e2054038804510ea09cc310809b04fa0bc419d86ab102626ec958887e92f74a9c57b875b168521fe007897b14810bc61e6883b0e6a0bc45a88b2b16a62bbc6fe8b0485e30bc45998b39165247d459a42f1a3960bc4952887f1a2e46f2178cb7f16262dec6fe8afc84fb4ac40228875001e2054038827301363d0c1e08621148236247cd827d003a4f1c6ad827884fb29043af881504fa152c326816900f215fc2bd87210e3208b436e82f084fb222c13e811f102602540e58f5684e701140388273013523ee3268dd50c8d09ce038804510ea4e54139487fa54a107495d4273801e205441c844f0c22185465a89851b1219340b48171111601e413e8d370afe204c1a08bd681374c94780933d141a472c04d404580e2011478091cb24f63504139460596662c0457593f916690e661c8839915cd09ce47d8b3083db0e446db4045808a07b2082c7c110bd011602286df0dba20441398071001e205431082f1020a19d433b8bd50b6a416c02e887f04f220c41648720820b05c45f291f90d4a18142aa80cd00ea0412191c2370e410bc64ef89ab012602440478bf3198907be06f894683db003c40a8071008a1b7436f8f1d02e24e54308861513821664326404580e249ec007881510260d0c1a0827300e201140f6862102022fec35381ef05e24e8c191805d0cee27c2191c687135a0c8a178c3430682277c5da899b13ce0bc44d54bfb902a290433a8e7710fe20c482192a309f219342648f20935b2f5431f933317f507b60078071008a09cc40a881306820d0c9ca81ec864726b4617885f0a8a416a0f6c8151e3a184430a8c030992133c08d90430c8a193433a86771cee3d940f6887f1066486a022c00f102a204c1a182730ebe316c3108101008a0c8c52086a703de26b402e89f18876468a4d6c71910be13cc82d43238cee2f5402e89f0808b014c3af834306820c9c6078bb5008a279c04889ad046e118c19190b917aa20d486e4c5b8ebe2054409834306823e8441c8f1d0796040460186a703de047c30b84c90e32017442988512345300e3088615099e0d8e445864c80e3003c40a807106763d8c64388131af644fc8c293cb02e24cc450b86a7002e26cc1538279086a10cc2a48c030f1901c603883631086316c37086e3230a4ac47768f9b17c932d630889850c89316e1b180711086003c40a8c5b011220549b0918498b7210c97e92a92562299a306c815196914062be850086c7003c8b9836318b620446b881710c1a285c20093c91dd935c637186e11c150d8e62d881510260d8c1a183411c15316ea148e488c1b215482d854923f10d8e2a88363175a21448c64363854a4fb473c407180e2052e5a88265165501c66b8836310ea003c40a8c8706860d0419386db00e2052c1e6883b0e6a113c3308c5b0c1a2c3262dc66118b618363eb886508c6279c5948ecb0b624ba20a5c815190e0d0c1a086db0c42015441c8f1d089e154426a8ecb1a123f9c0ce816903421934306814a80e335c41b18875001e2054643834306820c9c7098e2316662c340388ade9daf2c0487b8d409c4719841b186db1a2a1f5c62f846313ce2ca42a887410b6234245df86850f2605a450b8fa29ae30d8c0078815190e0d0c1a08d1513ca1544684868502d24c22684c6db1cbe4d6432543639a2a1b6c3db905b2602217a011d31107cd) (q (ReplayFast.packedGroup 6 0x1e42be84f11e3a07b44d58f1883db3c040f691cb124a2fc42a0868722ee140c39593d283db472c7e481ed0b62275c77285410d0e432c8bb411990de187440a84d10c2e184408c811b0d0e0c642a041ed9f862cc40f68b0a9f873f0c3cf4fc996062ca40f6c46303d93f0e74e8795271a07b459a431980e62eb418c80ab1b650c660398bad1f921ab42cd91d70631134603b886f0c3a20544c291351fd2467c6d988511f86437498d83e709a23c7286ed1cb10c62194231868d165d3f0e03b9135233e214430e898510de2054a208319a1ba4c6c78e420da86221bc30e943d233e030478a8fc3041a4724672420da87a467c78a861d018250c44198855264e204411a881500a608347e18a8710de16cc04a825d04fe0c64a20d1cb1f622ea49f6543f8d1a2d9aa1ec75f2847508c8af5439a64e01e2a19ce2b162d457e30e881522bd50c630e881520ba20f4638875f07820304a11915fa2be3392a11c61d284650b604b81cd285334bc8bb54239d36047c2f4801f0cf213ea060c8150bd646ac060801f270f33949c386169fd3188c7f451af8f5246baa10c959193e116a8d1c34323453066283850b1745098660c87fd04ce0aec1308224a83735fc5b6865116ad50665858b650b7219445fa400d883a003288bc491222d3e5ea358f968f9726443e54241850e0a1418f8240a81f204426a540d846a06b2a05c57f0cfd5006a0494010bad50262dc85b716b150066bf865116d9098e04c8095063a0a1c13184aca7ff452c8e98078a7f70ebc19780d106ad3ff691b80fb00ea3ff47f6883506d939c673885faa7f30ef47e74f8581f60f0c3118f8502a52afe4bf8c691a96267c2978abf0d854fd6220886f10b5402619d836d201203ec16b8078a7e71b6c3db93f30b421fbc4c282fea7e71b6c4c2878893331074231892b12ca266450546198b7e18629f7c6db1fce1c7c11d82331d2a15cc03c53ed8ce24fae3468b1ca2ff514c8bf53d78206113c8cf800e9b6306ac0d483869a0707646818db0a61f4c3c5aa53cb87362b8a9e4c23b0e354f065688a8315fd4ef63a28b2893bf006c00b801913bd4eee57583b715a540363d6900ca74b4b9c70453a3872a24ba9cec16f11f54e265ab8ec3169d4d3e19d836ca673135c2ee5263a69e498a8d4d0b3267246a2137c24d04dd2ff60118bfca7071b243a58faea1f7228c6cf888121f604448b143e382be0f8a9acc2c905594d4e11c83bf06d54d26189879b0ff94cf60b4805ca6671e6c18887fca1f722ac5e2811121f54c069808b22a6631d5c3ac8aeca623139c66a530f968e139c5b9458796322c9c5918587194e4802984cb19163e355c58b5301962e2a6c58f4d2d96f648045bb46958d2a34b2881c79925e937469de8c1d179610242454bc1862a4f022c3cb8d164104a633085b713de27b44fb8cdf18d2327c4d28edd1ba22f0485691030d761af42c38128a5bf1edc96f81da833712bc25a906b22960b640cd8452825306a4094875ca273217489c8858a5fb1cfc2c952f1a03620722ccc5990c994bb61418285063e0f3a974cb751a262dea6b7cd6f17122c428f2cb7b161a479459052d7872e0e8c56752d3818a129a95dcb7f1f6e2dea93dc25d050116662cc84cf11f5468611991a0982349ec59041d783ae195a15cc2b9182234c2777d3b71fda3bba958cb7f0d922dd2954c74b16153c6678c885e8a532c5c58f85291635403e11d900e9fb31b6c50642e18b620afc52c86c718ae3f6439582e11b3e142c45552a59156437a287c6d10a1d305e18f8c16a5271b7c118871aa50b017403c885f05aa1c6a7dfc0f906e52fe62ab8bf91f7d49ee586841316f5491e40d8b8d0b2544e6792913882db05b447d5229a232207a8dec74b16e9414e3ca90531035468e1a084a69da7079c7695185a0d60fea8b9c1df091945be19d92c308660b2420049c1883a2702893c62300d144263e88f34a1bb007c01083451af53fa607685ea9727188c8ed80f90786502c31183c3172602ac41f4fd1a0f61e3483d870b0f2131c63118c709f870f049ef40a981522cd27d5cb3315a62cb45948c4d15d53e6e38580aa9f333ff46d94f578ce250b442e8ffd210e17b2054cb3301522cb2787cceb0b624422730c7431f553136286824d073e043c6268e609ddb303c821823d00ee13e2539c6c914e539de5ff91f89cd311dc7114e59812a023c1a18e229c93118c59c4e23a61e100a709c7d31689382e03a8f989c0b026404b84769c0326ec7004dfda6922d8a6eacb3d0dee2d126dbc86f013936761948b0a9ae31f4c5a940238cea416c5ea8677175a0a840114bfd90264e245fe87bf10bd35b66018ae49a6f4b3c69b4d5b8d9e1dca13cc9bb04f20d040484d3788fe2cca68bc80f101a0a9c71a4d159a821c12684c2d70481338e80a864699af2c7c590847f164d316e36d82a11fce1e3a617ca0d0e3215d403c4c29a5262d72541c3291505300e56f847f15b92ef69338a7fa632118c9424a4ba1a62192520d2851665095e12b8e82941b1c7416b871893cf36741fe49c186520e4449749ad812a025c969406987963e82007c00f00d11f2e1818790801f26b46b1800e84af39a4631409b94962a245608bae808b290c5408ab9175d003e4e0800f148236244d68257008a205404d80890f96279c36e804302e24f1c32684730ae6) (ReplayFast.packedGroup 6 0x32944c68939006e0cc45d48f8b0fba4a92020cab70ede005c00d8019008e0acc65483b90082276c0c28997175211a40568de51922010c4ef929113263f5c2278f12830b011c4ed8017003600641598ca9156e1dbc6bb925106a2269a056cba90fc22212023cab70ede43b41cb90ed156e1dbc00d8019002e263449c8037103e27bc4f68ca519e62ecc73f89930652011c8d280ad132e0614216843120d61014654855906a62a0c4248f8f13d21e4c1618d9f05de277c3f2886510c611bc34b88aa85df3ecc2a493c50c961a1c9ae41858036005c00c90ed1cfe011c0568997132651bc0c289df10ca090643186870d2645d466287ef1c690616876804728de006c00b80191cfe2adc05689971326049c02081850ece219443184570d0e1a4c8ba8cc5101e0fec08182ad05924bb2056cab70ede207c4f68bb3065246944f7892d19e6006c00c8017131a00dc5d48edb08d236ac7f08f8b18762e7c46b8901110a06bc896825107ca3ca415b8294808f43b455b876f103e0ca400b8019003627bc67980411a0206148558047078a10141a98355042a033c13f84a10291011e00c801b002e011c4f282ef21560f148768e7f132601040c2834528de2ea44cb83fb07fa3b3443f8bd5055a01e445b8bad048202ac056936e868b3e2422b8329156e1dbc40f89ed17660e141c389ef0036006400b898d006e21946688c3b1ff602ec442872512ed011e8558ab70ede207c4f68bb313de43b400c801b002e011c4c680371a020d1422b886519a2219c61d91750d0e1a643098329070a3fec30f88850e4a004c4f44345956e1dbc40f89ed176627bc4968cf321da006c00c8017131a00dc1949039068a265c7498633175211a46a383550166323a1a2c2ef21560f1400d8019002e01040c283fb068a0ab443fc31f059209fa319c01b0032005c4cb8e931e510d1600c801b002e0bbc85583c521da39fc4c9847b156e01041fd93b5054215642a483450db6040c43f434585422adc3b7801b0032005c1a293c510261a1c3578d5924490d16194881f13da2ecc81c89ef194a3e3c4fb89a5131a24e401b89e925f22954425879308461e2488987cf1eb50bbe00b8019003643b473f8993156e1dbc40f89ed176627bc652847b10220c9c4078bfd068a23ec0b48d5d1f1e40e41778cc50c65357600d8019002e279401189df1ac61bdc603ccc522e9008e011941497fb115c021c80f0036006400b8cd110ce45d4343804291f7203c19380170032006c8768e7f13262adc3b7881f13ee26944f68bb313de329423d8037068a23ec6548f8f20720bbc662864722ea193c3498cd11bb61af4237875c85df42ac4fb89a50032006c00b8047006e340434386af10c6219c6ae82ef25f2489a47dc3ff102223ec6b18023180e217a47dc80f10222ff447d52279bb63c763ae86bc9cff1a346e2cd05110931ce32885b918e52ade55b93028c6745d43498632956f006400d80171cfe003c55b8dc518dd39fe40a8e7e9d4b3a944ef4e7f8c3a3c72006c46307220ca4006499b8d5a4eba1eec81f10361cd41c7801b0032005c02081850742266c14283dd1cfd484e00c801b002e45d49d7921311093a8603982a11d4d38d6407880d08ae38d41508ea100f21524913922a9d43115c03a81691956338a6f2c751103627d400c801b002e1f7c65c8eaf13de32944c68939006e3e2476186650cce2e7c5e587b310920af431343518ea2206c4f68bb313de32946348ceb002e006400d898d127200dc4f492f909ce37946eb884b1d4217741628405101216ec2de80cf031641f46cf821506a22f1487681f306e60e3c1dc88d10e0951c600b801900364be4761546f8fae2212a34d15f0bd5519e2f5857b1e0951765818b290b962b540078b3f28ab16e4328868d17e950f606e85d69c8319442dc84e70baa31a44cf811c9303205472041538c3a0f0c7c280f9287a053c0a9886f1301514e5a68b6d28360a3a7b5c811086a4b0c3f5840113761dfc7b55047901e03ec823544f8af60dc497385e50cfd39f673e881aa75712440d186e10e3e15ec26593ab00f1513627a85ed09221c7a9efc3b927bd511678285eb09ee1a0a633c61d102a467c2f4915f18ce3a6c35386108e5350847304315862a1d042d8804b03c21b0c4d089a31a3a3b947578dff0a5a1ca452c54418d363412a1ec8150c463e145c991c123b615ec341543180e61a0aa16cb311d6a2d92a11c68d16d950264698136a7a7258459753519fc64c9e7e18866a6374c6c595532397522c7298dceb51699432e20083fb038e26ca78ccf1928122d2a85bc46926453f265a484e716e93f0e2318b2e9e771a1c3248fe29e33502479d4e3395b238cc5964e699a822cba697cb390cb22caa053c0a70271319e8af8d2f012e3a6a18cc32906312136426935114ed14468c3851107f92326423884b0ac206047e945a782320c8e30e8815107e0f1c43a905c83db219c23785a6823b1a3471541198c3a205408c827d286221bc0f6832309ea457c08e8f0509a350b474d411d91163c5442a8851046e4a4c38d81db1e3a204408e937f137639a2191c1192862467c78a885106450c6620390b7119107b608c827d102a187463381ec841b26ec23b41ed8c3a508c0604119a8621d7c10691810e6a21bc30e881502323c548cf8f0509ae457c07b80ed020e))) (q (q (ReplayFast.packedGroup 6 0x17aa054c0c70152115c28380ff011621bc250833b086e17bc7ea89bb055e204c8008477012e247c51c91ee8c67139c56a42af902a4002063c0ff0116007c00e8507067610dc15780c70c6622dc3db86db252e16d438c40c781fe031c2838fe3086e0cec045886f01860db44148c870a81031e21b833b055e03fc045801d0a0e20544098c870c66031c061836d106a39ba319c33b086e10046c3807300ee0b3433f88e48bdf03fc045801d067610dc6f4807700e619fc77744bb9f2a2d7a157c08b0a0e0cec21b80f31c960db411d88351e2a17a207fc08b003e0074283886f001e1c945f291f9055e44fc84740a98116007419d8437199a030c7468de88117141c43784a1067610dc25d88e50bde022c054863306da03fc7ea8f25080226ec72e877f001e11dc48f81cb0e5e209c409472f8e5e413a3b7d44116991cbe40a86148c67141c04585ef001e12ec472886f067610dc1e088290c66382403a80731ed6204a386cfe31edd18ce19d843705ae286c11f91cd0802432c1ee8021040e071c03a8f2508ee1e4404c8552811718cc25d88e50f861edc21b85ef0a0e12847ea8d8700421b7c04582331066303a319c437067612ec472850706da3364414870d102517be25d88e50a0e10dc319805d0f8203ec8048cd9106a1c5c2f746338c6612ec472872f0ede23943f687c910ff15f42f347ed975a03ec2f4476f8a0e21bc4f584a1067610dc41a883106d64024029820314361ef415682fb050d1cbe283863309762394437833b086e473420081c70e5e0db480490bf0aea15f4322919f0dca11da397c33b080220d4382c5e70bd215f43f5463389762394283833b086e01dc03982cd0f8640241ee8835105236cc8f888128977141c43784a1067610dc42887251df612ec78a82a121b912ee9d28203059212ec38281a10c660db436e882910251c1625d80ff00f20db46f4857b106643a2283c43710ba1c1428387258ce2003a382c43710b621742bf82b3067600743198f9300f240a40618f1a8c6701cc0d08de88a0f10dc42d885d0afe0acc19d8efb059a3c5403c93a50342080c6f444a1867610dc1e1919306d60db400780f501d60f7416480790942216c2bf885c89430cec21b83c306da03ac1b59193001e03d41ee820309760b2403c886f09423f8c2838095055a2eb42a386e11c79141e19d8175137611dc72e44bb812602440478ab689430cec1e1836d01d603d48c9800f102a18842508093011e266a250c33b10261fb4370811b02ea361a1eec33b086e0f72054c86f0152128459743dda12a4732054c86f07ba19c44728793067612ec59686930a0e3ff45d680a88a0f19c4472886f0ed603ec5d690d4897719c4472833b102a204c385919e894321bc34690d310c50f76598800f16562cbc346837f16510ece4a2910486ff19441a8ce2b187a3c1a159c33b086e216c42e8c3700ba1f0c0cb92e70466361a125c05d0e2648f2120c7a71ebd01065a08795168900de7b38b4e803740345e5401986ae0d4c0c582c50c11005e4428ab70ede010464d82410e0a0ecc3a3882313da2ecc4fa8bf10032006c00b898d127200dc1268463205a0e2c4688807066a34941a288650e5e06dc3f48b9f049621f2120cc5f04821f5c43186870d26301a120c2410032006c00b8351132e1fbc3eb8e3523c1090600d801700322adc3b7804119361d1c12089e5056643b41d6882113ea2fc475243518082005c00d8019048227941598ac721d90bbe1d0824d2055090617780190036005c12089e9156e1dbc0208c9b0e8e206c4f68bb313ea2fc44f78c69127200dc1a88867074209345db838b030a201c5c1837f097619842ea43519a0a0bbc00c801b002e09044f48ab70ede010464d8747103627b45d989f517e224e401b886121120e8412681851c5a201c3688389110202c43308c8285df2adc3b7804119361d1c40d89f517e20bbc0208c9b156e1dbc3a3801b0032005c4c68037049a11bc2388345115d0bbe00d8019002e263401b886510ce30ec3f48699115d090655b876f0082326c3a3881b13da2ecc4fa8bf10036006400b898d127200dc1d0824d068a0904403832906620cd41998e2d21da265c3f4925121560bbc44088af08e2042c1c542ef84822adc3b78041193609343a3881b13ea2fc4403872f0497141c4ed4241956e1dbc0208c9b0e8e206c4fa8bf113da09341a283a104822ecc4f7801b0032005c4c68939006e25dc5db90390da61b44237824b115e0bbc44043459a3e1f9c2c8873085df45d40208c9b156e1dbc3a3881b13da2ecc12683a107120424855861f2425092e81c890521ea22ba120cdc5156e1dbc0208c9b0e8e206c4fa8bf1030b202440287471c5a21845db410f8f6e1b6c80c40ad93da2ecc12683a113ea2fc43a3872d100e0e241c281b50da21cc48448c9f11f23a44087811115962f1487e824a808f31a4868897680870ea44b24041a8de345455b876f0036006400b8047056632a41ee89ef0086265c6bb89a700821a1c34680ad13262194604824113bd010600d8019002e011c02189971aee269c1a38bb50856010455b876f056632a41dc886728e2115c7e781eb144102b600d8019002e011c02189971aee269c55b876f056632a46f289da80872adc3b780170036006402382b319520f744f6804121560e8c7c48bb313de) (ReplayFast.packedGroup 6 0x3074345863482af33cc49e8407049e121c48d8ce7143e31ec4898c47122e326467c848d07be297456d8f7915c20c3c18981df052219440ab868b07ad14d658e8b1915a2463c57f45338a6a14ca800cb670b722d427fecb3f0b722cea7f0caf30b722bba7bccad70b722b6a626c809100a16fc59f8af315b631345b346b996ca2cfc5798b0915b61ae45a64f6b961216e45824f67965e117458e40cd819a023a7add3c116313c6e85a8b0a998b331456f4f1387820db2436cfe310d93c0e5ae869b16cd3bee5738bd916053bbe19d843719b21004061819307b92a6e5818a9b16093b3688589d69d7b13d438f4d158afe124468a4cfba29a33ec678434f869e1762319c63315ad380e3db86db002a4b7c7014ea58e361c8436e85b510bd1be60f0839b0df13a4e22480730f6e22dc00a92e717bb0cf45ee4e91877e48f20ebc6bd03ae1aea73fc85d2816216a46cc44911b123d63498b068fb71f6c47a4e5b8d12409a725c0210dbe451271ec1cf0d5d37ae3af8dea9c6b0cf4708c33f011d380ea27885e80170acc3db8e67186e002c0d193ee9bbf1f0c9e44d5d9faa0db25ecc75b17b131b63469124983721bc65b4bf596a2003c7a88b4c97e720544914bdd86760cfc74a84cb011d252e0cc8905896212dc17b832091eb1b6c3db8c3710b2068c03c82d527563de246fc6db0f1e43e4508905b018e22da3edc7bd10b22ffc2bd810e8df341846b2427984f226ec107866d8686023a2fec6db0e321c6c87c8a110fb616743c545f98db626ac6439043068613d4047435b9b2227bc6798c6901be0ebc3a587ab06b633542fe880912090d6e06f83af1a321be49fd835b031e46e22c2c7370fb24ee43fd401b927e28147088e030035137e43e84df1795157619d84008a771e2c2ce878e8a131e2c3c885750aa513b62bd85ea829f188c1e180f9029d0e460078fe284c31cdc45087ab04c105ce5a48b4108fe2d0a063c00f0cfa022c33681731c6a003c336864f018e0e44993800f0c9e19f4045866d1c6a031c1c885b908c2365c6928ad288c331a44cf8e2b28b90e463468adb16ce1a345978a7d156a28fc34c86970fae2cfc06f83a703c216c46b28741187e26844d184e312fa245c7578d9711be4bd2063ce35018e2054007866d0c9e097c1e5862111063e8439a8f6f13ca1a3451f8ab514fa2cbc59f8b670fae16c427386c70eaa1eac3d48485157e223c7138ddf183607cc686437f96860d445b740c7801e19f4336808b018e05ce5848eb51601031e063800f1fc62ee206bc40107f6071c23b40c7801e19b498d800f0cda3f8c993800f0c9e19b47f180c7133e3ad45ee40c7801e3f8c336929912ea0ca4007864f0cda031c33e8f191fc6214406b8b3512ee18d436285310f121f3c78840d787aa003c3278f191fc60e4463491e721fe37d46608975065225dc8aa86350982157406b89a11c52262447a85070bf2057427685090a75035e0b986bb02ba161429d40c79c6a2fcc336800f0cfa193c06b860d018e2cfc75a8b28818f031c1bf84e718da482a1bfcb5b204e2dba063c75f018e0dfc98c8d5c86ff3a2c5b48eb51669035e71a8bf30cda003c33e808b0c9e035c4a58a65144e2a745868b0916022c0c6c38e1503c216c43a0837f1342268c4d494191dee389c75788930ebe031c8798b0f0ff6499463187930a16216c202848d08c20e049e791029297037c754894b0b722cbc59f8b6703c235942d88741134230fc77b89171c4e139c09c8a832832148c2028c3718c62da24a5cd9718d2267c5fa8bdc81af2b3c56d8ad50b7238ac4d089a512fa035c7838add0ebe3b8246ccf2510b513b64ba897722aa13040ae88d9129622044a484ec9c6b003c336931a9c133cb435d4bf3801e2fcc6f2c68d1699035e56f8ae10652035a6c3cacf16022c0c6b2c5b11d792fce007867d0cda022c327868d1fc62c2434c8697165e0e441948fc3167e2cbc53e8ab5147e16c45f983cb15b6037c0f090b91d7a30fc20d89a909c64b625f9cb3f165e205441e8f430c4250b456d84e71ac919b6007867d119a0f1c2188f6910de1e4c2bf866d08ae35746c387d710ce3f8c40a8b3f1e862fcc4f24dc594b22cfa6c3c68d001e19f44378f690afe10c4667866c9abb32445b343d9a0d621bc1ec4d438ce6003a68ac3fd0b12065c03c4d01886236dc7b4886f10ae1ef433640f181e2023a662c00f16a22d9c037864f1b6e4872654c43107f532761948e5a99371a649524a6794ce2f940474c8f931225f478c94012695301e5a68527109d07aea0181ea97fb0aa49fe47e98fd211ac4324bb5a2863d7a5c1c71b0e3208ec27b807895971f4c5704a398b461ab2510c2d7047d27ae5a689e9a0be2c624f2c68d16c9277e8908a4293b7203c1b549a788ea0fea4cdc475002d265e03a8073087e03d490a87cc9327073c781409190de3272047c08f012126365c3881a81270ee47e7914b287102460498091002d25960b1864a927341ac23a84b2920b063c8b348fb96aa19645b548d1858e0c82442cb330e8e2baa0f6c68d1f1207b22facbb31d1217d476d47ed803e46aa3e4c57b03461a0a397c751103517be7d993148a0f00ec01e879c8943203c41e40c78db61edc42c87190af6350a054c3bd18f1022e21b833b0a0e022c00e801f018e02a4079836d1bd220d403b82af89f6)) (q (ReplayFast.packedGroup 6 0x3c72319c623107917f63e78c6e8a6b10fc25640fd907e03fc41e88751f4214d48e5800f089e179c7d982b10bd6033c3278a870e6a03fc07e8b7f15f240c45878393065224bc4328bbf084a11c423787ad195e026a07ed1cb019e003c7d9864f089e1cd407f86330d9e17f410a8a1105aa0b3c11892eb224a2194343845701de4f1c1ff8e3b01fa023c320813b07f6503c6728503160e308457846338e6a2dec8178797177d17f68e5844f0e6a003c07f85fd1c4e275c975912510ca1a1c22b80ef278e10b404480fd011e1b7438f82d31c7604ec67292391e2e2cf22fed1cb001e318c28191250d0e1a4c8bb8e868a6b003c41f844f0bce3ecc07f883d10ea08ec693937901dd148e1e08b930c4603e48ed880f253648ec1b74479801e03fc3e285230e6a02ac07f927f08f24bac614919f0c9e211c5038eaf24fe472c3cf8172889b3a2c2268c6288f303fc93f84788a4703fc00783231f69129e53f886688f32dd407f922f248a03fc5bd8737253a2dfc2e5862d0d0e40fc8bb850313fa34fc4de8e271392275c95d87fb0b620ae2226c6870a0645da1b4c87b0e050d0e8798489160d05b60b6864d254646aa168c621023628d20b6c01f012e05b20e0c4b7095e0704784420b967a2d6c9cf8b5e81ff003c105867101fe3bfc8cf844c850b067c16a83690895082e1a180ff1dfe21bc3388f5d24221dac7828623106220d4413805308f213dc1058fed032a112c16a82d10512148a105c671242213d40298f5d10be1c2c02e87171026059c1b984a704160a14291d1bf25ed11e633880ff20f6191477f886f27290d0e07f8eff10de19c459a83431eba3c1423c434381fe3bfc4378b350ce2467c23c40ff8a4603fc33885fd0c3a188c4138535239e41c404086e512d21abc70e834301fa421c319807307fe022415643438ce200741a1463381fa421ca2c45358ce214d22fec6710bce14d690881690a6a41ec98e453589ee0174831434382e20d0c5f289690dca1abc70e8e228a471c940078f9910ba188c82d8e771ead146e20089bb0559142e82c8f150f864642205cb010652102a27fc26516cd0c06180825a891f47d45b44487a122117e6838b1c88172bac4638b348813379443143d78fbe0afa1afcd970baa18cc56e431994822ce2107cadb16ce2d3459f8b09197a2bca08fc329023d055e54d8b0a823f25dc47389bd12f238b45c88acd231e2bca087cae126aa2b7a064c071102a1b6c3db81570192003c08f87db106206dc3db86db130a043c8ae8788836f184430b81cd1f521ab42cd8788823f055c40a800b10624fcc64386110c2e0cfc8b240c98f6e205430e8c870192467c0608a8701164fba064c6db09ea457c0648e25041e047c3c7878b012a504a0abc7b700e220540ed8157036e187441f8c8706be081496991a30ed617f20dbc6db0f6e1c640ed8c75256a022c80941578db61edc38c81db09ea13cc2658c750116237a038c1190ebe09f40ab86dd00a606dc03887b703b61c6427984cb11bd06de08c81b705f72fd45a941b7823220543af827d1836003c0ab86dd00a601c410084b9081606dc4048f790b723dac7fe8a3f14fa2ad459780df0b621d043e881e1074e0bec32f86630632233c48c89a3142638c43608107042a1a1c842871c86331f443a085b90d9e3abc5f889cd1a8a4d245e3850b1b3e13fc83781fb1b690bee0f085b11aca30fc4d089a31dee35142918138836f1d7c13e8119102a306c00781570dba014c038840b040206dc18c82fb091e2b6a17dd18f05f62cba18cd0f316122c0c32885b10e82361c2ea89a309ae3abc5e842fb83c2463c06f83a7167e17643e885b10e82135c38c87930ff6275c77b8e270272148c63141b798d2267c4c188d312fe3abc3af827d0232205460d800f02ae1b7402980710816080417d8a3f14fa2ad45978adb167e2c243e88a1303c216c43a08d6514b21b043cc8d450cc616440db8c1c85f7205460d875f04fa014c038845e84032ccc56f8b6716a240045a1830f0ca210220abc2fb02ae1d7c08c88150db6076c100936118e90bee0ab875f02320c6434888151836055c08c800f04ba023c04c809505f6146c3568f21242e4dfa0abc3d702ae023a204cc3d1ac90f5e08c875f06331b7c8f141578ebe09f440a8c1b0a66056420484871bda046400780af00a631d42058157042a303c14186c5061214d418c8f6b161a43cc5818a591d5e237218cc3191ef22b447d384071016122a18cc1e101be0f5c18c8b1c8a6b2b4c5808b2f07af463c2dc914082b338547548b0082af37b40ab8ad3160231cc59741579bda1a3c49f81591226246c63d853508b2498c0ab86cf1ed6239a0accded07ae38c40ac468f92fa245c29a83d708b217440acc159160514ce3af827d00a601c2243c119102a306c230c00f2635102608c800f102a306c3af827d08121b6c98d8119001e022c205848708c2123e08c800f0b72341c187448781160464007845f08c32d9c7e1912c88bf1944346846088172cd45708b6928aa2c3a204c119102a1d7c9b091e3011d0c3e56f8b6720462c320accded1c622bfc22c85b103c22c24328830f0d861a3c085815913510f5e5678a9f15a10c3e2d88ded188207847188f6b153a299457f8b09161e194436186f91342267c4d48409081625f44ba88930baa123c22f84e30a66) (ReplayFast.packedGroup 6 0x3f0a355cf111659148686d8a4b1dae2aec08388670d0e219467286aa873325ec29090db14960e6443290f70fae0ca45428abd148e2bdc3fa89988a4329fc72493191f861f5c2318b2b15d62ca46978c25049a2efc502852128bd29fe724939b26321f5c7e18463165629b45178aeb146a34bc612874308de0ca4126839310c636bc5df8a050da61b4419c897d1c5221f42ed80b10f3928d659785b91655285e5ae874315e1284e5bd8b6d16c6396c5a44a0b8f3e37ec594497f96f62db457e8b490e522b9248dd1eb02411f8e0d292210291116622c90ea8cb32a4c569839f15d5164e74f8d7b011d04ae2c986db025607645f9870c8b271b6c095833b0f7210d43db81d91fce1e4c9fc83bd06da033ca0d8923102a3f8c6478a050533211c810412b83b23f9c3dc812b01f6164c1de914b06e61c5c543861d0531164e0958fe70f6e42dc43a92790c3a41743888a868257164c3db81d90f2604ac85b87e30ebe19623f1c8751bd61f8c41d412b8f6e4e143dc914b077a246c19385930f6e07643c9812b0e6a1d7c3898373019e506c4238a0512fe260e57b89f11a0925fe713897d28364cec6f285d7100a25fa095d14b077a20fca0d8847140a0a6499d85330c42260c4bd80cf06e608544d489f1025650fa4f8c68d15e504ae126812a93531a3456d412b9c5234741cf826d02560e2248dc5930f6e07643dc87930db62f9c3f1925d1236452c1b680cf270a260ea0d8847140a389c4be933b1bca25ec2eb88051fc225fe80087d71c59247e5b18b7b28822db248dcbe725961f8e1de90b70cb3487c3f187f523fe196481a8b1c8feb48745a847e3908e219450590d311261f5c5908a2315ed1aae3eb8f028b27076440a82999fc64cea13bc7d726f907663dd8fe700d60a6413b800f1a8648dc07d81d90e2e17a4407882f06dd09de03587e3267e040c2c9829900d61eec7f38793248e27bc6528849108e101432790471c964cec343827702ce191a2c9c29900d61eec36d8e9f0d56023c9b3827683b31b6c0ec85928fc71edc03593848b27204c3558e108ac719846cb440f92fa245c2ee90e519390c2e40d875726690a663db806b1fce1ee43c9830b0ac605ec3c982990b26103c58987e315fd103e5c689f719ce27d475789ef194a1cfc9ee8a91164e2d5c3eb911102621fec572832b075e0004096840f0cad164e56f8b0d075e479214cc79305322d445bd8f2f1822164c73e42998fea1cfc40c88710f260a6462f845712360e3c1e28a5525b90a6692c82991091246e3c981e9033612c41848405238d1fd639f881910e21e4c3eb9269103627d475787fd280a219418483c508ae066a2b1d3850ac62c8457f87d70e7e1fd456894251b22460c43189ef0d663ada3fac1530c3e24ea2b1c563161a1f8e5328a27153a18265c68d0513de1a5c65291111935158e6d28a0519be491a185c06b1fce0c2c2b181530c46187c9d3430b861601ac2b1c00f267d0c2e03587bb1f664cfc6338c768533369c50242499f0644520f9ca370ac633020b3c167011d07662a884f50bdd01ae03581d9001d01ae14c86870f2601ac0ec81f316aa375c3308a09134a3fda0f9c2990d0e219c7f382490f6e21c403581690f26115c0f9840507fe1e04325864f1dc60e3c46f8b8883e71b6c3dc8fe70f76092414c86870f6e21c403581d903e61e4c4248a051412337c4d288630cc2206c3fa86ba83e705a43c98b0503e6219c22b830b1092281466f88630f9e1e4415384571b222b5c3048b2b07522762304d06b119a07a419084b2861705a4202841d07fe2cac15388cd0c960c840ce84b283e715443c0866d199e100a0ecc2991fce05a43dd81d880d709243db82991fce05a43dd8b8100d62d5c0eccfb30c9625a42a887810cda100c200916d190e073c66186030d5d01ae5648a911626294c343817b00d60e5c40f89ef13da27dc4fc8cf31766269444991e903b2193c32f81f308c6106474b8c3b2106340c5cf41f39592294c1ea817b167207cc160860883e72c4c1cb832913e20d5c06787e283b30ca435e86bb1b6216a432b8419058232743ae406b8d0e2b245488a5302f60ca41cb806b025a207c59c8ae513de27b44fb8cf3176626941aa91e9019e1f8c32786bd0d7636c42d4875c80d70ea440f89f9112627b45d989ef19e6118c194806b23d2428c61d848d061607cc0ec90ba85333f9c0b4829917fa068c32342999fce05a4644866d0f761edc533891b011e12440d08e0084933f9c0b487bb05321e043268fe702d21ee421a833b1376247c00b8a17049226fc6438ed1077a205a14cc6db05324f52124c6db04921ee470293be9237299c2a7864d032e05c403c853f011d24662db8c448cdb0d0433643dd83423c5433880f305920f72484c4411a42216c0d08d3b05ae2eb42bf8e4d0cfd173640288470b9a1bea46fc57f096212bc0ce82d300f121ae2378f8b10d504a68f481288fc707a48d3433f8d363dba0a9c0f70ce617a20a7c68d1edd049607c83c30c4601547c28e57029e06fc46f8153024a1f8c19f84f7233241941b7415382a6260246fc14f0786188c72b81bf1fd2470409248cfa0f629ec630878890f71a0c2b9857f0f1224240db480b86521b1c1c9873d1c8d1c9637c843917a63c5442c46f990ba19ec7c9468f8d2625e4634897d188a267c76e86a323d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2aaa1cccbdf1156120c8ab42578c3a03020d6c74104ad05665808329035a2cdc36f86dd0d8a179c2f58a87019e03b49a080c302b20e641e787210ebe39bc7d543cf90221e4c248857f00ba01e459c82cd080221321ccc80d035a2cdc36e86df0bd603b40ac80c30bce193c5438b010db6204410a8709107e0f3411b8f1516721154528851b020106b659993bd1032330436f86dd198606b42f593411cdd06b640c8cc117122c0459986df0dba1c3c3838b291cde041ca1a8ad3079e014c67781ad13da0e645754cc1902211245f98cbb0bd617a41c7870f19820dc2661cb2d0db62cd45998b8916521434982882099770b9411d8cc30bd60db427a8e3485cb0dbc65d837285771fec40182bb05ca2f22046c0e500120232660cb3716722ccc202864f16521d140ad4cbb9022513471a44498892111e78a844719751126660805d01f611242f6871709ea2a6a660ccf91982332c5f9c6df17e533e62f68cc189ee4eda65dc67b1e2a017411d8cbb06e232f64088ebd1c6932ee78a823b0cf601742f2871f1b822fca657c8770a152ec63d58bb099331954966410d80ee1f0408640bf817e2dfa157ce9b28da0aba647c33b102a321a511d2672632118c9c692bd1e5500c60188a2299132cc41328b6e98f7067c1ff4c77859a0ffa019cb2d00662bc23edc00b0fb531ce56d80df1699319e333815a988b15ec8f8446788ce42a2620c37b12ed30fe0b78baa987b1a9c3528016814f037c0534c25a1220402610cc21038a0072610d373038a007a3f3cd9f235e088c38143839a3e1f9c1c14c1d95fe04045928ded20f130466528dd2981f206c6538dd2980f0e5c194903897f70ca41cb84251b9a056a021c46300852f7e34f9202976b1bc4895493b9ec6023a441c623241d117e5ef88071c590406590845f19762c84080861d127504065da8883077a2c8449d8bf502022c74346933a91072c845fd8ae915fe099458a888315a20e4c3a1824d162e24ec2e9c5b10c3a030426b915f1e46041c2e989589107220c5da4bfb97f60f1c65d4bfb976a1d7c9358bf58c3a3d325f9c6dd011d1a2632a86891cea116a5f2c6f9222e399a5e8c4d701812ed65908f8d0fae2c9c5da8b1d01e64dea5dacd071641220e590888308bf003c22f488387922c84311893b0fae220c0808c6f1639040640a80fd01de4f5c08086db0c7a43e49904baf8c4620fa291c523001d1c9e40387270711252610d8a1312912e46338925a953f165454f4abb8b621e7c4018c35153f0b9445543138e9a139c3d58313113e27543134a9b9c6a0dc206ec66b01ba320a422c84521c62eba20cc7ab0832088c8bc8bb095271f7c232c46510c929fe34c80350d79138634c84e094b70cbc06c835694272014404907e89bf425c37e86fb0436137a501cfe7170524c66d289312335266688680ec931b3edc3178846814f029c2eb42e18e720b82041d09f01050986031826093071a4c99b45858d8e16124bfc6c714b5247e40c898c91431d2c829482982d63962412c73711411fd676c866c87b30f646db47e38e6e25320bace790cd903ce73280fe811f03cc047416582ca023a0b5c16b011d03a6074808e81db03b404740eb81d6023a0b8c171011d0316062808e8187030c04740af815e023a00fc01f02e905e600f81788243007c090401d803a05d218ac3b106291dbe3db81d9207514d61dc853487330ca41268d22825707643db87930732040409546ab9a821aac597430f96a21dbc5a5412ba8360c3c5098b56820307643db903b0f6e07641cc802f02561e4ca0d875f04fa211c5028a07141225f475789a5180e04043128c3301be1fd2312cb67167e1f5c8fd44878cda321a1ccc02f0ebe169c0ec87b70f26247c187cfe3053219547af8a09134a1aec2d88d0516850a665b381e599da2d620c8cb09158e2c72080cad5135238aa017c02f0f6e436c3db802f03b204ac3c990910202219c0ec8fe71fc6205430e8a870e2217e49f54101a836260c432884721ee2814714886706520e4c5ef943e805f0e643db81d902561eec7f387b90f261b6c22b802f0fc60c3c33e848720d63d3c41290431dda4ad400f84c90202064431284ad034a20d4414888b0c2e321c7f183f917f50646192941b0f26074c0c881e527520a9c3bd8ab70b4a1a1c88e82988c4b1eec3dc86db20d63d3c25990430642189417992b50f210c3e3f1802f08ae0e6409581d90f763f9c3dc87b70db61c44243906b0f26506c4128e3b032207941fe93a90cda0a9c3c08ab7281e146478c8fe312fe211c4318a050fae25f41878b50904b506c190862505e6026404a83fb0f221ab42d985310a963c647f1882512ff25fc5b14825976a40923f1c457073204ac0ec87bb1fce1ee40f487e3104a121e2438d38904b0f2483584ad120a0c84179882510620ffc3f5921a8fc70e641e48fe703d2015401784570f6e076409587bb0f72220c33e8fe3267641ac3f184ad1eca0c8417993a8805f1edc0ec812b1fce05ec3c9897b005e4e145018a071d5e4cec0dc886113e211a46248a2b14d242f2017c7b90732115c0ec87b70f261b6c8358f4f005e40ea3fad0f718dd00be4bd802f0a432d0c6838b3e805f00bc327865516ce33b45ac881526c21874409910d1c4900be2d88847177e2824430802e87331edc3c981d902560e6429093191a0e) (ReplayFast.packedGroup 6 0x28c05280a1024a2a54394839f1562205430e80a9154a0c541d8864f13ba250478288010b9e03eca0a91ca81432a744268a9507560282426caa900f601f402c807f00ae016c5578743109a2ac4a1093e4909b01ec03e805900fe015c02d8aaf0dde2b24747884e81432aa403d807d00b201fc02b805b155e1d0c04f80a1152a1ca4558861d018221348af8963020e5022053c09f01422ab42dc8651014d23b603d807d00b201fc02b805b155e1f5c3a1911513ae389c71746ef8dde22fe558807b00fa016403f805700b633b4557484f84ca2a92377c6ef1dca01ec03e805900fe015c02d8aaf0e86027c05287d7222a27744d28aa910c6213c2968687156a140c8bb800e8ddf01ec03e805900fe015c02d8aaf0e86028c05286ee909b45645e893e4849f107412746ef93ae28c2318c81b0ca216e46c145cf880a11041278aa488db402c9f38693109a2ac2235c1db1bbe1edc38c90f90ae24ad478a93b687c70b8c18b43e18db64f22191c22926e249ea0fece350125060e1dc8d26817b1c9477f408d8aa219b2042cc191a2101b6191806d125a33cc6528413065636944258f7f215e15b404285cb017a18b432e81831de20d640148887114e22fc483808d075e3f720c1c0bd125a32942098f7f215e212c6d2856d00da197401588a7120e0f8431888ef065625dc80b86ee817b0d1c5e680bd03fa32946d287a70826212c8578f7f125a060a161c6db264102f61ea8347108632941918da50f261e9c209884b010a172c2b690af1efe01b44968cf30656293c5b591ad16e61b6c081871b042a3bc41ac818d110e229c45f890718450216652806d06460b0c5278b55235223fc66e8dd311da104c4258da5125a33cc1959017017a02141ac42c391da32946d287a7215e104c7bf884b125a07f480b8183817a060c75183e103ea293448140bd805632946d287a70826212c2b690af1efe01b4496832b110e229c16188db11de241c4bb822707c202f40fa935e83fb3294209884b1b4a15b48578f7f00da24b4679832b1de20d641d78029031a221c45388db117e241c04680858b9e03644bb808508d611b40fe83e2810b466c67f808503f923b665284130646212c6d2856d215e3dfc036892d19e60cac3168d6b0cba23ec51b8a75110e229c45188bf120e405c4768ef106b20ebc04648ed994a104c425865d1b4a15b4036892d065623b470e43e188260cac1f08ea305ce454270ec2c312ed2e8e5468a4f1745313e26485a491db18c483481f51d4513be2d884ee85870b0c47686ee95830f1c7d04323994a4ca41914085810a057a191cca50826210c425864f1b4a1e4c5608cf306560f546278e15158e1d7c19182991c4a17b427b84f517c21b6c6e6871b1f4a1b949064e15a06a2dba611c39501192b060078ca515812b4e5698ada9583210ca0d8e728f8f20fc2f4838f1ed901b670e80cf00da2ab470a8ac519e632942098da510963dfc3c987a70c9e2b0455c86db1c76308c10a87c70e3538ee1ca8a950c4617a270ec06d155a3854562807f00fa01ec02d805700b233cc652841306560d541ac838f042a0e4c1ca8a99152a188c557847f157236943af8fa10f26203438d4e1599e6104c1958e15019e4cb270ac05b00ae01f403f805900f63874022806d155a33cc65284131b4a212c32785ed09ae0e5c611881f0dea385270ec81900da2ab403f807d00f6016c02b805919e63294209832b07aa387455a8da510961e4c32781031c4a17b426b8397103e2aa44fa8d4b22b21d145574e25819e0d6410a93210e421b6c7ae4e1d994a104c6274e1593ea352c8ac406d994a01b2377c6ef229d12fe25f90a49c231c0c37e84e522f2319409c82bd1b3d38067d99255230e222c6724dfb9af6023a6f8c40d02b537960b884008d174b04847864a86930d2477445a98b521a2c35d4dcd8db636c49904dc19036314c40148a181f601723eac5a90faa22826d7c7b7186e005442c93ab0b69364e634942f113d2f06a138858976308843ac83ad17822ec415e8c6525e52f0645388a3126e226c5e0842892cb15243de867525c923ae0d1819f12ca15440664139830e062c09c47eb81da17aa3b5c0210dc61672142c67110bd081616a819f00f1031636d93211b5e031443a86710ed60a1442f40c58db64c8487c917f1b5e031440a85491dfe08147d985e911d61fac7934205820208dc11d8ac71b2503164098205018a1dac2f58875015620e26d7c61d0db64c8487c917f020215244758db1158e3b5c11d82331b5d36c611682371b5f01e40b38f2691d71b6c99090f90a9e1b944758eb29b4f05c432594170a35361e8018f030d3611fc5b64d4593ca1a34a118d4388fe2d9a69fc66d102534ee27a84869a5f135c00a4cbb81f232ea691c13d22bd0abe30e881522ee185c0e682ae9a43202c4de4d1f9ee21fba68ec0ed0bd116763c5878f0b3a154a51acb33146a102a681ca171d0d0ec61d8804b0eb607842d88ce71872269409c8f231aca033c6f84cf9811e0db2677c3c9175d311630e8f05188a17aa51eca3d12f1332e3ad83110f5e189a661c68d0a8133063e98b6897d33c9473f4b898b7e0e5419491ec83833c5424882d303810a36327828c8e0f1c1c2f54ad388262a0a528cba90201213630e800f1afd146e28d89bb0c8e192c2cd80168a3705bc5f443cf8fa6)) (q (ReplayFast.packedGroup 6 0x1d045a2420582ce027c05e8815101e2034990823b05920b54102871923963634937420582ce02f44069321046e0b54164823b102a203c102840102022b1c7314205801e02f427a8167101a4c8411b8231047605c46124167813e02f4007880d1f66141c10293210932484427b84f500f2059c0b4822d1849081605e809f0a0e20540078fb301fe1e4c102921109ee1c1403c8827105e05a42998efd22b514ce080846902aa205493888ad1bfa46c48204205817a027c2838815001e3ecc407880d0bda179c413882b105e188c38e907101021a1c372864b12d2005c2ba8555039e070c10280211c4612c43c24507801e3ecc28385330c9648442ba93c28a6720540078fb3101a1c14415882f200e14cc91b85ed185e030c8ad8fbb0c8914ce40784f70e2e331a283c00f101a4c841198499089e484427a81671705126640691530e31027e05e8815001e203c40681d9058614cc7d982a50932456c2a480790a0e03ec119809f02ce50747934507902a003c05e81d9101a14cc7d9849922b6152415282c30a0e01e411e8c25278a05a471e8f588a6702f40ec82c3101e08dc11d82c904620b545e18de5184914ae7448100817b02f440a8c2925d602f440a8c290a56258418c85331a8e335a299c815001e203429980770a923a645d38e5f22b63e942cf857d181a17b45d280c28a672054407880d27c611cc23a80172892153c9a3452b8d26003c407866f1a8e04047b78ccf27c502f6007880d01fe19c405e88271b6641ec72f864b0f7e1c12283c80f1b9a08dc116941d0c8601e407880cc88db023c7ae880f101a035c94191c2874b10ac4d3439f86622c921bec76310750bce637932283df38d40f7414d83ce046c0a640bb9842185a05cc057007224b41988ba91d1211a476d91d5207216547fd8087017602e448389771e520f9415b9100849f081c07586dd047d07be075836c83770bcc46841ad88564d3a0b0c441282a22dc62a4125807247a476e9226814f008474a403f87be0f940c081ae807b1d5c3cf403b8cc20a3a01cca85007e04946768a7902c2029c01f873520ba29d440a803d007200ec41d883914e20e3c310874914ba29846f58a65065207ba01fc03d007e06b43638a8103763bca0d6c24f271e06ec54089c51252270c61c81ad14e233b453c8161014e00e401f837c849f4e3c0dd8a81138630e46768a7902c2029c01c803f14ca093c1e08a7106fb32842958a74849f29949c789c514c2029c6768a7902c2260452e892911fa00f401c803b073e0df20ddc9c5125223f46768a7902c22054053803d007200ec0dd8a651bd62984127837d84da08541c4838b066204047a5846314d9093e0538ced14f205844c08a5d102a37ac1cf8a60837727144948ced14f2058440a80a70a0e0e3c1c98f4314c106b61c7850682c32a340dd81ac814f058454680a71b5206b20ddcbf113ea06ea053c161014d06b601e803f035906ee8a68a70835b1cfc779416199da29e401e8039007e058454081ad08fe1cdc6868a91138627144378c3911fa29b490c8a61023229d46ab8a70835b29940b08a8108fe093a0b0c1bb02c233b453c8815007e0df4548909102021f5c43186870d1a29f4007861d0c2232d453889850c9e19cc7d981ad18b62a221bec1bb14ca0584530803d007200fc4378a6d0fae1d0c1d28731180237fa0ddc1bb049f2a44437808b14da44f453441bb99da29e440a8d0714fa003c5c9861d14ba06ec9eb8833089e3ecc80780fc837733b453c8815007a00ec01f8bf5071e0ef45368463071624947148bf1127e33848948a891d7204020b0cced14f205842998a6482c333b453c8161001e341c53e416180e22a443af8815007618745fa8ac1071e141c53683291dea248420e864f19e61f1a092ca810e7629c2053ca8d0e8a29c2052c057193e42b4088891910ce47a41be9132814719445a5409f82ce033203fc2a9054205ac0b0854700f101f604a80d680f743fc0888a3c80b727cc684878a80b319a47f94057917e0494562809f1532015c1c783c107962a7454a80591592046400780a71569016604f8a99024a2b1402b83c1153a0ca41e58a95071e028c552841d049e24fc49e8917194a0d5429b80cf155a06ec7824057814604945628815013e2a6402b81190c3a4a2a02bc0a3154a0494562809f15322ab40078ab50ca22aa402b93e7157226844cf807112fa32945648c33197e35ac49580cf1542101454e833b1e25015e273807b00fa016403f805700b62abc39d809f014a194455f8f068147173c564809f1532049456283c7024a2b1440a807b00fa016403f805700b62abc04f8a99014611fc3eb8ab91f422aa42368f2d14b1173e04f8a99024a2b1403f807d00f6016c02b805900e204640798045155a2ad47208aa884df111c2f684f709ea3fb454d409d8862203c04e8d1510b509260b28078824b04943eb8abc824b2aa43ab824881431e5c884409f81422b141d0807b00fa016403f805700b62abc0508ac50e8e30ac03d807d00b201fc02b805b155e028c04f80a1158a1d1c13740a180f601f402c807f00ae016c55780a1001e341c55a40a18dde2b2403d807d00b201fc02b805b155e028455a80f301fe19c43eb88ed154a314455c8aa1116e1b6c4b2905a81432aa403d807d00b201fc02b805b155e1bbc564874304be) (ReplayFast.packedGroup 6 0x41604f808902de04148c38811067628343af82ab0e3e0b6463b410582de115c0e7864708a23e7c933404f82de073c7938105009e05bc0e78f270396113c96484f500d619b494980cc820b05bc0e786471e4e1794027c103012e28347ec86dd2739008e1ea92e1009e008c42a8103020a4b84429885520b6259438c868b09e605c2011cb25086e2c44027822d00462bea09ac1710c95041636d86dd040e2df45bc81710fc232ac3234023964a4b84011804f0462204436d86dd0dbe2df45bc81710fc2279a027d2e110aa214c99086db0dba1b7c08181710d161c82011cb25042a04d45bc824d164a0d1c12f81f910be2844082823d0562193c1428b55042a0ca40528843149e09943a18023133a23cc48981ed04da0d4c1ab8e31061a062c2148937113a14cc02785af1c561b0c34c86970eb907e650892e10f821f0c42981f9047908c699092df00ba21446b181690c8d041611881f917aa04120f6cb2525c2085412f8347047a0ac443b847b03d907e61a0823127221002011c85f04be28440528677183e09a422b83fb1022008c5be91b716f107b6194834704be02944218a4f13a6244c1a98357031610a449b85330b5e2de43eb8743100104d6194834704be02942028431166e4dac45d41138f4a1e8c16b40e5a4962752052cfe528c62bea04ec23322d501be037809d013e0cfc9e9409d902a027c04e406f902a027c037809d96ba01ee7f18d0480df02743b6809f00de232487a80a5065220547f1850f08f6206403d80e511ee044c08891e90cd21c74369861881cb029403788c900f616fc194880f20be0404072896f121625cc502813481cb16fc40a809f1fc603944c387230c0103962df880f0a0901ee32a88c880df23242df809f102a3f8c407865520be0404037863b1bed01be4648a4700de172c052847b013e20547f18b430caa01ec4c38989194a26844258c9903d901ee19486550c3216fc64286a1112a1a54088832919a247a409283790cd2245c45e871d03f245e41ab842501c901be05288c90b7e0ca423d809f013a20547f1941b061e291c5a88b430c3201bc03d868f23ce37d46e184c119a21a8c8f48125122e262435088950cd22abc1bc871d084607e41a9412593420492187c47b1fc60c3c2df90f513064d2c59d89890d12334476e803508de1d724c1c07b0b7e43d4194850f0c321a3c69986d30e3a1a8c8f48668861f01bc18746198b7e33244bb890b08e2261c4cf86190249029605288c9813e205414c40a5813a16fc9248a69212623244c18619014a1f5c3118ade9307027c40a8fe3101e261c4ba933b085641d2464c09d14d2424c2df847b013e20547f1941b130637dc4c3898918d2343c4644983813a492404f941b14d2424c2df847b101e1f5c5a8868f0bae033c1f5842b130529a604f88151451029604e83bd101e20345348c0315be2f9c0524a69901e476c92880f909da305204ec815013e3f8c04e8f6e8837106c8b9409d813a21bc04f8815101a29a43e791cb21e23ee453680c70862022c6808ea108e639fc87b8321033a12dc3eb83c9198a2d72536c815013e3f8c29547db9dc21d7c3ed409d90de115c234809d020129a640a809f10d929967bd8b50932b1d7c0b9445f983e2ecc22f48c9932a281431b86351d12232252ec6ef05ad28ee2e782d6801b28ec5b1800d160d02964bd809f102a0294682824d14b9298627b906a94bb313434d903d15b637743eb8ec6814b2bc4579944115ed02166c38c28807300e405240578072015c0424a4d80ae2e8a51ec05700723842518c0571ff1286602b80391b25260602b80391761010e01c805700850aee02b82ba8fcf015c3f343998072015c1cc49638072015c55d46098072015c30444df80ae00e426f494180ae00e454f484580ae00e4422468f80721a3a130c05704c10d6e01c805706b524ae02b91ae83db00e40f641d78072075a00dc0570035249601c80571935246601c8057183102b601c80570159240e01c80572371003601c80570019232602b88c88033015c00c42e180ae00e4170422580ae089247fc03900ae43ea47dc0391ba123b601c8de291a3015c5e4448580ae00e424248bf80ae4bca45ac05700722862457c03900ae4142213c057084d108602b8039084122ae01c8c64914f00e402b91b2890700e402b8482914b00e402b908a804b015c01248a380ae00e47bb488780ae3f4a440c0571f9917fe02b80390bfd21f601c9136867300e419c487980ae2a5a439c05721bd213e01c805710e5213601c90e6907700e4837482f80ae420a416c039212d020e02b8039010520ae01c90bc904f00e402b90ba8fcb00e402b8ac28f8f00e402b91128ebb00e43ae46578072195a3c2c039221d1cde01c80571ff51ca601c887c8e3b00e444046ef80722f12372c03900ae2e7a334c03900ae22ba2e7c057007222aa2cac03900ae22d22bec03900ae2292043c03900ae021a29bc057110d14ce02b88a680cb015c032450780ae228a236c05717950b5e02b8d9e859b00e443c420580ae00e43f2416780ae2fba0aac31912c230a205ecaf708fe2bd204fc815001e203c40680bd013e03fc0b382050f260b6416682d7247205541b58371105a0ef450684f508d905568e5880f02aa10045284155902a398c0aa850727420402283d1cb101e363224ccd1b16ee))) (q (q (ReplayFast.packedGroup 6 0x108c20789a1140a13848068ddb05ae363c2e741b7841e13fc597828d005e35dc584875f053209f46398adb023e2cfc2d8825f10de506c5a68b6d147e2da48e5879724022814503897d122e38a475785dd15061ffc194839509c610942118f7311a100be146820f169a047c27f8b2f10de2db459f8b6723ea2da436d8af30eb616c4a0d87d7177e1e4c14c806f191e00bc24382f50c4206da17ac4cf0d1d0a3627f8b2f051a0a6429e83bd0ebe09f402982f48a7b047c27f8b2f0a561a6434b820f169a2cfc2d8810110de506c5b68a3f15e6444449285cf0dca281450389ff1412259c4be8eaf188e2694361853d19960b5c20b817d1e5114f675785b10f5a1374271856f17b614f2146c101051a14366a38b58851b0a3458481010322047c27f8b2f10de2db4107941b1ce6281448b8b4d04fa2b4a146c75f0321083e08f84ff165e21bc14688310532083c2a582578db601bc4918487221a13d443d81a1148a095a107c11f09fe2cbc4378b6d051a0a645b3875f15e61cd459f8b69089a083a146c28d0c3a0a62247cd4702010a3608f84ff165e21bc59f806f19de2b6c2d88b6d158220fc57983bd0eb606442478b692396083c37b879713ae2d641468bbe891f01bc2fc411f823e0eae27f8b2e84cb0994597420f96d2472c3ad87970f3d047e5b3806f196e2bcc40c8a3f0e862cfc08f8fff15b6083c1de8ca116b23f8c2868e610bfe2562107c06f1032047c7ff881900de32dc5848af315b60eac5b38743049a0a6459f85d3023f2d9c5a68b3f16d6083c08f848f0a9740dc080448f96d601bc1ec833b190e123c5b6420f9eea01ea08fcb6b00de32dc6128b6b00de32dc1ec941b16da00be59f8b4d15e61d2458483930652093456d8c73041e1bb40258947125e2d6408384251a0a1a1c448854b0a0600bc5b487e10d9e047c8cb85ab0fc900be03786db005e121c347c5191f451a2e3ad87951e1e44c21eccb6b1ed236dc2bf83d908ae1a2c7ca8b688d1736dc7b4808b08621a2c8788f930f7e031c0ce890507921ae2345cd790fb51a26a07866c8c770cec4ae46019fae13dc049459998fe48ca268c4d122bd157e4aa86688ab73a248368eda889b275c713844c8aab15ec299d135055d143e782919f019e4ecc8af4505878603b436e8bd68787188c1e18cba89a714cc4e787b489831e5459844a1936a1ab2219c6ad2851107603b94308587076416143418db6280a19fd1f10cf217a2187c3bf23a50c3604785e8858f417408c8ca310de0f32136c851262e2eb2134c85f05b63c5211ec5b11c121e7a118c67122b50876343868d1be62daa108c9670dc9081e07c83bf04720b92102c6db0f11073607d8bf328b601e20dfc0f7034905b658491cd1639000e39f8003028f1f5c81f886280071cfc5dc80031a9a272a001c73f01ca317c0dc859512da1b943eb8fb71ab6000c5028e2719be2f1c1bb881c80072124423818f056e157c317846d000614e2072c6cf0fae3e5417182e701ca4e0209fc7d713ea3abc17187fc82431b7436f80ea813f01bc60d406b843a108c764404f8456060a006c09502de013c0358021028e0734006833b1c46073c0e586471e4e19342cc864f0ce219bc21984d322de157440985e1059201bc4ed8613071e37f40df813e801b07340b7800d0ce23682006c1cd028e4e5404a816f039a05b40f6809f028e01ac04b86470c9a19cc77e84d310260484006862303e20b7c0e8400d8bd6033c006854082430484311814110ea12820f6cc3d0b3245da0b6c1cd02da013c0a3816f012a30f42cc86470c9e07b43378ce308ae35bc5c3927f251e394c86d41ed991a041c08d81ed245227bc4f68ca5176604145898e49280d07b65c08b3716224dac77541cd80d626b42a886e10ab63ecc15083e705b226d20b6c04f028e04fc6b7816f034e05b434392450c8e193c0dfcd81020905b64d88a8f027e35bc431934510ce4e6c40f89d913de10746528a2f0409051e0358021009e05bc04a8475039a388c40781470c8e1664338816d037e186c7da41c396fa0e5c587416d88ea30fc0b781470c8e19bc9d48f27058e073433880970c9a3bf4216806b0042074449c84ad028205b441a88708283050409e85ea828f073423a8c3f00d600840b781c3040e156c34585450bda179c0f6906b275201cc163920f028e12b2103c1cd009e19c43538fb483f3406c72941cd88ea01ac0b785510ab63a647d982a127510416547884680d701ac0b781051e4e0a84323866d230e11d403e8491039a20349e841cd82de041432386710cda3c9c8c3847500d6072c02789ab019a178430a8154801b4d0c4b0800c820b01ac33681cf039a4954103855a80d719b40b78097273a073c2018829042201ac04f881280d719b404b939d039e05bc201882904221a9c40b8812809f05bc04b8105009e01ac33681f9230e100c4068fb31e4e156c0e682070aaa20a42ba82032641081e0b783fd230e15247ac88eb00f101ae103806b17860a941508fb2840f13d436e8021020a013c0b780951c460cec10381ed1e4d081e0818a0c83db008404a8fb3055a156c2f689b50a8a416c0cf906b08a904160b78095013e02240828fb31e4e156c0e781ed0bda07e42a2855100f20ab40cf89b483f30224243882883db13d42439210820b027c0b7810509ea19b424392c9230d) (ReplayFast.packedGroup 6 0x8c63678c090e7a462a0a4c06f0d0e3f8c1c8924303b20b0c36d814922fe43e440981010a9238d46d890908413240437241fd8f2e272c502898c82f303640708a5c806700cc421887482eb1b740b893cc806705d43b391cb00660404628934282eb4c34349803310863f8c614800f018b0764062403380664d0c03786871fc6003c41c8ebf261a4f144d58a670bbe3f64921414980de0522019c06f0d0e3f8c34980330f261e5c3d38b5f248203bc0a4c175190d00ce3498fe31086003c5ae8c290fae1a4c39a93430ebe2cf40a48af10066277447a83b107862b62056c747015a20820a4ca0b0f3e2bb2081d0f11fb6040c22081db041221443db8bad0f7a1efc07d825d02c23a441dd918103d206fc0fe92210bda052426582750a6a49c40e3823102f1097607d876100a60a042f6870b09f613242658021144217a41dc80930c5250dc14284ab050e1f2c12e4285834a098c4458fbd25f6186a140c0fb25660dcc2f685e9101e38d425484c90c52069499d888b1a5509a61dd8fbe8413040c22081db050a0a020edc4411fb643c419d808d03b648c478a82a122463bbc24b83dd1abd076e19d8fdb0f6e2eb43de8fcf01f6024c24b8cd914364732081d0f1020610c4046820921e20b247ed829b020610c4046881b13ee269415d864f1e2a0a8442889f51d5e0cfc5f883a7167e2d9c56d8a3f062616c43eb83af09c22004170830916ca09a40ed82370ec90e9e75883d885770b240818431103627d4757808d21e248c445b879305761892046c671282a05a48c6808d0a350cfe87b8c6f16120a143c983a682070a0414d805321e20b2423d86710206217c3c9933f103627d47578485067e0e9a242cb17090a2c8219fc81b13de27d47578cf3067e0ebc56a8adf090b1f5c01e433fa02e44440988cb90b9e243419f87fd10061f5c817433fa8560f8a081cfdb080a43c408181db081e424493a929f28750c4e2189231050a193c59f8adb0b62430a15dcfdb059243c440d89f51d5e0e9c4fb89a513de33cc3b0829b00a60cfc1d78313081e0aec0bd80db1b562eb4a0a8f15063e12141508269042a34a2242c64f27da50ca15dc47b0575103e22184a3093e44ba1eccd0716850e9e58190f700790cfe31689a91a0a2b7a15dc81b13de33ac4ef831304be341c40d89f7134a27d47578b430b6200f43468dc10fbe412446882bb057a3b22189c3af103627bc67589df13ee339c679831316862dbc57b85b10442012c6e093fb14790c4e3168d0513ca39144f8429b829a049c878847b05362de45a1923f16ba38dc67d81891966218c3ef80350eb90a6e164829b27d2341214dc7d721e233b45b0881b18de27d45ac8eaf0ce200f43c99231257d08b687886db0f6e076c45b8765080a31fc27b8015042a43e411685470bda033c07692d712850a0699d82f304db1f5ca1f420996d6341c5bc414d9fb643c430f826d067e082478a86790ce22154140814d0c9e424493a8b1727da38da140c2a107ce3a842ce8e550a9a1284308880f1a3d08267ed826d21e2217c2f49231080a033c164814d212230720a6c3c5067e3f6c878814d10be179c2f484a318fe13c427b857101da1e3c87c82090ec20a020a6c3c5067e0c4c7ed90f10cf63c5433c829f10aa0c7c0a685e501da05dc14d80170d5a49dc17f94431caa04ec309429b82363b4c0e782f50c2505de28c8f3c829b0c7c1e28a45029a05dc14d84f509961e3c87c8761283e0a0214dd4350b3a033414d880f002e2a9c30a433f8db61b8437180ed067e1faa189c67102a649b4a0a854918fd0b268788735170e076e87886db0f6e076c38c84f709ea31fc5c8859d116e0b2478a429f8cf23c54338829f0ed506f61d681bc838b1b8c3f541bd8ea6088463e4151837a07140a8428f883e48244ec428d805e206c5b5427d97d2216a08fc6650cce28ea017c02f16ca047c147426580de26aa0dbc7dd0dc9047e0c88b4d00de0eac43790f104ca2da4080811f19ea187437b8b58823f047c8484191836e0644045854a8323047c0db81910756099640c886f07b106de5b685cb283609f208fcb6704ca06dc146941b023d0a365b3802f16ca33b423f8b5902322db20f2d19f09a23c1208fcb67023e2d34189828d165e0f1c65081e4851b01bc08f8b4d062631c456d8b3f16ce0a34584802f074e35940f089a11dee07940378c710c3a03042aa850e879701bc1e58bae8627047c5a6831316da0464437935086272d9c017829988fe2d92146c11f169a00bc5b2828d02320a3e6a18b6c851b2d64146828f16da022c43781011fc64042147cb3f0b6200bc5b287a71ca23782146c11f169a0f046508298823f047c5b6827d805e2d941478b3e823f047c56d8b3f04fa21bc5978b67005e2d9418985b10e9a01bc51f86c718d61f5c5ac87550c421ea42428ee51aae34142818f4884fb047c56d8b3f005e2d943068b6718d62d6208fc11f161209f45b6808b020200bc5b28b670d8e2cfc3eb87550f264fd46288b2e84fb2cfc0178b651086172ca29411f81be00bc5b28b3f1cd631a44cf811f1aca2cba08fc02f16ca037c59f8e6b036e047c5b641b7903221bc1ec854a823f25f4502802f1daa2d92017c4ff165e0a340178d77161201bc3af811f10de083ca0d8b4d16da28fc14c827d15b631cc0db86db190e0c9c1ca892f084a)) (q (ReplayFast.packedGroup 6 0x20744f789f5194a2fc4658829f16120f2c58e83370262430442243cb9e620aa43e7863b1cd10a7e0178b6b0e72019c40e8cb113ea2fc44f78ca5147e3b9c0368f8f163a211434c9294845b2d9c81a8b1d1e623d3c7ac84510876007201ac035163a3cc47a78f59032a114400e403587962db43b78035053e08cc9db84f7002900d61e58b6d0ede0a7c1ea802f16d62c2401a822d165d0f2e5b3802f16d6019c1e58b67147e32940988cb10fd2173c43943cb93de0f2c40e41d583aa042c099443d819e3a32208c04d0e5222621efcfd519b10f765cb89ef19d620944fa8bf11d5e272439f91310f2a433c3b887fd0b0a44ec4b58d30839f0c140e785a3002d0f6676d91a50212059a124c32923a901fe15382a100fe005c2a18d6904910c3e239899a83bf00bc5b58067103a27d475789ef194a28fc5b48cc10f2e3dfc74193812306063c15e8565084d06ce40f89f719ce04e4633415f941e0c32033c02f16d6019c1d08af280cf00bc0af838f16d6210c0d98b4d2836077c5b28239073a0e8c5978adb167e048418789ef18d232944258847080a1e4c90a80670e3d0c3e017914d16d5077e0178b6b0e9600bc0d98b4d16d6206c4f78ca518d233ac421941b02be0e3c42584051e1a077a134c1870d85077e2ea85dd019e462483e41b3805e057c5b58b3f073a0e8c5978adb040e494407c8b65163a1cbc3a889ef19d632940d98793151e077c425840525360c3c4088bdd238214320efd251163a193c8ee850c836703e442388490c9e10141348215282217b20bfc6c7070621120afc02f16d60e5c58440838316109a01ac40706560f540178b6b075211ec7b38c511c3630ec059848d091600d44a088b902be27bc679892d06aa020c95581df03c222a20afc02f1aaa2daa059c407065624fc49e8917125a0d541ef92ab05d206cc059817f02bd0f2e3a28b3e876300bc5b5874b103a27bc59f87a7005e2dac3a58ceb194a173463485cb09ce35fc2ea43a781360712046c7250ce202343368da6824b337c1078124872306ec1ff42a589ee41ac7a7408d8ce2023442982a4870f44342f485e701da03dc27b86df25090dbe4d08a051dba1aec423884b0f0a159c443433f91ae057219ecd8527750c4e0178b6b0eae2cfa013c027005609c2135c5cf05ae0e841354121824247f2181c32922c50c0618b80871221083e4fb89a514fd07f6634880524c217542eb84bf09c605e436b86d316ed076600b86ad0c2a3a6c44585e90bd61f244dd41599086026c5958b33068e0c6443a8ced165a187482e875f158e040419481fd0bce056432781d9144507f6421831901362cac03784f5089e121c1078b3521a62ccc51791250d362cb436786870d3e1a740fe86111c4e242c28187330b8a171c0b342e1961e037c57042d186e60dac1688e3484b702c41c3415782ae2c3a102c221193906c612c825b06020c0c79841ad805a00a42ed4191959a116457541819a0a2dba04dc5cb01360642033c4d700cd026e34685b905c2198404d8c330baa033c26b88630f9e3dbc892933b0db604ac38c871f0f161d7c50883bd03590576059817f02b9026e34685b90cc225e44be8945140a211c42582c50c6e06043c986350ac214c4433886323d206c43e787690b1e081404d42e185c200bc34688630cc21a343eb837e85c3172c0074191801e06420afc15f11ae1b92168d1b500e6252a164d20f18c10b0e88d88aa85372f7c8f486e4838b071414d425781a220b20e2d03b04ae07140b942bb8d8e348471641c596f6104430e81c50b62095c5ba806f03ca193c33782af0a0627f44e189a50d761a1c1b141c584ae01bc31182bb07960b0c81d84791af6204c7cd81c4858740ec15d83cb00de2d2412b873516f610444088b750d8e424c311847905a20b0c68985030c2218e452f82ff0f262ea43cf8b2713ae1a244478e3885872dec3638735137a389c67589d71c722ea43cf8b270f263b2c69f42bb95fa188c12b8b7500de2dec1268d0d137a40ec5c9880b1625095e91c825705372dec00794231a09095e30e806f05362b0412b8ca320ba33bc1de849f092e0aec4098c250cda13d406042bb90221b7436f86db1cde41549b983fc84af187412b86dd0dbe39bc9a0870684af4e1403788130c3a0a6c491866d09ea03041e481d9245e03f4a1141d980de204c33684f50c3a095c0ec8eca853718745a4806f167221d441c87350ebe2dec8498afd18a22f64593844d16fe40ec36d848703b202ac76542858aa61e32140cca12542417213ad149096109767b0881e82eb0cf46a44033872205d40a4803310861a1c7f192430462097413a82811c6a13d491b8a0d185e17ba140c27504ba0ef40378231107e401c9fc8b830502023c2f085e3141a30bc7a9864924e6025c28f4281877a0fac1b784910e2e17b213ac3bd10222fcc1f591fd087a1c3c6b0425d80de0cec215892317e60faa118c06f01de3d2c384892282eb3f8c0198175078e052403784790ebe449c0298c171f66472c3439067272629420bacf33212204040198149261a01bc343923f0fc209344328457046249040448175102619b427a904304ba0f2441b87ec84bb1a1c0a4930d1e664244080923f0fc20934118924110ca115c037808902ea204c33684f50d9e03f49f486230e921cb44de8ca51e8a41c20bac81102e9) (ReplayFast.packedGroup 6 0x19b413c8e05039e475c78a81d9002e072c8ce80f1175a50541f4878c83b30bf44dd8bd30f19073e13c8e0500de19b40e7808d08ae071410683eb0c3a304c0ec43eb8292219a106c66d01da12a4066841d039611541064279839e023400c845700de43c423a84c3090e34fc1f586c5092a124c3198ca102461aa413c44c3861e023400c806f1af61b842a683f30bfa1e421f5c08d21e211d418781cf00de19b42438d3f08021b14150877f0f0e0fac06684ab0986311409144c38c4613ec54544ab88ee048c31184ed095111de30e946687d7006422b806f01e24d04076807904f2165c2cf84770bc20faa23bc06f0b02178c1f5d31f0d5109e66728e171ada2e2461441cf80de0cec6bd81cf085624ec1f541cf80de0cec6bd89ab12463ae449d80cd0396073c4d9827905420fa46f442798aba1e3476f8434839f1e1c2ae84350ae615c42f6408d811a0c3c4df854f0cde3ecc326906b0542073c20088112895023603789ab001a115c702847713660234323864b0aa212a400681e50d5d023603789ab011a07147d993d904f212447ef863d10ce00cc30e89850c2111560d184548953188c68e44a18066449224fca05141226244d288951c65028e7f18cc901450d4622b886c81472d6c5a580a306a22cf218acb2b15de2cec18a8ad6890b1b843bf81650801008e343868d0032008c03780ff0fea321a011c6870046217c99e86468843040459240d79ee2035a1d5c221156606f41a9818b125509be2f6826f09ee1c5c9db438b8dc6235200cc0190755096e2e7825b1dba1b6416b425b8842038e9038f80816b0e2c45c80b501c6062c8b940b5816a096a1c5c8c10b9e368c176838a88b3320c77485bd0e6d02e661d83310172002439b444d97e61c3c9a643dd900a1bc466a43cb852a00fa1d8c0f925350e1636e8ebc84d71c94428826a8627217c135c12f05423c520b6c32f0e3901ee6c786e480cf3e2437240358cae28c4360402f9ae600fa00ccb67005e2dac0b68b09147e00d45b6826b086200645a6807b0be2019c22b830f0b060ca41cb881f13de27b46758c6919e62ecc8969407070a2da41288253199e1a64440866923ce23144138fc716ca22dc327831321fe387c08a4067806a2db400c8b4d04d610c40b68b0900ce203c3eb8863005e2dac39f87d7171a27d45f88f5513da2ecc75789ef139231a41cb83fb051628fc34c869707620f2c39682531102479c4139033057d0f2e0178b6b072e0ca451f86c70da247545b286e5116e4eb439443b196d21b3c1d84067805e2dac00c8b4d02da2c2451f873f171a27d45f8806716d21b3c3e89265177232c434c832911023eba033c019006a2db403d826b086205b45848d05169a00bc5b58b8d13da2ecc4f78c69147e1a1c34c869707962d9445b84870db61edc32784b905ea43fc30d8107072e019a1e5cb4d005e2dac51f8349167d0ec634b8b690fc2219484c877518c6499417584c30a72259c43c4019806a2db40818018851b1cb439886d10a2500660178b6b02da2c2401a826b16d21b3c3eb873f07aa11ec51f8329072e29ac5cb828d10c6317c4f789f50d321a5c2378cf31d5e2fc40438f55167e189447787990f36089c00c434989ce1b1c39c914d0b62354c5fc89ef13ea0884111821b1a962864297835b105e4742146c6c70fa20f72135cb3f02da00bc5b58b1d2122097c23d8745103627d475787e9026232c404387d70b6224443294167857e0c5a033c1670f3900d60178b6b02da2c240338b9713de31a46528035169a210ca0d826b182227dc4d289f517e21cfc51f8c95201a42bc23682d7051a0d247aa883a869331a44bb85d70da61b440bc428d8fb222ba135c349109500d63eb803504be00bc5b5816d1612019c5cb89f51d5e27bc652873f08f6371400390af1f1e09aa003c5af000d09ae51f8a2511a100d6579802f16d605b45848067172e27b45d989f517e227bc679873f147e0ca48db824d184e01ac1c2838916d22d940da80350db61f5c7aa8a6b0da22fec45387930f5a141c38e80af016213d4968416d805e2dac51f828d16da019c40f89f513da2fc45d98b6706260f2c135925115b605b4579824d1f1232c43eb8d0514d61cc40c282f3900e1c9c14cc109114905b613583cb0532203c5b3828d16da00bc5b58067103e27bc675816d16d21804179818284d70f2c1898b67051a2db45a6941b07622d946bb8af3049a2db40178b6b00ce207c4fa8bf111f227bc6528a3f1f1232c46c78d051096403413581850316320a21dc46f1a150a6614c83cba06e2c7214ccb67051a2db40b68b691d720a621d8c06707610bce10a8cd316c90a7e215833b06e20db41dc823e851b05b45b48441005e2dac51f8b6706261f5c1468af3074209344118c5713de27d44f68b6518d22fc45d9845f116e38b47aa873108de193c2238805098e1c9c5a68d050bae21e40588728851b2d9c3eb828d16ca35dc179428d877205b45b48b670fae00bc5b586c705e6076c6938b4d042a354c59f426d8d2a394c4ec8667058223fa116c6650f46394a0efc7a5082a27620b6c3130ece0d1c0ef8cc1051a27bc4fa89c917e23e5482b8457163a05b41458c0b16ca35dc57991b716cd077e1a3847b16da1d9c82b81de806b00d422b886704da219201acb67005e2dac51f803516ca1ce41168b6d00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb408b8bc1032e2f4c05d877b07fe0c1405187ef012e168c2d080848147015c007801901762eb408b8bc1032e2f4c3bd83ff08ae1edc05140bb975a045c5e08057018e09945e9811b001e02ec386866d10ae0fcc187854d0f2102ee3368057022e2f04063826517a62eb408d87b7011601bc1be80bb099e1d8c3c8883907e6188468083cc8177015c007806f024604ac4c98d01017504ae35680848247015c3db866d04ca2f4c5d6811b0a0205da08dc8110909045e02b886f01e3003c05dc14f00310236328837e810b01bc30888910c4216ca02bc06f1356023408d808502e2015c00c84870f9e02ec87886aa811b01bc04689ab022d0236046811b00de35ec1fc81230d6203c2091c12301e32eb4078412380ae1de404287cf231a28a208dc06f00ae02340918d7b0676046c3bd83ff05b212445e9812b09e213d43e6412b8bda179c0cf888281e302140788056823701bc4d5808d00ae048c08bc117026a2f0a08bc0851fc6356402b40f1838a05246ac40bb9e2230a2042c057011a01bc4d580850176059409140bb8c3a2a1c03a806f09ea132415786170c22054c08d8a38810b021403789ab00ae023405d807908ee03c408b81238cda1e0c69f411780de021405d807908ee015c3e78d7b0dc213c42a3833b02ee0bfc9078017023632ac67240f1818635ec3708547192d02ee042806f1356187404682a10176179c78281cf102219b426583e6817701bc046861d010a02ec21c82a100ee03c48c3866d17861a0a078c06f011a187404280bb08720a8403b89ab07de071c34140bb85420fec1ff88110cda0f9c5e184cf01750216037861d00ae02343bb81070ef633a44918d3f07fe021403c8bad1fce0b4c0e280f10c9e045c2f580cf0102107470b863f19ca07640a092d4822f187403784c90c2218fc20e40f18c3a01bc2f38f050992020430b813d02764a0441e408580e61ac43824057825e0a8402b88110cda021430e80f1020e01e454384f509920abc07b8cad1e2a233a083c57f10fd03c63c48b990a8e2a1c03c4085825e015c1fc866d102201bc0468f31026a0a9c15080850f122e642a3854d00f22adc543862312361aa40e8819d033217b2042c12f0f0203c402b83f907da0234042826b020d021609780f100de02347988135038a04ac04284a681e304bc02b83f90cda0cec408806f011a3cc409a82a721e21aa407886231236045c90780750332074400b854d0f1204ac537411780de015c408808d1e6204bc15081350cda03c4311891b0d520fe415381170bda048c3c485470a9a01e48538ab68247045c2f6812f054243c40958366822f015c33690f114f503c68788a7b0bce2a2c2bf85730f11015e037808d1e6204bc09a82a71af6204c643878702d60ff408b84a900ae0c342f385e923e215dc9a081e50a3a03c470582790d52048a078c06f011a3cc440981171af612a4097805703ca14742f4934101e2321c2f391f10aee05ac3c38135054e43c435481f1024716940e88ab680af01bc08b816b025e204c3c3861d00ae43c4083cf3b1edd015e037808d1e6204bc09a88131af605ac3628c8700ae033449d85110c3a0714106801880af18740e2814900de0234798812f026a00644098d7b022e12a40b586c5015e321c0838123034e015c106c6550551015e94c85bf0bf60bf4664898b131e0ccc1bd837508c611bc98c8bf111a6287c5988b290e76015a08bc08d02d60ff4202806f1e62204c3628c871af604bc09a8019054e0a8432781a31e2a01e40e2820d156e0a140668477020e045c0a482a9093e212a154c1c502920064046847b17560aa217ec5bf12e217ea154cc291c2e0ca430c4285825e0a9c1068ab700de0234798813505423c540b583fd034601e42bd8d7b12764d0407685e10a2209e40e880c10d5109e6037849d094a20f2106c06f011a3cc409782a11e2a07140b583fd034601e43278405190e35ec04b820d019e24ec0768e171ada0ca49d1420d895603320b5c12f00de023479888130f0e35ec09a82a705420594061816b00f2005c23b82790af2083213cc06f011a3cc44098d7b018604bc150816500f211dc153816b002e1e1c09a85ed0aee083628e86a90b4904d615382a1001a4f147d980170b3625a409a83f91af504be0468f3100de04bc0e38811257219b20e3cd7b02e2100a097c08d1e6201bc0e3812f039f35ec0618402825f04bc0e3808d10220cec33687910996179c311920f010231ea097c1c7011a1ac4106812f175a1a0a097cf31025e1e2c21a905b20d6204437080c30a21071e0e781c7041b15fc2b9878c838f02340e786b1038d073e03785ed1a763f420e3c06f038e34fc7538a7b0d0617b20e3c08d00f2204436d91230d0609e2046c06f011a0fd41fb81c71af609940b880c302ca321c0e789b304f208345d686791c0a0a1213ccfd10bd908360e7808d00de0fd46bd826502e207146438d45094d073e037808d07ea09944098d7b02e2006464380c308ae43c46228cc91851072e77d8b00811b02340e58bfd05521b8c00c81cf085e17f45e741cf8396023415486e3004238146188508839702340378279039635ec37083f3039e304c4d98791099e15343569176839f023480241cb88ae49e4336806f1a7e072c3c38401039e1c9482d88550ae2467a0ecc9c102b1072e618806f1a7e) (q (ReplayFast.packedGroup 6 0x3443b40fd801a2df2079c00d07a103c6006887081df00345c040c9801a2d1a063c00d0c5103160068b608183003431540bb801a2d52055c00d162102a60068ae28147003440b409f801a1d9204dc00d16f102460068760811b00345b94085801a2e1a03fc22b265d01be3a88e0c801f003c8ee4057801a44649e58b3680671e2c03f8788806303a4066400fa38215ec1d88e07230210d4767400d801a14ac0078031010a0ef4006806f0d0e00cc651868d01de0062019c03100663f8c07981c4801f027c0188085077a015c037800f013603cc04884411d1e006478c873501463f8c05488e10d8e0232054c031013603cc04f8e8f1fc6003c0c0409b838a026c051400f813e003405481c50136003a054c031010a0ef403780910882092c9fa409f806202141de806f0146026c0e2886f01221104054809f05a21c4c9fa40a98062028c04d81c501e602a44f281808153021403780310146026c0e2809101e600642dc80570e6a11041de88e10d8e1a3404640a3801a003e00789ea81331a343288e2b134225f4783835f1615022e13a84b481133b343cf4085801a4cec042803101e60714007800d0d0e00cc07785a71849021604c801880af00c402b8b3b01360714079852080af022459e861d006201bc02b83bd0152328c5a181730fae218c01886870d1a08c400c40718d2e249202bc089167a00c40378b0300ae21bc0388ca3001a04044ca8ac680e300340808b030062015c43781c500da24840448b3d071e156a02bc00d02022c0c0448b3d006232841e38ac68063022c0788031023221d402b403180e200c4006937e806303c4042806f0062022c08c80c91ec61d8c05d8ca306c2023a045c00d020242dc0458a4b227a48fa018c0a310ea00340428ca120ba0f0485b876314960314018801881470714019808a812f0d946fd4085801a02141e1800f012d021600680850a46025a042c00d216e021493c4099801a417c080409791660062018c1c50caa19640068101032200c465f408b801a3ec2044c00d091d02163b182f080e3003461240578c3a328482e860d0782015c3af85550181015e30e85e9233e348c0f2400d801a046c0428071001a015c07f885723960d42042c0a3001a015c420407180e20ca4051800d00ae02140078f1901122cd459989e1137a4ab2044c085018e23346db83a6810b003408d80850c46028c006805701fe006404483c710de36dc0e08f6881132cb49a18b3516662ca42df901e810b02140e2805701460034420806f078e31e2042c0710146003402b806f108605645608fb480e30034038808b1cc501c602b800d022d01a6101935880ab050c0f5403784120a4a006c0370c3a003402b91cb00d2015403881c51aea022c04280a316662c0415d8aea810b015402b800d249901c602b8055001a2ef201bc00d00ae472c0348055006e026c03881c4806f2d445778b4f165600dc4bf4071801e006403480551aea022c0068057249a1a346928604801b015c8e5806900aa003430e800f1aea01c40e2927f2836026c2938bbe80e3003c02b843110de09f2006c05500ae003407f843110de0a0413e400d80aa071404d932500aa015c93f87c5038a472c034806f024600640068cef24a204ac05e87350156385c3278fb3072629141948865108e0ac40678471140a281c53b888f1d5e10944ef882a801b0034038806f03ca0d8c70086a5061d01c6037833b0cda16cc30b84c9018101a602a805708f2048c00c405580aa01a404288cd00e20e9a042c06900aa003c00c80572396021404d81c510ae115c434408580aa0212034c08900d20154007801900ae472c04b808b04023b5c194897b025e16e4087840b0ca2051409a86cf15f1025e0e2941b01360c545a8408980aa01c40e2809b08c101a604b806f0c42041c0e2806909e619b404480fd1025025e04c8075021a01a670c806f0c4201a402a800f00ae3a3c04b8a34826b1d0c09a85b9025d04d63a1812f0ca204d40e58bd90652231c5a241358e86275c4ea897d122e389c0d68e2d236e49f44038b0f06ba07f204cc099021904be5a8926115de2cac8fb8b3a821b0714083c0550136021204cc06f0c4201a402a808901321b7407ed4351cdd026602e808b001e2f5c08684390cfe217a02ac05700de187404c80210dba13d48868a870bd6033c09a83c3224e410c02a810701fa03fc285805d10661c7c097815118260aaa097c0570042007c16f82aa820f17ac03b81070a0903f603783c30c9e015c0e2868301fa0f240974135813213d436e806f0c3a2a1c2f58923241d04be0ec8ed6813301bc044812f0c3a015c09a93411c1e17ac2f4813b00e619cc0d1843301320ab41ff845700ae499a09dc135268211dc03c92c5026a4d0423b8079027618742f594350cda01bc80e861d00de0b1ca22413b826a50d49a080530c3a17a42f58477025e19b402b806f089e03f470081ed102645bc82e8691092e0bdc3878283079904d630e806f270d04be30e812f01864dcca34412f80de0222095c06f0c462854677412380ae31b208dc057022f12840e240bb8c3a11dc29985ea8147015c967408585f6015e05187d7010a071404d8057001e1022051c085038a026c02b8b50812f003c75a8018810b025c0428f691edd025e02b800f0d1a0062042c26500de2f4c5d6811b1026) (ReplayFast.packedGroup 6 0x46c44988fe711b62404502915102f6245c846835887a312dc25a849105b2115c187886708a61a1c346819505bd0f363db815902a602ac1ca80a900ba07a48e5838f0799008e82b8863004610821e4c3c901920f2405583950f26054c1c783d11fce1edc07780f107ae1a1c34682930322065c17843d78b6205ec2c1847b10c61f7c1eb8847141226947c4875d0d7d0f5e3278655052607b400c927111590f461e480ab072a054c1c7815923960f4407780a101350f4e22b81fd05e10f46054805d03d20f36432805d088a115c23484b1084221440118bb887931e4c1e3c153071e4b5c1cb83c703d207441e487b721e60eb21e4c5b10eae2c4c078914d1b8227bc1848ca51e8212da1e3c3970f263f9c87981d1075b4534629803c875305a416f403588ae45344fb89a513ea3abc2d8875108f60c0471b8cf103a606240d584ad0612370440087ab0f521f7c01a43018d321a5c4308801057e0b8c18043938caa3b0a092c68d0caa04921bfc0e505e10d7e3eb873f171a31647d78d0513ea16ec2db85bd0b221a645f880ca83db05a400c41a9a13a1a4c8a687570b62310c67d89f513da07b47578c9f196642b40d48a3107ae1d7219ac5bf1e2247a434a85151a9e157a0ccc347075a066217dc30f07f90a2e0b882de8187007c0614145872a02a2018d1c109ea38d430f91c123b615ec17d92e7032e08cc018413b86da0dc411c810e801b07bc3c9835f011a04ec1458335075203f404d8393001a10c442f8681058e0ab403c823727160894130829d143a044e089880d202a1c7c0b781710576132495b80168227044c408837f07f9044e409871f07f24ad40c8400d86be02340a2813b05160cd407e80bb01360ea46bb80ab001a03bc3678107225a32c47c4846f0b2a173c372896d0226374c21280e1140a281c48b86d5121627341ac884d03ea36d2145c00d051604aa199d05910b60ab482d428b8792108408680fd01361b3c006813b01760514126836708ae11c4237833319263a2c5e385b90b7a16ec2db8697137a27143728669028633cc4e4892912ce23146da828b03ea18ec05580a50f3a327408a433381360f1c086413b82760cca1e4c00d17510f1e3a480c887871b7c78543c1851618ea01bc2e7006d0e6e36e84f50e3104ee09d8793075210c41cd885e877b026c07e91b702190ea607e83a7a0ae10821d2cced01890e6e63682b086bb3d44158413b86ba03bc1af808d02760404210839b17360ac21cdc79301fe216204ac2c701290bd60b8801885533f540344145828a07be006812b825621920a2c14505ea0c9c1af808d0f260ca4055916b08560eec04e82a303de01d4199885f00fa0aa403442f586be023419480ab05ea0e6c22383328737051419480ab0f262394199c35d01dd0bd619480ab028a0bd42158333066b00346374333865202ac07e835f066a0ccc046809b1d161a1c34c8697225a0b7c237839a873f1a341b742f581760d7c0468145065202ac6bb810d08560bd4077864f065202ac40480fd013646dc74589bd0d1a31a493382ad058e175c22b843d00f10bd61af832901560cd4199808d01fa210c17a809b1d161a6434b912d08ae11bc72e839b82863f5425c817502e10e4e0a88e8a871714c4178437f82e21b74409435f8dce0d7a00ec197003a08bc04ac2ad00f101a62ae89bb00d101f604a806900f90aa600f82ac84c30aa4130801686fb216c42c82ad18fd0dd6331943c86cf03f4896809a83930bc40e4801886cb423c77e916105bd0d8e095886686c3130459a435f81fa1e54046435d8f2e03f2065c51312a6255c39480cb0b290d46640881a862b1d44988405f80c2017a04cc5cb013104a63498128861b201c5da426f83b209ba019c38b0065000e3cb8002860b1b6c74942fd80e6316a17dc62d0d050bde316867e803b18b400e401f8c5a007a17ac62d0cf90066325801885e3191400c42df8c8e00620b8c17100310b4e337801885a319cc00c42c78cee006215dc64100310ade321801882c7058c00c416982d200620b7c16f00310ac63388018855f151400c42ad8cea0062154c6a700310a4e2a7801884c31a9400c411f8aa20062072c549003102863a087970fa216c43fd89d51392039443186991962275c77281c31ab6028415b811f177d017e02f8260804f009c45f40998b720262124c39704910a1637082f4815b0e840564281a242137a13ec5cb06bd09e62c3842084eb280445a426fa56236e2132c3a90831092e9c480ba8463111c13741d587360752112c0770b3105e6014817880fb269c03e421d805a240a106c02b0449082640d80ee84071b6c235420186760e920fec49111bd07ce1dc93fe83e31eec1f041ed83e6041a0f5d2a90155079685080c483b346f407741d1a66a03220e7c60b0119072e99580ba838f278c21041c598ba041a0e1cd35020d07064fd8106834f2e2c05541999fca04320c8c64d0031060604d8a59019105de39f872c82d703ec8b84031a86a00c2006c00d0bed056600681c282a700346b740a5801a02920a8c00d24690526006821c828b00341cf4143801a29320a0c00d1f8104f60068e20827700346574135801a232a097c00d261d04ae006936a824700346de411b801a4a3a08cc00d24e9045e0069230821f00341e9410d801a2bea083c00d149d04060068b3681ff))) (q (q (ReplayFast.packedGroup 6 0x3fc645823d90b2217416c82f105be2ffc9d841fd85260bc20f2c63101dd078e71a90c5011d074e40886e30dc233e20e8c0e50f1d072e11c8cbd0c01066e1b588110e3e4ad40e4403380662eaa0b3c11f0dc21e220acc0e51f45054605b853b00f502de40886e102e2100203dc2a107ce0c3c15d93a880c31a342dc86511c5626844cf897d12ea175431a8bb910c604bc27184d90b1e3faa002c07b016e032400281530136066c210843102b2072c08b85b10fae1d0442180b70156041c0308127014a097c0a9847b0c9e004c0768151134238ac180886482a31f5c3a085b101da0afc52c815112fa3b9471381b721fe3d54070816720961374208852e81db16c43eb874113ae27744be8e27036e269487f80e11c561b0c34c80ec82a316c43eb87410f3e08f44eb89dd0d3225f471381b7134a43fc07086c301db054447181e280271f5c3a081070ece1b3c0068d050f3e1a644eb89d51c4e004c0764159816e026c00281530206217c1ae8158839f198c32f84290a6e24d20dbce2712fa1f5c3a090ff0bae2014682869901d9066e05b90350135059e46887e309a505467aa80ed0da21c72076cf550e5a1cac129891881d3363c431833910c9035618f842d0542518203dc0b701da1a6434b807b000a02dc05580ef014a03b434681510d0e03242d8810701aa193c33386610cca11b405d84230f5e3cd439a8085175203a421040d582a602dc05580ef014a11ec0768151019216c4083825f01aa2efc3d687af08da3e3c4328a0702c73abc18041518fae026a0a2c7df036d04be6c78f89036e218a076cd05013503563a0809a819b363c7c488630fba1d7205bc397161a43dc05b81cf061627d45f880cd1a1902de1cb90f7016e10140308153071e03b4097807903d20354432845701e212c206ac0d502b203b40978079072e43dc05b8405116e31bc163412f825e056406ac0d503a104be36d839721ee069c58680b7080a289c18589f517e23d5481a843b10ca2bfc22b837708e23d3c0bb8731068a19a436885030e3a02bc279854709a903b6052839721ee02dc202800502a60c7c11b81d105b603540ac82a114ad03561cb90f7034e2c348a689f517e24994066c37710c902de05b839721ed02de06a80cd016d03a61cd83c3051503361cb8735014a00140308ba910c62bfc47a868d01d20e6c1e1866d286a05c407680cc81d30e5c0f540d5816e0e5c002815317522bfc06a8b130862217c63782b081ab206c05289f51d5e27bc652825f02a611ec425886510c61acc18040b786160e5c87b80d5072e02dc589815317522bfc218800500c231bc088812f02d20b1c16f80e90d0e2ee40ac412f80f2054c1cb80a517522bfc218838f063903561cb80b716262ea457f89f7134a0352088c2ad022d035600281d303a216c4361864f022d03162d8816714b102de0e586611096066c502408988de11c43e34005800a018696b81450155001603085f102c6021400280c9024e073c3c980a504be054c05b8805018a16c4044814d039604bc2dd87550df61f5c3ee89b71872355c2978517009a254444b4089800a03240b181cf010a363c05b880501561e4c0ac91cb20ae1e7c04489d713aa086c111888f13921bec3b983cf11122ee2062c163000a046a05bc163000a046c00280c902a602940b180610b620214093879304be363c05b895b13aa1e7c7c487dd2396173c0a68897025e4f6a05bc153000a01840b18085019202ac19481cf0f2625dc09e814d039604bc6758c69069e4382030c005018a363c65986a302a6001423d80a504be058c0e780ab018a03540428329020e049c3c985cf0dca22e448681e5022205442db85c10b861ca410d86fd137233ac48e89d510060f8c15e8061016e0d620a8c8dd17c63abc37e880304460f8a088c1270dca0314083847b100a04f44168bad022205ec3ae80c502a239c436041e5800a16c406440d5810a032419481070f2603bc23f81e51766327c3518cb31b1e173c33486e5121a23c406a834d0436088c424825507c6281479b81fd121617042e1814283fb20144168111071a21842fd40d59966173c48686e501de021406481070f2603541b487030846109467583e308da27542d6880281ab03bc04280c9024e1e4c27284db01aa0184773875d141216c4349919481ab173c08382d7084a2124502888f122e1bf41ac86cd020e173c0a180d505ad07964d789ff13a63b9c424834d084a1c0c272846d0912189c48787df062d03a60b48bfd034a03a408f8018800b0e3c0a980a504be0e5c5138163024e073c0e881fd0f260eb48798005006a45344fa8d4b1d5e16c40f58cd11f12219c0f28963029a225c0e5804d09ce14ba0fec1d1072e289c052816303d6073c3c9825f02a611ec0fe8b12863b219422b944283fb16c41d6914d1b821f7c76189ef0cce199465288d1057a21220b1c793078e058a0cdccdf0615058e055839501520ca41e480a502a60e3c1e680ef01e2058c0f381e9002e3f9c18e8159239631bc7c48bb907ae1a1c0cd81fd0aea0bc20b1c3cd01e203bc0558329079202940a9838f1f120f4418e801707ae07f4258816308d21084217906b1fce15d40ac91cb177231bc34383d282c73e5443380fd0d0e1a347f3816305bd0f5e3c98457061e3e5443388651876108407e868d0fbe15f437284131b4a) (ReplayFast.packedGroup 6 0x40ac81c866904ce292202dc00b003e026416482ad058e01e45d68c7f063e08a4762864f00a6054448f89f7134a03041a486870752203414280af01220714002891f13da2ecc4fa8d4b13de1a641e48ba920561f3c121805b05050f260028085163e2bfc9848b19162e2c844a48d8f12310a1608f828509a90ea63088615130a0dee445819086933a24a1942c98016007c04c8151038a030414886871d124cdc58f8aff16320d2458b429185e20b7c4c2930682a307b40058431058e0ab45d6807905420c7c114815083db002c218885f282a07b408f82930f0219b41878ca88133026446689e88133247c4f78c690522463c04c8ad485230264581411da6ee04749b641c98d1a4dda00fc00b0206007a08ec4690325031e081800a803f0dec00f8005103e27dc4d28dd5023a031c2f482c90522072208ec64f023a0ac2164c1170bce0b242f4437b803e00141bd9377033f1a1c34682b1033d0dee40f89f7134a27d4757837b0c9e0ac4756811d16890dee04281170f260ad48e58d1a856b2ee4343868d033d007e042801f1d824b1a00fc08504be002c23d89ef13ea2724757801f26ee4a240c9868d060240c415882d4803f27d4757800b077211049ef8183009e0cec78a806900fa0a7c0478fcf022e007c3c991cb056a126219fcadf15ba0cfc56742db85b62d3a1b1c00b0882362a1b0cb0f20ae2bfa06cc0d90bb102ce586945721ee05dc62f8d05037202ca19fc3291fe10c5e273831501b31f9c06c88aa8607002c23d884301b2296c1aa82c108510b6e5a98b05119a48b216acbb9079e1a1c1c542cb8b72245215acbb91f2a1a1c22b82f10b1213f2148c29120ae4ddc34d8b5e85372b1c9ba8b1f1b32039a148cb231d562c6a08ac72911861b9408a830282f305e41ab86eb07b9099621b8bfd04560f7a10fcb5115de4984a328a6a83471a1c0d1415d8d8e1ce440f89ef196225247d7884d0dc904fe2dc8c69027d040636487a1020104fe4ba85d702ba4552080c21f0df903fe426897681672204620400b8166218c00580b3020204fc343868d18a210840d180ff058e0ea207fd05b027e03fc7c941a3855a0dfa099c3a5013502ce09f80ff0f9e0a44005808d0346001407f813f001604cc05d81010166002c1b140b381561f7c3ee81070d1a1a64430829b028a173c2108897080e174480b80b3009a122c246841b11f61fdc3fc87f30d6a13a4064889f12b614ba0d1c13f0016040407f8eb503dd002e07f813f04ca0a443e7813300161edc42c8c37034631bc199844b05aa36ba148c7b710b230dc0d186db0f161e241658bff00f1099609f80ff026602141328a2f16562cc48698b331a0e07bc5808349103627d45f88d0d0d8e21941bd835e84cb3504099829102a6021440e89ef19d634f47be90f70fae09945b7429b97820b1c156905b1f250a46042813f01fe04cc0f782911efa31ba148ce670c9e206c4fb89a51bb60a42066c7b70f161e2450892b5002900b68c780cd0d7900a60168029005647645134291903627bc4ba8e6703de193c9028b9b0d1a18c48aa833f053507160e28a2683df399c16382ad1fda3e4a09fc13f03dd07ee53980c8827f04fc8e580ff18da0ccc9be413f923e3c0404291cb026627bc4fa8ceb13922fc49678b2b166a2cc41b08b3305b60a448928c0b15560c5c09f817707aa07ec15a8888878f272467583c71b750a4651790c7166a2cc458a87d50e96206c4f789c9181604c4888886507b60a44372884d27050f1e69883ce87873ab458742658e9633ac679826518d22a4c9028cb912920e6e3728827109a479a01bc9f51d5e27bc4e48036872b10dc42d4333a0b20ccc163805c871b0cbc10e93e10dfd0dde37285cf08da24ac274895e86d303942c04037929200da095c09b0fae04aa01cc5b700710d664168fae869f0ea402e432d810a1bf46a980408627021437e8223043600dc5a28d9516a500de5dc8f950fa630d40dc8036847b4fc47ea9028832b2c84591925f15d104ce1b488b306260da458a82b1032a03fc6bc823d0d0e0d62068c0d1021204ca0b6c32d02d90c4e0ca80ff1af2142c189845d03250c4e59187d318de218c15886870479095610d824684a7219c43184570f9e0c4a0cac19504aa22ca0cac25304aa065415891c9033d09561a785410d1a09541a7c0ff0e4909560ca825305624e540cfc37705be0bc430f808104a903de0b4834f0bda179c07b80c6832b0da40ca88b3056106561b480ff071a1be442c8bad033e06542f6907b1e763ec21c6c25322710da607f872506d203fc3928cc301fe1c949ca823c83d72c2c5878e9d03d63eb21c3c16900b90dde84082f0863b179c1c384f70e22418a164cf25059100de01b8c0a84a70c7421b88b304a60c747f68437216e19e40728c8b05e1094e18e8437216e094a1b2c1c90bd1094e6618252869f006484782de839307241b285e6863b0d3c18e836999860ac21aecb4116b6116c5b743599c364352118c8a104610d3e07f8be4869b0244a0f8282867335ec49d8370863b03fc42e431781ce2cc2144c05301220a22185d1cb18de0ac40c98793022e4c2a16dcb3106c21bea0c9cc910562094c0c98c7f10ce219434382f101ca472a0c9c19310cd0b6600c8c0507fd064e64882b10d0e0bc416f92670562505445b819304ab41ec2f642538562)) (q (ReplayFast.packedGroup 6 0x90c57340b3972a27bc679874b19d600a44fa8bf11972363c7c481010b9e1b94059893302cb33cc6348329129221348f38faf060620b2080cb9513de33cc3a58ceb005204020abcb9513de33cc3a58ceb005227dc4d289ed193e0f5409390cd18de007c6c78f890f9e1f5c031810195de009c58240639922115c3469295001610c4093847b029a094c1358bad02f607a40df81650eba12e467883351679009e5ca89ed1b1e2ecc4fa88f91d5e27bc675874b001611ec4218329180e08840de85cf1d92062c4998429057a24ac03182711006426c2928026806f002c2188151006e00140ed833b123e23340ae89ec806f2e544f78cf319d627b40a8874b07aa0044005801f119a076c014803680b709840574037993e002c1e2825f0862049c392813f03260534346803504a6341494a8bad10a207a40df8165167a12e419a4011806e016c944803700b600447e58b9526ee1a643468cb913ea2fc44f78d8f0b2a25b41e3810080b700dc02d80ff9c2a2c7a02fcc5f16dd016e0088fcb172a27dc67389ed193e2ecc4f7803700b6287c02f8267175240ac76d833108d2351c09880b9028a249c0848af1105a091407f405f9f962e544f689f719ce287c5d989f517e23abc4f78c6919d635d42f8933b0d321a5c8ff805f222240d48158edb066211a45d480b90dca2bdc1228109109a0d6202dc0111aea00dc02d819308d2002c220933b0d0e4fb4346885f282a0bc408f816a80b73f2c9298ded212227bc4f68b1f14562bfc5748ad11b3233cc5d991a527f632e46c785cf02ae1b9201bc05b00223f2c6ba803716e22bd441181a993ea2fc48db8b6e806f00dc02d800b00223f2c5ca89ef13ea27245f8812f020105762dc8651076504be7ca87d308ae0f0460541019aea472c780935a81032e544f789c915f22ee43e983cf219e1e5465c868d075a0ae201bc0111aea494c4f78ceb00b627dc4d289ed176627d47578cf318d20f547e5800b01020b6c0e2812d0d321a5c01b90c916e22b745858af510ca037c999846f1c7e0e6a01bc9ef139233ac6ba803721e63a7458781eb15ce3c6c6c787711b8e1dcc0808219111100de4f78cf3006e2be41028ae0810300446ba925313de33ac02d89ed193e2724679800b08623f2c0c9808106860714a3a812f0562217c16a879315f22b845af8ab30d2620146fb4081810243245b88c6f05620ad2040c19308ae002c2188d75005204bc158885f05aa1e4c79282d915f22c3c84d80811bdd04be238846f0d1a0f0c8668c6f177204bc19485cf15962be40de82570755016e02d81a902ba1a340fe41d7801610c47a781d682bb016c0088d75103627bc6798fcb13ee339c50f89f517e231a41ea800b08f6210c13e815d1b3a2b745858af51cf638c45b782c1030a082a0aec27d002235d440d89ef1f9605745678acd0442284c19f415d84fa016c0088d75103627bc67986971f9627dc6738a1f13ea2fc46c7815d040a02ca0aec05b002235d440d86991f9627dc6738a1f15ce0ca40ae8af684fb00440d48aef1efa2d445328a6a8353016c346813e80b7031c02d81a903fb002c218833b03de07b416382ad00f20a84891855d092e35720d4c011018e35d440d89ef19e6016c7e589f7134a07f40d4426596de1f5c7214243a1ee29ac586420b839e365a0fec1ed0c9e38ac5a08b0315aa081457641a9903627b48f489f719ce287c5d989ef19e62d3c5828aef15ae4e6419493fb207232e40d4812e80b7004406383d5252a219c22b805b03af002c19d8bab22463f5414f405b9aea3f2c866881b23d2219c4fb8ce7143e27bc679805b169e2c145778ad7273204bc238832927f606a62e78157905a0eaa09fc2b103d900be81a902b1db60cc4234802e80bf34f458f8ad116421f5c3f191f300be22041ba8376806f27bc6758795177600da096c1c5000a002c23d884317722b84587832910d604b4718928d0582073c0eb40af83fa0b7c0b7801680b7001401ec81f003f27bc328868d041e04fc43188d70289004600f800b0182016c00883b901324ddc343868d0d2600f414882c7055a01e418f82350511026600584410676349c1548d5e8023007c48f89ef19d6016c0088041a39647fc5d49300807b082c5a540118016007c04c805b123e27bc6758157038a27d475789c918d20304029847b07aa233405780110c9e0b1c156827d00f2010418f92670d0e115c1d4880f195227cc1a6401182ae0a440088687007902be48f89f7134a27b464f8dd504161a4c66d81a88083201401e88630626432201ec041177238dc5b8835b15c1004600882d50fa600f45a0401196e22d14170801080b7007c48f89ed193e02bc02d81dd93a2099a02dc1dd015e002c02d83b9003e0304029809104860b1c15681f300f24fc4a064243a6ce0a420eec0af003e247c4f78c6920be2c7c58c8df9162d02be005805b0772007c029833b1a4e09946af8fd512122eac24d80910d220a1a02dc01f123e27dc4d289ed193e27d45f88eaf13de33ac042825f0016071404c815100b602bc121864f04ce2ea48888cb9041e1fc42e78de10d862d6c56c81dd1255099e9b692ae8487097c00f8085123e27b44f78ceb13ea3abc5f88053001602640a8805b015e1e4c048800b1f72103c42f40af815e1f5c81a8528815f37b40028bb3262649049b68c352222) (ReplayFast.packedGroup 6 0xbc7e5881f0d1a324443184570f9e00cc01e4041815a00bc7e5881f13ee339c50f89a513da2ecc4fa8eaf13de33cc008800b08f6210c84880cd00c6039c34386990d2e010434984bb11ea2c6c8838b5f15b22bc45a58a17065211bc43080df150632749998e3f027e1b9410a81cf109a011a020c0ad005e3f2c40f89ef19e627b45d989f7134a424406680e70d0e018c0088681032a0344156833310a2002c060809f00820c941d48a11101a203c38c8ca9256a16d4627830e81cf2ee40968b5280c703340568062819b00bc0569091001600443db80cd1f96207c4f78cf301ce0254156807b15d22b4457f864f13ea2fc463492dd1a721f5c1268177100a365a03dc6db00f60a4c17e40e7916e07b42028f5a819b004436d80ad005e032e34688630f9e0332056c0c7005e3f2c00891cb015a0ac4998881f13ea3abc5f880e717721a1c0689057237502b60638c6c805f0044005802f08820d8c11c92151aee38d405691cb019646d403a81a1276e04543c983ac819708c41c240ad86c638d40058441242a08e40638305236900be12f80110dce002c23d8843000a00bc0e280cb01fe207c4f78c6919e62724056868d0d261a6434b88f516be2b645a584bb08de415c3e980df150632742e78595058223a44b681cf044e177436b81f51b5a1dd209fc851069d03fe065802f000a097c005847b103e27d47578dd50eae472c14b80e7006e2ee2065c02f000a031c40f89ed193e032c0a881dc81971a341658d0526ad00be008802f2396032c63680ad0d0e03fc1b0813f0e7e2faa07fc0d101fe08dc04a413f805e032c0568687000a207c63689ef19e6472c008813f042a08dc04a80d11bda3e5c7188ba915a104fe01780cb015a1a1c002881f18da27d4757825f0022002c23d80ff023b499c18085b1022b2d0c81a8b1681ff010419940d1801610c416f838710bd0106060829107522144156880d0e3e13e495a84c9008102b6002881f13ee26944f68bb313de33cc056800a819700bc8e585f1000a097c005847b25fa207c0e289f513da27dc7578bf119ce064c0738bb919721a6418085b10d6e2d0c5818ad501a2318c19480cb098a2292073c30b1a3502b69bb8e89025a2332031c005103e27dc4d289ed176627bc679868d18de3a240968d70805f00440638005103e00bc0318215046e00b2017cb0521ee2ea4017402d800a0ca440f89f7134a27bc6798c690022002c23d835306ae10140c588b70c9e0254637868d005a3df2031c011018e1b6c3db801501824ad47d187890f9e168c2d08c6f00830dec309402f803e054457f4027943603ac11f86e100ee1e3c17b811e803b002c22080fb05625052008c011003a03fa008c01d004e004448f89ef19d60102008c027002200749bb868d0101009e00e8011018e247c65c89f51a96009c3a5812707423e246c785cf112e0134031903523fe22345a140278022009c00e80c7172a27b40058cb9176627bc6348ceb024e00f47c48d8f005e1b9412f81610c9e02b42348d47016702e45d440ad94562c6458b806fa1de01bc10c884c805f2e544f68bb313ea352c4f7892d0e9632e47c48d8f0dca173c33488d7112e23c4017804d00c72c644468b16804f007400880051bda009c9bb868d01020d84031829a81030474158861f06c9009e0138011024e00740028ded172a27bc3a58ceb19e600a44fa88f918d2210c0409091253e4b745748aff1d92284c52d8ff523ce3ebc18b8980810300740028b951bda009c01e806384be1d2c5ca89ef19d633cc01489ed176624b465c8d8f2072173c37286691266235c478802f15fe059458c403d8d1a3244744801f28d5009e00e8011032611a4005814d24d5007600584310022007401390c9007a0eec042891f168227d44fb85b1075a3abc4d288010f26219418488e508ae12b43278f90807b00740138b71000a00f46ba8af50352494a01ecb712192002c23d825f103e27d4757886517722d043ab80378b620c02013c01d0022049c0058037004e0eec19d916b24a2357c10a80cf01ce2d145a9803d1aa5009e3a583d50016001492989ef19d6009c16d801f00c5009e3a5800524a627bc6758cf3005227241ea85cb010202b415882d5161e32e401340ad800a0f0c8668026806f0074008800b078a00dc19d916b24a2247c6af8215119a27bc06780e719d62d14196803d900a0c5201bc01d002200141ea8b9513de33ac4e4800b0e9633cc0148431007a00dc46680638e962e544f78ceb19e600a465c8d8f1f12173c2ca86e5126625b40b283c7161d00de00583c504be10c409382b103260b5401b403d972a27bc675874b19e600a41e2825f024e1a346488bb9006f00d45a2401d802200f400e8037007a2bd41d08d7514860f54008812724a6367458589ef13ea27b46348cf317e22ecc031813f169e2dbc13287d708be3d5412688050da202b42378471068a479c08a85cf12660c0a031c3d500c6007c5a7403d806e00440598005007902ce0a883d50016076c48f801f119900f60a883d50016018c01e88cc80c71a34005814d16b631bc40f8d050f9e1f7c3ee89ed13ee327c35189a500c500de00880370166007400240b3806e0044059801d801610c462a816122d62eb450d863b0402157422b830f003a324405b853a8167004401b83d5024e055c09f80b28203)))) (q (q (q (ReplayFast.packedGroup 6 0x2c6ec8b128027207c4f78c6919e63294773802f19d600a4009402f900e00ba01cc00b1f12294c922803916c5004e009881e805f201436686cb00b205e2013c4250cd60384497402399d631a4652894912ee3b9c6e9838c802b17042e18014803b10940ad818d17ed005603282d7129e1bbc2758254802727bc4a4881b13de32947738ceb181e4d8c16b883b1f5e0cbc10e834b048d0046178811f0515003621780488017004c00a800d00221124005868d0346052400e82b1276e047c8b8400b80260054005800d0022076c0a0400d802600542248015008200446ba800d01fa1f4c03040158016004c2208011002a008c3db88b7004e018c04a84210476380c71a8ef902cd009e008802e8047004402340158022017400a80130082002c19d802303de07b40fe8851012a0b1c1dd916b045e009c6af402380260cec008800b002a110405d86510b7205744bc8bed00161a3419d8d5f0776333c0eb4015802204f407e800d011a004c1d380411aea002c220833b002a08548b5836b06e23f54666849711b208f41ca40158dfa271c09740138026031c00a80110046004a00ac03d002202ac020810d011a03f48e5868b0191004e03d80110176004c00a80688027004405580fd0652010408680050136231c05d85bb0b7a010408680fd1b1e003404d83bd06ce4a9c1268147002626f44e28471028619a467988fd042e226c64e870080f700f400880bb0156010400280fd027a0034086808d04420ca40838d752396363c3a7913120fe3e2443185bd0b7626e44ea8697028624749998d1901c220aa034c0110082018c08c4041808200440994049861e12ca020c00b002201040248d7700bb00cc04d40498022012400680fd239601740428061802202340648bb90f3e05244ea853113920f3a02ec011009204f48e5800d011a02ec3aa80c88093002c0818011008202ec008808d01361b1c3eb80c901221d543c9800b0882217c1dc8061012a0c7c11a83228083004401e8041008f02ec04d80c90027004400980fc80830104008803d0047472c07e8c6d0562008a020c011011a00f48e580fd008207ec05d4041802200f407e819f177100f60208011007a031c05d8119002a018a020c011015600f4086808d044235d40028329018e02ec04d824d0d8e4fdc686403d8022026c6838151006740d4210402f802a02ea016cceb18d225dc7fa91e701b1005603080c880230044017802d002a00cc998881b13ea3abc01e80410892002c220809f239604543cf879310be3a9411d80948083002c1dd82a30f82044201ec00b077611040e4809d067645ac15180691abe01f403a80c2806700bc005802d088200446c58239242a35dc103881125fa3a44067881b00ba47fc4f7885f0e3e31a40194015805e002c0168441024e004423d88b70892193c00a804100c600f2020d331103627dc4d289ef12ea1a3410792ef23d21af48aa817d0b521d7200ac4490016110445b86db0f6e362c11c8d771c6a3a4400a92b509e62e647d182f708a2168c7278190805b011c0249091008200140178127001611ec99881c5103e27d4757802d25ba4dd45748b1715fe32e47c48d8f0fa64ccc2d886e5105e02b2016c005008e207c4fb89a513ea2fc475789ef19e601249988041005a00bc0938011001611ec218833300f6193c04a82ad10a20c9404c86870d261a6434b80cb0fa63e5422b8d030d02027c9498ea504b2284416782ab060e05bc15d8171002e14642d240ad93ee26944fa8eaf13de33cc05640cb800a2c3c57c8b53206202b61948fef0d861d74070818706a902665dc8e2b168901ee0058431000a011c40f89f51d5e27bc67981c500924cc48488041005a00bc008847b1086045c3c9805d00f605ec0f48169161e2be45a98b452062346c0d283291fde37043ee80cf06220d5471f81cf104e1a6471b404984be0104002800b08f6207c4fa8eaf009202069bb92fd023901260028047038a002c01783c5008200b4008843106662334040864f012a0b1c1568851046e0c7c18d8681044a507c14e827f009202b458790d9013102b65dc8f950d0e115c0894099a5fa472c40f89ed176627d45f88d4b1d5e2d148188b77065238dc400852d1eaa1a647b989188103002c02388cd08620f54002881f13de31a40e2825f008200b4017801108f6210c08b879300ba01ec0bd81e902d22c3c5a29031034a0ca43ab83ad1b82033c5fb87df057a23440e784e30bb901ee1998bb90d0e04fa020c011005a0014023802f0082018c04f8c7480c71edc00581ed012a0ab403d404180160f140a8800b0f6e0df436d8c75103e27d46a581150b62018c02088b7012a08dc18f822926e23aea031c735009209ec697852e808f00b400880c7005e02041588117063a017430f80f6805b011c031802d00221b6c065402d805a011e017800b000a11ec0938046805b1a3400886db0f6e018c43187cf0f124ad400a9451042a00b487b40478d1a011c6374063800a1a34063802f024e002c23d8863008f1f7c3ee8e1319f63a1443381ab03121d72020c00b18fe110c25181d101ca264487c827e8067193c99c402f802200bc0568041006631b479c800b08820acc04c833b092e0ff47ea81691d1a017404a811680670104056802f002200cc0fe803d813e080a019c0110016010436d87b7015a) (ReplayFast.packedGroup 6 0x17cc440873280d711b4026401d8026031c02280bb0cc2097c04d87d70156041c23d81270652009c06485b10e8234145df86990f5a1ebc518846d0d86243c4d18eaf003901367c48d8f19621b92022c0130136341c009809b01921d042d8825f0fae02ac08380c708f60134054806b0842011403689d503020afc003911111a101ae0098143009a02a4063809b0192028407e87410b62097c3eb80ab020e11ec1948f891b1e32c443188650b9e0c044eb89d513ba245c65289a51f0e42bc03582d6809b004c04d87d7026a004c09380c70136050c06480a101fa1d042d885cb04be1f5c373810708f63e246c78cb110c621942ca85cf0602253c44b89d713aa27740268ee5194a269403584ee8053363c01440899a6628da033d0af1f1e010665c86e521ae11b2014d0af002a40340a28040803b0afc1f18800802b42bc8068dd308d9004e009801501a2031405680c3171a0ebc4f68bb30652007403d824d0f3a042c0848b8d13da27d45f88d0519620614452401d84be059c00ac08900264b5c00e8a27034e2c345678ae724a63414080824d13da1a6434b8805100e2ecc00a401d8112004c23d92d70052019c6c892a70fae341462f81c513de27d419486990d2e11bc6528eaf003a1b94857800708d9022612f801325ae11ec04490f7034e2c34567848910c6207462f847108de1a5c4fa89f70b9e19a47578bf119ce225c4aa80370602014414686b7070204da044c25f00264b5c23d81c5103e27bc6528f8f215e32e40448d8f1f12435c5574089903e27d4757873f0fae317c003846f008101ae2ac866520d6211c3c9856701aa1aec03c868702d20552009c08900d603140cc801300f602b45cb89f517e246dc066876f0db60ca44f68bb3049a0e245db81b513de33cc95380d1026632c46c78f551c5a1b943688729016234a404f904480d70224093847b005300a451390f7034e2c34573848910c6494c62f824d0d321a5c4f789f513ee11bc33486e5194a3abc5f889a512aa3124003828d08da16c43338269109500a605280670fae1224014406795ee0ca43ac8d8f003a01ac7c48cb9155e1eb40334029814a4a9c5cb87d718be27bc4fa89f710c632947578bf1134a1a6434b8f8f215e001c0e280290f8d038e4cc8cac8113097c23d816308f6001412f808921ee069c5868863103a317c4fa8eaf006e2c0a020c46d11a20102044c005038a049c23d92fd103e27bc6528f8f13ee26948578cb90112363c7c4875d01c62aba044c81f13ee26944fa8eaf0fae317c003808882db036c0b5cc5f0159059e23d8163808602b439f914d0b62317c0a0816313e9059665290c1026205fa0b0c91719be0d5c40f80aa82bb32944e488470ee2193c1c5415782522cb20aac191023e0a4c33682fa82a321042318296829b0b4403c414984a20a520a3c1df045a11b20a1c01301d1002e00581e48063002c01841418016408209fc00b19ad04f600581548267002c849412f801635b2096c00b1c91047600583188237002c0b941178016265a08ac00b0495044e0058d2c8223002c13c4103801630a207fc00b264903de005827281e3002c6c440ef80160822074c00b0235039e005936481c3002c93f40db8016298a06cc00b25b503460058a52819b002c5bf40cb801603c2063c00b01dd03160058b128187002c57240bf80162d5a056c00b16f502660058b62812b002c342408d80162dd203dc00b15f9018e0058b26808b104c195866701b624ba009c01316162dbc04287d70016317c5ba8b9710c606e44f78ca5215e27d45f88eaf148632c42448f8f000e0114014c50705c60bac4aa80288093002c7af8b74807b20744318e5313de18bc927401585320e22009c00b0026172c0428e17103a27bc4f68ceb194a27245d98d3d00922dec034806d1dce3e3c3d38e6d048232e466b864f05aa2ddc03d805b247e30a48f4803d00c6201400a407b85ba301c55740498016021440e89ef19d634f44fa8bf11c2e1b1c1c18049063248148588ca51dce3e3c42240498016021440e89f517e2253436383831d5e27bc70b847b00921f5c43192e90d32173c2ca890d12ae0ca45358977018a17ca024c085103a27b44fa8bf113de33ac69e8bb3194a3b9c7c7804880d31ec4033c6651ca50196149819080c7327c34a871480c31ecc42482c10df901662348a2c8093301c0bf404780162dd45bf826f017e0f3c5dc8f9505ce16346d681b90421010e0058b48808303a4400403d8ea2207c4f78ca51092211c0c78ee713da327c5d98cf319d60b5c2838693190a05b401e86fd05860d5a01ec21b11da09b2017c043165100b65ef848308ca0e62011c187110d004e00280850026023405d80231242275400580ef0f4e02ac08383292072363c013802d005e2814447897d007a11b414085bd00b100f6211822322f500be773900d08d900b637281450b16451a011c00b0026023407780bb0156041c652900d0f4e211c6e98ceb0b9a33cc6348023061a0362014ca590519004e0098b05072e002c0098b57169e2c1451b8e6d172a199433389ef13da32945d98ee7197211b412480668027004c585800500162dd492b881f13de329460890af201a32e41078d8f0089004e002802d00520214009402d800a002c0ec8029041227bc4a48a5319720ca47c48d8f0dca21347e4802c8053)) (q (ReplayFast.packedGroup 6 0x4cec349802f07462b62017c005000200641c78071008a4bf440d933b0d1a27bc6528239007e01640528dd7005e1b6c3c9807500e6018c38f403f8002006402292fd103627d4757825f08f600fc0404045874604ba010c68d009a050200cc01924f24da42348020803300140358207014a006408b8fe68033001497e806b040e206c23d816d0032029499d8687047200041c781210e3e4ad4053804508a2064493992e2814f1e24052cbe1022101ae97e813f08d2206c64889ef00d6329462f80f6813300142bc85770245022e1d0807a810f01ec1db80c281072b741da8b30801f003c00240718746030a036c6fd238901661d18ad6804300049b68b1b162e219c1bc8f1e803327bc6348021185a0062025ca1f003100a6002900f039a05342f64025802620744f78c6902b6020c2ee4021946e228c58c401999be0132004c81f194e3d7a000c001001202b406c8c5e8013000485b8a4b0012291c59092fd0049002613b800182da00044e8801880034bf4004881d003227dc6738cdf0be211ec01080010099008602c804a80130014014881d13ee339c00c800926761a1c8ff806d143e01c436d808700ea01cc21f802101161e4c74a811f1c6a362c031809f0e31022e5ce881c80430014010823302ea38d49738fd505bd021e7f3804501820254148407193de3294304811280db001406589ef194a0eec5f0802f00e610fc07a81e9242a2412017c02f1fce0112017cdbf005d018e95a80a709f1012e4f68bb313de11a40594045800a01dc36d80e505fe3a541308021234216d4178402f800a452c03c8095047600140cd8372805320740178009005227dc6738cdf08f6287c026402f801200a440e89f7134a339c4f78ca5003200bc50f8adf168642cc8888cb900e2213a017c009005e006201fc005077208e417280fb1fce072a017c029103a27dc6738a1f103a1fa44f78ca5218204c465886e511ae24040a389ed176627bc4968ca51db606bc198846920560f948398148803300bc00c926a805f1cfc5904019903a00640098b1913ee26944f78ca518d228ac590847b01ce29546cd82c5201a109c0c581870bae3ba436188050b620d7a00cc00916422c5c62f802915a220744fa8eaf13de32945158b2108f616c4682803700323fbc34c804b03660102014c0050776187c65d40198fae359a004c009003202b4031808d01321b1c39c8331103a27bc4f685f512ed00660048dcb001204fc9b4881f13de329419b89f517e21ce40e08164801300242f88018801300245b78b1f14861822004c81f13ee26944f68bb313de3294004802f148e2c845a88029066e19848608f8900d2376c19880a4805f207c4fa8bf113de329467586c70e7207040308165027d00a640f89f7134a27bc6528c6913f21ce45908b51066e295433090c10262376c500846d05ae1bcc37a86e90dca09d42ea8865101220ec17482ed03fd00262f88019001204fc80d92f113de33ac69e89ed176627d45f8802916de0bbc57a4029994a0cdc014933700d24304098833123aa1a5c51d4029994a00a200cc0d1015a018c04680db0e721b1c198843b103a27bc4f6892d176632444328c3b225a04c48158edb010e15f405c83d9120e236c25f803f22a2091a004c009027e2e14206847b216e20746f889ef13f23f146758ca5112634f4625848b091a1df42b6846d10f9002609f802f20be2e1400283b904be17c440e89ef13ea27b45f8800900da2034407809300ee0b4c072806706fe006417f86030e0900266758d3d194a2a3c7808105250e004c6528849082a105c67585cb008a1bec37e8569064e12fc10682d711ce0024458406d800a0ee43b3881d13de33ac69e89ed176624b4652806d16de1fa46588131066240ac76d84690dca094483988d712020f2a036c005103a27b45d989ef194a0cdc0368405082e074c409832701164cdc03481310d2e02968ea8aae811720744f78ca5066e27b45d989f517e240e40bf406d903a27bc6528f3e80d7001407c91dd05a20b4c0f9406785a609841bf404d802619541cf4045800a32946758dcf16ee01840b2402f966628bc5988b150e72155c4f789f5194a2fc4014c33702c9004e1a38005800a04ac0098005004f04b40b54013800a054c00992fd103a27bc4fa8cdf194a3abc0e28f6f005e1a642d88aa300cd004e76b8005800a004a00ec42d17410056343815c8027004c04d83a50026007408c809b0fae032c05580c7002a02a401380bb0cc2037c19480f3125e21942028457096212bc7a38390804f0054009801d0232026c3eb80cb0286031c079886508ae032404f80a101fa1b6c2fc880f004e022c7a38f5907fa29848214027901e345c15382f908063d1c25a40158be2004c00e811901364a9c08687d7028602ac08380c708f6049c1948d8f10ca115c23880290176198401380151a0a03b434b8c49000e28ea00ac24d0fae32c40268669002a25545028e27051900a6009809b018e032404f80a101fa1b6c2fc880f0052345438d8719142213dc8c240298c3e413415280e2803b097c00980450176007405480130156037c06386610136041c23d8329004e01ac3a08d05036e1a644eb8a05005101ae06380ab0cc2037c194892f0846009c04d87d7020e01ac806886310ca281434c869708de25f471381610b2a158c87f82cd12ae) (ReplayFast.packedGroup 6 0xbc162847b025e138406f8e6d1b1e02f40208b6f030a0372008c00b000e004400cc33d25e227bc4fb89f919be33ac65289a5112634f400bc11d000e04bc0f09205051e33dc549825a80230004034805f0026005c033805b0f260b4403c801d05420c3c05b853a801f2f7c0bf400b8022001c00c881d13de27dc4d28ca5001603fc6eb8007025e2904231800f10ca07843f886c28023002c008801f88f600fc40d401180222a3c0058d7d0002198446640118002002c466801106a2005e0008013000e016c022864f1ca5004e23982a701b10046000800b119a11ec12f800707aa04bc022881d13de27dc6758ca519ce269469e800f09c232e47368d9b0f5a363c33480230116226c02881388017002c008813c8017004c7808001019a0854008800b103627bc4fa8ceb17e201b2009c00100d2017c021804f002603cc00880a31af5004600880171a6e2dbc0018b70802f0044780800b000e0004034805f0086013c04980cd0026085407980451ca6005c32782af01ce01f4029809105e2015413182608023002c0038001008a394c40e864f13de32944248405006a3224000800b000e0114729864f103a27bc6528849080a00d46758d3d0b9619546528849080a193c00085f104be01a402d801f13760a9c36290cb0f2201fc15b8010806b01a4021804f0126033400980f5011e039c04b85e30a8e181c26a40319e02001c5b890c9010600f200fcca51092063c67586fd00c215a405985370b9207dc4bb4017903a27bc6758ca50dfa0122005c7a716de2a3c3c980010fae317c2318b3118de002a009c0b901c5002e034805f0086013c04980b901c603d416980f302b23dc405784f11f75001e00380ad000e002c0968c5e801f1e9c92b400985a60b44046805900f1001e00480070016003c12e808522fa055a007c00f000e028c000803b009a03ac055400f8016002400380ff020611f452040098002002c00380090146054493c8035263233b4081400980e6001c000806901b600e404e80b1008e1e4c070808700d6026407282d306d213c417a4007806e002c7b08031000e195400083d5103e00240428d9b13de16e41628c690bae17540d68c91031615ac23180a6800f00dc018800b1ec2003c00391cb043e219452a84631d01003e0058037006217c400f8017110a2e3c33089ef13da27e41078c691766224c61d8012800f00040078037036202a40058f61006217c440e89ef13ea27b44fc8c691d5e2fc45d988931ede1a1c008864f1aa2394c16280850016354400083d501123e2434b801321a62bac5998007030a511c05340858016052a01bc031001e0004034803b01da013406a840501d6029497e80d31aa21e4c38f8797256a13cc97f84bd017d00c6007800b0002036c0398031195a29147b0897b013e0b4432780ef1ca61e4c05d400f801e02142f8800b01fe2904330881b041e27bc4f689f713f231a45d989a51126376c009c127073a118c432801308b1003e005800100d201cc0078cad148a00dc2bd879301c2021c0468a1b01ae290475a80b78dc602da002c339000903d60e9800481e7078c00240b582760012018c031000901fe03f8004812f025c002405580aa0012009c013016903be226800481db4d4c00240eb82420012073c15f0009038e14f800481bf004c1b7404f809e001206dc2070009036631d800481ab0a8c00240cd83060012062c1f1000903061a08004811f023c00240bf81d6001205dcb830009024e049800481734f7c00240b380260832058ce07000902ae49180048153084c00240a78026109a052cde70009027694d8004811b4b0c002408b8026221a043c435000902066bb800480ef3974002407581f60012039c0f9000901be5d5800480d30cec002405f8856001202cc23b0009013611c8004808f08ac00240438772001201dc3bf000900e6002800106760ec45c2911e806f001407c800b00020cec0078cad1ec2193c0fc4035800a0cec36d81b10426164a00fc4631109005e83b8aee801700141dd8001067610ac00f836d019e4d4c928803500f602fc00b8759001500d60028017000210ac19d801f26a611ec0939331024a206a00bc0050776000419d842b003e0db404e80eb05460abc9a9807706d6093c27984d5019624147ce81e722d2005c257853f0a32120200fc0050072000401a803724a202fc6ba83d5003e03ba01cc005000200d401b9251017e023403d80d11aea0eec215833b01de032c4f789ed1f3a33ac63489c9008e32e402180391f12363c02d86e50c9e01ba01bc005006a35d4000925108f6247c4f789f7194a269401b804d0076008e009800107aa290c92b8dd70b62354480680230d85013602c8b4107e239b201bc013123e27d47578d7500020f5451b8aef169e013459d811519961e9c0348667084e034a01ac037011a0014000804301a2097c1dd842b024e00d40b54037800a004c000847b24a2021448f89ef19d632944fa8eaf19be233412f811b1a7a19846eb836f0f4e00dc02f406b810a206c4f68c9f07260d72031c00501a6477c6e44019823a0ed409740018002006485b839d149501661d08aec809b0e84577403f820603fc3498129028100be0438c03076e02f200cc0190002022c00080192662206c4f789f5194a352c0e38131218244448598041038628ca00cc0010032))) (q (q (ReplayFast.packedGroup 4 0x440e89f719ce001400380810026016c3278a1f00123df46c78cb9041e19a45a88aef000e2b5c40e89ed176627d45f884cd14d63d5439886d10e3a042439340098002016c3278e530f2600140038067001233f40144011810e01a403b83fb02d24e5a007c007000201a423381d5080a033c05a400b800e20744fb8ce7009500160058005004d002e00280ad0002017c00380cb18be115c06c806f1e8e12cc25880430375001600a80051e022a3c0058007002e0cf40188011104207e44ec8dc913de27d432d865d083e00ac5f882d7001e00b45bb4015800a3c04547800b000e005c19e882113de00647808a8f16de2dc486480151d150066003800100d2043c03140118016001c19e80111661005e002800b000e11ec7e5882113ea2fc49118011904227bc6758d3d194a3c04547800b00020f540fc80d300c215a40c780a6800b002c0038019000a11ec00580071f964bc466f89ef19d634f40104005800e002c40d89ef13ee27e466f8ceb194a26944498d3d002e0014008801e800b00040058011000a001c00c400580d2017c05180ab000a286c05b4011800e002c40d89ef13ee27e466f8ceb194a26944498d3d0022005e19e80168023002c00880ff103627bc6758d3d13ee26944fa8bf1194a337c000801300b6193c6a88007108e) (ReplayFast.packedGroup 3 0x2047e54003800a0024933800308ae002a001d31900064e32005c001000e017c04080d900de06ec065860e8013001400080690012028c64340098012053c23d800b001320744fc889313ee339c66f8005000e000400480151ede1a1c50f80170022115c5258c5f003630ec5498adf001e1b9200bc6db01ca1ee40ac84bd032214fc0b840158012172c00286db000220744fb8ce713de329400383d508f6020400981b100b60984054864f01e2287c729815b0f260b14806808b004a05ec26b828500f205c40728190801300540a580050db6001c000806900120a9c00b8087016a3dc403a8fe6802f1b6c3dc81d0802b)) (q (ReplayFast.packedGroup 2 0xc8400b8095033a065c032800c8013000402e400581820b44002801300b5001e000809b01d202040194005800204d2001c0c700034bf40038003018603440028001015a01c441089f513da2fc45d981330282317c0968471010201ec126818514d60d1417987308007000c0028009000e015a004c001000e) (ReplayFast.packedGroup 1 0x204ac000809b1a0e0004001809b0192001405080fc800b000404d83a50002026c00380e9013e03143eb80050012004c065826100b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h27 h44 h48 h56 h58 h59 h61 h63 h64 h91 h100 h105 h112 h115 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u56 Z2884 56) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R Z2196 u59 59)⟩,⟨⟨(R u7 Z293 7),Z3321,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z3965,Z999,Z999⟩,Z1590,(R Z2378 u112 112)⟩,⟨⟨Z471,Z3519,Z471,Z471⟩,⟨(R u71 Z1153 71),Z4050,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1745 u100 100),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3713,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1339 27),Z4165,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z1952,Z2736⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3904,Z860,Z860⟩,Z1497,Z2259⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1627,(R u63 Z2399 63)⟩,⟨⟨(R Z524 u91 91),Z3574,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1212 u120 120),(R Z4084 u115 115),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1800,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3760,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1384 27),(R u71 Z2003 71),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3922,Z896,Z896⟩,Z1520,Z2311⟩,⟨⟨(R u65 Z396 65),Z3422,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z563,Z3618,Z563,Z563⟩,⟨(R u121 Z1260 121),(R Z4106 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,(R u56 Z2653 56)⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R u57 Z2078 57),Z2796⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u63 Z3231 63),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3945,Z952,Z952⟩,(R u27 Z1540 27),(R u48 Z2341 48)⟩,⟨⟨Z440,Z3470,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4027,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,(R u121 Z2531 121)⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,⟨Z1298,Z4129,Z1298,Z1298⟩,(R u6 Z1915 6),(R (R (R Z2694 u100 100) u115 115) u120 120)⟩,⟨⟨(R u48 Z758 48),Z3835,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1451 u61 61),Z2156,(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2928 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1483,Z2206⟩,⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,Z1608,(R u48 Z2383 48)⟩,⟨⟨(R u27 Z477 27),Z3525,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,Z4054,Z1163,Z1163⟩,Z1751,Z2571⟩,⟨⟨(R u6 Z648 6),Z3719,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1967 7),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3085,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3908,Z872,Z872⟩,Z1505,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,(R Z3991 u100 100),Z1048,Z1048⟩,Z1632,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4090 u100 100),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1821 u44 44),Z2613⟩,⟨⟨(R u7 Z691 7),Z3764,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1388,(R u56 (R u48 Z2019 48) 56),(R u56 Z2765 56)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3180 u58 58) u61 61) u64 64),Z141,Z141⟩,⟨(R u27 Z903 27),(R Z3928 u115 115),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1526,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3432,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),(R u57 Z2493 57)⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,⟨Z1275,(R Z4111 u100 100),Z1275,Z1275⟩,Z1886,Z2657⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,Z2086,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3951,Z972,Z972⟩,(R u63 (R u27 Z1547 27) 63),Z2346⟩,⟨⟨Z448,Z3488,Z448,Z448⟩,⟨(R u7 Z1126 7),Z4034,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,Z2542⟩,⟨⟨Z616,Z3666,Z616,Z616⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,(R u6 Z1923 6),Z2703⟩,⟨⟨Z777,Z3841,Z777,Z777⟩,Z1456,(R (R Z2166 u105 105) u122 122),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2943 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z3896,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,(R Z2217 u105 105)⟩,⟨⟨(R u71 Z309 71),Z3337,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3975,Z1022,Z1022⟩,(R Z1613 u64 64),(R u48 Z2387 48)⟩,⟨⟨(R u27 Z490 27),Z3550,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u56 Z1176 56),Z4060,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1763,Z2579⟩,⟨⟨(R u70 Z661 70),Z3733,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1376 27),(R u7 Z1976 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3095,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3914,Z878,Z878⟩,Z1511,Z2283⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3995,Z1057,Z1057⟩,Z1636,(R Z2434 u127 127)⟩,⟨⟨Z544,Z3596,Z544,Z544⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4095,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3776,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,(R u56 (R u48 Z2028 48) 56),Z2770⟩⟩,⟨⟨⟨Z164,Z3198,Z164,Z164⟩,⟨(R u27 Z913 27),Z3934,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1531,(R u48 Z2330 48)⟩,⟨⟨Z424,Z3437,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),(R u57 Z2502 57)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,⟨Z1286,(R Z4117 u115 115),Z1286,Z1286⟩,Z1895,Z2661⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,(R Z1425 u91 91),Z2126,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3311 u112 112) u120 120) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z977,(R Z3955 u100 100),Z977,Z977⟩,(R u63 (R u27 Z1553 27) 63),Z2361⟩,⟨⟨Z454,Z3501,Z454,Z454⟩,⟨Z1132,Z4038,Z1132,Z1132⟩,Z1724,Z2551⟩,⟨⟨Z625,Z3697,Z625,Z625⟩,⟨(R Z1320 u122 122),Z4148,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨(R Z791 u112 112),Z3860,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1462,Z2170,(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3900,Z849,Z849⟩,Z1492,Z2221⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3981,Z1032,Z1032⟩,Z1621,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z504,Z3568,Z504,Z504⟩,⟨Z1190,Z4079,Z1190,Z1190⟩,Z1783,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3742,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1380 27),(R u71 Z1997 71),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3099 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3918,Z886,Z886⟩,Z1516,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R u48 Z2450 48)⟩,⟨⟨(R Z553 u44 44),Z3613,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4100,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),Z2649⟩,⟨⟨(R u7 Z706 7),Z3783,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R u57 Z2070 57),Z2785⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3205 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z3941,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u27 Z1535 27),Z2335⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1695,Z2511⟩,⟨⟨Z596,Z3652,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4123,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,(R u56 Z2665 56)⟩,⟨⟨(R u48 Z749 48),Z3829,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1431,(R (R Z2141 u44 44) u58 58),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3959,Z992,Z992⟩,(R (R Z1586 u91 91) u127 127),Z2372⟩,⟨⟨Z463,Z3512,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1741 u100 100),Z2560⟩,⟨⟨(R Z632 u69 69),Z3707,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u27 Z1328 27),(R Z4155 u115 115),(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1946 70),Z2729⟩,⟨⟨(R u1 Z802 1),Z3864,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,(R (R Z2191 u44 44) u59 59),(R u56 Z2869 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u56 Z2885 56) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),Z2202⟩,⟨⟨(R u7 Z294 7),Z3323,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,Z1593,(R Z2379 u112 112)⟩,⟨⟨Z472,Z3521,Z472,Z472⟩,⟨(R u71 Z1155 71),(R Z4051 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3715,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1343 27),Z1958,Z2739⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3905,Z863,Z863⟩,Z1499,Z2265⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1628,(R u63 Z2401 63)⟩,⟨⟨(R Z525 u91 91),Z3575,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1213 u120 120),Z4085,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1803,Z2606⟩,⟨⟨(R u70 Z679 70),Z3761,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1385 27),(R u71 Z2004 71),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3925,Z898,Z898⟩,Z1522,Z2317⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z566,Z3619,Z566,Z566⟩,⟨(R u121 Z1261 121),(R (R Z4107 u100 100) u115 115),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z721 71),Z3791,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,(R u57 Z2080 57),Z2797⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z3946,Z954,Z954⟩,(R u63 (R u27 Z1541 27) 63),(R u48 Z2342 48)⟩,⟨⟨Z442,Z3471,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,(R u121 Z2532 121)⟩,⟨⟨Z610,Z3660,Z610,Z610⟩,⟨Z1301,Z4130,Z1301,Z1301⟩,(R u6 Z1918 6),(R (R (R Z2696 u100 100) u115 115) u120 120)⟩,⟨⟨Z760,Z3837,Z760,Z760⟩,(R Z1453 u61 61),Z2158,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1484,Z2213⟩,⟨⟨(R u71 Z302 71),Z3331,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,(R Z1609 u64 64),(R u48 Z2384 48)⟩,⟨⟨(R u27 Z480 27),Z3536,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1168,Z4056,Z1168,Z1168⟩,Z1752,Z2573⟩,⟨⟨(R u6 Z650 6),Z3721,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1968 7),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3086,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3911,Z873,Z873⟩,Z1508,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3992 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1633,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z529,Z3589,Z529,Z529⟩,⟨(R u57 Z1223 57),Z4091,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1823 u44 44),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3767,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R u48 Z2022 48),(R u56 Z2766 56)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3181 u58 58) u61 61) u64 64),Z161,Z161⟩,⟨Z905,Z3929,Z905,Z905⟩,Z1528,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z411 65),Z3433,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨Z575,Z3635,Z575,Z575⟩,⟨Z1277,Z4113,Z1277,Z1277⟩,Z1889,(R u56 Z2658 56)⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,Z2117,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3952,Z973,Z973⟩,(R u63 Z1549 63),Z2348⟩,⟨⟨Z450,Z3489,Z450,Z450⟩,⟨(R u7 Z1127 7),Z4035,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1715,Z2545⟩,⟨⟨Z618,Z3668,Z618,Z618⟩,⟨(R Z1317 u122 122),Z4137,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),Z2707⟩,⟨⟨(R Z787 u112 112),Z3854,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1457,(R (R Z2167 u105 105) u122 122),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3897,Z840,Z840⟩,Z1488,(R Z2218 u105 105)⟩,⟨⟨(R u71 Z310 71),Z3339,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3976,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1614,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨(R u27 Z493 27),Z3563,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u56 Z1178 56),Z4061,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1768,Z2580⟩,⟨⟨(R u70 Z664 70),Z3735,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1377 27),(R u7 Z1977 7),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,(R Z3915 u100 100),Z880,Z880⟩,Z1512,Z2287⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3996,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,(R u48 Z2437 48)⟩,⟨⟨(R Z550 u44 44),Z3598,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4096 u115 115),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3778,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1393,(R (R (R Z2062 u100 100) u112 112) u120 120),Z2771⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3199,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z916 27),Z3935,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1532,(R u48 Z2331 48)⟩,⟨⟨Z425,Z3439,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4019,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),(R u57 Z2503 57)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),Z2662⟩,⟨⟨Z739,Z3826,Z739,Z739⟩,(R Z1426 u91 91),Z2135,(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3313 u112 112) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,(R Z3956 u100 100),Z981,Z981⟩,Z1562,Z2362⟩,⟨⟨Z457,Z3508,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4039,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2553⟩,⟨⟨(R Z627 u69 69),Z3699,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,Z2181,(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3901,Z854,Z854⟩,Z1493,(R Z2222 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3982,Z1034,Z1034⟩,Z1622,(R u63 Z2394 63)⟩,⟨⟨Z507,Z3569,Z507,Z507⟩,⟨Z1191,Z4080,Z1191,Z1191⟩,(R (R Z1795 u100 100) u115 115),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1381 27),(R u71 Z1999 71),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3100 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3919,Z889,Z889⟩,Z1517,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3413,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z554,Z3614,Z554,Z554⟩,⟨(R u121 Z1249 121),(R Z4102 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1875 u5 5),Z2650⟩,⟨⟨Z709,Z3784,Z709,Z709⟩,Z1413,(R u57 Z2072 57),Z2786⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3206 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3942,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1537,Z2337⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,Z1696,(R u121 Z2519 121)⟩,⟨⟨Z599,Z3653,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4125,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1909 6),(R u56 Z2666 56)⟩,⟨⟨Z751,Z3830,Z751,Z751⟩,Z1439,(R Z2142 u58 58),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z3960,Z993,Z993⟩,Z1587,Z2374⟩,⟨⟨Z466,Z3514,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1742 u100 100),(R Z2562 u58 58)⟩,⟨⟨Z633,Z3708,Z633,Z633⟩,⟨(R u27 Z1333 27),(R Z4156 u115 115),(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1949 70),Z2730⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1476 u125 125),(R (R Z2193 u44 44) u59 59),(R (R u56 Z2880 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2926 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,Z2203⟩,⟨⟨(R u7 Z295 7),Z3326,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,(R Z3967 u115 115),Z1001,Z1001⟩,Z1595,(R Z2381 u112 112)⟩,⟨⟨Z473,Z3522,Z473,Z473⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1748,Z2568⟩,⟨⟨(R u6 Z644 6),Z3716,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1962 7),Z2742⟩⟩,⟨⟨⟨Z35,Z3083,Z35,Z35⟩,⟨Z866,Z3906,Z866,Z866⟩,Z1500,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3989,Z1043,Z1043⟩,Z1629,Z2419⟩,⟨⟨(R Z526 u91 91),Z3577,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1214 u120 120),Z4087,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1812,Z2607⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,Z1386,Z2005,Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3926,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1523,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3425,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2488⟩,⟨⟨Z568,Z3620,Z568,Z568⟩,⟨(R Z1263 u91 91),(R Z4108 u100 100),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1883,Z2655⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,(R u57 Z2081 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3947,Z957,Z957⟩,(R u63 Z1543 63),(R u48 Z2343 48)⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,(R Z2537 u115 115)⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,⟨Z1303,Z4133,Z1303,Z1303⟩,(R u6 Z1920 6),(R (R (R Z2698 u100 100) u115 115) u120 120)⟩,⟨⟨Z768,Z3839,Z768,Z768⟩,(R Z1454 u61 61),Z2161,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2936 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z834 65),Z3881,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1485,Z2214⟩,⟨⟨(R u71 Z303 71),Z3333,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z3973,Z1009,Z1009⟩,(R Z1610 u64 64),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z481,Z3545,Z481,Z481⟩,⟨(R u56 Z1170 56),(R Z4057 u115 115),(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1754,Z2574⟩,⟨⟨(R u6 Z651 6),Z3722,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1348 27) u59 59),(R u7 Z1973 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3087,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3912,Z875,Z875⟩,Z1509,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3993,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z532,Z3591,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4092,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1824 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3773,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,(R u56 Z2023 56),(R u56 Z2767 56)⟩⟩,⟨⟨⟨Z162,(R (R Z3183 u58 58) u61 61),Z162,Z162⟩,⟨(R u27 Z907 27),Z3930,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1529,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z417 u105 105),Z3434,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1676 65),(R u57 Z2497 57)⟩,⟨⟨Z576,Z3639,Z576,Z576⟩,⟨Z1280,Z4114,Z1280,Z1280⟩,Z1890,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1422 u91 91),Z2122,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z975,Z3953,Z975,Z975⟩,(R u63 Z1550 63),Z2354⟩,⟨⟨Z451,Z3491,Z451,Z451⟩,⟨(R u7 Z1129 7),(R Z4036 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,Z2547⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨(R Z1318 u122 122),Z4138,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2712⟩,⟨⟨(R Z789 u112 112),Z3858,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1459,(R (R Z2168 u105 105) u122 122),(R (R (R Z2854 u115 115) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3028 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3898,Z845,Z845⟩,Z1490,(R Z2219 u105 105)⟩,⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1617,(R u48 Z2389 48)⟩,⟨⟨Z496,Z3564,Z496,Z496⟩,⟨(R u56 Z1181 56),Z4077,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1769,Z2583⟩,⟨⟨(R u70 Z667 70),Z3737,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1378 27),(R u7 Z1978 7),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,(R Z3916 u100 100),Z882,Z882⟩,Z1513,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u48 Z2439 48)⟩,⟨⟨(R Z551 u44 44),Z3602,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4097,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1866,Z2647⟩,⟨⟨(R u7 Z703 7),Z3780,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1394,(R (R (R Z2063 u100 100) u112 112) u120 120),Z2778⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3200,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z921,Z3936,Z921,Z921⟩,Z1533,(R u48 Z2332 48)⟩,⟨⟨Z427,Z3441,Z427,Z427⟩,⟨(R u70 Z1100 70),(R Z4020 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1687 u105 105),(R u57 Z2505 57)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),Z2663⟩,⟨⟨Z745,Z3827,Z745,Z745⟩,Z1428,(R (R Z2138 u44 44) u58 58),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3314 u112 112) u120 120) u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3957,Z989,Z989⟩,Z1563,Z2363⟩,⟨⟨Z459,Z3509,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,Z2554⟩,⟨⟨(R Z628 u69 69),Z3701,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1323 27),Z4151,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u70 Z1941 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3862,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2183,(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3902,Z856,Z856⟩,Z1494,Z2252⟩,⟨⟨Z315,Z3357,Z315,Z315⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,Z1625,(R u63 Z2396 63)⟩,⟨⟨Z513,Z3570,Z513,Z513⟩,⟨Z1194,Z4081,Z1194,Z1194⟩,(R (R Z1796 u100 100) u115 115),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3758,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1382 27),(R u71 Z2000 71),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3101 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3920,Z892,Z892⟩,Z1518,Z2304⟩,⟨⟨(R u1 Z386 1),Z3415,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),(R Z4003 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,⟨(R u121 Z1251 121),(R Z4103 u100 100),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1878 u5 5),Z2651⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,(R u57 Z2074 57),Z2787⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3207 u122 122) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3943,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u63 Z1538 63),Z2339⟩,⟨⟨Z434,Z3467,Z434,Z434⟩,⟨Z1110,Z4025,Z1110,Z1110⟩,Z1698,(R u121 Z2522 121)⟩,⟨⟨(R Z601 u5 5),Z3654,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,(R Z4126 u115 115),Z1296,Z1296⟩,(R u6 Z1912 6),Z2667⟩,⟨⟨(R u48 Z752 48),Z3831,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1440,(R (R Z2143 u44 44) u58 58),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3961,Z995,Z995⟩,Z1588,(R Z2376 u112 112)⟩,⟨⟨Z468,Z3515,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1743 u100 100),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3710,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1334 27),Z4159,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1950 70),Z2732⟩,⟨⟨(R u1 Z811 1),Z3868,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),(R (R Z2194 u44 44) u59 59),(R (R u56 Z2881 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2927 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1482,Z2204⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3327,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z3968 u115 115),Z1002,Z1002⟩,Z1601,Z2382⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨Z1158,Z4053,Z1158,Z1158⟩,Z1749,Z2570⟩,⟨⟨(R u6 Z647 6),Z3718,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1965 7),Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3084,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3907,Z868,Z868⟩,Z1502,(R Z2273 u100 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3990,Z1045,Z1045⟩,Z1631,Z2421⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,(R Z1820 u44 44),Z2610⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,Z1387,(R u48 Z2016 48),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,(R Z3927 u115 115),Z902,Z902⟩,Z1525,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1656 1),(R u57 Z2490 57)⟩,⟨⟨Z569,Z3632,Z569,Z569⟩,⟨Z1269,(R Z4110 u100 100),Z1269,Z1269⟩,Z1884,Z2656⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,(R u57 Z2083 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z3948,Z963,Z963⟩,(R u63 Z1544 63),(R u48 Z2345 48)⟩,⟨⟨Z446,Z3486,Z446,Z446⟩,⟨(R u7 Z1124 7),Z4032,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,Z2541⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,⟨Z1307,(R Z4134 u115 115),Z1307,Z1307⟩,(R u6 Z1921 6),Z2700⟩,⟨⟨Z771,Z3840,Z771,Z771⟩,Z1455,(R (R Z2164 u105 105) u122 122),(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2938 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3895,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,Z2215⟩,⟨⟨(R u71 Z308 71),Z3335,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,(R Z1612 u64 64),(R u48 Z2386 48)⟩,⟨⟨(R u27 Z484 27),Z3546,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u56 Z1172 56),Z4058,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1760,Z2577⟩,⟨⟨(R u6 Z653 6),Z3724,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u7 Z1974 7),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3088,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3913,Z876,Z876⟩,Z1510,Z2278⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R Z1056 u69 69),Z3994,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1635,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z533,Z3593,Z533,Z533⟩,⟨(R u57 Z1226 57),Z4093,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1825 u44 44),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,(R u56 (R u48 Z2025 48) 56),(R u56 Z2768 56)⟩⟩,⟨⟨⟨Z163,(R (R Z3184 u58 58) u64 64),Z163,Z163⟩,⟨Z911,Z3933,Z911,Z911⟩,Z1530,Z2329⟩,⟨⟨Z421,Z3436,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),(R u57 Z2499 57)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,⟨Z1283,Z4116,Z1283,Z1283⟩,Z1892,(R u56 Z2660 56)⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1424 u91 91),Z2124,Z2806⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3303,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z976,Z3954,Z976,Z976⟩,(R u63 (R u27 Z1552 27) 63),Z2360⟩,⟨⟨Z453,Z3495,Z453,Z453⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1718,Z2548⟩,⟨⟨Z622,Z3675,Z622,Z622⟩,⟨(R Z1319 u122 122),(R Z4147 u115 115),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1926,Z2713⟩,⟨⟨(R Z790 u112 112),Z3859,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1460,(R Z2169 u122 122),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3050 u91 91) u115 115) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3899,Z847,Z847⟩,Z1491,(R Z2220 u105 105)⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3980,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1620,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z501,Z3566,Z501,Z501⟩,⟨Z1184,(R Z4078 u100 100),Z1184,Z1184⟩,Z1772,Z2586⟩,⟨⟨(R u70 Z668 70),Z3739,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1379 27),(R u71 Z1993 71),(R u56 Z2755 56)⟩⟩,⟨⟨⟨Z88,Z3098,Z88,Z88⟩,⟨Z884,Z3917,Z884,Z884⟩,Z1514,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3410,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,(R u48 Z2444 48)⟩,⟨⟨(R Z552 u44 44),Z3603,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),Z4099,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z704 7),Z3782,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1395,(R u57 Z2067 57),Z2784⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3204,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3940,Z925,Z925⟩,Z1534,(R u48 Z2333 48)⟩,⟨⟨Z428,Z3443,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4021,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,(R u57 Z2506 57)⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,⟨(R Z1293 u58 58),Z4121,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1902 u69 69),(R u56 Z2664 56)⟩,⟨⟨(R u48 Z746 48),Z3828,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1430,(R (R Z2140 u44 44) u58 58),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3315 u112 112) u120 120) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3958,Z990,Z990⟩,(R (R Z1585 u91 91) u127 127),Z2365⟩,⟨⟨Z460,Z3510,Z460,Z460⟩,⟨(R u71 Z1144 71),(R Z4042 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,Z2557⟩,⟨⟨(R Z630 u69 69),Z3703,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1327 27),(R Z4153 u115 115),(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1944 70),Z2727⟩,⟨⟨(R u1 Z800 1),Z3863,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,Z2185,(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3903,Z858,Z858⟩,Z1496,Z2253⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3984,Z1037,Z1037⟩,Z1626,(R u63 Z2398 63)⟩,⟨⟨(R Z521 u91 91),Z3572,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1200,Z4083,Z1200,Z1200⟩,(R (R Z1797 u100 100) u115 115),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3759,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1383 27),(R u71 Z2002 71),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3102 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3921,Z894,Z894⟩,Z1519,Z2306⟩,⟨⟨Z391,Z3417,Z391,Z391⟩,⟨(R u6 Z1073 6),(R Z4004 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z558,Z3616,Z558,Z558⟩,⟨(R u121 Z1252 121),(R Z4104 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1879,(R u56 Z2652 56)⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R u57 Z2076 57),Z2788⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3209 u122 122) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z3944,Z951,Z951⟩,(R u27 Z1539 27),(R u48 Z2340 48)⟩,⟨⟨Z437,Z3469,Z437,Z437⟩,⟨(R u7 Z1113 7),(R Z4026 u115 115),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,(R u121 Z2523 121)⟩,⟨⟨(R Z602 u5 5),Z3656,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1297,Z4127,Z1297,Z1297⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨(R u48 Z755 48),Z3833,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1450 u61 61),Z2154,(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3962,Z998,Z998⟩,Z1589,(R Z2377 u112 112)⟩,⟨⟨Z469,Z3517,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4049,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3712,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1336 27),Z4160,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1951 70),Z2733⟩,⟨⟨Z814,Z3873,Z814,Z814⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),(R (R u56 Z2883 56) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
