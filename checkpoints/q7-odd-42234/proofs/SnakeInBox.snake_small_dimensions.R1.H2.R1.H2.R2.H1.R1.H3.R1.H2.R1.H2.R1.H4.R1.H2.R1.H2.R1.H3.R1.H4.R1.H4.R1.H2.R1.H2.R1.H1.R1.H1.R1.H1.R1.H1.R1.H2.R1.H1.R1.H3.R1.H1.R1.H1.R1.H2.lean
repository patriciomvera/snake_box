import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 25502392428) (lf 286725) (lf 286725)) (node (lf 810742502202318980) (lf 12080021511) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866527) (lf 9150562459341049888920)) (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 109961363914776) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 14564335777)) (node (node (lf 5838675991) (lf 3490121) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 125357748158536) (lf 417811) (lf 417811)) (lf 120410282221763) (lf 132506789404873)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 6107603027) (lf 1648379043718479918))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 95668787273862) (lf 15435874311) (lf 95668787273862) (lf 95668787273862)) (lf 106115691421857) (lf 1794261)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 117659019165736) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 18143619751945) (lf 3408215) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973740197) (lf 119861129461846) (lf 101716973740197) (lf 101716973740197)) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 14698569875) (lf 140203773452495))) (node (node (node (lf 79791760533807327459983364) (lf 3293449) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 5570617411) (lf 1135026967093543068)) (node (node (lf 12013756563) (lf 3473719) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 1062977070778040516)) (node (node (lf 7969822190145161576584) (lf 3228003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 170428463464470) (lf 15705342052) (lf 170428463464470) (lf 170428463464470)) (lf 6375989323) (lf 62129722662957)) (node (node (lf 106113677910169) (lf 12885426181) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 52232641372183) (lf 132507192107241))) (node (node (node (lf 1286277) (lf 3277077) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 140202699612375)) (node (node (lf 117108257235091) (lf 3522881) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906181) (lf 128108608643271)) (node (node (lf 120409073868947) (lf 3162479) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424494424216) (lf 17047617648) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1712209) (lf 139104396091621)) (node (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 14564384969) (lf 1859763)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598770236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 12885426183) (lf 1368103) (lf 1368103)) (lf 1144019871287591070) (lf 1558297154224275482)) (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 6778806339)) (node (node (lf 87421443301523) (lf 3342667) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (lf 129206509461699) (lf 128108608430249)) (node (node (lf 1548445) (lf 3424633) (lf 1548445) (lf 1548445)) (lf 855787295844221098) (lf 5839151171) (lf 132507192090831))) (node (node (node (lf 1105927) (lf 3293443) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 16107044871) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 14698586317)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 15704850472) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 1261025489527668744) (lf 3539287) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 9150666052578913616040)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 186922681647172) (lf 9372026984762097385646))) (node (node (node (lf 7379382255801213173892) (lf 3260685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 12885426193) (lf 128104984289445) (lf 128104984289445)) (lf 13356277955) (lf 1576312102422429726)) (node (node (lf 29138736029715) (lf 3391803) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 138550545711156) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142154308) (lf 1062975421309026468)) (node (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288703145) (lf 17047519332) (lf 106115288703145) (lf 106115288703145)) (lf 7449862223) (lf 68726792429613)) (node (node (lf 10805813401) (lf 14227767301) (lf 10805813401) (lf 10805813401)) (lf 139100906021037) (lf 1540282755446259734) (lf 132506789224625))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 102266259734699) (lf 16107044881) (lf 102266259734699) (lf 102266259734699)) (lf 46734412161093) (lf 140202699579599)) (node (node (lf 117108525703317) (lf 3178821) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 117660629778496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 2214830107) (lf 3309935) (lf 2214830107) (lf 2214830107)) (lf 33539064487963) (lf 12396716465226540220432) (lf 139104396091565)) (node (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 119311441666201) (lf 3080313)))) (node (node (node (node (lf 1597575) (lf 17114710238) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 14227767303) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260897) (lf 14967070931)) (node (node (lf 1187857) (lf 3375401) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 13060754226330580041762)) (node (node (lf 711652314142883974) (lf 3342673) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661834789) (lf 119860995244116) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 136904835899593)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 14430150867) (lf 132507192058031))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 1333088032240467976) (lf 16912449543) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 869299194036617376) (lf 16980336797)) (node (node (lf 5570256915) (lf 3391797) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 17047027752) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 1603340847750348836)) (node (node (lf 101715631349911) (lf 3490139) (lf 101715631349911) (lf 101715631349911)) (node (lf 828761849185206420) (lf 125358956118106) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 1071986469458690250)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 186922681532436) (lf 62129856946225))) (node (node (node (lf 630801) (lf 3211535) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 14227767313) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 17114587355)) (node (node (lf 46732801122323) (lf 3277117) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 116560715481146) (lf 62126769446953) (lf 62126769446953)) (lf 1477224663142154248) (lf 61029808365607)) (node (node (lf 50031738707987) (lf 3408231) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280873) (lf 138553901154406) (lf 136901614280873) (lf 136901614280873)) (lf 16040730831) (lf 139104396091627)) (node (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 999917878962176150) (lf 1085498367919390896))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 16912449553) (lf 3288703019) (lf 3288703019)) (lf 97926090784102505085681668) (lf 1827025)) (node (node (lf 7822122132367603810436) (lf 3162439) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827363070096) (lf 15705047104) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769480) (lf 1044962122311188646)) (node (node (lf 4093911069) (lf 3441009) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 16174948559) (lf 9298240007368016167084)) (node (node (lf 55528894341157) (lf 139271) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 14564368537) (lf 3080313)))) (node (node (node (node (lf 73733) (lf 140203706269886) (lf 73733) (lf 73733)) (node (lf 6912532515) (lf 14630469639) (lf 6912532515) (lf 6912532515)) (lf 1441187619047702560) (lf 14698569883)) (node (node (lf 663569) (lf 3506473) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 15772475619)) (node (node (lf 1253401) (lf 3473749) (lf 1253401) (lf 1253401)) (node (lf 1387141674136125460) (lf 131955623329876) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7315497035) (lf 136905372803241)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 14698602707) (lf 131407411994831))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 10200743953) (lf 101716168335525) (lf 101716168335525)) (lf 5033730115) (lf 2072781)) (node (node (lf 12013707411) (lf 3522869) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 116560312827956) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3277151) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3422871575) (lf 136354072559706) (lf 3422871575) (lf 3422871575)) (lf 5436465223) (lf 1071985919098699946)) (node (node (lf 35736342732825) (lf 12080021509) (lf 35736342732825) (lf 35736342732825)) (lf 95509714816837451367415836) (lf 972894631594852500) (lf 13577312605488510795824))) (node (node (node (lf 9887797121271134814212) (lf 3391763) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 14630469649) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235375299) (lf 14967038111)) (node (node (lf 46732801187861) (lf 3375425) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 126456320278586) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035271) (lf 1612349146651181094)) (node (node (lf 102814874558611) (lf 3539303) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184537) (lf 16913350780) (lf 136902151184537) (lf 136902151184537)) (lf 14966972615) (lf 130307900350669)) (node (node (lf 2886000675) (lf 15435874309) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 14564384981) (lf 811059))) (node (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 14966988961)) (node (node (lf 1677910035) (lf 3375433) (lf 1677910035) (lf 1677910035)) (node (lf 3557187619) (lf 17047224384) (lf 3557187619) (lf 3557187619)) (lf 50033081278531) (lf 136904835916005)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 16174948553) (lf 9298240007367613317292)) (node (node (lf 99517413531813) (lf 10200743943) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 16711885001) (lf 16711876792))))) (node (node (node (node (node (lf 286739) (lf 208915598770236) (lf 286739) (lf 286739)) (node (lf 1026915284316102788) (lf 12080701492) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 864796144299262110) (lf 1794139)) (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 122060287901856)) (node (node (lf 2080563219) (lf 3539273) (lf 2080563219) (lf 2080563219)) (node (lf 3959840803) (lf 126457259802696) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 132506789404841)) (node (node (lf 1319069) (lf 3252619) (lf 1319069) (lf 1319069)) (lf 105015911276699) (lf 5704933443) (lf 1648378493358686254))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 126455112851590) (lf 15436144742) (lf 126455112851590) (lf 126455112851590)) (lf 106115691389089) (lf 1794253)) (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 119858042454056) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 1261025489527685140) (lf 3424599) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103915996995749) (lf 125358687682646) (lf 103915996995749) (lf 103915996995749)) (lf 13758980293) (lf 8855486620552901755048)) (node (node (lf 12819112095) (lf 3539325) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 8043744303020015894674) (lf 140203773452463))) (node (node (node (lf 79791760605864921497911300) (lf 3178765) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 12080783412) (lf 128104447402121) (lf 128104447402121)) (lf 5570650179) (lf 1826911)) (node (node (lf 14161240211) (lf 3506487) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 15704948788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 40136939708425) (lf 1062977070778040484)) (node (node (lf 7969822190145161560200) (lf 3375461) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 170427658059798) (lf 131956697071716) (lf 170427658059798) (lf 170427658059798)) (lf 7449731147) (lf 68727060930637)) (node (node (lf 10805829785) (lf 12885991488) (lf 10805829785) (lf 10805829785)) (lf 103916399665325) (lf 1540282755446358086) (lf 132507192074449))) (node (node (node (lf 1417349) (lf 3375385) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 15436226662) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833321) (lf 17047175226) (lf 132503030833321) (lf 132503030833321)) (lf 119310502109321) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 3211631) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1116998273120665752) (lf 138555109113976) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 62127843434569) (lf 132507057823949)) (node (node (lf 29139809902627) (lf 16107217008) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 16711885015) (lf 1728691)))) (node (node (node (node (lf 1204357) (lf 16980484285) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 12886007872) (lf 2751782947) (lf 2751782947)) (lf 1144019321196232862) (lf 1558297154224209946)) (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 6778806307)) (node (node (lf 118207768879251) (lf 3178833) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 138551887888456) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 5839151123) (lf 132507192090799))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 16107233392) (lf 22542605918217) (lf 22542605918217)) (lf 869299194305118384) (lf 16980336853)) (node (node (lf 1812127763) (lf 3244337) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 131952670539816) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 1603340847750594628)) (node (node (lf 88520954929301) (lf 3359067) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 136353804124246) (lf 103915996881045) (lf 103915996881045)) (lf 1712333) (lf 131407546245323)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 186922681647124) (lf 9372022478413690945710))) (node (node (node (lf 7379454313395251101828) (lf 3293453) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 12886089792) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 1576312102153994270)) (node (node (lf 46730922074131) (lf 3440955) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 17047126068) (lf 62126769446959) (lf 62126769446959)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 32437673615379) (lf 3506533) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115288703129) (lf 15705358438) (lf 106115288703129) (lf 106115288703129)) (lf 14027448523) (lf 13429734148748914294828)) (node (node (lf 12953329821) (lf 14228168788) (lf 12953329821) (lf 12953329821)) (lf 139100906021021) (lf 122609976533143) (lf 1085498367919587536))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 128654538801323) (lf 16107315312) (lf 128654538801323) (lf 128654538801323)) (lf 55530505183301) (lf 140202699579551)) (node (node (lf 117110136316053) (lf 3195205) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 119859653066816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 1071984270166999238)) (node (node (lf 1946378261) (lf 3342703) (lf 1946378261) (lf 1946378261)) (lf 94902964506261946789871642) (lf 114912858317001) (lf 139104127590605)) (node (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 136903762043033) (lf 3080313)))) (node (node (node (node (lf 1597587) (lf 17114710206) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 14228185172) (lf 6912548903) (lf 6912548903)) (lf 35738356162593) (lf 14967070923)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 15504023779)) (node (node (lf 963853893275631750) (lf 3375445) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661834773) (lf 125358553464916) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 136904835899561)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 14698586323) (lf 140203907735759))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508168) (lf 16912539772) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 869298094524989600) (lf 1745101)) (node (node (lf 82814444134824463330082835) (lf 3424565) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 130307766132963)) (node (node (lf 88520954912905) (lf 3539291) (lf 88520954912905) (lf 88520954912905)) (node (lf 846776247694688404) (lf 126458467762266) (lf 846776247694688404) (lf 846776247694688404)) (lf 1941709) (lf 1071986469458690218)) (node (node (lf 8191210140627843104918) (lf 10200743941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 14564368595) (lf 62129722499121))) (node (node (node (lf 368645) (lf 3244303) (lf 368645) (lf 368645)) (node (lf 8560118009301034123428) (lf 14228267092) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161600707) (lf 14967070879)) (node (node (lf 29139004497941) (lf 3211583) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494582086001678942224) (lf 117660227125306) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1477224663142137864) (lf 56631493189671)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136901614280857) (lf 17047535718) (lf 136901614280857) (lf 136901614280857)) (lf 13893198023) (lf 132507057873101)) (node (node (lf 2885984291) (lf 14630821978) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 972895731106496662) (lf 1085498367650955440))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 16912621692) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 1826977)) (node (node (lf 7822230220957683957892) (lf 3211591) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3457393) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 14027432137) (lf 8855504637150434525356)) (node (node (lf 88253503491431971867082756) (lf 1187847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732417495893935505438) (lf 136903762026697) (lf 136904835801273)))) (node (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 14630838362) (lf 6912598055) (lf 6912598055)) (lf 1441187619047604256) (lf 14698504347)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 105564391079976) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 15504007363)) (node (node (lf 18143619768341) (lf 3490133) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 136353669906516) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 5436448837) (lf 132506789159081)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 14430134467) (lf 131407411994799))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 10201735192) (lf 128104447402149) (lf 128104447402149)) (lf 5570601027) (lf 2072733)) (node (node (lf 14161191059) (lf 3359031) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (lf 8486466157489772093574) (lf 130307766132901)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228177943) (lf 138553095848026) (lf 4228177943) (lf 4228177943)) (lf 6376005711) (lf 1941613)) (node (node (lf 10625473221738958618640) (lf 12080685108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187765) (lf 1761367) (lf 13577312605488510795824))) (node (node (node (lf 1286289) (lf 3490067) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 14630920282) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8338874188302428700867) (lf 17114587343)) (node (node (lf 83417800140907063963435012) (lf 3408193) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 15704997946) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906183) (lf 1612345298024710182)) (node (node (lf 120409073885339) (lf 3178861) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614182553) (lf 2081002) (lf 136901614182553) (lf 136901614182553)) (lf 16040714439) (lf 130307900350637)) (node (node (lf 3422871587) (lf 15436128358) (lf 3422871587) (lf 3422871587)) (lf 7084401006900703232156) (lf 119311441764553) (lf 679987))) (node (node (node (lf 9961593105864873607174) (lf 3244321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 1777873)) (node (node (lf 47830433718291) (lf 3408201) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 116561655005256) (lf 3557187603) (lf 3557187603)) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 125905692598437) (lf 10201653272) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 14564270233) (lf 136904768684216))))) (node (node (node (node (node (lf 548883) (lf 25502392380) (lf 548883) (lf 548883)) (node (lf 1026919682362613892) (lf 12482723847) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1144019871287689390) (lf 1558297154224275530)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 1859683)) (node (node (lf 5838659603) (lf 3162443) (lf 5838659603) (lf 5838659603)) (node (lf 3959840787) (lf 15705112648) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 136904835915977)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 5704933395) (lf 132507192090855))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 126455515504774) (lf 1916935) (lf 126455515504774) (lf 126455515504774)) (lf 106115557171377) (lf 2072795)) (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 125355600674856) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 59930162520101)) (node (node (lf 1261021641035644936) (lf 3473751) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103915996995733) (lf 126458199326806) (lf 103915996995733) (lf 103915996995733)) (lf 1679563) (lf 9150634525732254580904)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 1744981) (lf 8855513644349823500462))) (node (node (node (lf 110512261243017) (lf 3195149) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 12482723857) (lf 101716705222821) (lf 101716705222821)) (lf 6644392003) (lf 52232909938767)) (node (node (lf 7748434236364146507923) (lf 3522871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 8707908163813707907236)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (node (lf 170428463366166) (lf 136354743648356) (lf 170428463366166) (lf 170428463366166)) (lf 6375989319) (lf 68727060930605)) (node (node (lf 12953329823) (lf 13422362629) (lf 12953329823) (lf 12953329823)) (lf 103916399665309) (lf 1540282755446358038) (lf 132507192074417))) (node (node (node (lf 1679493) (lf 3408153) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 1916945) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 140202699612367)) (node (node (lf 117110136283283) (lf 3359043) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 109964048269376) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 3244399) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 17047683192) (lf 1531963) (lf 1531963)) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 55528088969251) (lf 16643981317) (lf 55528088969251) (lf 55528088969251)) (lf 4362592315) (lf 14564384921) (lf 15168323762)))) (node (node (node (node (lf 1597573) (lf 16980476092) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 13422362631) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 1558295504352788506)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 15704719384) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 118208171548823) (lf 3211601) (lf 118208171548823) (lf 118208171548823)) (node (lf 102266662445202) (lf 17047289928) (lf 102266662445202) (lf 102266662445202)) (lf 129207314768067) (lf 132506789388489)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 6107586627) (lf 140203907735783))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 16643981319) (lf 26940786663433) (lf 26940786663433)) (lf 869299194305118368) (lf 14698586269)) (node (node (lf 5570224147) (lf 3309873) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 136350717116456) (lf 7449600047) (lf 7449600047)) (lf 127008023060679) (lf 1603340847750594596)) (node (node (lf 84122774184073) (lf 3391835) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777897163571364) (lf 138552827412566) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 131407411962059)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 1531270608053633044) (lf 1974385))) (node (node (node (lf 237585) (lf 3326221) (lf 237585) (lf 237585)) (node (lf 128104447385737) (lf 13422362641) (lf 128104447385737) (lf 128104447385737)) (lf 14161584323) (lf 14967070935)) (node (node (lf 29139004465171) (lf 3522875) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 105565599039546) (lf 35737416605737) (lf 35737416605737)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 50029859659795) (lf 3539301) (lf 50029859659795) (lf 50029859659795)) (node (lf 136902151184565) (lf 131956831289446) (lf 136902151184565) (lf 136902151184565)) (lf 14027448519) (lf 13429788191944442740780)) (node (node (lf 12953329817) (lf 14362001413) (lf 12953329817) (lf 12953329817)) (lf 106115557138605) (lf 999917878962176198) (lf 1085498367919587504))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128655344124075) (lf 16643981329) (lf 128655344124075) (lf 128655344124075)) (lf 55531042054213) (lf 9371950412022486253726)) (node (node (lf 117110136348821) (lf 3227973) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 125357211287616) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 1071984270166999206)) (node (node (lf 4093878299) (lf 3375473) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 14027448521) (lf 139104127590573)) (node (node (lf 55528357437477) (lf 2080773) (lf 55528357437477) (lf 55528357437477)) (lf 4362592287) (lf 14564368585) (lf 3080313)))) (node (node (node (node (lf 106662426886276) (lf 17114579134) (lf 106662426886276) (lf 106662426886276)) (node (lf 3154436131) (lf 14362001415) (lf 3154436131) (lf 3154436131)) (lf 11806208975238779502624) (lf 14967070875)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 17046896664) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 15772459235)) (node (node (lf 963857191877664902) (lf 3391829) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 29140480991253) (lf 126458065109076) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 128108474212521)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 14295916739) (lf 140203907735727))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 1333091880732491784) (lf 2080775) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1597507) (lf 2072789)) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 128108474425541)) (node (node (lf 101715631349909) (lf 3162463) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163456660) (lf 15705260122) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 14564368581) (lf 1657386792662171728))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 14362001425) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 14967038159)) (node (node (lf 46731190542357) (lf 3277119) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 119859250413626) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115288604825) (lf 16108044400) (lf 106115288604825) (lf 106115288604825)) (lf 14966972619) (lf 132507057873069)) (node (node (lf 3422855203) (lf 15301640197) (lf 3422855203) (lf 3422855203)) (lf 139101174472861) (lf 999917878962077846) (lf 1085497268139327664))) (node (node (node (lf 385055) (lf 3522845) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 2080785) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 14967054545)) (node (node (lf 7822230220957885309060) (lf 3227975) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434227) (lf 136352327729216) (lf 434227) (lf 434227)) (lf 1663051) (lf 1071983720075411622)) (node (node (lf 10478020867438799962132) (lf 3482023) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584834533905444192282) (lf 132505178579145) (lf 9298240007368015970476)) (node (node (lf 88255274378863047984037892) (lf 1105937) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 119311307448473) (lf 16712007896)))) (node (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441187618913386528) (lf 122610245066907)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 15772442819)) (node (node (lf 13745439023113) (lf 3539285) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464594523139899412) (lf 138552693194836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 14430134419) (lf 140203773485263))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 11274616849) (lf 101716705222823) (lf 101716705222823)) (lf 6644342851) (lf 16980287693)) (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 3342687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149972701069334) (lf 17047437402) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449747535) (lf 68727060930661)) (node (node (lf 10625612834976808796176) (lf 12482723845) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557187757) (lf 52232641470535) (lf 1657386792661942320))) (node (node (node (lf 1417361) (lf 3522835) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 15301640209) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 17114587295)) (node (node (lf 83418980732527781374738436) (lf 3440961) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013061) (lf 1612349146650951718)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (node (lf 864792845361676440) (lf 136355548954736) (lf 864792845361676440) (lf 864792845361676440)) (lf 16040845519) (lf 139104127639757)) (node (node (lf 6644097059) (lf 1916933) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 136903762043093) (lf 203416228479026))) (node (node (node (lf 1302673) (lf 3277089) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 102264782405656) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 1777825)) (node (node (lf 2080579607) (lf 3424585) (lf 2080579607) (lf 2080579607)) (node (lf 483379) (lf 117661166649416) (lf 483379) (lf 483379)) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 1286299) (lf 3473779) (lf 1286299) (lf 1286299)) (lf 103916399648939) (lf 1728595) (lf 62129856897103)) (node (node (lf 125906229469349) (lf 11274616839) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 16711884953) (lf 136904768684216))))) (node (node (node (node (node (lf 548899) (lf 208915598770236) (lf 548899) (lf 548899)) (node (lf 1026919682631049348) (lf 12483354682) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1144019871287689374) (lf 12765570287405265141786)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 5838725143) (lf 3244363) (lf 5838725143) (lf 5838725143)) (node (lf 12550840499) (lf 131954818023496) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 1286293) (lf 3408249) (lf 1286293) (lf 1286293)) (lf 102816351084699) (lf 6107619411) (lf 140203907735787))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 1917063) (lf 1384489) (lf 1384489)) (lf 106115288670369) (lf 1794205)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 126455112319016) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 55531981545509)) (node (node (lf 1261025489527685128) (lf 3490135) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 99517816152213) (lf 15705227350) (lf 99517816152213) (lf 99517816152213)) (lf 15906480331) (lf 9150666052579047833768)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 46734814781461) (lf 9372026984762365821102))) (node (node (node (lf 6198790635083801870468) (lf 3244301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 12483436602) (lf 97318121808009) (lf 97318121808009)) (lf 97322144410151951708749891) (lf 52232909938719)) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 136351522422836) (lf 35737416622121) (lf 35737416622121)) (lf 44535120437257) (lf 1044961022799544484)) (node (node (lf 32437539397651) (lf 3424613) (lf 32437539397651) (lf 32437539397651)) (node (lf 1396149972701069334) (lf 138553766936676) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449731143) (lf 68726792429645)) (node (node (lf 106113677893785) (lf 13422862408) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 1540278906820018198) (lf 132507057856689))) (node (node (node (lf 1417373) (lf 3424537) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 1917073) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 99516339658901) (lf 3457347) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607913) (lf 116561118134336) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035209) (lf 128108608413863)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (node (lf 34638710399003) (lf 17047715964) (lf 34638710399003) (lf 34638710399003)) (lf 12396576851988690042896) (lf 139104396091597)) (node (node (lf 29140078338083) (lf 16644087928) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244527) (lf 136903762043081) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 140203773386943) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 13422878792) (lf 3154452519) (lf 3154452519)) (lf 35738356260913) (lf 12765570287405265141786)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 131951596797976) (lf 15906250925) (lf 15906250925)) (lf 8412670172896167501956) (lf 6913024035)) (node (node (lf 118208171532435) (lf 3244369) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 6107586579) (lf 132507192058063))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 1333091880732508196) (lf 16644104312) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 869299194305052832) (lf 16980336845)) (node (node (lf 3422773267) (lf 3375413) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 138549740404776) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 1603336999258325028)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571348) (lf 17047404630) (lf 846777897163571348) (lf 846777897163571348)) (lf 1679557) (lf 129207851638955)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 1531270608053633044) (lf 62129856946257))) (node (node (node (lf 368657) (lf 3162383) (lf 368657) (lf 368657)) (node (lf 101716705222793) (lf 13422960712) (lf 101716705222793) (lf 101716705222793)) (lf 15235326147) (lf 14967070927)) (node (node (lf 46731190509587) (lf 3178813) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 109963645616186) (lf 62126769446957) (lf 62126769446957)) (lf 1477220814650114056) (lf 61029808365639)) (node (node (lf 50031738740763) (lf 3359079) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973658265) (lf 136354877866086) (lf 101716973658265) (lf 101716973658265)) (lf 14966989007) (lf 132507057873125)) (node (node (lf 7084274890716363292816) (lf 14362386518) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 8191327264458147414166) (lf 8892402629997261095088))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 16644186232) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 1827033)) (node (node (lf 6641530511650192507012) (lf 3342661) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497287824) (lf 126456722931776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262138234951729288) (lf 8781695141208057757862)) (node (node (lf 2214830101) (lf 3408241) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 132505178595529) (lf 9298240007368016167116)) (node (node (lf 55528894308389) (lf 2080901) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 16711885013) (lf 3080313)))) (node (node (node (node (lf 1089541) (lf 140203706269886) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 14362402902) (lf 56628003266595) (lf 56628003266595)) (lf 1441187619047702576) (lf 14698569931)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 98967321215016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 15369789635)) (node (node (lf 963857191810515078) (lf 3424597) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1387141674136125476) (lf 15705210964) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 5167996997) (lf 136905372803273)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 14295916691) (lf 140203773485287))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 2080903) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 1745053)) (node (node (lf 10403094675) (lf 3506485) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 128108474425509)) (node (node (lf 101715631349897) (lf 3211615) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228276263) (lf 131956025983066) (lf 4228276263) (lf 4228276263)) (lf 5436465227) (lf 1062978719843958954)) (node (node (lf 35736342749209) (lf 11275378728) (lf 35736342749209) (lf 35736342749209)) (lf 95509714830349899919622172) (lf 14295802005) (lf 1657386792662171696))) (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 14362484822) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161633475) (lf 17114587351)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 125356808634426) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 1612349146651181126)) (node (node (lf 102815008792731) (lf 3506535) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184553) (lf 16644915320) (lf 136902151184553) (lf 136902151184553)) (lf 16040714443) (lf 139104127639781)) (node (node (lf 6644080675) (lf 15301910628) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 999917328870719638) (lf 811091))) (node (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 2080913) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 14967054497)) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 138551351017536) (lf 3959857203) (lf 3959857203)) (lf 50033081294923) (lf 132506789404901)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 16174948557) (lf 9298226494919463764140)) (node (node (lf 88255274414894044026257412) (lf 1187975) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691405471) (lf 136903762026649) (lf 16712007864)))) (node (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 15301927012) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 999919527894007962)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 116559507521576) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1053968771944571074)) (node (node (lf 18143619768329) (lf 3359063) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447603) (lf 17047388244) (lf 103916265447603) (lf 103916265447603)) (lf 7315497029) (lf 9150666052579048063176)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 14698569923) (lf 140203773485231))) (node (node (node (lf 79790579942186610048679940) (lf 3227913) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 11275477032) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 16980287645)) (node (node (lf 12013723795) (lf 3424567) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 170428463464486) (lf 126459138850916) (lf 170428463464486) (lf 170428463464486)) (lf 5302214727) (lf 62129722662989)) (node (node (lf 10805829789) (lf 12483338298) (lf 10805829789) (lf 10805829789)) (lf 106115557187741) (lf 47834326425623) (lf 1657386792527724592))) (node (node (node (lf 1679505) (lf 3227925) (lf 1679505) (lf 1679505)) (node (lf 1342097980676988962) (lf 15302008932) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734143692867) (lf 122610245099727)) (node (node (lf 99516071190675) (lf 3473729) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 13208364209366475784230)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120764072) (lf 138554572243056) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 6644129827) (lf 1917061) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 119311441764505) (lf 1859795))) (node (node (node (lf 1433745) (lf 3293473) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 105563317338136) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 1712289)) (node (node (lf 47830836387863) (lf 3457353) (lf 47830836387863) (lf 47830836387863)) (node (lf 417827) (lf 119860189937736) (lf 417827) (lf 417827)) (lf 129206509478091) (lf 136905372803303)) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 5839167571) (lf 62129856897071)) (node (node (lf 125906229502117) (lf 11275395112) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 136903761928345) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa5cccc350d55207640e8b989ac3126c2e14d5f8fd2035c6adcd5b131d35764d08d5b987216aa6acc3ab1009355e06b83189aab11b43558c330b51197e2cc865e9aa7264c4824d518896148c2464d4f9a9a18f461f4d4d901a18fc6534cc58aee33126a5c0bf022135262cc85910c81351e31c8c791a8b203461fc63b187d350e292850e9a83204440a83fd17ad34fe299806d0c761dda69ec52f091134ee25986eb0de21e441104d398bc62c8a69bc5f90bc62bf269ac52f091934ce3c887d29a6302740508a570bc61a0a693cd271a5f1db45cf4d2d93ae34ae34986c69a53349c3b48b9e9a4f20341e98b9e9a4b00f40944d23834206b42174b9f8c622e7a2b7c7930ade1f4a690c355039a050268fc5fb0d0534761e8832e9a3712ac3754d198fbe16e2633c5df18cd345e0e6813c9a2b060c6534d1388f21b1a688c01d00363352687c7d51a1b0ad43e54d059a0a2722685c2e104b5342664c87e891ff25d447f4d078e761b02682cc451915340e148806c9a031a1410486ec99ff0d4c3fc4cfd86a61fda67dc787102133e64cd88929247262c4914cf7842608c267acba30b8533ce4d2891e99e30d4c5ef4cef85a208d2676cbe7128533ae37f870b19b933660808cd899d321544b388d499cf126c36b4ce58d2a1f92671c01d00360bd461e4cd981ee336467189e498a70d246294935932624d2671c9cd003e006c3f68987105e24544f68c5f0b6227225b7cb6f0fc9338618383bb0659215e1a482e7085120b603d882d10ad33660808cd899bf1f843994cad8b3232b266ec9d91992275266cc9cd0bc6336266dc7db0b5933664e680f713da26b44d386570baa1fd440a881117ae1b8c0d18c6899af112425c4cd585ea0c6a669c161072133463b1806c913720dc44d489593162252667ccc31009333661a8be299971cec4014cc9803e00746094cc7890a1b02662c7630fa9329e3b38ca699872dd44594cc18d0e1b5a65fc6870db532f6654889299771e844084cb9895a1baa65bc2bd011d32d637f87f4996732bc46d48cf906a263c3f643b7919e0eda658c34d0ff132be4cd88b0995b19342e84cab8bc61fe2654c99b1289329e3b4806c994b04a4651c98f194324fc4344c9f992e1faa64ec7170fe9326e45d89a511b13266418898890db264c4364c979312262c46e4c958e3a30a2649c307071521be4ca886e99231cf45f04c8f85ce10c2646c3c70715322e00f801b190132263c985710fa1321e0fe87150d8532164c68bc30db1320e243806c990315fc2d64c7f8736201244bc833112d31f63ee88af134a25da32fc65f18f7142c30f4c798eda01b263bc70718eb0d5c3fb4c73916220bc449823098e31e344094c6f8fde2014636c98718d7266c4cc4c698bc6195c34185d10baa166c2a687f509b212e25fac01f00362fd262dc8bb1072316a633c5910ba531965c488ae98c70fe45c24c61905e254262fc5910bb2317632b85d09807300c1184c0f981e225a62dc8910461316633185d698af0cfc62acc0b1175314e173843298a32f2c18b4c4f872a0db2626c50d0c3d22e641b88b898970d5c17382589893178c3fa4c478b5a311648a8c43905e31064c387ec987f0f4c0364c3d8fde261c4cd88b1063530ee2d68c39906a246a61bc4910ba530d62d68c33929225d448c4c31923630be49f88b6985b23ec615c99b122930a61a887fa984f1abc612cbbb1169308e1a481fd04a5308639e89d4983f1b5c60ecbe71309306e3578bcd979a1fba60cc989182f262c4b84c158cc2175a413c82702a9304e34386ae982323fc607c975131930362f787f4911b260c44648c79072231a605c839130a1fba604c2f7003a006c18d4c039806225a603c6f90fe9240641a8900980b23fc601c833180326343f74bff8eae20325fec5f30fe92fee24f85c30a921b5a5fcc34d0fed23d64c188f497ef161c322849f0b852fd62c085ac97e7178432b868297971fbc5e588b091470f44219482790e6209c451825e97e30f444064bef895a1c142f386f10fbe174a5f6c2f707420c5a5f5c68d0b121f725f4c2f504260c6c36d88af17cf26944a74be58a5e01b25f1c46d0d5d2f8634386ac97bf17f43fc4bdd8b2217742e84bdb8d8e1b0c298876500d92f6636386c30a6212225ebc55b0582023a5eac6d9045e253c5e9c9a511212f46130838c979f1e4c4084bcd928a2f2e4cd89869793041c0828b7c978f0cfc36c8bc591822f0e4ba89549783031c2d54bbf83c21b225dec4010cd620625ddc83312912ee60808340976f11b42d44bb584260cfa5d9c1011763035c5d7c5c50b562e8e5d1891e975b199c332808e975720bc458831897531a643f24ba7905e24542d54ba581a216aa5d1c83912252e8636486c10e2608025c6c00903e22e325cfc62f00d92e763998739052a149c0364b9b8bd2174a428c79f0f3a023a422c8511043016441088449733206c0044b978d3a143439b4b958d3a00525c9c0d1172303645c7c009171b016440d899310852e2e4c28b89934a22ea5c3c75f0eba01b25c2c30707760e2a5c1c73d17030eac4014b7f895a1732283c50708b52df610c821b16f7002403d881f132a21425bcc85100f52dde4008b75906226725b9c7dd0fd625dc4d2898496e3113c225873096df166c2ce801496db03942dc4b6b81d616e25b4c1fd0d8d) (q (ReplayFast.packedGroup 6 0x36663b0880c99f3352c3f24b958f2e299a4c4cc55068120e62c88b7e9067004c0b08d9a9063310c6ac43878fc614345cb83870c3d20be4c48a6f1066303432188331bc2295c6fa8a73131229bc704883114963844535807f13ee01744d88cf91486371c1c9839b148e0c1c41c8e25105e25146cc8a5b0b2618543f2838f0d0a09ac34a8b9514be039439e833303c21ab26ccc5871b32200439e8a5e9c4b26245378de114ae20cc32189211c4920e64c48a6f1bc2295c4198643132e20e448f8e258bde188467f8a5b1476388e2c38db69b8f33e45218dc7147e0b444028999105e236c4b7841707c60f94523830710261dec3db873d14be299c6cc86951c4315f43f24cf987560bd46e38a3f05a233e470fcccf062d371e4f989ad01221c4c383871d14be298c527873d09361a1c40489971072247c4a785c30b921b6c36b85890efa2f2267cc1ef19f2297c52786f914c6084c24d8dc70b86247c41c89971009371e3eb88051c021b6a67cc7050e22298c52f82130e7a07bc404822f19f226626ccc5ef0fea33fc38887131476293c51f8db7007a24a444d8dc6906338244c48a6f1bea29cc6f08a57106620c41f183f9148e0bf46cc8e19100a290c1c9834d1c3d36664cb88391176366470bc5ef0ff136661ac8d99068120c66f08a571c1226245378e1114d6027c04e8431085e0d341ab83590726290c51f8a3b10260bd4080877b1c2e265c4cc899d107220bc41888bb12de22cc1a18317042607840f7822914c6297c3db86f90d26387639d86c29c2f0e4c6fa880514e526266f08a571bea29cc70b8a4b1c3a28ec3f689851072247c45d898910622674321809f013a36dc08087db100a0d041c983e3085d387e04f809d0865387670e8e17149620cc04e809b01d60d2c33781429c3b290c70b8a4b1c1237d453987ed130e20bc4cc8e19148e0fe404f809d1c372ecc2174e198742201270bcc431bea29cc7088a6b1c1220cc040805f18fe291c4008d59100a1cec39e8a430726297c53383070d2a385c70c87310a1e16543f24e19860e203c3f28db91925385e2c987e49c2b292c6ac8a429c1b028404f8e0c9c23378452b8e091bea29cc050809f1c2229bc709ce0b0fa235a63f4873b1ad138467058a730142027c3e987d10dfe1c2c38c87170e76298c52f8a3f149e084c343849b0db6253c41c89971001383e4178999100138363e98e0b8f0e299a5e9c7dd04622f4c4bb4e099bc220cc040807d0c4219b2703c7eb0e7a35a2702c39318dd310e62189989c071a1c6c54e0197ce265a6ffc3430fb21b626fec80503de37ee4d188b9062d25b64d2896c9bf303ac0a14df79ad21faa6fac635106530de07b8c369be70bd418b4df187261cec4064def87c6204a6d4c4911b5137960638de49bdb0f8c6f5c77b102537a61b183309bcf0d7c07583629bcb11742dc469f8d3e1f926f1c1ef17c120ce4198de18cae29da6efc5eb19fd377639d86aa9bb716a45f389129bb3035c18d4dd784261b626eac9431ba720e44bb82f50fb931866308978917f262c45f49539316254a6e8c1ef062e30945f14d5b9ab61fba6e7c6990e613736493893f1185372e34a8a668d3f004c34f4db19242266c4bc4ba38afe126c23685c3174616a26d7cdaf14cd20ce337883299eb36dc51d4baf8afe36c2419ca5314ae20cc5378baf0afe190c67a8a3b1b621fb267ac09d013604ec0638dba906720cc3fc4bb387262012419cbaf14ae294c321809d013620cc5218bb3147604ec1ad80c7147e0bd43fa8a5314ae33d452f81ef0636372645b8835906a246c6cf4cf58afe1c4437c8a4f14c6126c67a8d9e976720cc5d88a42906715fc1a98351069a28ec51f8a4b0202171448f8925107220cc448891312aa1fd45d98a4f007a371c5db8a5e9b8f1be43858a6314d637161098dc185a208ca5d9c0a101361c443828a5f14c61a1c10985a90db6117424884ea976315fc5d94baf81ee294c52b857f0c862ebc6e08a6e975f294c3218baf148603dc52b857f1b8a2ec451d4dc5948603dc5298a570afe027404d807d13ee045c17a80b5017a02fc0a1835b06b228fc5258dc5118620d449385c49b8b01fc02e83430682084c1f183e514c629dc523881307221e5c1354baf813a026c03e89f7175e3714537811506a6050a6e2c0f714ae370e2bf8dc1919e17125d7c0f714ae031c2bf8bae9b7f33cc4c24db19b6226126dec57f1b6d36ee6228d9e9b7301f402d80c302c936de08085c49b6b0bd418c48cf919e249a6d9c9131b63040441c891f0b89369e6d383189b5f028404f87870ea21f426d6c2d10f6d36ae2bf85a89b531dec36b4da799e622ba6d2c6431b471dec4084da186a21fda6cfc57f0b5536765e686ac9b37144430f48e18d3e1f9241bc83711c136660808a3a9b2f04046cac2fd06812dd64038b75128d364e23586aa9b23162440e4d8f820236361f283409b17084c36d4d8997160d026c3c3090029361645d89a510c5360e4f989ad0122032c06a8b8e982f305c4334d818b8e130c092481f932a207a422c84500f535fe24885c69afb04042e34d7b84fa09dc20e4d7982020d0a6bbc2f5068135d606983189903035c6404d73872a10626b8c9f3135a024407c80fd16f935be17b8395062d35b638486ea9ad7210c02c4d6996ee26226b3c57f1acb035c2d54d6388da) (ReplayFast.packedGroup 6 0x2bc25eccbd9004e1b1a6aac6871aa939ae17e8e6987ca0cfa733c7191b4139964cd858112f325e43ee4bc784262f1a616c5a9185a133a65bc037196d398e3ca83ff1025398616e87950fa5397e01b82bd0441397601180270b7136be2f38c9c98d336bc72c87930f2a1e1c3c68a27011e19ac40a81a3035a31a272dc70b0d95396632b88109caf07bc7258de29cab28bc0474e53835a175a728c0131c4d393e3438b4a9c9b32f41184c6189361f7463086d6909f264c4274e4b984a0c5a724c44b0a2133b636b8ced0d5536c63ee8db10b8525864c989609c8f0bdc18b4c338b5230cc3574e459c52170a48ac7410d5905b60b68625122939061d0899d100d2dbe39d880093430b443df49498c4205b248ac16d0c4229cc02d8e4114c620bc050809d14a615fc34185fd0bf228ec527849b129229ac7228b6f0dae1a343478915133624846be49998726201a41ac0d7106a268248ac915133216a42d5880108d21d146c14b6f8ef62dba722c57f12aa25d44928d7c9293298c2bf849b1292297c050809f0e161f5451fc74f14cd2526050809f0d0e11b42d48913122a24644d2899b12ea253c47d89490dae133c718877b007a29ac51f87190fa5390e4898101134a247c2e34e41905e299c52b8a769c7f1cf471f49179316245a71fc46d0b522dde5bb89169c7b1ed4707896e94af1e5c40849479316251a433c98b10cd016e6ff805b14de178c52b4e3b8e5e187a71cc2f519f2356247ec98b11f920e62ed88389c6b31541a24cf9933a22fc1a0405b94ae016c53b48c591c62312626c6950d81291e07b85d680b7016c5358e0b148d292e00980bd1b35291e417881080b705b4310805a8d8b1a64533405b82da189402d43878182058a02dca53070e05b44178a730bc217945278a3b00b6298c51d8a530fce166404f809d00fa26c44fb805f0fd2261c533899b0d3226644588801100a381c39d839314be251467c848914860bd406b8d590636292c0f084330d8a1bf41b04945802612cc08885d680b705b42cc882f00fa016c3f4898714ce266c4a28e3114be1a545238a431c6a0c1c1848cf902c6313271ac16d0b321f92523c7e9130e266c4588999013e027417a80d71c320c6452383930756292c21783f914ed38c6343873d1ac5361e3bd8732870f38cc539816d105e38d41c38a630fd216642e684b3130e26144cd89a5133222ec6c34e1588da16c26c3ca670d3203dc4d889f7100a0e4c67c8a431c320bd4523834107c638c4085801499f326c44fb8d870fc90e1e71a8e3314e605b42cc882f0b9a29dc3f58da309221b342cc807d13ee261c4c6899b12ea26644aa86d70dba299c34286870412084c4008a5f147e1cec67c8599013e026c4fb808102160e1c1a783551c290e1e12c82510e2a07f425c87e5070e0c3271bc355085138d60b68599105e1742719c62502d938c603e89f70222352c05e838a9c5f0f8c20d4e2d8f1a2042715c5c30dae38a65e189249817302c4a74e27861a1f92712c30719c9384e6218c7e9c23161c6b04e09919e170a0b6c16d1bff20bc050809d0d0536e64ba89729a630c243f24c2f8e1a331a191c5910b9905b652d882f00b6017c0b68a571a62176453786411bfe29dc6d785d914a6178452785811bea297c53b8db906452e5634981fd0dfa1b1a191c5e51476176452983231abe290a48dc91b185e0c62191c5d914a601fc04087f1130e266c48a85a908ba0c8c5ca86950f4937fe4178b6f902229da191c9b113ee2034364832316dd37d623685b3988a16a20b6ca5b105e161c0b68a6f0bde17e45298a4f0b66297c23685a9122626944a78a7710221dec5ca8a631bc3126c6604db98eae299a451cdcd068116ce53b816d14de17f451d805f00b617bc3208a53105e20541f185b3114627cc52148a3813e02741a688a28b67017c02d816d14de17bc320882f102a0f8c40885fd1476294c03f805d010216cc52389f314860c1c1e3880d0ec21d5c3d286930fca36e4135838e93e7040406b82f51b3e0d045c489128b6720bc40a807f00fa0d94201416d905e05b42d989f314a5371e38687d493e7296c53b86470c8a161c3f68987131a26144cd8975134a24544aa88bb123e367c2d489f31b8d33d637e86c093e733d41f188170ef627cc2e08d7186761b724f9c9f3012226b42e3849b093a293c2fd8a3b01962df46ff4cf593e602444d68cf50b8e0d141a0849d06022df267ac9f3012226b42e08101147617ec527845f1792307e36d8beb8fb20cfa429c34117920cfa421c85300f516ce52d816d14ee19142c3882f0b6617b42f88635147629cc050809f1c26210c40849058936171a421ca4f14d6299c3f4898713362664400873d14be1a544c289a5123e26344ba895512f21dec3cb87e514c60bcc24d8beb0dba35c42e344c1893635f221fcc1f0fd105b60b68a76883f1bdc360416d94b6161c417809d01361fb44c3898d130a266c4ba89a5122a25cc48f85c30b8a03dc0b6863514a6367c2d480c708ba210c2fd8139149e11b424d84c114be298c3498811102a1dec7058a6b0f7a1ed439d880d0d82107c37e843f1495210e4c289a5123e33d221fc2d1147d05b652d8587130a269448f85c3130e266c4968999012226b45398801100a1814304851902da0a0429f843f00b2210c4c9890509f5371e5318b951021))) (q (ReplayFast.packedGroup 6 0x21fe49d887e908324ec420407b92ce01ea415c967105520964b388248d23260c34848239306208a442c9831109217e4c1885e907f260c41f489f932a227a441c995110522764c9889c9113264c444485d93162172495c99b12f102ce4cd80b2924f266c49648c99336232242dc9a510b521564d2885491c72694495417591c605d2426c8e31099233647188cc90d7238c4354849927e2122473c93f1261239649f8926888f25d422347dd93021f7243ac97f0fb921764bd87dc90b725dc3ee485992fa1f72348c9410d21111e473844690ab2394223417590ea05d2059c8590165213642e80b29093216c059407b90aa01ea02cc84d00b1211e42380589057212402c400990560022414c8290011209641280089047208c0044ced8d0e33b268ac0111a752f260168bc896fb00bc5be469f813a3452060c0c10d3d292e2d08a4a928b00444a248338b4220ca6a0c0391a81206e00e881a983b1a1c60e4ecb8d2a3b2a749c35b1d2531d63898c74991b0c1c64642d5812e0b52169c09705a506f604a81bc837702540dd40dd803603720fbc01d03ed07ce00e81f283eb00740fa421d805e0872250c0310941128e01884a288e7007c23945678132159a020c019008100fe00c803e8ad302642b440438032010a06dc01b01b53bc61a68ce09d3b0d2474e4cd78072335a69ec0271a7934d60138d349a9700d46a544bd807212f225bc039096d12ee01c84ba897300e425c404b8066012a2bdc0a10af503be01180ee81e3008c07840f3804603ca175c09f05d50ba604f82e885df027c17742f1813e0bc20e7c09d039d011e0198046809300cc0244bd780722f5a088c0350221045601a8114822700d40894221806e088208bc035022d1226013848881eb008c07a42ed813e0bb2111c0370445089601b8224891b009c246448b804e122a247c027091d081e0128206840700941014205804a0812100c025040139262918e489aa3009c6a84eef8e261fea776c1f904d5206e343868d0d1e00240fa881b13262202775c7d905fe07cc3564ee9808a0502773c101131115ae2b584ea9dcb12d437a4ee38ea22032770c50b0e613b7e0e384329dbb1f342a887d49db70a3c2194ed98412315a76bc50b0d321e64398485190a20fe458f4ed588921bc2769c04502853b4610484910de122ce4c588b29d9f07ec3614ecd82ee10b2765c7590e62148c3604ec983560e2a755c587161d345668a880c9d4315dc3e84e2b8ea61d540364deb970e20324b9c2650711213e427807a923f13fc39848b1851209aa428cb1f1c562c6c428835515061fb44c289a5123e3a7c58788b10b0e2c4445dc651102922c66db8643102921a624d8e8290a338ac58d88691d922ae43f58987131a26144cd8975134a22c44b988bb1d3e2c3c75582c505b60b8475082f514a6272c6f587b710a239d458e48518e76284c52989cb0e7a2c4c58b8ecb038a023c428865b102d3b2e34a842d07260efc18b806d03c214bc3644eab85ea284c52989cb085610c41c981cd062e2a0c02481e102023aac1284ec99426294c1dd8b85085610b40cf82db011e3b1e32d88149d8b09fc18b4ec387662012760c2ad05560cfa75fc0d307660c62425c0591276212a75ec5870b853ad61c98e8b9886200a684cd0912e138ae7158b1e9cf71a043ea452d8f9a14b43e94e2b9d162c3c1ab886915f63a3c58988131cf61a1c40988150ef6190c24d8e2b0ca23a12752c2f502020d0c6e685c89d170d5c6554e878bd61fe24b7c96f0f6921a6745835716360d5454183491572089c25f8869163d291e52383429d03072c2174bad8d0e2c4a4aac2e70e363a02434c2f51bd63a1c08087ef131a26144c78975134a24fc4aa88bb123e21a41a18bad0681207e40f8008975b04045098a51139228445298813102a190c6db85c90b12162c2c38b11175a1e8c58a8ea9093e00245be881b0322264c093883b0085337e66f838891db260c4764e9b853e0a7419f48eb932a23aa74bc3c110193a4e38e85ff0ff93a2e74582db1426294c58f8813102a19747524e8b9d363a2c5418101085610c41c983bb036a2ae417a8e9316361fbc4c38985131e266c4d2893f116222ec434831706863ad40f08e969d271c743fb4e8b9d2601144e585fb039a050c745842c9d771f8434a8eb984d60e2275bc10115053ad601d804515063ace08081269d1702d47454eb185ea0d0a757c79710313ab63bd88189d5708241a14ea984321a3c36c4ea7995a17442ce816499d31df43bf807b19d20fca752c55d011d3a8e18383889d430b9c58c4e9f8cae205274ec1fd19c13a6e7438b1e9d3312942e64e87961e284c5298813102a19ac7434e978412094274ac1c502be06ca749c045039a17ec0a04e839d061b5a748c7190fed3a3e38987f69d1b1cf4401496d8e7a39fa4a7c96d129d3a2e1dd83bf01e53a26284845a9d0f214458b4e858b0e2c42741c7d70b8d3a062bc87d29cff1edc4b7c80318d625ba73ec391071205ec5ce4cd18e761efa3b8c76519a11dbe3b7806b0ee11a7e061869e91e3264c4784e7b962a1e5c58b44718d5a1ac43448470914701a40338772880f228c6be4405880e02242024e79857609aa73bc63f0c7a01b273ac6390c7601b2739c5390b8539c6034806b07b530763f58c1d0db539be198832d030a03c2736cadb0736) (q (ReplayFast.packedGroup 6 0x40d611a8231053a0b52819c56d0d0540c65ff83d51a8d3fbe3498feea05f11a42d4502d940e2cc2815c0d70b592dfe2f08b7ea0530e944025027874640963a28802a0470a841558232a043084c792420d8d1e083436c48eb8896148c245447191d620840f684709fb71bec7ed4d198be61c442428d190d8d402e80584c8a03f16042d450118926404280ec6930e4d0a7e14f82329fe33fc40dd501b98d622f280cc6c30d921c442444cc39986386280bccc306314056063857d0b71404e24285b8a02316242e1500f888a13ea806c95d0e95402e67988f8a0131d246b550078bd61fea802c491200715fc2e14d759aea0e744105001872a3d527ffc74f0d813ff6143873298db31b470c4ffb8d923fe64fa87369fef063c1a04ff58fda2d8a4c4c0f713113fce27d860e835706ac0624ff180f621f25c5c2130fd62e2c7924fef8df632e27f6ca4d1fd712442684fe98eae1b226bac2f7073e35d27f3c03f09a13f965e186dc9fc709743994fe18e92269a62bc21318ad3f7e23484d29fbb290c007801112f13f6e3498cc69fb316442dc49f189f6242402c89f100113f5e0ca80ab02a93f560cc8191024d0a96152825e9fa72f2c18c4fd18fda28b27a1cf4301b93f3e0e9827304bd3f3617287d499b3006c00c8cd902493f2e24286ca9f93134c5264fc7916e32840924fc583c62e3a5d2c58517493f0e5e188589f831a1c6e84fbf8a8e170a7dcc84f1f722de27dec0d5025134be697880c9f7702941a04fb99ad6118c40f4fb78d161a2440f4fb58b06161440f4fb38d2a1b0a7d8c5ff1f2d3ebe2bf8b2e9f5b246c6cf4fab90b6250c3564fa98bd212b42e94fa78126025c11a4fa588da16a47d1c7d717c53e8615082ab045d3e7e21e892a9f3b16140688d5a88c7160c23185a89f3716a4342845d0d913e6623686b09f2f1c443fa4f9581ae3e4e4e789b51d0f0d647434f9193ae1d5c4ef4f8f8afe17127c6c57f10b93e2e17b839f1f13036418c41a5834a10ba7c3c011001e00da7c2c03d04653df6349874f1ef93e0e34a875b0d913e0601e84d29eff1a4c7bec6f70d853dee0f786b09a8b18bc3188d449ef31a347bbc68f16f53dd63c286ea873b0bdc1ce4f738636169e3eb85a70d5d31966328a069ee3160c2c2881c9edf163c4114f6d8bba1fd27b5ca61144221127b4c1ef1bcb32a465786af1bca0c6a7b3c58d12553d96108820d16f53d8e0f08d6e9ec31b1c360829304010e761ce88f183d60c5a474c8f111d13d6e7ad8e769ebf163c2c6814f16f53d7616887bc9eb71db434a880d05220a1c36487330e6e11fc2ab8d429eb316b418d8f5788ba07846954f5585a2105a7a9c3590ff93d463f68b389e9f165423f845a9e9b2f2c5034f4b93ce29bc79d8b569e930bf442e4f4782a22e3a7a2c5f71e5d3d0e42f88469e8327bc53b8b5b1e762be279fc3e515f13cf638287f49e7718fc31e8d45970e351279cc9511bad3cde17a892a94b7296c008800f12753cd616889ea9e670bf44954f3185ee24aa797c3590ff123de343868b11ed3cb62a18b7891ef00c429f84a3001223da795c46f0b51241e27d8823120d3ca6343892a9e4f161c2e24a07872a281a792c2fd067d3c8e13187349e4311242e94f1f8cd219ac0084f1d8a9e15642784f1b87ca0e6c20b4f1995b62bc41f2836e9e2f03b41e7832e8b9304042e44f1583560592789c03d04693c463b8806d090e1b22787c08d0aaa3c3639c89f704d13c2e01c80350ba53c260d781149e0f156425e4f058116156408885d29df73bec5aa4e0396922ac47018b529e07165434e87e49e0306bc08b4eff8d361baa77ec2030669012e04d804a9df71cf45a04ef980160c3277bc101150d3bd60c385b8942f0c242cb87e4905f20bc3148a169de70bac1478eeb85061cca69dc44b08f6288a509c309142534561d0873d143628de6618802946700940118334945f00e401b86f494571a1c1098a2792561b6c2dfc5bf0685288e39889f70ef1287e4fa86c8943707bc5f64a178c2618b44fb806c94270394507c331065e0a441014a0b9ad6063c4274a0785ee07bc18b4a0387ca105a4ffc50d08b527ee38887fa93ef1cc4144873893eb0a1410049eb85fa0f94109833f13a7326c20b49ab96e21a54243850f0e61269e0f68be0934b0bd4775499b8d3634524a2c59b128900564f18014932b273c4ca49939396264a4c5c9c31315260e4f589829303279c4c0497f93de25fa4bec9df12f925ee4e3897a92f326ec4bc4977936a25da4bac9db12e9259e4eb8966928326dc4a0493f937e24fa49dc9d31275023e4d8808e926326c4498492d935e24b2019c021006500a64d4802891af005c46b404b8042012a023c021008d012601080488083024c020403f812600fa021c093008501060158040807f00ac01f40438056010a047c9ab011d0046008808e801f003c0474015945600524caca170029264e50980149317282c00a4983946600524c0ca2f002925fe51b801492fb289c00a497b941e00524bcca03002925de4fd801492eb288c00a4967943e00524a0c9ff002924fe50380149277286c00a493193ee0052496c9f50029021604280148107020c00a40398072005201bc037002900ce0198014805300a400a48d7934e0052043c087002900d601a801480b3235c02c400991ae0022414c93b1051) (ReplayFast.packedGroup 6 0x15fc3f08027004a1b1c38886f90e26271c4ba8941007a126c0808d7d20ba04926e4c0d71b913f1e005800d21ce25e488389cb199625dc06b8db313060bcc39e8fc7146f28dc18c4fc79f8e002c0068db313061cf48738979220e272c665897701ae0bcc1d5910d1316276c63b87f5128217e40f789c7063611b445a8bbb1ef53f1e005800d1b66260c39e90e712f2441c4e58ccb12ee035c4e782f321ea040488689db0e0e1c144a089c703de00f47e3831aa21b002c0068db31306439c4bc83a1127e0eac4c583930e7a26bc4d490a713de26dc87883f906ae197432d842b05b6023a87ac00d001642cc236897b0e3a1c144a08e5712e9332e005800d21ce25e488389cb1b66260c1798023004217f4886835913860eac3fa910f002a332c0da813b1e02045c0d690f4a21f1c2c87489d699974434005800d21ce25e46d9898306b2270c1d5835b1282441c17987e100ca0094168841d11ba236c4598c6b062e07bc665510d8bfa442e0058023004244260a19101827e070c08b50e79b66008c0109101136a17f4873835320e9440688391011395280e1688a02a20f1f8c2f78e5ca2030bcc4e78101060e26fc880834d13860f941a088c311ca22f461588c5001a002c1a889410afe1f742e3849122121fd488389d70e221be44e3841312e9441e006800b220e1a1c4bd870513b54426006800b1282273c3f087f30bf2271c20989db12fa1bac378879b04414406005800d1b66260c4e787e100ca009451987f9072617bc2fc89cb138e15fc8808913132e441c665c9d719964062883c46d1b55440608082f3171233cc1a08db707c6190c87ac81513dd434e24d90cf90ea23946be507388da3e426d3c57f01ae369c6db4f0783de0b4484d88dd082d36ce4e7800d001618d431289cb127615fc867910113ae36cc4bd85f90fea3cf438e897512821a1c783907308ce4422783c027004200343388f0709d541ce343857f20e627bc179881521ea0f8c77c90d306a626d2839c2f3135e26a400b864513de20541f190ad10a536ce31a89cb139e002c006910113ae15fc179846d0b52244c5c48db30fea17f4337897713de20541f18bb89b67273c31a89cb0016433c88089d7004600843f991070c8619cc6d990731369441e4e786351396002c006910113ae441c4ed897d14ae27ba884c5a912322eec3558c330e7607bc406831f1375441e2bf846d0b52244c5f38687093643bc36b51018fc24402867c00b001a1fe42fe866f219e25da87fd0ff13ad433e4f790f5219d36ce2bf846d1b6616a2882c1ef1281440e49589211b6d44060068065004a43fe3508f91203143f63ab9018a1f71e7c4ef50f98df21b1a87bc78713bd43d640a881105821004879c08f0f3a277a878c3f9102943be3bd881113dd43b639e8014a1d70c5c61885a8a1d3003400586ff0e321c5c4ba89411f82271a873c06300c20c1c1a983dd146543962378467171d438e39d873d0d92275a870c85b132d437e3cc8f0ca1bb06a420150db93760c1c49f50d980160f441e0830ca1af1f8c2ee8e5ca19f3be44df82f3001a002c51983d113860f94867864321a6435632b8994a1a7003400581010682230c4728db71f1e161c868c9930c5624ea867cef914660f444e189bf07ca1fe417988110bc617bc2fc89cf1396271c2bf81010682230c4728d7d0936276c3cb89dea19b1d241d68808a1971d6c3ac806ca193084c3468343020a208a863c0eb065d1dde03480670eed43161c98332a187171c71486da8827084c080849b007a35f44928929112e21ac4628233024e104c1a250c18e2e13ca85fc4530a9a12f285ec49d093e2dea85dc3d707b201b25f2c80d07ae0f645f24d03901a1b0c0c48d02a173244c48e8b8910d60d042088122a16f15fc06b8c2b0b5942d63a787caa16715fc06b891b0b5942c62bc84f0a15f112425e50ad925622f2613c2f5184e0c5a5d5c341175622f2855caf907ca2b8a854c38b050e0e42853c2f50d0e378c72b821312860eac5f38b890db20d0c19f819919d1429657c8ab121470e6c79a50a19a121ed284fcc93071e0ae4458490d83fa1b0a238c56708e2243284ec3af0372107284dc9471166426635690978fb20c5a84ac46d0b02412682486aaa12707f43ad8759065a0cc40c2806ca1231a2c17c885c971b07a45c64f758d323dd2847c3b10e92200a846c68b05f224aa845c94f0f6d42266a085cca10f0e8418c8c310b5533861a58ce0a10b069c08850838d3625f2840c54520ff06745bc507d86820aa41a145898b12124c2e3507b81920bec18c4c838b72062464150798e2a01142774f0d8fc23c3283bc011006941d60e68142a0e73c0409d50718f0a1bb2837c5d320db156466b4fc98132024c7e4506b8b021822834c2e50fa1419e0e6842ca0cb3f3c1b6506381ae3f4a830c1d703e938760f08e1ca0bf035c09242a7854e2de282ec86b1251416e39e87bea01b212c8065059919a268a82bcc3910e941561658416a0a716e4319905189aa1124245504f88a2154c25b504d986216b281dc63b2075412e2b08682a0932eec42c504783de08c2822c099012e1ef263cc76b18f1410e7d381ef14b940c68188b3513be349a820c18f037940fe23484c8a06340c434a8757004a009c364503d8c6a272a81dcdeb07a639d281cc031005a171a81bc83b0081)))) (q (q (ReplayFast.packedGroup 6 0x277c00a89eb130243fc4c28b8921b628cc891833f04124454010802522320b1416889b704a243bc850873b13de20544068377063e0c3288cd0db2246003400590ff132220dc4c68db9222a277c00a87bf1be2105a86dc00d001644744e590db081a43fc4c28b8905e6448c19f8991106e26346dc89871856277c00a87e1135e26a40138017004a44641659121042a449420d84170e7614744e381710d9235ac4eb8f71176d446651982f3001a002c87f89851712448c1a09119223a272c86d80f7131e32844c38c2b13be00543f189af1352005c89689950ba2445c2f08977138e15942b18b79104206e406a8129098e16c2896ca3305e643fc4c28b8922460d0488c911d1396436c4c8883719e6261c6159115135e26a400b90d1225244ac6b5884f0a7639ca895c51b1b5544a6893841902de367a893c1731b3d445e3f19116a23303dc3f1800d0016041c07e9118a24b08240318021004a0a64107821b05da26dc4ed870904a9436e891800d001643fc4c8883713be005416790db082d448e4f78a3322270f8c40a4f91801a002c343897d0f2e276a77cc9d71f221b22665c5811abd28ce4f7800d00161f840318a330e7625f477c8ccb0e621cdc3cf910d86fa09a2665c00d00ca332a77cc80d2229332e2aa86130a1d28ce006800b13be005417989af135243fc4c68985132236e45c4883722260f8c40783411466270c77c91210f6e1efc20d84170a7a063c0b8884f10ee332c0dd4ef9901e28cc4e18021004a003400590ff130a2e2417983e3067e082416289df002a0b444db8251068206c466589b5069e3be41ff90d58cb6023a665c00d0016040486a4a33a22a443486c8ccb1465444e006800b21fe26146798b89131a2f0c6dc89df002a0bcc409877b0f6e3a6c2ae877b0c8600340059113135e26a400b911d0cba195c32889cb011e273c49d85810f4617142e18975020e3aa485e50db801a002c1cb83a721b544861658ec10f6d4456005800d222a260a88fc3f91175445688a899d193243fa88ad1151001444e88980f9136a002c0068105132a03dc3f185e50ba2195c4f75113a1fe0bcc4c28b8906820f8c679911d139616144f788151d3e190c889511d801a002c4f589810c6a260c88a8df6a237034418c5119932a26d488bc5e50ba14456006800b13be00543f090e3804e009487151138b8a273a888c1f1074e0c5a87bc2670e65277e87b89ef102620440d887e1001a0194328865b13bd4346006800b0b0e15fc86849df811e143c15c873913bd43de87b89ee999700340058811102606c41f1910d07f60d2c04789770cd2332c4e7510f98d62004351cc2b12561a8c2d4510d87f23be2883c74f13bd44160e68432a1ff003400589eb21cf1fa44c050d783de3672782c65b179d3b9e0d681389997003400589eb13020bcc7734cab8bc632c24f5c9eb1956332a6d9cf71110207ca4f5cccb0bc627aa61bc6eb0de21e4411049eb8fea36cc4dd8307137e0d344e183e5001a002c1a8894106a625dc66590d713960bcc3f18f05002a439c4ed8c070e0a275c4e3803d08da27ac4c18625127616042d4891312322e2447f8341186e133a873cdb313760d344e1800d00160d444a082d10fea0c1c4df83e506a625dc66582f304260cfc4608897178608cc01e897b0e22275c34386d913de1dec72c4f0599961f8c0068daf0dfe3c124f5c39b05a227ac78d89db11b6301c6358e8d13ad4136344868b103936ce6658db318913e4e0f7904c9b67002c0068db31306332c86b87e100ca00947c990fea09b11b45f1831b0fae41327c9cf93138e332c86b89cb08da002c0068db313060bcc873870712ea1a1c875897701ae252e4a586ab0e7620341c990f5923616c24a5c94b187216c2875c5eb21d30d6c3fc50e79f26271c66590d7139611b4005800d1b66260c4a090e7129630e4312901f1275439e0f7846d05e63dec5f1873b0fae20341c990ea9f27002c0068db313060bcc388871d0e0a1c5c4eb894112ea00540f78f93129a378c39d880d07260c5c86c88b50426270c44b8f9585a208ba7c9cccb21ae272c2dd82f3113622e418d80d71f26270c1688e4b842608ba6d9cccb21ae272c2dd82f3001a002c6d98e4b12f61c4438e87050e2e275c4a08975002a07bc39e8be11cae25341d588b913163e5418d4e4b9996435c4e5910713ae44146d985bb05e6003400587f91c960eac4c58f9301ae43d2725cccb21ae272c88389d708da36cc179800d001643a400a873d21ce1c1c4a081ef1c963dea873c00d0016005466590d71396441c4eb846d097e36cc4ba87231c620d6c4a589771872035c8735107897e44146d98ccb0df21c4c3fc910719961f8c0068e871e0b3c142e885cd1a96022c25c4f058fc600340058f050cb212e46a585d2a1131f8c32b9088a20f0c3c3f189b113de3a7c32b85d10b9a20441ae810d17ad44162f18ccaa1eb0034005846d0b62246448e8bbb11720c6c0f789b70e321c1c00a8e3112e9439e66590d70b62272a82ec7d70b593f1e344868b171d36ce6248ccb85e6003400589cf1b66260c88389cb0afe439c4bc8ccb12ee035c82e89d71f8e278c87a87f50fee17e44e3846d216616b41d5891d131622e41ab9105063543d606b800d00161c644a081ef1b920c6a82ec00b001a439c4bc91071396332c4bb80d7139e) (q (ReplayFast.packedGroup 6 0x2f5a047c94b136a002c00681e7132a179417a80230042262409f4065801a0194005802517be0d6c047894083cf252c4da82f5001a019400580250b7634640f385fd22160d6c4a089ef1b4a3c547808811011f023c3428f9113ae43f44be4f01929626d40f3800b0b7617f401180211e0219cc09d4f15a1a2270c18f8061001a002c1f183e5102a204c49f865b0cba194485c4bc784ce0ffc1c8408f8bfa019440888150ef60b045e389db196a1e8479e808f0af6070c3414da593de0c3c868806300c20034005898307c2369486889c3063e0184006800b07c60f9449f88150716194478a4da5a1a2270c1d581e7001a002c4a589b50b7617f4885835b128234644e5857f05ea008c0108da5083206d409d8e3981ee38e26d2c3ab001a019401288dd11b622cc42e8c6b062e1a145c081ef0e7640644eb41e79a32272c4a589b505ea43444e1800d001626046d285fb138e1fbc4c38985132232bc5c4883707523f140f383eb1d36106c0dd887910f620fc7ef4fc585ea0fb4083834083cf434468c89cb001a002c4c0894b136a36942fd87ef130a33cc4c688ff138e15fc18789af1352008c01081e7107a2de424b85c30b8e14ec07b84d1007e089c1af867d02713e260f58fc483cf43444e182f51a32272c006800b1302252c4da8da50bf61fbc4c38caf07522614679898d11fe271c2bf89af1352005c7ef883b107e213c24b85c30b8e14ec08284c908d2117c423881f074e079c18b43a987523e227efc7ef130e30ac4d780171fbe0e9c87c88209fbf1fbc4c3898d195e23fc18c831701a226bc4d48017228e207c0f181e7007e3f7a8a3c45f1b55444e3f68c97083143e62348daa9fbf20848958fde9b4b3464006800b130216ec6d285a313de1944889894b136a0bd486889c300460084006800b0fda26144c88b89106e0d0407b813b036a10641d5914a9b4b0c3c868894b136a16ec885835f001a002c6d289809cbb36fc6b04da5844e34644e5857f0b76252c4da82f5135e26a40118021002e002c3f68987130a26446158caf171233cc41b8da521f204ec07b81171cba41f41a185c50b8e062c1c9854506320c5c42180d103a2223485e821ca1f343444e1800d001606d46b990f9127d35ce1f28d72a1f3252c4da81c3036a43444e1831f00c6018400590f9072610641f189ef0c4a05941c891472293205c15d808f0f3a09aa8a3c65b011e0aec40950f9929626d40e181b51a32272c17a90d1138643e420c8341067e44a420d83a7020a041c74d89ef063e26bc4d4806300c2003400b800b0c4a05941c5838f07fe023c135853517523ee410c8974a1f30c7c030800b07c60e2c81ec62502c9369686889c30fda264441b89851712252c4da830f00c601840118021001a002c4c183e1075639746d2813a9cbb16ec17a90d113860c7c006800b01ee045c0d38341035a0f941c5893e9b4b252c4da90d113860c7c030800d001606d40e1841907c60f9449f89ef071622ec0b24d19929626d4006800b0b4a17c481e89830c4224ec2c38e5d129626d42dd910b21a2270c1d582f5004e008c006800b004a1f7c41889e7199e0c5c1ad894103de275c68c86c90d8e1c2c4e3873b002a201c16889971cfe43e46d289ee92970034005894b1302451c4e580d7229224ec2c08d5aa293002c00690d113860bd44a58981228e272c8a4914b8c4a260a8a4c3ab20c5451e86889c3001600344a589810c6a20c44c151458aa2023a85ccf15011e0aec1c8494b85ea252c4e79145207a246c4a589cf228a40f406b810105ea43444e190b913bd360606b857f21660c6445788b719e632846c05145a1a2270c005800d13060eac0318061061e0f844a589cf02020bd418f891b1326188471c83e307ca24fc4f7838b1e2a20528a1c71906b9246e06b891b1acd252e2f191311296272a8a0c7f90fea1c4c1ae494ba1a2270c005800d1296260c1d582f501ae0c64459913f933a35624a5c5e302320bd4868830f001a002c81e87f90fea035c1ae87130e3a1c1c4eb89c712ea11b4343894aa1a343444f74d85824a36141a150f9804e0094679885b1ac21a1487c89daa27b1c5c3fe513b8e8e200289cc0a702a540961d89024a26f03f41a051358fda36fc2e35107a20e009c012870f0d95234641588d0a2671774898c5911cb9448e24d86871b61435608080d7175541d62fe9074a1a3448c86a90d1102544be4628342a1ab0fec1fe90d4a25b1a3c49551258b0e2dca891d0d1102143ce2c090f2a23b0d645ef511997120d0a88ac3fd0cd620521dac82b11a20ed287fc6851255434686890fb87fa197440a50f381ae421a877cbb30665436e1fe8814a1b3216c4c250d1a1f643ca642c213190a1faa839cbc51e4928ce1dd838893bf003400589de93d716042d5431f94660bcc006800b21fe26145c49123068203dc4f58995063e445c4da431f94660bcc006800b21fe26145c49123068203dc3f189eb132a17442eb8491222a0c7c4c590d9131a23fc4c38c2b223a17844e5880d138e436c08e9073099d3be674d87bc93d70034005831f1316445417989eb130243fc4c28b8922460d0408089b521a203dc88e89cb0b663be44bd8023004207342fd813a9df344543f08027004a11b477c50db801a002c4e5911513bf16ac2c08625127505c620d8171082d0c7e179800d0016) (ReplayFast.packedGroup 6 0x4172013c01713ae277c4f18027004a1bdc69540219b9a171a00bc00d0016271c4c089df13c62fbc03089bb21a2270c01080250fda26144c88b89106e27bc20b82c5045a25ec4df89cf002e1c6c169825b04120d3c78a4017a1a2270c5f7800d0016271c4c089e70fda264441b89ef083208b44bd89bf139e26145c488ab082e135c13d8cf3130e30ac4a08583058e272c44680170bf626d200bc57f17de43444e189af1352005c08081b71b6e0d142e3854504163ee24dfc5e113cd22ae5f7800d0016279c180834101f204144da85e913292236006800b138e26044f387ed132220dc4c38c2b17de43444e191290bc226522c2c3010b0a24aa26bc00d001608b44bd90d113862fbc4e3898113ce1fb44c8883713de105c16289871952277c4f189bf04120b4c4a0822904261ab44ed86850e0225f43c28e8b0dde260c26b87510f9d160e4e389e700c226ec868831f004600942fa8de885a70084012871b04a908b686889c317de003400589c713021fb44c8883713de105c4c38ca913be08b44df829d1b4a160c23586b10d5607441148687043a0b4c44688aa9b4b003400589c7130227bc11689bf041243444e18bef0fda264441b8417058a261c65489df13c600840128277059a2f844db89db0e0609524dfc00d0016271c4c087ed130a2e245f7806113763c9449f8e8b1d69169e26785390ad108b686889c317de003400589c713021fb44c8883713de105c13d8419130a2e244c688ff00c226ec18f8023004a41742c1846b0a3a1d1c2698983045a36944db8331137e0d3c17e8977023e0d022c1c00d0016271c4c089ef20ba43444e18bef0fda264441b8419082e160c2d38992a0bb003400589c713021fb44c28b89130e31ac5f7806113763c9449f88051d6b36944c145a7935e005c2d3882111520c7c011802500c226ec19889df138e279c868829d05a6089c2f883628b4f279c86889c3037217c44da4583801a002c4e3898121a2270c5f787ed132220dc4f78419130a2e244c38c2b195226bc4d4801708da16c42d4816f0fb616142c185a7108e0cfc0e8882293df01844dd831f0046009486249df801a002c4e3898113be260c03089bb063e008c012833313de3ad2780ceb50665277e4f3800d0016271c4c090d113861fc44c38c2b00c226ec6d289bf05fa2fbc4c28b8906820c7c011802506620ccc1c98991106e105c16889b7069e25dc08089950bb2272c20c811b13bd34b622f8b8e976f11b482e8d6293df00340058f00938f2fbc006800b13ce2edc86889c3001a002c03089bb063e008c012833106a225044e3801505a20d4c4bb8333072604044f789d3068127be86889c3001a002c03089bb063e008c012833106a225044e3801505a20ccc1c989e70fe6009c17e893f1b4a260c20b88db18d6438c40189db0e7a34b24e3c9ef001a002c4f389c7176f178c4ca49c7801a002c5db897500c226ec18f8023004a0cc41a9897706a225044f390d1138617bc2fc89cb138e439e2bf8412a1c70034005806113760c7c011802506620d4c4bb83511282279c86889c30fb6104c2fc897a976f0034005806113760c7c011802506620d4c4bb89e70fe6009c695878d13ae2edc4e781011f2217bc2fc89cb138e11b47ef834504121bcc25b90b98cb620427efc8bd1fb330ac6d54f9187c631c25dbc5e313cf2edc005800d00c226ec17e893f1b4a279c4c14da5863e008c0128d19878e0cca4f3c06113760c7c011800d001600946d2899322620cc419989cf072620144ce89a3117e326441b87ed13ce2fbc1a98d191e2b25dc08083449b4b01844dd831f004600948778061137643444e1831f004600340058025133a268c48b88bf193220dc3f689e717de0ccc67f8d19072625dc1a2841901ee040408d8da49e031cf4871897d0d2a275a5dbcbb717df3c544f74bb780c226ec86889c3063e008c006800b004a2edc45e88c1117e23146548c2b178623744c887ed13ce0cc4199835106a60e4c4a089770832105c16382d1059a06dc0dc89e31a3232d44ba8e3913ae1a1c36d8f0117de264a780c9af1352005c36d86d90a8e2de4410846f182607947da85a89c731c2c3fa4bef801a002c65a89752266273c24d87f50e2e25ea5dbc00d001638e446e8c9921ce38e419f8209068203dc03089bb063e008c006800b004a0cc41a88353128225dc109810113b626545f79131138e272c656893b0b02237448b8c07176e275a71cc33f1c7234644f34e39868203dc03089bb21a2270c18f802300420034005802506660e4c20c81b502761fc44bb89870202046c61589952262272c6d2c00b001a26544f58cad1275346603089bb21a2270c18f8023001a002c012833106660d441c98941082e084c16889db196a278a478c3a711e1252e1d3831703cf09dc20b406584e62e3a031c5df1fb101860318061061e434403283e113de002c00681e7132a195c4a589b51b4a346486889c3063e018c006800b07c60f9449f9149071136962f280230042070c086813a9a3343444e1800b001a01944c1894b136a079c4ca8e39075617940118021027606d420c89b191b626266358d5880cb01944f7408f85821022032c94b136a002c00681e7132a179431a82f50cae204440a8f15058201944c0808f131204c408691450d0526262f289b10046008409d85d50386))) (q (q (ReplayFast.packedGroup 6 0x47048e1c79d1695470602d800f002225d28dfc05b001e00444c54d1b9a3646f602d800f002228ba65bc05b196d46ee10086c8a37321ac48e4ccf999e37ca8dbc1e108ba1b2a8dac2fd068546ce1d58df29dab3b5424451b1889a164424451af8b221f928d6c0c9063546ae22b850e98e700f46398dd8a3531c2c5fc51a7874228da8d2c39b1405468e07591a1869e0cc28cfc3a1100546760fe919b86920cb28ccc27d04f208ba897d12f12b1465e6358b80a30715fc71f50a78736463c00b8a0291a307bc7bd8c251c8d0ee646883b89fcf031c19a4e3381d60cca60ac5991829383607b8d9587ca3652705c34f0bea03ac7694dff8e7a429a6fdc3f91025360e49386049a771a2c0e886ac98b7457c3c14be587260cba5dfcc5b068529de17a8bb894e7004c0774a6fa18242bc2784a67898e04a2531c83d0081297e34386d894a71d046b54a4f875637ec5c04a3f88a212e251dc59d0fc926b639d8bbe92930c1c3f2416d875636d204fc47f1a75016e02d894914a502760cc85c481370ebc402409188ba16ba02dc05b14ed02061658be480fb1d1416787b680bb31146d5405b812238cc539809d013637fc02d85fd0bf615fc5378a4f013e16cc3f48a6708ba11b44c3898514be30ac635892719e616ac063807d14c6126c2e380f700ba04e203fc83b1fcd017602e8b6f0d821b24125872680fb38cc539805d00fe01f404087971022190c3288a5b0143181440084f50e761cc204fc05b012237fc2fe8a6f0bf6293c2bf8e0d013e298c37b8df514bd027e0488dff0bf6293c02d8e0b013e02843e8873b0afe355451f8a5e812302440b691828c031be43fb409182da38cc539898718d6016c2bf8c2b147616a44c28cf30202171c21b85ab01aa37fc2dd85a5012226b430084bf100a200428f828100b2360c47782ff232b443c2395193905a24f43245191875a1d147454fbf8a923efa677c03d19dd341e22e8d06a31f0e6c401518d8fc616740788332a3170eb420b51898a7615243da518785ea3f726e5c8770375336e2368c1a94d7035c66d4a4388aa12e2362c4550979017e13d841680bb01747198a7280bb372c0b68a6f00b61b144a48a530afe298c52f805f0b6611b4527917f0142026c2dd80810fd2261c6358a670d3a12f427585fb1476357c5218c2b0b56031c3f0805d100a20041c986a9066629ac101518582c20e3a6d4c5871e6d29ae0b68a6f0fd226345e1898719521a14050809f013632446ce8be314d61cec527871b09da36a43e751838fd229ba72ec5871cba1fa28c0c5810b6545f639e917c90133804404517f889e12328bec6ab1776267c400517b889e122a8bccca9124145de49588bd177145d622e86c0a2e705040a180b5022d45c635787d9063545be27890af09e545b63ac847d0e62156c22d516b85ce1f32885c6fd22153a8e1e38ea28b7f1f6c2df5169830e34f48b3c01301e14586198832d030a45828b2c307065a458e1e183c500d9458614a806ca2bf20b44b5515d87fe456e3cf8818a2b3099c1c482c10e65455e40088050e860e946b5515586a20d4c02351538a6606240364f6f8b1a3dba8a8c17702c9453e31d8e75194e45361e4880ca29716045b95149a12e1aba8a3c703228b087c3764d938e8e364a899c2e70fa944c657b8e6915c144361848699145e0c1c78685270896114437586f504422e54885c7030ef1441e00f801d0d6143f62c282ff104543e63529096a1df0394076816492ef28ec008800f12ed438e17a833ea17f13cc85f84eea1a3432c19f83410426040454550cb964a408456950c589c234f285dc46d1731424e19880bb1cdd2f9616788448017002c5f2507f801642ea83bc00b20ed31e60058c78a0bb002c8654deb801637aa79dc00b1e7540ee00590929a07002c6814c838016320a697c00b1a5d35160058d449f0f002c7c34f1180163c427adc00b1eb502160058084905f002c41740838016020a01ac00b0069021e0058086806f002c01b4f0b80163c2a01cc00b007128be0058a2e8d3f002c34f4e77801639da3b8c00b0ee139d60058e749cfb002c73e4e2b801638aa737c00b1cdd35360058d4c9a7f002c69f4ca78016329a6a7c00b1a9d349e0058d269a8f002c6a34c3f801630fa694c00b1a512e7e0058b9e97b7002c5ed4ba180162e82036c00b00d92e760058b9c970f002c5c34fe98d0e216a7dcc18902fa0e327c9c5230a1d3c56143910c9d6b0a141344c3587a230d44064de982fa05926d2c2f518a1330e29d907e986b25f4498c00b12621d7c73a4bef865e0ccc1a88202971b1a6437a49ef801640ea4f3c46f08ce2e32377c6990f0a1bba4f1c5c70a8a17124ebcbe1134e275a4efc2111f421b624edc1ed13af07945c749cf83d20be418d49cb8202048a4e3c7171351270e2fc8f3c935f035c4d749bf8bf244f24ddc7190ff926de6618bec936b1a643cd90f68b4f00f42d38f80935f11b461a82d2935317e43fa48ab8972175a090c1210835223607f86471f1d009e01e802682eb06e406a81748b070e5426bc2f71cad0c7e3c3881285a707bc7c987d917c508b623086890d5d01862b887ca804f125426740258aba1cc2011c2d1075639fa00bcc6b11b5003634a8fe88017277c4f1801713ae002c88389b680170034005802712ea01844dd831f0046009419983930426) (ReplayFast.packedGroup 6 0x18a96dc6930dfa1bb27a3c1491e8d49de3499276a5b301644af874ca5af1a4c37d9232a5ab41641b752d38bb648ca968c795102503be2dc8ef501dd0a8e00884af0545421e06b8acd210e2bda967c4b300714b36008897ca5970eac20c52c9a3961bc2963c4b30de94b162928512a5870acc3e852c1801e00444bf4fbd83723ef295fc79b0f3241da95ec7d30f960a3c17452bb910a211a95cc78d102d4ade286923ea56b0b4473f52b3896612d40078038a56300440078994a55f061c07852ad808e13c2955c69b006939be73780f12553019c1014ca3807a1fc46518124a54f00f46014be597ca201278fc28b05d522262a684b685473c7c2cd85d684e7074415182731111345e1aa8d16a54b0c244bf503d8a664a94217818300da0a241c68389033e0c2c81e52a58a660a3c0368fb9055e0bac3a8826aa5470d5c215842d05c2060c03652a184d21cd281fd12b207d4a7e2bf9134a53b039c197529b879e0f340364889843a22240fa5299917e21743468852a52f0f243f1880d051249bc061838ea52b167c2d08974a52333f467f85ff0e4532ce20b8cb3062d35362ee83228ecf35343b39290a52717cc64e5291901a4a3e31e907e87470d3470b437186ea0dc41818305074a0e8c5c7528d8c6e38aa3b3c76720fd4a2e503868718f94a263cf8b26a50f011c27552858e763a2a941cbcb1add4a0637a86ed0df612da93fc7a3102549f61c781a902c949ee2c885970b2a265293cc3bf077a01b293bc6fb1a350f2e1e583c900d949d66a683c91ced379e1968de7066543be8778332a4e7126c6d8405f8502017a0f3c27d03cd454e3c4878b001d016e02d9152a2ab016c8aa516580b645928a7c05b229d27be02d89ee8017016c005507f80b641fa63cc05b18f140c602d9030a0bb016c82e4deb80b637aa79dc05b1e75422602d9088a077016c81d4d0380b6340a641c05b190534be02d8d2e9e23016c7884f5b80b63d6a007c05b001d004602d80109e3f016c78f4e7780b639da3b8c05b0ee139d602d8e749cfb016c73e4e2b80b638aa6a6c05b1a9934fe02d8d3e994f016c6534d4f80b6353a693c05b1a4d351e02d8d469a83016c6a04c3f80b630fa694c05b1a512e7e02d8b9e97b7016c5ed404780b6011a024c05b00912f5e02d8bd680db016c0364b9d80b62e725c3c05b170d49c614083b4a4df0e3c1c481a91bd149b62bf8b72a4d7016c7c3800f002200e4379462d80b618b4314806ca4d30a44103526780b641fc406926585260cca931c05b0022260272ac05b0cca199c72a516180b607f448686c70a624582784c5cb1e1149865f38b891b161f641a1525f8d0614ac2bd51ef8cae3a7c40882c1080647bc0d185d509b21a0a92ec05b0cae3a7c408840117ae496e2e685d50b3a04428b1c05b22c54966148818907b9495e14a82930669495600b918ea4a7016c38284ed09d217fc023525180b62e1c399524f8b9a175c2f48110a49b016c0088940a497155c924c5990c3e3054923c17d23d13b2605a81109c9b06c476443b79c9a304a13cc2130d0e07bc3578943129a2f9c5c4889b1172297c36d833f0686277c11783170636151c0cc8279081e05cc42783b6a48b0afc110500ba016171a62ec5e318b9490e02d86330c6e01b2920d0fd108d24c602d800f002224c291fc7370e620aec134523d80b6003c008893ea47748dc39a523987ca214a91bc2b904d148d602d862f0c6241fc6f54d4580b63512919c05b090a1b043638ef50a660a4c03649bb86ae26ea0d5c7e10fbe06bc0d552318aa61144287484d8a1209aa0a3c05b0a0a189c03640cf9042207c0678147109925e61858978a45f1e8c40c51e9834e47a2916c6f70dd948ae23684c8a4531bec376522782b60e3a912c2650e65473638d91cc911322244405223842608640f95221832e0dd290fc3ad059e105a90ec56508d6132290dcd6b108e213c44289a5224148660e68682a42f22746b55215930e31ac63f51398c1a18140cb9138a4271c6c3ea521187fa0fec7ee520f85ca10ca906c57f21b30bf486c410f821e020a905c99d122e36aa904c1ad0189481e39d85610f9529be537824f80b6093c023520580b619e40e58e2b0fa102be0578152a407178c2e64ced88da33b2900c79f158547fe02d87170af217e489e835906ae011c86084f1089234d28fec46d23f7126c67651f98afe35528fbc2fd156547d62928510a3e7438440051f195ba2b5c54c8ad9148a28146ff51ef835a100a8f6c61f02fa058a8f5cadd0e7a2b5a8f4c0bd02c5474602d881523a220428f3cac515722b047188ab6a0ef016c0079076a3cb07bc6f951e38d0e1aaa8f0c10b01e6050a8efc66923bb1e7440851db8f3e204a8ecc2c10f49475e02d8011001e260a8eac4ef09e214a424651d38e761cc477d51d1835a2f5a8e7cb2315d22ca455083ab0e7a395a8e6c04504b1472e15f8f8780b63e1a843c581210d13f634e84fca31b16448c64da785ea369a8b6c05b02f201b2238c09908e143f63ec90fc93b700744ed49e7803a279a85ec0312179421e17b90869ecb00bc7b244fd89fa45b2879c2f721e5027e227809e9ed727647b548f7888a23da787c55d1e1d451e3c89146998702646615081806242028e4c79717193d3e34b8f4ea38f0adc1344a3f8aa628fa842c0bd2109420e34c9082a38b)) (q (ReplayFast.packedGroup 6 0x122a9d3c2b905660a5a09ac0bf026a4e9c9c0c44f0896167c39b933d16e20e1430f81b127014ea658b8b2700ba2d5a9d3c0bf026a4e8e2cf937d089e112c9d3859f27454e9e5ad83ff0cca00429d2c2650e6d4e8e9d1861ea1eb43d458f53a387061f922afc3ff0802004433287930abd04d63108134a6fb06c49be53a18fca0c2c785538d96964c64554533b95960bd499d5387930e32a4994536b8fc24e32997c661265e2f5c4085363965a2b2453b8a92a6971e1c399532f8cc24cba98dc30726d504d605f852f1a6a34f435a86fb0e1a04d4313806d16b63c3e99e82650e661cdc28587a8905f06b483b461796ae1fb44c38c6b09bf2b0c6ac8af088430f2469741359a6a34f4386871509be1af435a830d017e14bc1ff83f905de04d4313806d04ca0ddc39b861719c904d629786510c4a0fe41f1813526361a0a1bbc38106ee0a5a09ac3f9060e458c8b2833306c604d434140bf8a5e20bc35a86bd08424cf478784e5017d3c3e9b68f0f0362004205fc621017e20bc1f18d3d0df61c549b150f580ba2cba862c6130e6215743d4430d8b6a431205fc421105e1ad435e852f061a4db405f84e58c424062186c613101e1cc205fc421105e1af435a852f08ba02fc9b686270c42189469e90c509ca137c37d8715061a15f42d089930b662602186d33d07c64e8418681ad03460ff41af814127164e1c4ce90f50fda4cd49a58c7f15cd0c3699e830d0fc94e8663d840324324a6c98e832d066a0c240784c7b83461a0a186c30d070e31ec007536d8b3e4db29cfc05d132513563f28309010502fe210882f0d6a16643f2936d09aa16d42e880bf00694db6009850d26d9135669e90c509aa4cba9cecacb2737355c54a53998c4e01b29a5c987130a30ac5c48dab219510869a58420a72f2c742bf8b2ca6ff0c2478544218842004c2cf937ea1eb2b7c56383a116362b7c5488ac701ae0bdc87a539599324ce29c9c18703120cca210c62108414dee045937aa6eb2b0c70c8adaa6e32b4c0808a7c9c934a6c9834421905e1af435a852f1a7a431480c84d509be1bec38a870d0842392299acad1265a16ca98ec4230d0539261f1936288431894297901907c611743138421018e39242be85a101e248645ac8e6d26e139269be93350c3e4c747245371a6e22c742d98b62a6e320144ce89a3122e20dc2d78b19153e3d5457344218a5e4cbc313806d07c611745ac84210fc62d5c3f59375130e26141c98c2b17120ccc9b84421a6fa0f8c22e8b592726100c3418423039a108419a939516362cac56389f315214e563f69375130e26146158b8926e14e4e1f182b905660a5c1c99375900a4e1c4ce5371a19636ac56183a115a120be9b893750362184c91d882f16e24e062ae8010905f4dc49ba8613247606c49c9862d0a5e117424584df272a102c31581b1101e1994417800f23ae1a149c08966a72b06c420581b1101e41a420153938a5e34d48bf8f0f00214dd63109374a72341641b6538f87420e6c55a538d818a020a9c5cae116a22d8c5c58aaea7132b5c63f8aeca70f22fc64c87eb15be2ab48108b4ea6e318849b85385a5360cba961c2c125854e0e4028b58a70345f400a537f88964db29b7cc41267e4dba9bec08b0352392430f537b811a102a9bcd07f1c4d4dc669a8d5126e22d6a9bbce6d10094dd669a859f1aa2004c9b6d36d0c3d4c5e7279316a6e72c74596805d16c54c5e400931713394dc6009936d0b3e194430f536f98d620045ac536d82fa06a40b1536ba2c60cca6ffcdff16c14da6328897ea6cf148c244806b247d48ee1608f2324754d962eb85cd0bd642129b1cae305fa4cea9b0c7a72379148e291844b0911432e8658aa099b34a6c19949b399b226ca9afc59f0b4225f29aec2f7072a0dba604cc0913794d6e0468402a6b339242258086a6af112425b4f0787563c1a9aac34f065d4d4e0078014a6a3167c2d08086a69f00449a6c00f12f94d2e3288b5aa66b02dc99a53498b3e168404253479df6200a9a2c4df0a52123a1eec06900d60f729a1caed07562afa9a0c2d115d94cfe77d8b58a67b0b0415c8732a6772ac45a98c5716c94ce63f58b64a66f0bf4824533582f2058a999c13f028205fc0795331963215fc594532f8b321732996cad30afe2b42995c4e109aa1732994ce4f0d5e2b0c993c1ef15514c961a590c6a6472d1c5188a7116a22abc564827985ea09e26ffca75146a2ac45a48b531bfe2b2a990c49b16094c7e5a6849b160d393e7278b40a62f251c98b531d8aae204298dc1b515862d645ab87e9132220dc9658af0a6330bd462b53178d562d0298ac2131af14c4e5be833ea6230c1c39987531c56489e8b19226a61f126c2bf84c9120221d2986c1431dde012a605cc0b14bd4c2e1858390a6130fbc1f88b78a60f07f41a483349a8f18ec6a353058fbe1a4c2e985d10ab2290a981c6590caa4b02980c3d70ed2203268cc3071a314bfe9528332a5fb1f443e582af05061c3c17452fb9b5616a42c08b20a53b01b494d929ca5f3310c5c152f78a5e4a6a68fc5791a3d4bd63879160a5af17b496b52f3860a216a978c7e5061200e2977c7e106614bb634986eb0dea1bf411052eb8d321e5c65c52e988ba2e52973c309259d4b9696e80eb0a5e39dc83f92e383f20cd2970c5cd0ba212d40869076a5bf3d1c1b752dd81d6) (ReplayFast.packedGroup 6 0x12342cf801322fe3544308861f0c4e058c04594488d7b1884297826d22fe3544313935885df1884136852f091a167c009848f09c24d146a886110c3e189c5e880bf0a5e188413682ef1d3e1af2905d3a527510bbe297862104da12342cf86110c4e354430f8013091e13849a282ef17a3058c0cf868285df1884297826d05de1af68bf8d510c4e01b49d28bd0861b2bd41d58ac685df14bc310826d22fe354424686110c4e01b49d2848f09c2414405f845d0baa0bbc9b78b6485df167c30f90850e362d5c5a08d1f025650b49c387ec84db02fc45d852f0c22188435e830d26ce167c22584792416514438980130d6a02fc30f817d02c601b40458089033e504c13682ef24be1fcc216828d08610bbe17782970726503a905c625061a4d9c224844b0b3e004c31086110a5e02fc30f817d02c601b40458089033e4e7c92493f528ae2e5c1438283085e11749b9933516362b7c57a920b1655515e3d28816a7eb0c349b3844b0c2211249cf92490c421174a2b93a8a73f0c349b3844b0b3e184430f801302fa058c04586b528920c349b3844b0b3e184430f801302fa058c0cf86210a5e01b422486bd0d6a02fc22e93f516e22e5c3e28287085e4e7c9b9933516c94fd630f817d02c60224297806d08ba09b49cf93f505ca0a5c94d8e26a7eb4dcc5ab9335a66a384c9fa539f82fa47a42eb430d817e22ec35e86b50c421844297830d0e224064291859f0c3e05f49acd41b00d910867d7941e86fb458c18393fa861b1884308852f017e11741be806d02b606247dc838b0fc60c2c30f93590a1a142c133830d1e16020c9cf437d817e1ad4210945d08f20df45ad539fa4c64e7c958545d8c42148c35a941ba74a2d6a30bc67f085d108638586210c2214bc38685230912167c30f817d00da506c21086210a5e1c3429186110912167c30f817d0d6a01b49d2870f017e517430b8b58a8bf084c54f545d85ca49e4217842b039a0d82a2dd3210db950b698d8307050a50b2a2cc3e515c1515e3c38b7086fb4e94132861b0a1642a41be838ca8ab00e401a85d4a8a71be4382848ea8a31c2c38b848ea89f0a1c39b544d84262aa2a25cbc527e54eae93c838c8c2302fc45d86110c264c5c2279445277e2d6a308c6110df21ad49d586130c9e5126a098b5aa7571844297870b0e2e18842475369959e2a7458193f315c943d6099842897a311749d4499587922f42308c6210c22117432693a88c2318442278613277e51124c0d0f516c9184605f9411130214bc3088995091a4eac1859368932b185431690a9061625f24c0c0bf28220c34309861108ba51243f0830b0e6e26047858265132a18b49cf54498c2a18441c893ab04ca18b469a544781e2283aa22c64f0ca60042a20c30707760d34a20544395863dec554544187120abc215543f96822c145548b2715862c5c546943d8afe26ba1c3d279070e01b2a1dc2df085d50e66bc8a82826b04d456b54378fd2261c6358e6d100550d655c81ef153d50ce1d58dd0a8630404758542f87260a5aa16d163071150ae1de838784c20e1aa14c57f1ac14f766eb8aa49b4f2c9c6d38a8c86fb0c2c1be93dca7031e549c0542786161f92a12c03d02022efaa11c5590aba1bd2a10ca75146a2d2455882791595507e5a98ab1161a2cbc57c841315294e8e9d18aaea83b0214043808326c1506e18393aaa8330c1c1dd9324a82f031c6235415810e504e39893bf0f5150469b39316a7fb2ac456593fd15f1503e5718b5316c22ac479a8af8a6cf18849b3540d9bae2a5aa05cf3515694fde5b390a595c62d4c8528b60a7571ad43f25367a7ee1c4435a93ab26ce2d6a8f8d1f1156550260f789b6a80f2cfc5538aef140e2b02a02c73d214d500e55290a315d950061f28aeea7ff0f9457853fd8e7a160a9fdc333065a0d4c07853f7a7562d949d5931727ee188469e53f788ba12149fb90f4a7f3386456553f78b32193499553f595ce017457453f3842639aa9f8c1c106c14fbe40293d7a71e4f5c559520ba41631fa9f6cc4326ed4f5604193d48f931f2421853eb8ab212e29f4c7e918223e029f3c393018e0cca9efcae327be2d9a9f2c0bd006931662cc8c589f5f3ebc58f53e38cf210ba1c3c2d7052d0096285802482f705ec1c353e195c64f7e7098af8a7bb1ccc9edc0850f514f665928db715150dce547931f1af909ee3de827b0f690a961b982a506dd4f5e1d58acca7ab498c91e91d71c2646fa766c17b1d994f4e24d8d8aa7a32b4c57483e521954f3e06b8c46a79b2b7c5568b4f16ba428c57a53cb9c262b429e4d2bb03e54f1e1f28af2a6834d0455253c5820a42f29e1c0b500694f061b18a0ea77f1cc415d8736a77b1e7c79153bb81121ea29dccadd1c322b12131c2630e654ede7098aeca76b1e8c10f86f4a76707e419653b18426302a8fbcb2d16a23584585510185ea47da509c143142644029d7c52f09154eae05f88baa74707bc564538185be1f42272c00f02c50dde5708af707ca4e2a09ac3e515d902fe05f813527024e8a09ac135017e14bc9d584e5262e1ad435e86f90e2640642c9862d06ee3c3a98bc52f0c421232272c52f026a4c5c35a86bd09c90dde1ff83f905de0ddc3f253178a5e04d49d580bf08ba123424585930c561c743829317060e238298bd33f06ca4c5c99153ad860e08129d5c70b0e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x943c3865110210a765e18db90efe297c14e87b6a97f0994a5a8b9712fd52f606889e6804b189401254bb831e06eaa5bc687296d52e63188b86a96f2f844f386aa90a70fb442954b584ca4612a59c62f07962032a58c2b7044952be148828d04a152ae3438d9c84db17ec1a780e703923b4a012cb650fd200945a4898716ce09b45b08c6b29531cf4400537f862a1aba97bc5e925ba4bdc23b937ea5ef4b7497b9324a5e705fc0c0832e9d333a649bf4d2994fa29fc63f8a9284db09b432786532582184c313936f29462d6a136c26d1a5252aa136c62129522b8c5b38b6504da454e5658c6d98da1fa286ccf7125e62072136d4a92956188c9b7929b05ca09b438d948b0092454c5ad426da95652a4571802516922d4c3438b650e4a15e486c81cd0cfa011c3f78987131a32a45e1826d09d6124470150d98d0617843f68faf21b152a65b38b651c0a52a45ad54ab8c4a52aaa56d3f3156152ae5b39395133a2ecc9ca899d16ce2be45ad8c7f15c652a6313936f1c5609949b9918512fd06960d881a4a94f0ae41c5520585be1e2c90254a5918a0d12a4ac2610711454e9b782e70c4e38aca4a8c53293e4db48a98036a94738ac3c58f22a94349e41fa842e9ee732a46578f731255527e1a481f904a1527638d8b04a9370c5462354998132024c52a849b09a151b693c946ca92f364c3eb902ea92b188c1738349253610aaa49c21b14bd520e3aa9482a9230f0c0fc83070659523e6738b269fcf07847f352b78d3a4adaa46c46d15cd454e0e2867f22a61f42a45c3552209522606f91a0a7eb2b6463f8aeea4130c2c9fa9209001d4dce34e850d24924dcc270548780da458c0c38334a90b056c30f5227860e489c036548387860b8c13281f9052d135e1d084d6a9030bd442e547f86164fd2a08c69d0a1a5042a3ec095012e106aa3dc00f249951e629c86d6a8ef458c183946d87160e240ad946ca8eb064c20d49ff8d3a27faa39c77b1bad51c604b809328df084c119546d84ca01b2a35c98718d6026a8c5c031005e1b6a166c2cd2315377628f880084db11746ee826ca8d30a1410153df88de1d1c3555283839a347a2e7c19f02ee073a012c5cf1a4e2d942e7938d15f22d6c34a8757004a1b2457181e10c224a0c565534d85fa4d746c6819501562df2628cdad1551173e5b3934d15c62d949c693df0b9e2d6c34a8c5103fa1b243ac905d030e3922628cacb267226b44c345cfa69a2b8c17e8c5116ca2d9c5b08b53146a27b453a872715621fac62b898707e20fbc63590270b9e1df442791568b9f2d4c1098ae305fa1fac4c28b89068626345e18c5707de0fc44f68a751d521b7424885cf278a2cba2e7c0f70b3219342f085cea8cf187c0be905ca56b0e6c95a546583fa1a5481d86c8a8c7039c19a54618d1a1b5a5b5c59316d5136e2eb84db0ba126b66578c6b233e26b45f64d71893635c44344c51a69a4e345ad86950e9e314436481ff247e1434952897f0b421f9294ac49b253d31465b38ae30e9e1a549c68acb05ee0e843648b65159607846284975a52a34c44ba5449905a2444a24545d87420bdc1b654579086514e34790c8853f084414f5449899e134428d8568a71b1ae4136538795b60e84561534d804a4c665ad92638eb64dba6a8c59f12fd186634b87df0d0a1c34387926307c618643328d508c3310041ff800f0c31354604381610c3e28fc98c8b570fde4e344c68ac1152e2aec5e18d5118ad4c6660a80f716ae1fbc9c6898515822a5c5c482130689498e34b88150cca199c731934c9aa30bd455b93d3152d18661f183ff080247049319319249918563328bce8abf2d5c05f86c90e1e00949c381ff0c32458c1dd852b0a4a354430a83ff08020ba43e88bd70f26157c9a64615860e0e4430a88148c330c1c5e886190fc94e1e012870f13ea19449b7828b0522461440a83e307fe1004644924d23824c6698c8fdca30b0c2c8c2461183fe2e7a012c0bf0c222d6c34a943b12fe16840129386a877167ca1d4025804a184ca095387861605849fa861f1e1e4cf4282850b00da4e1c007543b8a1a116c398855b28255046252845aa7eb058499dd0a926dd184605f870f16b61a5492493732582184418393f48c231a5492493732582057c30883e32675184636489f50c22080294ec34b25394e1e0d69386a81f003c93153f599ca4e7e2cf93998b42020a9c3c18701894dce3c590f6a6df188c9cc53678bca48629acc3e307194cd651f85d69157004483b88aaa493142c3c4873098b30fd4a1d4629860e164c0b080e518b218a4453c1ff26350b5642788a705a9482e34b897c9aa339e497e4c598c3e14948b18bd199260e3c15c826a9303208c450494585220f8235ec7eb130e30ac58b8d9f164d1ad62cc861f02c2098401c84af09c11846148838c891b0d3450740bf84da02fc297862128a502fe05f8611102a1232270c59f0022057c30f448d8c2214bc35a9051091a5044009859f0896187c0be91e902c63164310845d13011236310848c89bf31ac26f8b58891b1ad429790510c2211746a8917f091e1234270859f0b9a189c905806c8d6b188413686fb0d6a1844297845d0a461224009859f0892187c0be86bd23d2058c62c89808d7b01b42cf861f274a057c9d482ef8b9a17944a2426d8c4a02fc45d86bd0c4214bc13682ef28a2) (q (ReplayFast.packedGroup 6 0x18ac5cf8b1b04de15fc7c688750fba24ac42d904912e2239445c88c512a2250c2378f8b17f6486a5d5c0b1246a02f457a94fb01622b1c9db8b4f09be2d745958adf072a0bdc5a287410ef61a1c301862b16363e342bf86a307ca3eb446588dd12a24d741b68bab01b23aa441353b7a9f6137c38f93b7004902c605e8af5169e2d1434384df15be2d745b1873d231e0e6c4ce899729da251c4638c9101621aaaa5ec0d929792eae08280d117553d268c78f4913394b561fd83fd281d260617e839b231e0f9496a40b1945a279417e83e506de0db442e81d31f9e10ec05889809f1b3e3459554ed85961dfc4b6547383fe1b22a33cae7156a376453f542f87ca2b6aa08c5570a214fc65a693b995e64fcc555535f96962bc49f98aa8a6b72c9c5dc8a8c9c4f1a5c7134d8987ca3622642d4c1173d02f631280bc904f105c20c829b031a209a4d6cabf0d0e2b02359c3e5237d157e5798395158902f601284df017a1c9ca7d8c850c424edc40a83e328e502f66428b59190a4d7c2af938d09be3214a7d8715017a1f949ad8adb135a07f418486c926ea1e9425d82bb056a021422d85010d661dd29bac55b0aae116c043535b804a137c64294fb241b492c8ec8e9ea193022c04487a4817b32142af8715004a53ec90580bd0d0a188490640bda49602f452185d6935b1fa44c389ad15854086045935a990b157ca7d80250d2a137c9ba8727285e1e7c81091d7271a1deca088b2d273e3212810c02529f61e7c3bd855f0d2a137c9ba8727285e18849c6941120424e7c34a87e526de0bcc1378f83051607fc3f6898718d6519c40290c907fa4fc2864c7ed131a36e44c38c6b277241144008743100a4fd49c790c8a04348f48e0800f249a1fa44c28b89102a0f8c81054cd8d2a1b240ff936ea85f1e7470dce1b26dd3b863ce8ee0a6eb157c9c694c126dd492e2ad924a9497129492740bd817a53c452546b383f61fa44c38c6b26ea2014359942ea19334143f48985171226345e189871856281454c8ad1041a49b489390c9108d50462cc938ba822136c0879076990b062c5578ae116a229c44f487e505e61fb49c5898d130a084c64283ef17862e2436e83430d1e4f12a33cad3135a2aea95bc50d28ce4adaa60c1fb1f0551cea768b4a8d6f1f8435b832ca6eb200439d86c903fa4dd29d4c69529813fa61a494649c37142c4fb455f89be009438f86211c362d445a386871fd24edc2af4fe9a99a2d1a2afc7e90abe261270dc02509be1c7c39094fb29fa1fa49db8621130e261463593a929fe51cc3cf8fe9038a4dbc1708e1aa9ff0b041fe8fe9a47a470400892b1001e264c4b382fd0afe3fa2a7ec79d267e37daa7dc81100494ede9db8814a99b1fa44c28687299a157a9dbc2c10b32198426d8bd7249641da91cc2fd24714ea69db898718d64ea2a7ac1a3035a05029dbd3b715ad4e269c493a9900220148f5873d07362bca876c00f21da259a9c2c349270945769988f329cab0fec1fe91d68c330b84214455f95c22c749d48b2c89cb2c745968d671591137e01284e50c32395401284df0c321394a7a855f0e9e45749b994f3281d1866012865109ca009426f938d0c322d5aa7cc79507f6205aa7bc49b0c534fcc5e28d8a8c331e1ca73881689cb1394328802489cb137c2728619004a1c34387862929ea157ea7b855f0f822042a7bc0250d2e398ca79934ea9eb185401246298f0e1d3c8ae9373249218a4a7992b1001e47043f4892d005225ec4a088d71326126c109898d130a15fc94f8bc3171233cc6b0819b1b161b743ec868f21923b042a48842a9e71004966d47f010518a62cc8bbd1155186601294f729e6157c30c88bb29ea18a41ff8401259953de3b2862ca9eb0094a7986970c3218a404354f38d2a1e1c3a7873304ca18b2924c6952491139601286510c4a00942728814a7e30e4ca74842f27e210aa272c4df271a0094a738b59004a137c9c694e729e60ff41fd935f26de189c311876505ca322427254f3a71a539c9f654f18a4a187aa77cad128be3c92a76d20d15521f6462b54eb962a517ca1c54e99fba0e8491e54e78f0e1d3ca6ac695267a53063998eb50d9139567318e54a93b38ac92444df804a194426f8cfb16ad4ea62bf82fd10b5137e01284df29aa5304727865129ce0fe440b877b16962c9c3f4898d17864ea4673949d1551539e012862129aa5304a39ce4f241b2c5c59387e9241a2b6a513c985171226345e1898704260bf451353a9a8e6205a920ca612932293226fc02509be539c31094d52982393c5a08b4b14ca28944ee8af1162e2c9c3f48b59130e32a463593df29d22c1438d8aa91fc24ea4233809b248249b2a74c57f1be9539e9808b9ea9cb041c85e54e38022259a26fd4c10fd6261c31284dea9bb537458054e18db60ce442d54df84320cfaa6ecb3f162650a459154db95b22b4c567932d1ac1536658a8b0f1bc22beaa6bc08b011a1e4c20188169b37004c22c8e2689cb13940088d9aa9ab19442cc8e9f299a198499786150f2a17844555335954a2bb49f98ad68cc319840d681a90c3e136c99a54d386aa10c2a68d38f1005532e0078011299538ee3ef81611c764612a67c7330fc20e42a65d4cb13055336330881093ff167c4ff54cb927e31fc4c554c98802531e008800f132553160858034a9870e4c40291d6a983) (ReplayFast.packedGroup 6 0x1234389871100962eac6e4933127ed37268808acb15c62c7c6e48b2ea66317f40e6835924be022c8b94dc987424e746e48a949e7353f45ac4e3d87ca4d32246c621175602c471e8f390b32123426fc59909bd3ce611191011c7a2eac05893310e3a3ce45708b47155e2b241098b5929fa2bdc63291309e7302c438e8f3916862d04a7d86609e7302c438e91f122023ce439e933710221dec39e86870e3a512c2bf885d125626744a8919f2819512e55d84d715414cde5688ab909ae2a7a79cc68715ba368c79c53319c7a4cc45a38b1d16162cb46d19336a6632eac11191011c7a02c49988b1315ae2c0455f8b2307422d04a7d88bb204220443cf84030346497c2fe8a89287704046c053319c7a088c5d588110ef64cc439e943b15a647ec568543b9756088c71e88110ef64cc439e91011012390455d8afd07422dd65ba8e309c831a1c2bf91f910ba390455b4809957253641d08808a39f473c2bf938f0e7a1a1ca688e7f133a251c4a9885d19221b6417b8229152d4cc63438add16524cc45838ac51bc20bdc7e151cf95760bdc8e75403a8062b8aa04cb490d0e1cf458f8b0d1f5e11b4824540396922ac468acd1515954ff65b08b6715c64ff45a4539996522c645a191f9160d38f61118bab016238f438e924727320d5c71e936f1756088c058871d248e4e6417087f90bfa19f40248433086252bc9f7c2bd04494e665a4868727322d9a9ddc08b277535462d08d50a7531a1c5a4539995c64fbc4ce894723ce0bdc7d7885ca3cf479c55f44e589ca2a4a9c5c5330ef14cae8c18b2ea61b1cf426b4e3d844638f4565524d963e2cbc76dc91b152938f65b38ae3169250245584e29902a204435bd02123b11986a018ad68447188433080b104464e345d58e29117620448ec90210c46189c1a68cb1253601b435b81ff0cfa3b6c3644e298cc202c411187130e224e3434a9247117620443cf879d097627fc714840327321352714c8bb07c6447486d800f256249344bb899312f6126c2bf8d3184265292642cadd16522aac98f8c8504261b74a258af2990b350440a881113fe0ff41fd879d26a519865ad8bab04464e34931866091572b4c9968a9914fa126c1098d7d1c521b72396c3530bfa039c0e4930c822b045406246618d2a1b24a1d81ff247e142c33093491a620212330c7a92751088e71e822309b716640588bab09b61c7426fc815190a204433091df058222aa26dc59901622eac391848d8bce136c202d1d10b990bc69e18a0e844702c4111871d248e38f2145c46d1619088e5d58e3d16b61c8c2cc80b10bce173425284a91d32136c99587e509be4e2c11193c30e5a1cbc246840505860bc4145828d066538f60588e3d15c22d1c58e8b2d0d0e2d9c408877b266e2c2c38e85f9155e32c457b950ba896375a99bc46d1bc23f644a84e3d975638f43b780bf266e4a1e05888bb102243248ec8bd70c46154494383510ff2408494d862700da0b8433e8432a50f1c8c94885f9250d4cde5ad8e3d81622eac71e8b4316262b5c591857f169222eca7d83e315da0e6c17e8f35154a1c741a88b0117be101e24d8a890202101a71ec0b117561a1c71e871d06a24cdc45d8bdf10221dec3cf879d29fe100c0c5915d0e7a38044e28ad323f747f456749c58e7a47ec4e28a0d149a2bf45728d2707365426167896ca3f71cf4718846d177647ec4cf918f15d1380639e8ad115ce5364700918ea2bb2b745949331263e2a3c6be915d124153fe86d94ff0022003c4a1801512f638c44c9533797562b8c0588e3d0e3a1a1c5b0873d163e3ebc586846d266d38f63438bab01621c8c2fc9509117632c4408877b0f3e100c0d186830ac238f456e91eb15322b344a7cdad129e375a71ec6871e721cf471e550981622eac39193f72a0317e465854fd902a20443ce8e549e732aac8ae8f38a9f7205440883fb07fa1e74a71c00f29c53d2639e8f48975753ec5d58cfb16a553ee31080b10e162eac67d8b490d0e2b8c38b8b0d0e322ac458f8623248e3ebca7d94fd159553ee597849b1f5e2c7c5a4868715625404a7d4a1381d60d4c2fb8a12aa0f37944a854a59afa0404a528928aa0b2a8455d82f71ba1433e17e90ceaa07239443a5501869a4a6c6665425953e517ca1a942515051f2638b871900960d640e685fd02821a0c8b981ad0f9153f617b81ef10b6250c5f14fe7839a17f40a09173035a10b2666c46d199a0bcc42d894312262f8c7f385ac999b11b4197832d018e078466654fb8c522be2a7bc3951ba153362369328a76f004c0884bab81621c643858717248e18845d58b26a48f178c2cc8cad0b9a28fc26f4bab9696393c58b8b0515b615fc24d8bab155148d65708b0b155e53dc57b521b918a4d7a906c79d25a93e361458291085d349e17e86870afe21643ee9049178611bc23386d70db23aa424f821b1792033c5bc4c85a41a20425d5c2fd017b3f0c6c540b1817a02c45ab44dfa48e187a058c0b1271a02f456f84df16ba2d3c34a8bab0eae349c3648af50c222b1c1ca8c851e6a2ab25d5c0bd16c602c434a938d15be498ca6686c9158e1c860f089b6816302f45ab80b129f602f4012879d0f3e436ca0740b1817a2d5c0589235175602c405e94fb004a1e7c3ce940f03162bd45a78b450d0e137c390822715be2d745368a2d13ca2b1c17b93b71656))) (q (q (ReplayFast.packedGroup 6 0x32ce05887f50bf222ec40882c11c521a5493186c10d86148c65944db89b6101a720c6950e9e1b0436185231ff1136e05884db13522cbc88087f70fea17f41ae8e011c822b345738a7f15ca2ad49c7943a9c834404571938f163e2a3466488bd195e355c56144db917633ec40886150f2a100c0d4939f09b5372634a8dc89c4f1a543a786c10d86148c0ff923e9c031a543a786c10d86148c0fd923e9a0f035c8598d07234d37260fe9161121a2f643f1875b256d363e2918d75a77e32ce75a8736938b0d6c3fb4321902a02c43fb88110f2633ec9cf81a926fa187c29285110d2e1f9419086c689b7187c292851109b6389a203c407138a23e45b349c5880e2cb44e28b6696eb15fc3438fc2938b101c5a88b47163a2b8405887f50bfa503454948f98b3220262f186618ba247449014407880e178ca25440791f202c42038809167e19845a18ad705fa5024a7d8b408cc319845a44809880e23e4058880915b22b448f58ae315a62044330877b23f520264048407138a2d2a537c5fd1ea527165a988bb1022436c1fd879d23812026343840711f202c44e288090ffa0d341ac910122ba502445d881107f64c742a894fe90131a1c05885fd22ba1cf486788110ef62fe48808c65101239041d08b751a6d2716343840711f202c42fc87fd069a0d5c88086611f5e2b2c3ee94031172286c55546618bf21ff41ac8357008e22ec6a090db07f64c74277856d00224c5a203ca6f138a2cfc591857f0cc22b5c17e8135080d198647c8b43167e02c43fe8aed15ae198417e813506b60d445448abf177222fc89f49c594de23e405889c515b247ac5718ad310221dec8fe89a9159d271653788f9196627145a68b2523062c0a032d18f132e231c1cd83e513020db40538064938b32cc53788f9016227142fe8d74938b1a1c8ae90cf117620443bd82c1138a062c2014d758ffa0d6c1a9897527fa20443bd91ce99930bf46c74cb38bf2512a5fdc73d16c129be47c80b115a22c545898b1915ce1a1c39e8b1f07362044401877b133a267c700894712a636e42fc86ab0dae1ed422e84910ac213a247cc0b1250e4cdc53791ff069a0d5c1ac8c49220223e456b8b23157e2a2458081010742360247cd1011a3e23e49968ab3153229f44d78ace91f31a1c47c8afd157632cc55048f98d0e15fc42d892b261e250c45788f912422544a0593df1992490481c8bfb1b924c2454e8d75156d347e5928ac1154e2a2ca1e8b0294df02c46249287266e02c48608ad915ae4cb4566868714de17f41a9835b1a3e2acc8808a9928662b3a537cacd15a62b640588a7d269a2b3c2fc857914de1a0c45d88110c2a068c3ca923ca69b11b424d84131afa2a6449083511856320455950c1a1822d4c67d8b4aa1834a1c99b80b121822bb459183e505fa15fc203934d06b6347c5528b01093618a47278cfb16914d36591857f080e2a240808bb9117a230c49588e51c9e171c67d849b14de2c02203c5f90bfa101c58050c1a69a512a68fc5791a3e04dc86084f108924c5aa25c0b10fe929be2bc868303064dbc0e7808b011229bca08c7d50fa61d543d5534d8d0e4cdc05885f90bfa4d348678cfb164d4d362fc85fd269a1a1c867940d91760f8c17e940b8afe1a1c8bb53b99ba22a829cec0d707420bdc2bf885b1226265c4578c81233e1aa418e526985ce096c934820708660a4c73d4d31893634c29ccc2e704b2089415f82bd0fa61a04218534d85fa4c3a867cfaf161a2cbc54a849b219d4cde58f8cfb162d4c3e3438a81150a15fc7e1cfc31b914a1e05887f6a40f2a5406b8319115e3ebc42d51c5a1c22e0a8e1c2fd215a4fca839c29100d937262bf868710b22eec2368de1261e1aac3bd920681e302dc0bc80f097830bcc3ed8bc1065d34be343846d044533e6299852b0fa932ce1d08dd098cb2b0455c8abf157647e455b4baba7322d324bacaab15ba2d345a18ac515e631949dc40c18182136a390c5ab09bf035c54644db80261684a08861e891b34bc317907e8447415c2d440b18c4a18841118b5115b22eac5a680b1091a136c56082f70742137c9c68713154e22ec1f1881105822d2c34a879d2382498c86d86c915de07841688cb289bf088c56c8b5109b62b041d082f7091a02c458a8bab167e22ec40887210e3a2c0c26f846d164a470c40882c12382068c92f85fd21662a2a390c48d11762044160877b04462d445d58b4d167e1cf426d8ac1154e008c57790db2389136e24680b104462eac26d938d0e22137c4088b4b0d2a1e7425d89ff12e9136e058848d04462d4456c8bab169a2cfc26d873d0e420d4445d8bdf151633e43b780bf250d33e640882c107c62c943ce91c105fa04041fe8aef19f2463a390c22316a22eac5a68b3f0e7a12340588ad90e462a9c2fc881119621dec95a8aee891b2d4c111c621175602c424687111b92137c38988bb07c620443bd822315c22c2c5578b2d0936084c83986dc84472eac058848d0e22372426f82230e264404408877b0e4238a488e8ac3164e32141d088ab91562b3a642d247162d1c86058871109be22ec40882c10ef61c4c9c6879d190a1c84567923d1156068c2fe925e8e431c4c45d88110f3a4cdc34a92630e421b2299bcab3152e48449c7940a93a7274c871524792362a326e4cdc90162123438892469b9318845b382230162) (ReplayFast.packedGroup 6 0x3d261908651163e3ebc59786431e922d6c9fb869505fa0d4438988ab240d3d263858cfd22053646190865116a64dac31283210ca22cbc190865127524de42bf83210ca236445b08af916ce3d245a44d91a6f20c84328857f15f2364417e8cfd12561c6445e94aca6f30c843288b1ea6d70c843288acaa41b20549068810a69b07f499bc25b04ae0ac41124fff8d2a3ffa881d103152949ce17e9272a6532a2491acdb71b9a33225e0cc2b18d624ac5d98bc0a1472ba48518aa0a2070bf488147bba46a2cb226ec4dd09b619445b244db89ba136c32886430f762d4a8cfc3570e3a1ff23ddcb1f0d1e1a3434387d7165e28d44f68a751692343c5869429124230ac81787baa14b07342fe91729a1f17e47cb4bfba5822d245ad874f1a1d136e26e865116a613743288ae30c4a13743288b670ca6193c3288643214a2c7c26d8bfb233e4cdc9948b2ea66f1c445a4519f94de467a994c2f7240f15fc6d8849b1619467e1d082f7240d2fee17b8faf10b6265c5fd919e89b70c3c8528b1f05ee4c5c9948b2f0afe21d4472942909b61c2c38b8b0089b74cdc2bf88751b62239424d94dd09b62c1299bc5f90af226ec023916ea62f29bc0e683590bfa4b5498b532987420bdc99487190e2e4cdc5508dd115f94cde17b857f1b624e7424d8a80a6531a841d082f7061e4ca4958933715fa012493493b8a66f17e468789bb0e76395c550532985ee15fc42d89971c314c5e38c804b22e549a61ab92691375429658f8b2f0afe0bdc1878b67074221d442d88e5132e22bca1494d125821cec5868d0f16b62d8439e8b490e221a548524d0f8e2e15e468753139aae2a225c8c2dd17213f5e95883fb1fad476e1fd91daa61f3cdc49052d586b217fc89e52899ace2a528dbcdb7152940c61fd92d092f7003c008897a9faf4a244094f8d8d2a1d3c99e4ee195fa0e54a824d5d8e3227125c8c7190f992dd62a888108d9f3ac429dc6d30b8d137619080b1169e14ec36786030d0e2d148188b6316ae1a145b28adf09ba0734313936f20ba3b8496a8f8d0d8513765958b1b09ba2a423ddd36f0b562e941378b908d9f14ec19086cf168a351c19086cf168a14ec5958b1b16c62d5c5b2869515be0bdc2bf885b132e0e84401873b1dc24b5440a431d81ae32048db831c8d9f14ec1908adf0162189417b8b2b163615fc5a78b630742216c4cb86cf1d1a2d72367cb1b165615fc42d88af16ea2c249418d57152114ee3128321261e2d8c57a8321169e2d5c343868515be2cac58d857f145a29b44f2860326262d7429d80d91aba026a29dc68f0d1a15fc98b8745059e409c4ce899f132e248c6dc88c70d9e171c2e18fd70a9214ec3dd4fd78336192449b893d10de20b47eb83e726b91b3e367807ca62f0e5417b857f1ab226744cb89171246231c5d2882310e222841528fd702aa065c2e2531386422d14058931316c9446e6b5911b10394c4e3a78787102e1f2c39894d50af2148a987c32115ea0c8458d8adf16c60bdc595857f10b6265c63f530387d24d72980c0d90b554bde3a081f117c1019600e8064a2af409c8ab50d585ea4352177c59b05dd40f6185903c9017202c74b51cf8d3a473a972c34f25c94ade2c0860c9eb718ac7ad52ada60239d2952c639187d4a1e3cb88110ca21a6432d8813036232dc37a91bd05721ce499e85272461499e1a08107020a4c4a032c2fd00c9033e7da80ce93af441c4eb4471a20e11c2930c3cb26f147be2f091eea4130584904524d8d424ca24d2d10713491f263e48a6e85ab025c16a4db3803a36ca177c4b305dd40f63f0941c97a30c1c5e8480b901640f2924c06b24cd48a61099260a13f0c1c84f42178d1e085a876c01121d948461fa9440a3f701aca1651cf8fbe4daa8d3c2f7234d45a617a8d8c9d331f8c74c515d80ce528a8a8c59125ed433e170949ea1831a4c91448f98c9a23e2426c657260516de046884c86ff16dc8b4417b86fe05ea4bcc30712f142be0cf91509f27112c7c9405b852a016a7e1c8211ad62de410b881c9f67041c7c74f39812a025c20e4edb8eae3eca10bc77f042e1b6275bc77d16f138a63438b729b1f1a543ab86c11b1e1b0a700cb0f15ce33245414d91965e2b8c54a8af91f5e0bf48568cc89a0f493456543218c4a0c82203ceb7161d0c860588c4901620c845fc84069967162c6c84c858d1a1a3c065881c915707f48b086c708f24a9241ac52f0d81137641a8e18880f0c8420384dd1e722d9a26ec0b114de440426e8b0f15a62aec54283a101ae0c644578b89165e22ec63a83e32195137626e8ae3159602c458f9101074229bc76d44dd816229bc88088bb21b620443fa8c7507c60fec2fc84dd0f3a484400794e9002225dc86a899289bb1dec455910109ba2b0a455c8ab15b113761d08c8489b729bc34a874f1a0e492436085f90af242bc95689bb05ce13743ea4321880e136c659832116cd37262098aae9967136c6e4840719662d9a6e4c4db080e02c44d48b591a0f38047204beb84262fac6eb44db8162101c26d83211a0e2d6c9fb83511b9232562fc8c949a0f0c8405889a919fa012421081fd06a2096c12b82dd04490c8645d8811058232cc190840289b7136c71484071f862b8c6838b2ea14b1b0c7fcc1e11be5341e56580b122022c7c34a938f1a0e42944e28a949f872d6c714c4db080e)) (q (ReplayFast.packedGroup 6 0x271402447a98e1629bc02484211a1a15dc98887cd0f520b9410053118eca4dba3d4c70b1cb61ea43614d0d8fa61f06172936e88430d5c9cc89ba85bb184c3e095290c261f04a598d0d05ba108415c8b5b2622188c34e9163230b46140424421811a12ec210930b16b5108667e8420a6770c1c649838902b60584a3493faa617099c311930b28a2533c0b0933aa6171d4c715848f02b64c2c99dc9ff01091f0616e8d0d0c2654c4a59830726761f04204947f0c46189c8b1943306f91f063e080bf011612ec3d5862313fe458c04194b526dd4cee3098d0d05ba52cca999531267615dc2b893730812003c008947712f94dce8b1830702be0e3c313936f28d2099441993faa6770c1c9b9933b081251fca9587d10c46189c9b7944785260df299dc30701164cec0d186830c46189c2fe87f31066511a99dc15f060e4cea9b9c6232a3e458ca3b87d126e6102417494b5010552ce309914f1a1a0b741b294b316a62c7c5868af916922b2c55883ab05ea3f02a99c64f0ca64b02a98c2dd2a461082a97cae715de2ba457291fd15d954b65968b1d16a22d1c8fe8b0aa87b25dca3d94e3256225eca63943d1fb954ae1748283051a0e22a8ec08b259a1eaa5c8c7d30ceb19d43fa42078526081a16ec6132a3a0b74044808d0e32271402487f5172254ac8e5825505264dbaa95c67b0fa52e465c895298f162d6aa93c089011a0aec8e58391071209540ad8944aa3b184c38c89c500925474960936f05c63b74149822504a954763098719011654743d595210cf654963e587d3051e4dbaa90c7190fe95476309951d2a3f1d549b7551d8c261c643fa922705c64dba913c67b0fa93436309870b2a3a193c329951f2a42439ca948d0d011e0acc15c8cc50f9a1d949134d0daa4a056c078877123f601b42bb8d0d198954961838c930722458c1578cc4aa435494309551faa3a194c32795210c255476309870b2a3a547c046840928fe54aca9286230c4e4dbc8f39526aa571c2c313936f0ee20b8c76e551f8c265474a8f95212a56188c313936f1066479a873d1bf256225eca6391c112ee439ca3d552baa4a54a6385952786ba1fdaa92c70b2a4717f43fa55218e16271402492c105ba331431382dd0e161dc40368b9103f6472c12a551fa73a1d3c9b98d3caa3b1c2c04580890fea54743d586270cf61dc43e5551da73a440c69e47a9889e1222309c7e70c26136c246936b0f523bce3968ae28f531f9c26d848d26d60d3419086530c9e45e402494a316b61a54a8e87a91de60acc99e843303964172779c695085a10ac0e582b5055e417439947a988161ea4779842aaa3b1a5494d83cd0a0a1d6491f42d785ae52828bcca6f06b207342fe91730e26012a852c35921493f9e0bf84329c770d647f346139c76190c312917926de38ec31386132a372d6ca8cc69504ca417439b55178bfa43a4a8ac7230fe945e658f8b6716a62cbc7d78b0d16c22d246b091791c61544e4578df2aa230d640e685fd0279543617a8d56a7b713f434a862726de41741328f0f274a186c9d551e783fe0df271dc62527b62d6c6a88b672a220c2c0b0947f0fca0f8c71d94150726543406380c501ee20144ce8947117e35dc8f3551192fe1a742868623091e288c4ff937509754f6e5ad86950c4e4dbc82e93a504ca3c3c285861b0a1a533ca3f93daaa1f1b1c14986c0aa1b20144ce894723ce541617a9016aa030c2c6724dc9965a2d445858dc915254b3696691038112022c88154ff8386497aa7ec35b1ddd53ee5b094f38e7a2d22a74cb0508da2c5aa6ec9dd144a299442254d993aa287452e8844a89b513436d47758a661dd2a68c039006a175a748c3571d21401e11282589e131c6480346638b320c1c3f2803902c250543318f09001e031419494a7a94e0e3aa64c5d10b9a042c2528f0aa9731f543e582b505d14d9622c845526c9502ea058734a9672c745a38b0b08da4c8a9b2c59926ca187aa4fc05911de11caa42c5990b9a1744a4284a9293d52be2cc85cd0ba228fca3053f1a7e22b72a56caed27e62a92803c35b200d528e38983512699527e84291f5a3ea187a8eac4ef089e4752a42c5990b9a17442289461a10a187a1f0c29507c1512e14a938aa88314c4247543b8e3a1fd282bd4b92965405e80b88049acb415c6b25433a8d20e22a09d2a3101513f634a87590a0a13f49a89412a85b0c04411541582c21f7c71d940b0c3d4c463c5826726215036a34820305224612a05c50522c515d62ba87d4a81301a40338774a77f019c0ff8bdaa18b0d4c9fe44fd8d2a1d6428293bf2826431427e861f02c25052a01c71306a245829fec30722c6459419781ff01ce01b29e2c6c9017e1b0a8afd15f0f0142a6854826aa7730fac165841aa7531274a30539d8e163ffa9c7c3eb21794df63339379880220527a4c2cb0f6d2f1e7a4830b02c22f1a939c3ff0802538a903c0890cce440ca79520587fe10048df51038a1a13827a4c79f04ce021434e850d0e71389e1ff94c89b23142ca42949c93f717e44fd472d86421944321872d16a52fee08393c48e5b2cbc7d795010e5922ae16f92050866188c94d472d96922c343439272891b0c843288ae3064219449b58d91091a2d4c19086510c9e194c7a4868516b62fec9fb83510e264d3448688ab00921cb482e4bfb96b61a843858bfb1c4d) (ReplayFast.packedGroup 6 0x189406084bb02f61c1c37c8949267e1c145ac894f100105ee25d862501821f2427e894910664b3c01c844908a2129c311936f09c2187c04487a912fe543c3b7817b285649e4951820482f718943b7933f01821bb415a936f04c2189c3e4894902f60e2414b82f303c208142bd8d0716ce20044ce88b328ce0eac561457b86b62f7a0bdc0c10dda1dec0448949072605ec4a2857b056a549c129835b009125fe13089490562087c7b0933f0ede081414b839316b220144a7c99d128e2d04a7494428af74cfc58b8b5916c22c9c73f934123062c1225dcd510975136e2cf85a1010625044b393490b321f8c02584db131651b4852806b287a080c77844db8e7a008c1688fdd12da0e4c99d44bb8182136c38286f90e0e1894311936f129215ec03384bb13f603cc4a7897f0f361b8c95f92032a2250f24fdd4b5001e016c4da497f929e1dec3cd8fdd23ae46fc008947b21da008c00a494f945e143451144bba6de019c4a48089220612ec0419209034603d42fe868289b71894060862326de253c3d4947f09b61cb43ad850d00221e6c511494f81821f248819427010520ce0b0883289bf137c5614833a9e220ca405c59f0b4250723e4c59f0b421cb23d4c48d196e2f5c376472d806e00e437847218956494a283c4b10a0d1ad600894d08d030bd455f4613963e2c345658ab1152a26bc5a444dba8fe4b344da80110072136a27ec6f10dd60afc3d344dba59228ba246c6f123961baa1c1c5570aa61baa190c6ed0ab61bc216ed03d0fc9030616e8651064222ec200881117ae1dec8788625018217e43fa87f90e221c7438b837d0ada1e74341876f0c4e02fc0e7813709d50df620083ff240a0044a71800f2382475ca3d80150d0e1cf44a740c185ba194419088bb08020ffc060861506f733ec9a740c185ba19441908625070620443bd88bb21e223e4a8b837b091a1e74727933f2a5e188c313936f175603041be81e103f2136c4a389530d5a390226dc97118a1123620083ff12f6389c00894e3001e47048eb92b1002a1cf48fe437b8ca220443bd84db0f3a155c99f876f2a5e54b49b78c6507562e044ce89a3122e22cc41b8b1706f6187c2be872086f70f8c1c2837b082e0b147fc829687070b7432883210c4a43c445d88f90706123430a870b2a46136a1c1c2dd0ca20c8445d840107fe43c440888f919e20124a5190e70aae0e0c311862726de16848f3448d85ba19441908625117643c440888f9091a17f426d855726a20e0e30f81610706184c3f244db88020ffc1f18fdd1c4e48148eb92b10f9225da246c6510c4a22ec87888110fea1c4c9c6848d26a2155c30f81610c264dd2246c40107fe0f8c7ee92050022003c8e091d728f6334c00a44558a9a1a0a16ec2dd0c9a0c842cc9203091a0c1c3f2845516b60c1c3f2941512fd123616e864d064216642f185d124062c7c565848d0952129407b859912fe4f0ca3f830b02c2042c90482f507c6529c1a08393117a32bc9cd448d96b60b7432683210b32480c51f861f02c24dbc35a848d163e12444bf9365172e1ce439d877b16a62c346768b48891b166432692030bc61234a6484a5290a540401c448d8b3219349018a3f0c4e546c9b742dd8fce0b7427e84db091a4dac1a689fb1de513f616e84fd0d02343c8ff468189fa0b742fc919f0d020c1c77883bb069a484478f89fb08660cbca3481cd01e20e3a340c4fd0c4a0b742fc919f06ca1a0439683f507ee17e44fd87a90c9e4b023d4c3f507ee4c742b693db269d1a0616e84fd0bf2467c405868106ca1cb227ec2dd0bf232743d484fd16b6415c64a8e3b0c46458c3bc8067296a511a71dc3071c761a744bf8161282a193c32992c1011e0ae4a0594a6992b1a549318e3a89fb32543d484fd2676188c8b144fd8f522d6c27e9476992b1ea464a82dc9c773c3c9b74d9196ce347e5a98b6115f22b2c5588cd387560b4410989d291572c7c5978af915962a543e4c3ab21a91ea63d48625163e2cbc57c8b6715962a543e0c3ab05ea246a3d4c68106ca0b743128e930e5b37fc5b346819a1e0b72309c697010d0f86a0483e08977194c96644218616334a16ec7e70c260b7426d8321091a4dac3278653069a46a4396923d11562b6a16ec61305ba12ec1838ef107760d3419791a90d020124078838f28d21c64210468194de38ec38c804a89770b7430984bb07c60fdc1fa868124d2012c3e4943d1d021ea43c4951f27311ea65618b2713e62a32340c70b22f2012421086810f824c4476e4681a98e25dc958897b23823f74a3d810101ae00f417a82131b0912ee30982dd0f52022498b8e7b24d23a0425d877b0f16393c5828d911a3e53344a18be7291d12ee30982dd0f5239ec934808d01124c5c25d8681261650fa161c25d05853646591857f16462cfc6c88abe8d030b7c29687d329421a043fa4e7b85be1c2c66294a103961dc473d87f49d032ae417a93fa9b230bd463047a98c261ea416e8d9124d2012c3e493732a3a50f43c4943e9c832c8c5808b3f27a62a926c8c70b14de01242108e410f561f046628edd24f23a043b847a98c260b743d49269009636443e4943ea7f72c3c58a8afb284a2c4a9ccc57120d24dba3e4c7c90ca642926c8d2690096188c93c946d1c761f843f193731b224b34a1e4d0d8ae234329b9c64f0ca650f2934c71924d2)))) (q (q (ReplayFast.packedGroup 6 0x488674f82c1102110ae989930b0ca24c44058842b16aa1e54a7c88171cda0acc94287cc88574c4c98586210ffe19449888299259a0fec40b877b162e27745128a6515b62c9c5a582fd0afe1fa44c3898d130a10ac63588c912562f0c5c48cf3204e455c347889d2412097c1f89220a62718945ac53118f462042985c65107fe2052978c69325e14b6e5748e1316594b369f68b5890a715fc936868d0d1e499403b8852a5930704a6951ed8e0e3682288c451096d058e00791f523da003c0b1851080432c3c568840700423802951c8e50b8d0dae17b839506d54a261a782528d6b003c35a520985fa3aa49d48cb32412207410d83ef020a0d1a940c77f292509c617e8e2882ab0bf41a08105104a4994439815504e149ae360950f0ee949964238d6b10464824082907c850b0a14135525383fa48be1a7832ca45b411464587b70f6a44ac040521185ea49b2904c84f103a04144f1520584e60db28fec031005a4a7c50a51e7818e34628dec46d188d292e0098a4aa3531a4c9165185a26a392e19c86da893f127424f8e4b17921712138c397082e09c41b55179872e20828adc6932501451637c8693091944be3bf8a5e97f73e1c4b2d1c9269d123e007848e885715fc4c38985125633cc347900317f63e3a1efc82312c90606215843124f24a6c14a818107bd3b867708aba9c97162c3ed8e4b24cd0b0e16282c29a471c246915103824e28e2873c319152d3ba6774861ea08729048218a3ca1ab2abc39e8aaaa153016c9325057968e33045a8503d965a2a4ca188ac89dd3154c22891f48a030d54774416380d2140404181629ff30ffca4a4f0f8d261f9270dce1b15b13bce253845a8a0f04d42834e95808e13b2748c3fb22b53a065678ad71bc22b4a73fc1ff1f0539ee1048cbe9cdf409c00b921e9c4f389c56c4869893604046be858910d21f5c3ed858b0efa1b6c5dc8e4b87da2df2207c40f1c95390617181f904b538ee07583349c6f0d3c8b04e2795de384c5a84c119822134a70dcac107422d426cdcb5f155e36b457b4d678d2611fc3f2830b0e5935460e08e369a8b087c96d4d23843e1bca683c30726360f0c142838e99db0eaca824cd387da42f48614c958d0e0bd46c581ef2a0d31460e980a7104d1ace359923c97fb03842dc496f8e7a25ba5efc5f721d12e464a287db082528be201880f0352187c6cd91f494472bbc53f8ae915ca251454d47bb8f762d424fdd40715b1262e2f9943a8ccb199465d497f87f649fa4bec71117f9253e4a2849b0fae35f24a2c49b042604048978d8a8c3b1bfc30e46678cce436a455c79b228920ce5ec8f61040201ac244480b8706114424647219cde283a327c79b0e71044e07a937d022518763c6926a85b30b6455f448f9f0e00e48e4897c84830ffc93f420587fe48ba089c0f501824a1c32888bb19760ffc9a740f5818203d434c8b5a81eb030407a82410dfe044c26d82050f220b7c699852d0cf25282210c52f091d090607a8653022603d421087210c3a16642d0859f0fc60304327824118ee1be4382934900664294a1e8ef107761f26a34838e8e43044c21080f5018225246a2864d0c9e090438386f90e0a22ac02590a52879090632787a9091a193c1208204884303044058113018203d4326894908421be4382870700964294a1f46779f5e184a210c0c101ea136c3d4936102f6044c210842f0cee1fd2210c1130c4649e2089c0c1022603d432986ff09b61ea4390872d001e045421047218dfe136c008879102f62e4226dc5590aba1baa089c6250e4216842cf811301824d243e4941d145e260c04180150e0e1be4382877b0812136a390c0c10e421be43838949022603d45ad8833115726d43cd82670e721434a2591849067194ca22800f237e3f748de91d728f600543bd90ed00451fee85483908e43030408980f50ca612343d4820516b609063cd82670e7210842868038840b194ca22800f0e5905ee15a82b10dd9045615b82bb0dd9044e07a80c1011a508c2ac855d0dd61c1c11040f58182044c3ef869b0d321a4c07a86ff0fea178c2fc85fd022a3a445fc817b10660214041943c82f71e3c68641158d321a6c3ef817b0ff503d606081130d321a4c34d87e10fbe1c8463b87fb0182022c120808702c250343138d351de20814025933101ea0452390c0c102261a643ef87210ff720cc84147218182044c34d817b81160234043840928fd044e060811302f61bfc3c785712a49141e5918a77151113f65978acb14ee2a5216ec46d15fa359c5404241896a480a102c56d0e4105ee060811326a205ec31282050df21dbc05f850705b9081631280c102264d4404683210706187c311936f02c2021c10284b108b61bac2a8822108ba08243f2857b05e62d9c120848f03f61b0c39d8801133a245c45f84fd0cfb36ac59744fda8722c3a120c5f909e209043fd44e1963e4a2459742d996261a04989417b8f32386a089c0c102f613f437f87c910661cb49b78623022649e417282d900220fdc6918e94822703040bd86ff09fa1f24419872d26de0b64270845102250b6637f82d90cf634ca089c0c102f61bfc3e484fd1066081431289490dd61234378879102be08843fa8d5d0cfa2d9c08981b307c622aa33dc67b0fe913f63c2936f097709943aa873282f712ec060880b02f50816967920282f7) (q (ReplayFast.packedGroup 6 0xc6a294c1ef19223d045b3422997c21edc69d827704524f2226cc2f52295129640683c91ce9113e826874a82131c1c3fb40358fc21f8c22d40258bf600940228d20804b1364085810d006a12942cd924f0bf6042426c8a4b004a042c01a84a507a20434022844f20ee0b6ca45444f811a153c11284eb219e11d4036412b8cae1732012c12b0a961364086810b021214a438e80250bf6292c0b280451cd23bac2b582bd219e01b401a84750a061294227845a8ad741dc20584a907760c1c1c7826500da00d423a856a9dd7042c2cd80349cd30fec8ef90768a9704ac29484d90e2a042c38d876f006a17ec52584d922a20424294871d004a1c5402284a50b36113c2a584eb08ea4a6c03681f9219e4e9c1124a4b86aa039c0e38ed28a974d1422d85210a96144a227c4d90b36129408685fb008a1f842278a4b09d6153c65b90cf0ae64a72095c4d9021617ec0228e69006a129427585730bf60d540958ed3038e3632095c35501ce04ac7fb4e6989b2042c1aa8e690256071c6c68475006939a62fd83551da6039c7fb8475278513662fd8355008a13640e69172804b01d401244d98a5217ec1aa8045038206bc76980e71cd2136490c4e69835a3fdc9e184750ae613aa716c5810afe2c82294c5fb06aa14a40e08ed301ce04340848045011645bc99b81f90ae601b2294c5fb06aa14a40e68ed28a5304242fd8355008a037c073812b278614a427784a5022d14a69e18475253601b41708e68821317ec1aa80450e123bac0849077095638b427884ef01d6037c9e1855108f2475465c811682131c241aa80450bf604240d681c101063b4c25380e709e213bc2948ff7a53618640364eeb843e0b6c12c4ee9933a245c97d4e69a00e023404482db04b232dc2144e2d86aa011476984f109de071c2948d8da5364b8c0364d898026045a693c2fb235931de34986fb0d8130562a8855d0d052f560548173171d28be07683530bee060c0a149b184262f5248dc581167923e640688bb8c7241fa35ac5d1021a1ad2390c69516b5199e183832f22ca03b4149806c8ccb1f8c32b88088ca30eac16889b1082d13761d5891a88571a5482e86c903fe48fc145c52500d9058e0c88ff682972c7c1458b4881632d6c03ac0b100ea194440886210182199498888f9250e044c3338d4102c6472c00791450fbe1f8c3788c77223a1c14a1e834d0e4102c603a88bb0c42044c32880c12622100c9cf862100ea044c32880c1250e02c445d931121ba204433291f51dd21a6c37882211b4228ba058c0750c42194406092871c5a2d54058814b0c4201d406092870ca2189471688110ef61c1c37c933f15e24ad4554414b80ea18840608113250e2b6a058c0750c420304943931280eb194421591dd00ea19442158a57182a2cac3108b1b241a204440a8af50f3e1e1ca0784010c4a2b7c05884dd16c62b1c9e6818b07362d743bd8d27168a54240a54d27a4c60dc634a890c82972d3c5ae8a6d145a27945a2873d1a4d01d6215865123ba10ac03a8651029633ec3288e9121f60d1a0a5c42b00ea0dc4328814b19f6214a686c7551dd61f32429caf31c262b721b8c6510856189403a8cfb16bd052e312865119f6214a03ac075085502ae0ff86c280eb180c310865114ae34343128c151b1202ac6c68811102a476c99d90fb0ef60f8c9b6932f0afe48f400791c10fd224b446b802905fa261c4c6898510b631ac4648bc3171233cc346868f204e455c8c2889d2412207403a814b04be0dc26c6c65114ae30546c4862515ee395440a4c158ca2166474f92210d6a06b40d48c149b131894686840d0ca2295c3108603015530566568c150c3e178451f4d0d8f5a189488f8852868f00449a94155859e09fc3db40cf8fd60bf46c440ab82aa02ac5748acd14922b9c50489c115de15fc17e87e9130e26144c88c6b12562e24679902722ae4614346868f103a041494f80cf13c60d1a055d3cb01560bf468640ab8fda264441b89851712261c464920707360f947378e691b1a51ac1b6836f03b202ac4135207a79634364de8a05148a2b4c30a8ad882ab2d445968af7163a29c44f48a3115c215fc3f483e505fa261c4c68985132230ac4648db917862e246798837225244c41a0821b0432041c08290bd2006464c7df91892752055428f805c978f1bf448648538ca218845e38a57240e475ca63801120ee003c8e091bf125a235c0148015007230549588615a322214a215cb570ca218542158d0d24962042686c6150ca210ac33280b10a6a4c4c3108b17164e2b6c5a593511a1a0bf42bf8a65144a27745aa87e9130e26144c88c6b12562e248ab9027230a1a34347881d020a4a7c06783478da64c241a353518c2a4fb49894d0d8f263432215d3130c2a10ac9a78adb21f6384c578534994fa543455941638ca200440b1533ba56243ec574532fa98e43ec5734615885619449be86150b323a7c40886b517ae4cbc2ab8c150bca518230ac6510c2a43c4578461588564df49a78665262618545aa919116962d543108b17164e299451289dd10a71fb44c28cf3171226345e1898718d6214a998c2c9109d4c5e8c48e730f69214e42991858e862002429cc6b013615fc423885321fa1f6424e9184a617041c1a252cd872a3e2c88d4ff185a2083c7f8841a9a0324ac680833e88571944910842b16ad) (ReplayFast.packedGroup 6 0x248423690b6935f4b0441992b10022003c2f789930afe17e44bd85fd12ee0af400a892d11ae00a403a8a5b091e470424d8d7d124230ac9a789ef23ae27ac8178dab0196117c896493ba382123e008848e9067178c008800f007241dc2ea865725810af615e934512f518765c887d708250af696082bd0c3a538c3858c0c8c3b01d452d861d2382003c00882bd1e164ac424d85870d421a1c419894117be399c4bb8fdd120f4c3c6be48338c3a47040078011057a3c2c958849b00ea296c2c38833237e00cc1138b911b1625dc4a88a13230e24aa15ec011001e235c01489931aca259c236893b0dfe1c648e080c128f61a1c52d858125820af46aa8c330b5234bc3a381d512260c049a78be711c633ec6c58643093212544838604857b4b04008800f1aca259c49d86ff23821a1c38c947b132611b441991bf125a00a44c18c692562126c314893f04f20af47ee493b8022003c4c98d6512ce11b449d89af14b6160461b91c10d0e399c7ee82f5044530de2c08011001e00e47c386f11cce1a147ee87f705ea0d6c42d8977122640aa4d7c075258124ee008800f1aca259c4c98833237e00e4a3d89af127601d406080f5022a30dc49f8fdd22021a14a7b49af8022003c4c9858128f636bc4c1914f127e26bc7c0d2ad1fb926be17e8833237e00440078d6512ce264c4d7839512ee3f042fe8cb5238136be008800f132616046b2896728f620cc8df846d0b52246448e8bbb117236bc7ee81ef075645226d7c91911fe244c5f38011001e35944b3947b132611b4419811519fa47044bb821314be3e043bd85612579359625f8011269e34f49ce48338022003c0198f8718964b0403a861d14b647049a88bf91fba0bd485892b11eda264c2c08daf12f634bca7188331d0e1a146b28976a1630044007803900664d4c858897aa6a74b049a88bf91fba18748e08f870022003c0198c4b28f6253c5378976a6a33e1c008800f0066312ca3d92c10c3a4704109807514b61c5c385897b12ce1a1c9a892b10936161c8618101214a25da9a8d2c10c3a4704008800f0e16259c343871712f601d452d8f0b13261604236822318660bd417e81e11fba3bc449f4c4b8e32312a9a2c011001e00e401990b0929f084c17a8101129e37347584f0b8bba3c2a858c5f921613c2e2c88f0aa1631c5c858533b87c6438a074c0e9039204ea928c06704ca4942912c75b24494cbe4c189ef269d42be5c283bb02ca42bc034817910ae143c98d94690e9e1cc2996c559095252ba989c5e1095a17527bbc10517923dda896cc6b185615fc40088050e8a449c42390fd225a208a7bbc6dd0db61dfc7bb5131a2620bf457045cb8b9606bc2465255a4aa3c6a922d2450de13c768b7808b1e3a49a6341924f8306073a925c0c701d616ac58f520d8bf2467a8fac05b03121a748fa520780b6062434e86c923eb14bc225944f00d9479623f805b0d9147561a49490a32b2964477c07514e9113e6358c2b0b02201440085a9050205cc28f8d6b1056016443088ef12be47548ca80db0626113c4955195800a02a48ca51d5985616042d4851f08da1d2a8d6c005014e4adc83591798a8213ea8a2c591142e2524785847f08553c1e39e8f069fb32d6c03a8b348f930e648bc46759fb2248225bc3e319250af618383c7101a329c9c9817d0f91045637f8da1096e1a6c61b8451057a1e143768221022a1ce215ec6ff1b4212dc34d8b5b0dfe1e343768221057a05ec33a88169f5f3ebc03a8e84896f1bfc6d08bf918921fd42fc84b722893f1e1c783890352023a444c3e3071242aa25bc4b7111202347e351458dfe36847ba914516b61bfc3c68e6304421bca8a2c6ff17f245143c6881110261bcc32e82bd0805451637f8f7516b53a167428e2d161d447e3c68b5aa0df3c949b88344a00f3bdc5904ff7961611b45a34407880e0d127e3c78f25793a167168e849f4729f4569932d29493cfe79f8f2482f705ec6994f7b8cb2178c2e84f418e3230a267bc21309321df436e4bfd95f22b2c0b68b6681df177405a80ef08d52f8e9d9806c88d717742c8846a8a5317742c8898b1eda1fe45ef87130e0e0d4405a80ef08d741bc5ee40ef81de022c0d78cd71a9903be08880130c7a122a05ac5910b7203bc05a801317ba4fac2e94361952a0bd418788b3112a251c558835d06c207bc2068dd9062e0c6c58f80c902e62f8c5b081ef14ea28d44f685291e822d4c5b38f3d07621cf45868f7b0d5a11ac7e34be3993a2c3465a803d19ee2d4a5c9c5f70b2e2ff2535ca6b2729294e39f8a5294d729ac25f814b163e2d24187894717c6401c57c8b5324d21bfc5588a6f03de3e8c3094a6b897e052c58f8b49122e251c53a8a3513da2d845358b67292e1cf435586b10fae1a2c34481f1172616b2535cb1f16922d6c25f814b116627bc57c8ff714d617f486ed0e923ca2ac27fbcc99163e1fbc5b284bf02960e5457180f5167a16047fb507f8ebe39d27fbc9170b512f8e7fb84bf02962c7c5a488b3128e29ac6ae8ab103de425c5f14a6b9166245c54a8a6b2735401e58f8917128e1b3434380c117c62cf40f78581156235748158a949fef0eac1ca8b67229e2b8a775c953124622fc4344e6996a6292e1098eb0913707bc39e909a8ad726dc565454f892a12645bd454b85ea250c4a68b89113622e47588231023a))) (q (q (ReplayFast.packedGroup 6 0x365417e8f2503360294495848f087a47045be86451d3e4ac2103c1e3281e04e48df87ed132220dc4c28b89130e32bc960807514b616046ad8011001e32144c186cf06ca118c20c841702de064c10381e7059e37cc7c08346840f4b0403a8a5b0b0230ac2d489270d9e0044007892d11ae00a410382151ad6211c436884f22723a6c21c90fc840f4b0403a8a5b0b020044007892d11ae19142a092b1227221cc103882b08d225ea231c3650022003c642898308c64b0403a8a5b0b02078ca078d5b02e61fb44c38c2b0b5226145c48c850d9e0044007892d11ae00a46468469042a25ec322886f840e4ac2231c26f1ce908562c08c2b0b52249c23185170c1a44e4053819710e221bc4118b7921fa085419f4c8d9ab605cc3f68987185616a44c28b89125a235c01483b91ad60bd48718f9d1256077421e881c990b4b0403a8a5b0b02078ca078139237e0044007892d11ae1fa44c38c2b18d6249c4f585a9013631fc40088050502147c6b5886d1aa644e421c917892834ac483b8c5e8d9f4b0436792b107c63a7a367c3e3258201d409c8011001e25044c186cf0d663f740078de919191b3e09c91bf07d60fb43674c37a0fe1292367d2c112764b04008800f05ea078ca07807514b6161c49688d700521fb44c3898512562e24679868d0d1e2fdc5bc881f020a1b3a5ccc1e31796503a4a0c1390d6604e48df83e307d60fb44a0934e8ff700440078fdd12f21fec0b28067078a3ae24a0c139237e078ca0792c10fd226146798987124e31ac03a8a5b0b0e00440078039125a235c0148f87239247045fb884f1ab23f744a08393075a0ebc6498d6b028a25963068519100125060f18c6f281d233e635880486f733cc5c48bb902021f6c18082ff217a171a15ec011001e0bd417e8fdd18c624fa09cc13925620af41a392c1109a0dea15ec8cf057a4702467c1e3281e04e495887ad0022003c49688d7005241dc36692c1109a01d462f945514b643c44c985e50b02204449f89770f4a0bf44f787ef23ae261c5b98c6b1ab632148ab42078022003c01c90770bc221342ea413983c6503c008800f125a00cc46b802920ee4b0403a8a5b0b0e04e400a82071fba0bd43f78987131a2614657892b17862e24679848f23821a3434788cf065607844bd894112ee04046db8d270b8e41f432390bc928317ec69048cfa58200440078139040e3f7417a807514b6161c0f1940f0fde261c49588cf0d0e259a467d2c10272081c7ee81e3281e003c00880150fde261c17a807514b6161c49581e3281e1fbc4c28cf3171226345e185870022003c496803311ae00a47c3868d065625ec38a825706aa25dc08086ce86572fdc2c38d61093624143238f76840f003c008801500ea296c2c38f8703c6503c496803311ae00a461a834923ae1fa44c68985178633cc1038257091e47045fb832b0e2a25ec6b0849b120a191c419cf7709db1a34a70432ba3ae078ca07800f002200547038966840f078ca0787e9130e32a4008800f00723e1c0f081fd12ce32444a04139a58201d452d858720ee3e1c0f1940f0022003c01982e7040e1c6c381897b2382126c2768fdd0692094409c8977119e35f209cc349039a522c195813889db081c38191c10022003c38789670d0e078ca0792c100ea296c2c382f516e5081e17392c100ea296c2c38f8703c6503c008800f007200cc12c825506920d544bb8101040e25ec37791c10f1a1bca103c57909da1f5435f82068ddf233c48245a38e061bba2a5c2f51bb10af624792c083c74b042a591bf10664ac4008800f00ea296c0f185ef0bfa17e44c985a312ee0af418782f509ba260c6a1896512760044007899301ae25ec41992b10b0e4d3c4d8896708da1a1c8598df1173126c63898757094a363a4b2c833287a4d3c34a8bff0eae1f9478a8736857b078c2fc897b0bfa25dc008800f0bde264c41992b100ea296c2c3854b237e00e47c38fdd057a51ec30e894192ca470215ec833256204040078011057a005401991ed294647044b38687093611b46be900b124224946548bc323c61ebc67341e38022003c0f1894113623f741a887f893630044007803320ee0c3c4d8897706b62f7c99949b190664ac403a8a5b0b0e004400787f50e261c74383896712f6470408086870936171c4928929178623146738ded1aed26be17b928a83c7003c00882bd002a123c8e088332562152c8df82d100ea296c2c3892d11ae084c4d78101020a041c4bb8cff1fba30dc87183e307d6204c40a877b0c86334c85e868f03c626c2669ce450db930de41992b1020e084c0078011057a005403a8a5b125a235c01488c11186225c5e188e5045e2fdc0f794e31a1e25ec24d8d8b0d1a3dda4d7c48f2382084c2a591bf001e004415e801510664ac4168807514b6161c49688d7135e23942e385c50c86191c5c888c1117e36e446e881510220f8c3bd841b0f7a06d48254b9186860d1418082ff271d26be1098899118608bc1a1834503aa1f6418083eb19a5152e4d792c1091e32c43fa8fdd10664ac48e0854b0e221c4c88e897b28f6253c4bb454b906647046588fdd001e004415e80150066259c5c8920d28f607bc852821312ee152c648932e972300440078967238232c43fa8833256201d452d85871fba0af4019907712f61c8c24d8d2106ae25dc70b8d7d1326) (ReplayFast.packedGroup 6 0x18ec6f5445795d640b455141ab8ea218e431d8e750c4a2034146828712621e2c3c4821508ae06ac956892d1595115e31286350afa3a142f186591ef624ec0d0868283574ab461b91010ea218e431d8625101a39d4146828712621e243c58785125a24eca0887f303561cdc287801308ae49820d5c7510c7218ec312880d1cea0a3414389310f121e2c49d8215072606ac0638c7d063106ae34e86b313de06ac34181c30b9e06848e7493b8f8619ea498c735173a1f4422c85710a1d24b673a8751101a0a1c31287871e0a21ba46bc8bf10ba1a1c99a486f8e661cd431c869d0a1d20965918aed26522b5a3fdd0211d8d179e2e885e714851d2e0768b8681eb1d2c3fd80750c5603d23a5c3c7101a14cc24783070e9637ac036909f016e49223a5c0670e951fee1e3880d0a66123c183926f051201b43a5c18717dd1b3e1838165294e102464946b3810e021404181e28a830c1c1e3927d1d45123e1e3880d17fe31e43b6817d17a10f7e5678afd246a2a0215ed1db23be00e688a81e28023195c910400f8022003c01c802923823e1c96091c900ea0f8c3fd86b2842b4b04008800f007200a45fd91c0808746144104033807a5122014d2c103c6503c83b8011001e01d452d87ef130e00a42c385812562317c4c9402983c6503c6008011001e010c4b38687042a475c4958ca9006651ec46b8029112e2f0c15e8c1319221a1c1098dd706020bfc4ef8cbf0a8e10dc1ef8780857b004400781e30086259c343807514b608548eb892b05ea3f741798ca9006651ec7f08c6b185624b446b802903c20794247899305fa375c49f877b057a379c1c983c322c6200c174873b1d4243b215ec011001e0bf449f82f51fba0bcc03a82bd077643ba247c9eb27be16a423386a917aa201a10accaf19520044007804312ce00cca3d82151fba0bd40f78de31be20c5a10ac21503c6503c3f589851712123c0f1940f006651ec0078011186a46fc9f9893f078e0c1c68c8de7018e356c4c9448f808600cc101836787ae20320cac7570d2a3fea021c0430022003c0ca8983186e4d3a021c07514b60044007893f032a260c0f1940f006651ec02189930fd226145c489870b024fcc17e91bf12561a146a1934f0eae2ffc1e9923e832b078ca07803328f60044007804313261fa44c28b89130e249c6358c2b00ea296c2c0892d11ae00a44f58805100216cc0b982810a3e20840ca893f04263c941b39309256e150430441958022003c021899300ea296c0f1940f006651ec3f4898718d6201461589eb02e6200414088d7125a16042d9851f109625746b58d5310da211c476898d1786249c3508365227210e4239874b19ee13ea021c1950022003c49f81e3281e1fa403a8a5b006651ec49688d7005241dc0218463930a2e241098f2507de0fc417e8cf317ee515c513419583c6503c3f48985171226345e1807514b600cca3d8011001e24b446b802904264d3c0ca80151282161c100877b0efe204c1f18c57068a1f6417f830129ca5382100c9851712084c4c68bc30db21f641a1833f03321a3436e820d19e6225c6b88101020a42f440e9037053d065634a807500660044007874f0f0e26ac39984bb0e621b24287852104024bf41fc90ae827330ac7cd892a8067078ca0780330fd9010e62f92b0806700cc09c91bf130e31ac008800f032a538c02189931ab2260c7ad934e806700440078043132600cc31a898280673e1c008800f00720654a71834723823f740fe8043132604e48df81e3281e24b446b87ff0fd226344c28bc3171233cc019870f0e2a00549ea897b12f2468c4bb8869256249ec8d78ce5241500ce4c88837130a2e240ca94e31fba07f4008800f0086264c36792c1027246fc496803311ae41dc7c3825704aa0d3c1628977083606dc62f92b102020dec10d8344868f1bf434986f0832b06548eb81e3281e1fa44c38c6b100204e48df86cf03c6503c0ca91d70fd24b0403a8a5b28d6003c0088831132220dc4c28b89131a2f0c4c38227007224b446b80291f0e1d1c02f873d108e35ac9a791c923820d1c17f94de868f1a1c4b08885124e07cc7b78c1b12560c0440e843708721b6c36b8605043615243c042ed851e0bb210ac931269d0656008800f008618d44c940438022003c021893f05fa4b0403a8a5b0272078ca0782070b021b3c49688d700521fb44c38985185631ac493892b171216a4a6586090c0a1a14247843d1e4a13d428b91c103ba1a1c7a394e3269e09bc3ab923e808704e48df81e3281e081c960807514b616041138011001e235c0148365042a0bd418082ff1ab61fb40638987131e30ac6358927194216a41a386090c0a259c0b5843908da43f4412881d10e2218441d815301b6010c0db8195024d0856008821512f23f740f1940f040e4b0403a8a5b0b02003c6ad87ed018e261c4c28c2b18d633cc2d4834712ce11b44bd846313060f1c9aa89771b6e21ba231c581221d0d1e00889791fba07f468c94c3066508560f1940f027246fc10a883123ad0856960893b0ffe4b041b28139237e078ca07820700ea296c2c086cf0022003c49688d700522e641d487ed130e26442d98927125620dc302843d0d1e252c28b8c8d2235081e008800f258201d452d858103c6503c3678139237e24b446b8d5b0fda261c4c28c2b171216a4103893f0806)) (q (ReplayFast.packedGroup 6 0x5e407886cf0c9a2f72204c65f060e1d2ca3483330b3a1f9434e8083278602dc1c58409042a06c42f385a28813022c8ef84088e970e241c787790352477c10a465f860e3bc41dd834d28d20cbc1c4874b071e0fd410a80b702f203c484281650b2217742e9865f265916762ce859b010527fe6488cbd1f2927de3ef9163065214bc2dc48a38bee0d4c075813e90171c744d44229a5ee1d0411447cf91761aca3d3c30b14751de61c78389035210223bbc52524611dce49d8b5a8ebb228c406472b88020ffc10a46e98cd60852373d27928251b965a98af915624fcc57146e38b0227ac2d4902f01aa032c69646718d1a3d9a014c3fd07f600a22e5c5970b2a020a296c69b0966173432a84b689ab122c5b68082896f174c2e585cc864f1b0c36081ff090e01b216dcd350ce213aa124c6930df6090a123c2930405090e26d848c810f1bf4043423f8fc6424a01bd10713a900d629680df010600d42968453006e0c9c5d44037806a091c124905d069200dc37186e904a60b849c54037869200d42968699006e1bb4196845109621a641238349060e1ce44fb8f0d0dca1b9c16d90f4806f00d4228821f23360c1c78640358a5a037c0428025048e092482e94410d320d2411f879904761bd401b8509006a0cb211fc52d01be0214012824704924174a2086990692135437586f50e0e087c1218037047e0854a7a89ff07fa179474284b689ab14b40428025048e092482e94410e561e5c3cd82150d320d243ae832d0fc600d426a475d804a1a6419387e50afa1d7453784b68ebb1c1c25b474b87ee0e22396c79b042914b61a4824704924174296423b8dd608ec37a46e5a46e0ae42d0c3f7042912de5b28b1f029616ca124c06900ce0f3c07393070ef1091e1a483d10b421cb4372875d170e1d7c0e380e7253a0cd41838309010610cc21682db0492091c77384b68e5b0f44653818318a508fe10f823f1aa20852372c5a107a214cc3728187260e228a372c06d05c2522a2d0c3d1069216841a486e524ae39d2372c085255d16861848d1d065a038c149853300d9167e2d0859f0105168e0d88e52896f1a6410a880b21bd021e3499160810b021c299809e8107020c042418190ee06f204fc3491e2e4a6c5f1408786921f8418480870e5a168c04f818108fe14c43bb8d8d01d60c9c3e741818a66027c04385a3172a1dbc173877706121f8439687e306924a6c6c6806d01d639040248ef30302202a04fc0870b460c243f0872d0fc60d246a7809f172a228c29987731b1a0a4c075877305c2096c1298049043e129c77986eb07061e9c03a8512813f0d2423f853111461dcc6c6829301d61f3a043c3490e061c2437e80870a62027c25b88a31b1a03ac1bf44b78e9612da04fc7090dfa14c424587030ede442c04f84b70dca03ac02490ce810f14cc6634085810e021410a46e78dfa1c0c3b783490dce1b8c12882db2219331e37e8703198e18d43b74cc78e0e1c24184873b096e03b40758b8700da0124867821f0dce00dc01a8509198e08520c0c43303460602663d0fb19374ce44c38c6b04d1168e25b83270fc603b45c380eb01ca1a641a4872d0f9e168c03682e104b601242538ef30e561baa3e7c53108ee01b40248d0a8b471a6445587e300d6149c886845b1de61ba40248256896f1a642d188ab096e14cc1a492571c924e143bc8785221912de1a484b68b473cec37e8703069214b692b938a896f495c73b426990022d9a11ec7850d321d4c3e785210e6108de4f58b1e828f1e1438186990dda09a417382e30e0608f411b8e7516ca0b1457c820916ce12dc57187ed130e31ac0a3873b0ea6521c5c08aca828f1e1434c87310f9614840a344b79e36326c79f42698e061e145b287cd0a5a09a43aa87850d321ce40a3c1471ee909a63c287030f9a38ac3e985710e7615842bc874f16921d445b38d03042a06fc58687550a5a331c1348af902ae1fb44c3898d130a32a463588ff1712168c10484b71ac6348225bc7d91702200c19f8acb072612da2d1c5a3092248ac690d243163d340e34c9146998f02241348c8fa4f20fdc2174147828e48c2612c1cd0bf61402169c0d703de0bd46ec8c2505a532362fe8cb48f1f1e443c782148cbf197c285817d0f321a6476b89f7293a2e1c9c545198d3241c213ac8cb125e26741b7836d0c0a201c0ef84450a3209d47a34c858d0e2a349438a8a98732b645778cc915150a0e14182ea986b2d349d88aaa98030bf45694bfb85fa1ed43db85631d364c2489b8b7897df195c40b4bd181ee317a5cec58123e52e660f48003139e0c5c0b98f42886f207c7da84370b59296e1a780450e2a07f471b934d1a560c2423c872c948701d452187330e6248dc0359230948701d43ac875b246248dc39c49ab80ea0ae499e87390eb248c24c9c66b0cd200a24c1c02d005e3ac244fc355191d0a9644f881f02a20a924bdc715198d25e687d91db12ef08544b3c65b23b9257625289418c7631e249fc89711fe370476884ce8b6b0d343fe42398d861b0411c85b50a5e3b5249dc6950eae1b04498c52f1a0522de49d89ef0d660e4c61b82f52a1a22dc61c88af1712035c1878e15159e2b944988cc91a6e1fd2498cb890232169470a8cc91a6e1fe41ae870701822bfc4988b02927717e44f7943b02320c3c1ae87f892631a1c2c0885a8d67) (ReplayFast.packedGroup 6 0x37f2085c10b25553c5684186e10216174a3d4c1b10f513c362ee8f09016a17747a0428d8fc20a3277fc4b31dfd3c2e40a8cbb26223a5e20082148dcf3a5c1fc85330dcd3bf674995169dcf39dc3b6914c9dcb2d540cac7f5032a1c8a770cc3716a93b5e61b8b5a91372e0c1d5889b13393b5604581c50cb2497a768cb37151e2b148798adc839f073c763d24f182939060e78ccf8346497a634cfbd174e21920e7d25f0306073a5e9ca87150242545444bcf8fea450c3fc49fb8cd22f3a4d7cae714fe2ad48438aea8f8f0eac66747678f3a1e7c10a463d8b7a184e7ad800b801606522dec71318910a3618492cf1ac909163218cfa83570bdc43a40ef93f606ac07786130b7a0a3438b86ff0e3209147438d4f16262bec54f8b0f0d0e126c6c58951229e27bc956910104f106ae309828d0dfe2c546a78613051a1bfc58a92750e2e2c0c12280ef0e32012c31e8a1303562d4a31ec0ef0b2218f2077c7c7051a1bfc07786130ece2c523e3c0ef0ece03bc07a8613051a1c5c38c824516262bec54f8a8315a21a1c17e8945161e31a458f40ef8c2616f414687170dfe1c643e380ef24ea2bec54f8b1515062ae4a1a945f0d0e00f417a8bd281df184c14687170dfe03bc5818b1516a6353c0d540efa2021f1c30985bd051a1c5c38c868701de2bec54f8a83286a517c72040ef851a1bfc38b824501de1f1c34391010b7a1c644d78a9d1542434c53c49af851a1bfc38b824501de1f1c34391010b7a084c4d78afd150204048568342935f0a3438b86ff048a03bc3e38687220226bc53d8e45928a2aea4d7c28d0dfe1c5c12280ef0f8e1a1c88085bd0e3207bc7228a7d135e353c5114e458426390601e8bd28f8f184c14687170dfe1c641228abf154a2c0459f8b13151203bc4a78b228c2716f414687170e3209142d28e410f8e184c4fd81cd06b235c23e3c28d13f61c6412287c69c8327ec8188e411e0a0852720d0fb13f73904722914f255a06ae63485bd051a1bfc38c824503564404321881119f61dec727885b1cb622bc63089fa9c8b16f414687170dfe391275cc3e50cc5391638c8245229e4ab47294e41a55a16f414686ff0e3209148a78ea08b7b39042de8e8518d2235a3e3c34d07a21f1c4064c95966216045894bdd9546160454f45bda4ea15f4720828d0e2e1c6402586ff048a353c75c85f70c7a3914509858703562cc45518abd166616f464a463d8bee0a341228ddf0ff206ac3218bdd064604bc2dc863d20a13ae614687170dfe091438c92751a9e39045048e450ece03ba722cae916462bf45508b2515a64fcc6e68767157528263ed87d70b0e2bfc5518a87128a2cca468cb2f0b0e2cf213cce4f125506ae12288d118d22d2414686ff11a231a45a9828d0e321c5c4688c69161a1ffc0d58e451d7228245248a9b04263cfc566827924ea523275cc1ab051a1c6437f88d118d21c5c12287ff15621b949f9927502965082722c28d0e322a5c55a93f3229e2aca0d5c68711a239140d58ac29c8b0a3438b88d118d22c34343828d0e32373455481ab8bc606ac3fc4dcd91822f0c44b88bd19521a1c1098d8b03de411c2618c1291a318d48a78e411d0a0a3437f87170e3209148808eb91b9a23445698acf22462b62468ce851c8a394c7428dcd2202234434391231dc22ba2468c46d22022b045778aa713f650041ca88af1ba2234446386851c9e1cec1b687871fc5373656b8b2316022cfca568dcd1ac13ae6122828d0e321bfc7208e851d432b2c5a48ae315f22ac44d78b529cb72c8c5698abb15d22a844d78b249ca72c0455b8acf153a2b944d78b029c8b2c4c5688a9f162a2ae44d78ae69c830a3437f862b8c56030271bcb23104a161c5984e15811602243d540c5818a020a6f8cac3151a355c58b4de9a6922b42146c28d0ed21d441228d3e9b5f204c0d888109b430ff4217491b95b22b3c6aa8ad091af246c58f467ba20222cc46b89fa8a8344044fd8bb521cd0a3640681890fea18e4036828d244d091638587610a821fdc4068189051a1094036852f0a56396c12294b88a831d84385867b0fa90ac615f82b10f9905e618383c71a320e3c05b81790a81060e0c1925e9b1b0b7c1fd84309ae339d41e9920e83b71a3c49581db0db5359692286ea9aa30d3ca314d0b823206ea3aec14906dd0f661ec875c832b06546854d4389664bc269bc7131b411f1e1e88ca70ed21f1c7f38efc883f1a4c20f448f8612020a215c8bb1281002e247875717fe002c0c4842a9283250440640e381c6020a69ac76d0155340e32d8d029a5b1d0c7a34d2b8b3a2522271c713269a3bbc36384e300913486216843305660baa685c6950eae2ffc0c4806d0522481c80c41958a4a14bc0ca4d038cba0852185c30b010515662ac81af0429331e951887497c73e4c2ab873296db0c8437893571ec11e263c4878b042928ee2ce8f0e8e971df4a3c87b4808723744ce921f0136010a232c81f08ca2082367c307071d198e17e90ad1e49197e39985570e6d10263cc8ee4848f0c1c12384090d32179e2ce87e4848f197c183808d04ce529c1c482c1210a179c199832f0d9e1f943318203048e1a742ee806b1e46044c28746cf8fbe166c2cc85278e661ce4293850e8cc7023418387e50ba6080c123869d0cc601ac2878f228bcf0c1ca538267071242141ff8089016e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a7c36a8b908b8333cc5fb85870b8220ca24fcb510fd226146798b89131a225c58e8119165a29c44f48f8f285247dc2e180f7008217ec248849f1b822abc022907902761174a0b45bd8c8e3eca007d2630eae1cec34a800f0306284c2de886716ce1c4c3e08a6f15961f1c0f086c708ba2c7c4518af88f8f1f1c57c47c190fe48345658b1f165e2a543e08af890ff3a145a98a29165d219e39d874f0eae41740b39263001e060c50985bd1d0a1c4c3fa89790d7e1aec2fc85fd07c644044d789f327ae200c4ce89971346245c43388b3117e21744638837136637a4700836f06da51f420c84171da2077c0c682cb059e097c452887f109606ec8178d57156d27ce5648b1d165a27cc5494a2995962c3454a84e10936390a2dec5bd0305285e1858ce49427060c4c9c713181925de00a8a8e838f031c4f54183838e060c3ab800f0e762d9c5a98acb15620bd4400901b1769071e0e3896707c6248c0c1800f0eb641743ac87570e9e1cec4bb9279039610bc17582af1f7125de2ff8b66838f343c02583e3124641740e38359085a061483a49678c6e4172491c75724c6060c007905d0e9e1cec31b865196c219445b38a3513da29d45a98acb15622be446b8b1f05ea33b41f6802307d647cc068877d1ef119465b38acb1562194457c48a39dd22e020f1c99326f2078a332d1db102220543ce83fd03c5138e0da841c8827358457f43dfa7b217146b081011501060e82e86370d761afc4bc926320ba1d643a786950ff60f7c0e485fd1f62012c0c186571a061974407818705721ce409d8d890a1d0f7e00786bb22021afc1f1897920ba059c3ab874f0e7645042f18922801f41743ab874f0e761a54007841305e60c1c271897919e21afc33283e30c6e1fec0b38faf12461fd438881830cc2190c1ef48898fee2ca21efc3df114622244ce49239f5e17e433088a3133a267c48b88bf124636e49e88c3927e24da481c94eb093635842e386432312066c408877b2459228e4008dc8911322fc49193d11ac230e23fbcb2d164a428c5694413801e104c35dc6bf08020ffc4bb4413a0ba104c35d9392882726a43fb834d19e21a5400787e52806498c3ad87590eae1d3c39d8c490ff646ac20986bf902a204c3cf8d0288270d343f2857d07c648dc3308dc90e721dec209466195de2ba453f8a9b1a622b92209c6610d7e2b6454c8ad308262b3a35fc39b100e267445f8cc927a1198653e8a8f256a29e20bfca171e06020a007c6610d2a05fc18394030eb243140239163061e498c3ad905d0eae1cec69586371d0a228c1f188891926099c8b68157001e4c6c35f86bb283e17e42b684f291472d9c5a98ab1152a2cbc0808213068a1ae680d88008cc31a540bf830728061d648b1905d0e9e0d3477892f308f505fe3ab874f0d2a05fc9fb84e386a207f477784e282ff1d6494d834d0eb641743a78bf90e261aec19a817f1a4111ee219847b085917fe5718b1f152a2b2c06b91a689ab22ac26a45979a124112071c0e3065d16569eb8e8a8aff2c742afc57f1c11135610a87991a3511ee1598f1e861326344c2820117862e2467992291b16041c3eb87d928a63efc7608842849b124423d845a834302145e340158bfa068400a8f230bfe43a467f8ee483431fd4791801501822cdc58c8b5f0b0217fc5838b4d023229a451489e1049a2ca418481a10fb2126c2c0892112a2392c2e34309802a2c642ff8b07049a2ca47918b4d09362d840608b3716be16045348a2913c234bc5a18713155633c488e8ac515e60eac7d680d9061222f44a88aab169a084c8718ded0db90c261d58581185632bc4958671205e23c4347911a849b2d8432b859d0cc10686615844f0b55005652f85f70fea15ec5b080150bfe3c8c39186b9002a180c2fb85ff24862d544b38f93277a340ca7f8214802b09345af80151e762d5200ac24d16be2f7c2fb85ff1e46068445e8caf002906869f88ee72a2900561268b5f03422b145ef8aab05ea17dc00a85b9018e0c6418d855f03de2b747738b42802b2e4c00a424d972617dc12680c7061109365ef81a1158a17fc0258b930bee165426a8359049916560d08ac517be2aac7918b4d042617fc17a85f716c23d143fc8af3025e0eac18c88b5115e2f0c5c490e307c6204c3bd86dd09224c7c6338b2889ab018c884424d99da2bca0d0c5f70bfe03ac08b81a1049a0c262dc80158b2a0052126c5ff022e068407583530bee30a4041852f049a0cd48fa8b54849b07e41268a2f00d906862fb80130612165c5c9948903fa14bc26a411781d60d4c2fb804b145e37e445181a11ed2377c08b8a130612121c863907306613da645183530bee37e40d08b9325ba045a770c2f50d0e3da252fca5f166d25d610990468bff25d41ac85ff0ff1297e03a8b6092eb3a4c5558f23169a3ec45a18ee115e63e041f583ed07c625d41098dfd158a0d4c1838a5f100a0e4ca19832c94bf29a4514899d12a6297c65f854722bd13de27b91389f033b845558f23169a084c57985ff19e22b141d590e3117a32bc6f981ef1f2e2d0a5c7c6090c0a05ac21c8b8e92eb3c8c2ff8cf10fea1c444ba4ee196be3c8c7c08e931f623b844ba4f818bfe33fa7b3c63f1bd53bbe2fe8eee9e473c8c5b04f4385ea07bc42d95129e7f0bd40f78faa9e474a1c5aa4f1787f210b26fec3ab05ea) (q (ReplayFast.packedGroup 6 0x18d457085ef0fea1c8c8f58adb23de1afc1f186b920dd2f563358ad715323d146788acd156637f431a8ae0923b4a3c7b342bd857a2b6a48dc45d01691c765698a7d129e271c567466b95c619ac48d8ae10e3a17e4658919f193a47c238ecacd15a2246c570866b15b22b5c3438a45140a17e43fa89c70e3a2b748f5938917262a648be8adb05a226744d18ab308de119c35f8947117e20dc67883e317c247bc0b890d10602276a48dcad101822b5456c8ad70b0219ac34385f915b61fd4359871d07262a647a188bb156519ae0608ad515ae2b64567866b12362b845ea8ad108da16046aa85a90e76247440688b9072623e46f4491b95a2160456b91eb12352f56a8b866b95ae030456a8ad1159e11b42c08ad91aaa16a439d891315b633cc4718cfb0f0e190c409860529b613d491d866a8da71f64369834297270c3c56e8ae107562e0c44d899d153222cc5c98e93131637a25c9cad90d422b848f58add170626744a391e308ba0c3c4de8a45159e38c456885ef2a2e29f405a8eeb15a5223e0f4888f21192e462bc8a66971f486492d4a678e363982437c6b300ea39d414390b910dd290e9ce8ada945f16043048605235a054c03b84fa8cd719a4335923c94530b9c2bc871b0faa284e3a887610ed234fa505c7611efe26be0fd8e74935719640869312927b03546ad48a38e820e9c0f89098889f30ac22789ea911f1f5c3ed8f729113340c40a44dd98922b4c0778ae10fea271c2f785fd159e2b4453e84dd1cce045454c861d15b11376559910109b921fe447821c88cb3edc35686ab03d21192193d05d064d20fe82c945c906706bc95f42d78c66490c33982d68f8f462c7e147a780362e3a3a5c1071eed170617b92cc8453015c114419581de0652296c40d111113b606a8c68893f1f64a2943df8b760f7a1bdc6870e950bc600d8bd4840f01d4a5f41c9891e0bc20b0c59b0a5903963cb8dce81070394041415982b2020a0aec15d01050386070808281bf037c04140f382c2020a05cc0b90105030e0618082817702ec04140b7816e020a051c0a30105004e00980f282cb004c0b24111930e31ac9c1400f8eae003c5b1837b15ee2d440e489670222498c59d8b1d0b021d3c2dd8b5f14e228c439d87e9131a36e4276849f054616cc4d087bf0f6a2c2c22e8aaf05961dec5b3877d0e2a14e432b85c10f4e081c0c5882d127a192a103c695040e16744d585cc8f4f15b425484e88b831fa42c085b30a2e360c4c345398b822d9a276c7570e9e2d7c0078b6316a2259c58e837b0fd226346dc81c902221cec5b385390f6e13b41f185c18cae3ab2276c7570e9e2d7c5a8898d1b721cec1bd87b70efa1dfc4c88837130a2e2482e8af714e228c44f481670836105c2768ac9074e282c6bb44ed83921d5c1bd92631676259c58e85810d2a34ac2768b508a731d5c5b18b670a721d5c3f489851712498c59d85810cae3ab41f185c109221b542ea80f7068917063ab8ead07c613b44c28b89131a2f0c4c38c1f0d2a1b4449582f51a562b2229cc7570e9e2d7c5388a3113d241740b38af70d421cec5b1926316760b3c423853901021fa44c68db90f6a01644888909130e249c2c087a7032e159c2d985c10c191e9e3ab874f16be29c451889e920ba059c57b86a10e762d8c9318b3b059e211c29c87e9131a36e43da8059122224242b387e9130e249c2c085b30c0a170622f84fa8a731fa44c68db90f6a23b44c389270b02158c8c485370a7210fc347868d0c1e11cc41180a7188d04463ab8b670bc21d5c3a78b5f16c62c743f4898d1b722bdc9318b3b14e228c44f4905d02ce1cec58582a30b82195c08845c18ef61e7c3ce87b50f6e08542b1818b010104463ab8b6324c62cec3a78b5f16160a8c3f48991106e263c650898d1b72160457b8a71146227a482e81670e7620641f185e51526044485087b70ac60b3c04081b70832170456480d714ce4f3a2e0c9e914e220844c28b89131a36e4518873b061e2fec1dc42a38b0211a42d941118eae1a542768bbd07fe1e9c08882a3010513b64c28b89131a2f0c57b8ae12262365436a86d129c1139634a8a4286f71d5c1bd81c8893f160428d85b286f72d9c74f91df1ca907263ab8b2d001e072454992631676161c3a78b5f16a229c44f4905d0e763fd44c3898d130a30ac6dc8b8916ce33cc5fb8db70202190c32385c7093e2bdc1bd863709c90dee3bd877f102e0f8c1bd44e5930e30ac5968a71146227a41008aaf00b6061c98384e4893f2a4c0808a71146227a40b3863717222c7436a922c83931d5c596926316762d440078b630e9e417424f85c1039217ec5af87e9165a2d44585849b0b0e29c451889e9131a26145e18cf309da0caa0e4c0f7081a07245af8a71146227a43e38c25155e061c09e834b0fde2b244c2810704260bd41008b89067e118c67447c78f8e061c68b47c79616126c5388a3113d22abc3e0c3090fdd17063ab8b2d16c617042f885fb163a4a5458545c1a0ba07243ab8b2d16c6498c59d85c10c6e2c743e087e9130a33cc7c78b670c8648642b6805b005210b23e0c34b06aa1fbc5648aaf130a0bd410991188b832cb42c38b630dde2c2a24fc1c902ce1cec31b8af716be2cb45a887e9130a33cc5fb8b89131a2f0c6dc898718562c742c38a71146227a42de922d0efe210c41f849f0b82) (ReplayFast.packedGroup 6 0xe41a6898b124a2f0c35c8efb0eba2d5c01c889f0c162c9c24d80611c9e1c64a26498b8eba2d5c01c860b164e0e8c44f873b1ac226fc2c38a8d166a262c2fb80bf16d526fe44f875d16ae00e43058b2709360e8c2e4460b8bba32c201cc75d16ae00e41a68b170746227c77d8b41195626fc5938ba3160900e63ae8b5716b62b0c58b806101822cd42c083a31df6227c7278039164e2ec417a8a8d1b624b5499043a396b6182c4e5875d07462d5a4e5cefb0eba2d5c32190f100ea2cd40308e4f162e16045a091ff160a11b42d48917133a20141c99387069a3332305c075166a1d745ab8efb00c23d1496a8b41162e182c58246e98cd21ba23aecefb0e761d744f8857913962d6a4f8c75d160a1fa44c28cf316b6190c44f80750cae2cd47088b268ebb3bec39d8b5b29f21fa44c38c6b17aa227c4f8875d151a2c143f4898d112e3bec16282e7155200f4a3749f196b601d459a875d151a3bec206889f00c2393c4ee8d170e76246c55487eb130e26346158c6b112e319c16282e524862c5c402858113e2357c495821305fa08cc049927098cf53e45eacc89042a2ecc521491b85ce246a4f8d243162e059c03680d513d6188c59a491b8af2484a44fc06116951d7677d81cd12362c5c3ae928324860b9444f89f11c0a522a4f8c0610fce3bec39d872518de1f343d58393058210ba44fc91b162e3bec3ae85f1243215c492182e529f208547028a428ebb073477d87e700c21cec5ad8d0305be0fec44f875c93a741a4921491b9df61cec058891b0af217ec4e98b5a92372c1464e8b348ebb4e043ca85790e4a1f321d1cefb0bde26ec554806116822d2c1098a8d25260e8c5828ac3007a253c0f78b2712360eda305c46d25aa0d642c08d5d009641d406385af12322eec678924c807340c44fd803888870bd463e950c80c33bec88f8b5b1df601845ab86ff0c7a0454624840b162e2b0c8808b27057a0e84646924680c3018477d8b5b0f1a3bec9f6840b9cc60dd66818810820751ac3f6406180c23bec5ad865d18cd01860818efb0e760182081c1031df6346c5ad878d17f5040e77d810317aa2d6a081c3e31df61c0c5548d1b0fd626145c4898711922b6c17e81031e4a083c5ad8b410e920f8c68b807507fa2cd410a853529ba0e943ae410396821d244ee8adb07c6345c0c5840b00ea2cd43f5814f00ee0bf44c389851192249c5c4836f06ea3c941a083a503b2040c0cd860b0c12110c4f84d1b9a360fec5ad4d1b96b63bec16f87910e7601d495c8bd527022cd45f786790aee2c9c217858707264a6c3f78ac32202261c4958caf21f22d0268bc747168134261598214993b16042d9846d16811eae3e68edd0f5531a632b832298530b9492140618f1e01846144c6787fa4ae2614c78f042a0b7c3e642438b3a174a085c59d0ba61734086810b0485307e5a0874929b92fee681881697ab1e346fd41a7a7ca069c0b24a6f8bb212d42e64a43838a36824e9d21913974e0468142e385c6484a4c9c3b318dd25f6381916a927f1a1c6548c6b12563244188c3111005218e0e6889e8e3b23fc7f5463d8bde32d22bdc5cb246514a61f681b70835137623d8334882300f43498897127e3d5c67741258b5a46e409242bd857a2b6c9438ae2857b14a4687841119e21c74208857b0bfa2b342948adb057a2b7438584dc857b2acc38e8acd15322b6410982bd05a22b8c35f819507c62b849eb89d288232b6438e8acd159e0af456880c115aa160429489bd148a281453e80490822178c71c8add10c6528c54c803d042637044498c2b18d62b6c31e8ae1100a0eb4371868f05fe24aa431d1410a51104638e8acd14fa2b3c15e8ad100922b640608ad50b0214a45699371093618742e38a99124224a4a518caf10d62314559934914ee035c20889ca8e3b2b3c15e8ad101822b542c0852915b21c7456e870b189229bc56993710936171c4908c2b1b561174521471da23a2b64567871d15a6126c20682bd15a2030456a85810a5229f40248d7d10c624843898357294632bc99b8ab303c2152a431cacf14fa2a6401e8ad309362914502821326e248a46be8fa310c624947ea8ce91fc91c7656c8acf057a2b442948cab0bc631d47438ab30b3a2a6453e80d7220200f41098c731b0a078407b8adb260a174c2e8818320da1b2215ec71d1532264c56682bd15b214a42f7897d159e045c53e861d15a618dc56d8b938d2a45124c9c3a3057b2b8c38e8a9915b2264c1098529057a3d1456d8add159a0b445598f5b15c24f5c4e983e30d7d0af6294897d159e1c7454c8ab315b229f44a78ad30bba0af48a049938e3a2a642948ad90e164a4c3fa8f6d13262b3c2fb8ad31566253c53e49938a521c2c56c871d15323db44be8ad3159e045c53e861d17f22b324c5c5f71ea51c764c985288d7317bc3fe466b8d2e020a294c6b90e3a2b34294871909b914a638e8acd0d7219ac56b898b0a5217745c987f906a22aca4c5c66b15c61ae44c58acf0af629f456c807515aa2b4c9b885870936171c492892917862314740877b10260f8c5dc8e1706a2440238ec6b90cd60d5c70b46b995c619ac56c8a990bde2f5431a8ae10d722b346588ab323e20af438e46b997aa29f45718a990cd62b645ef8ad30d724a4c30e8ace97bf195c62f91d11a991ae656c8a99042610343358ae317aa))) (q (ReplayFast.packedGroup 6 0x2d2c2f785e30bee0af417e8faf004224ac34287d5067217e42fe886712f24cf461c8aef1a0622fc67d88dd169a076c553800b234a37220edc8670bfa2a2c2f78b15195e30ac2fb85f91a6e1c4c4d88e1b063a2b02010c7d50bee0af419c83e30bc617bc7d785f90bfa01d40ed88670d2a00844bc933d15022b943308d03117e33ec46e8b07074634dc4d885c516150e8e54e91a500162c2a0edc2fd07462a344948101118a0d02010c49b0bee0af417e8c2b0faa178c19c83e30bde3ebc2fc85fd00ea219c34a8979267a00846818c8b19f6076c1b990390b8e35f48038a390ce22fdc3a58959118a499a0edc3390faa1a54433933d1a0633ec61585e30bde126c7d785f70bfa25e40108c8b057a0bf465783e30bf201d4492892911fe2f0c4628661147227e4543897714fe19c49f9903f03b629e469b89b126c629ec73785c08cc3332453b86611a6e2ad23eac5e30bee0af42f78faf0bf217f43ea8b01167e2a2424d82fd1afa24844948279118a33244bc8aec8fab178c2fb82bd06720f8c2f785f90bfa01d43ea8b03162a2a2c236810105fa1ff441fc8bd06811ff658a8c2b25f51f562f185ef1f5e17dc15e868705fa24ac2fb82bd0bc617bc2fe85f91f5e1f5417e83df0c860ce41f188bd12a21ff45dc8a808ffb368c6f047d58d0e24842fb82bd0bc617bc7d78f328dbf2d341b9868705fa540a2fbc6bb03c6178c2f78faf0bf217f42fb895711ca2c9c1d18b4a86e70dcc59445f78bc61aec59385f903c6178c19c83ff1a06204435d85ef0bfa3ebc1f1877b0bee2d2c1d1892919ce23143ec935a8bef17e435d8b048a870af403a85428bd708845b645c595fe2adc57d90f31501150e59a8b17151a43cc56143a3960a130454643398cde2052178d1ed1ac90b8e7318888858b49fc444424fa50e2b0a120cac507f6429c55a41e39e16090468141d595662b2c35d8ac2817f20fc70c403b80762d5c77d80bf160a046438b803900c21cec7b687170af217e43ea87fd049e3c720dfc03b16ae3bec05f89c7160900ee01c8af1113e018472789dd1a2e3bec3d68b5b00ea2cd40f1803b15521fbc4c3898d18d6249c44b8bc323160b140df8b170b02201463f85b31ab624ac1408d6b10da258489c843905e2075410689df0a861e020dfc0bf160a06fc2f68b5b0232018401c8af100761fbc4c28cf3131a2f0c44b898718d62aa40f18075166a1f9c44f8e4f1a2e31bc6ac937707262b0c183925d164e2fdc07f8c1f13be07846f340ff8b0e191c07f85c4837f078c16280611c9e227c3f7898d1786462c4c38b5b00ea2cd44ee8efb0f5a2a3422781bf162d0b1668b806f00e201cc60f41bf80722bc43f7898718d606fc6ac8ac2837f03ac77d80bf160a15e4030803900761fbc4c68bc3112e261c6358aa9113e393c39d8c6f26ee0e4c183833303c2375c109877b045e0b143e8403b9df602fc582871b16b601d459a803915e20184727873b0af2398417187cb0f26490c10a8b170b0220c4561803b0bc22c9c3f68d5b24da261c06382f318d620149bb839308020e24776833280772d6c77d80bf160a1c6c2bc8e611a061cec3e58793042a0b8c9218b1700ea2cd42c0877b113e01847278683036a06fc0e1806d151a14bc3f684f309d2261c4c6898f007612444958bc31942049c19c86de83c700e40818af0817f2d6c0f18061017e2d5c44f8e4f07462c9c2eec7e9093626344c28bc319e6538448243a39df6018405f8b5700722bc444f8e4f1a2e195c3f8898d1786204400889fb0ef60854a3586d70db2062c24c821b183d078e1d181e316b601d459a85810bb22c5a207c6db05561b5a1d1cb270b0e3f620f1cfd900722bc405f8b5718de0eac56187ed130e31ac9bb83070fb6160458b81e300722bc41d58ac3072602fc5ab87ed131a225c44f90c701d60d3c1998aa903c2103c62b41e3817e2d5c01c87ed130e31ac9bb925d16b502fe01c8efb017e2c9c1d18b350bd6078c2fb8581162e17745e745f795860bd401c8af100c2393c42e913e83c702fc59385e31df63d042fb8aa900c200e457880bf164e227c7278efb16b6078c15e8629092231a235cc9db0461078e73189fb03c517de2f58a8d155200f401c8af1113e0e8c59a89dd1a2e2c5c2c084ed0bee2d022f9c5f3044517de3a4846d1a5e28945328d6b0be716a417f83011232207447f80268bd702fc59385eb0be633fc56145f3913e01845a080bf164e17ac25f803915e2393c77d85f308ba11b43548b172366164478685b9116a2aa4063889717d2130c4ba45f380722bc41d58061168202fc5938e4f1df6309c0f78f0915510e8e0308621018102fe7ec889f093600e457880611c9e161c05f8aa91b1618744a88a8d12560bd46788ac2817f161c44f849b00c2393c77d8d5d151a35f44908e671e6e2b0a01cc89f0d722c143ae8b57007202fc2ee8b27093617dc0248a8d0be62b0c1d18efb129e3a945548209189502fe35c8b050be62b0c3ae8b5700723bec44f80611c9e277468b873b13762aa410982f513162c9c7b68e87151a02d401e80bf08d62cd407b8eb1177e22f40f78caf125619c450e8a5d1d7e163c7c4498b8eba2d5c01c8efb13762aa435c8b050be62b0c44f894f1e8a2a3235cc75d16ae00e49498efa8be700e43ae8b571df60d3435c8b050be644f235cc75d16ae) (q (ReplayFast.packedGroup 6 0x8e61f283950d0e36c45428a55139a24ac2218239117a380431a8b2c87472b9453f887511ca13045744375902e408472042d98022090400587f90fea0b1c07a81db00ea1c8c1ae837505b2195c2ce8bef18ba33ec1f180f704f220fa1bac07503b60af41d1800b0ff215f42c0858706ea195c5f78c5d0b9a535c1f1812f19ae16e4a778bdd1b9a2bea1d1caff15462bac6e693f286eb2bf49e88dcd15410b66343872301de1eec15e8e5b10ba2164495885b1ca6232c5dd8897178622f4457849b18c233ac6c990432316115c5f68a1b081e07a40f88a9b07ca3f149ae81491e8e20842308f2d088d090616380f503b60af44058241102642e44088daf042a195c1fd82d91c9e18d47d78339a4361f7216cc2410d66016c43742419016002c3fa87170ff20b1c07a81db057a004403a83390d7e20444bc86571a060d7400a824106ea2a9c5518aa121aa1a1c2c382d886eb25e40ed82bd06ea0e8c1d0889b1cae2bba1d1cb510b062bda1bac6bf1022340c15c865712f2076c15e80750e761cf43998b3b16a22cb457b86850b0e470a120cac9152e1cf412043399016002c3fa871701ea076c15e80111c9e4cfc5548ac303de1ab44a688b917da2d6218ec80b00161fd438b801100ea2b0c59a933f1c9e161c42d8943264e1ab216cc85b1286265c3568de327462e0c54d42c7a202076e409881107fe340a07ac1e3057a03d417b824e81eb03d4943800b0fea1c1c55440f581ea4a1c72c8b2681eb4a1c56185bb1026078c15e9287002201d407a88111386340c4bf8635160a2c5c578846d140e30c497d40f587c616ec0f182bd250e00440058cb516b2286c5aa88af1e0e2e24578911d26b5004600886bf1681004607a801100160f8c1fc83fb07fa440468182150cca0b1c60a855b0f4215440ed81cd171e393c544917716450b1e07a823f87f60dd2118c3fb07fa0854681800b0ae24c743fc40f581ea08c4171840b0f2649ca118c135057a004407a80ef168e4d0c55f8aed0d0201d459889d5143a002c3fa8bcf196a1c6408c8b3f154a52b445e88bf195e232433888dd236623c4a2e935d03a605240a78151103e208c43c88a10376097c163841481eb03d45a082bd00ea2cc457682d91196004455f813526ba05440a78149072a237400587f91686275450e9287167e08c4346868f103e21e411f934106ba342c20a423fa50e1afc3fd800b00ea3bf44058e410c86195c71b4231967e2bb40088abf072a08c45a381db0d02216c8e188af154a3bf411f42d983b6004434082d903c61aec727885c85b322fc4598231168e004455f8aed00160af41ca823f21d252b459f9287168108fe008863505b108c65a18011157e2bb49a18231057a04d411f928700c24d1c92a899d268222fc3838c49138a141a11fcb4304620af40088abf1cde01d4598868113aa287452e8b3f1e6a076c11c868d0d1e08fc45988bf06320c5c8b480a5103508fe465899d26ba34b45c042399cde198c495885d10b6086c10c88db119626744578d7306da2e0418c816f04be1d0c90b41db80ea076c5984231802201d4598868103c61aec7279347133a21740edcc950b0e2f7c5914011802203d635d8b40802300445a3800b19622bb40ed8b4301ea1fe41a88aa519e22a2415e90210736469479a88dd167e22fc4e18cc91c82195c59141db80161fe41a88aa519e22a246588aed196a271c59f8b010c3a2c8c32b8cfb168103d640a800b1a0600445a386bf037e1fe41a88cb110260b14968877b167e393c5a193dd2682422a008c00b19e232c403a863501ea32540088e9f03b62052008ccf10c6a01d464a80f5001632c401082c1002220440edc6431049008607a800b19621fec47c80ef19e2340c4088e411cea270c3af87a4801701d42f185ef0bfa17e47d7833907c617dc15e800b250e00848f681db046234e454482fd02020d048bb88c30d0a23946be8db70922190c6b28cbb047e1fcc11c42318bc617bc19c83e30bee0af40059287162e17e41188b2705fa2c142368fdf177108fe3f1848f08424b1422d42398fca283c11f80bb2552459a0edc00b0042045494385f7067217e42f186010df21a4c215834d05e240849ab926a804317dc005928706720f8c2f185ef1f5e00843428231220245dc59340218042002c94385e30bde17e42fe81db021250fa0edc5f700164a1c19c85e30bde17f41188b270fe6076c15e423180164a1c2fe8a8c83b744041f18faf02022ee445e88c3158632bc4728db70b8e190c2488cbb091a0ff457883951be1008600592870bee0ce41f185e30bde17f4010854313e5008600586930df218042fc85fd1a8e0d7473a876d0471002e2fb82bd0bc617bc7d785f90bfa01d40108afd16422c3c5428b2503b62aec87980d7165a088c69c866f0015088e343846d187606aa0edc5e3004217dc2fe8a850bde2c3c03a8b210bf22bf419c83e31f5e300415e8b25142a273452a8d2f1a7234dc550803d0426432c33188bd11821a3c61588970dc608c413b8232804317dc15e833907c6178c2f78faf0bf217f403a87d50042219445e892107be190c00582fd03b634dc63a93631872380433089b30b8a28e4543864524ce1a3422f822283b73ebc0ed8a9d14f2130455341db857a0bf4868400b8bee0ce42fc85ef01de20446a387fb23b226c400540218042) (ReplayFast.packedGroup 6 0xaec15a880f0c861dec008803b267e1dbc5ac806924860a5c1c98807133a251c45986ab1586117417a885d202a0c62034ce4f162e2eaca978c65170645f44ce891705b900ee01c879f0576018403a86350c7639d401d82bd079226541c48165061500ee58b8af115860e546d3402180720084681879f01862b0c07d82bd00161fe4405806900720084681879f0f46393c3ca865b00c21dec0088cf122aa00ec11882450c6a23e41ec8e7503aa459c85482f3067103ee00587f90072008468182bb0f46203c32d865d00c201d407d813722aa0c1c1c48391078a05940eac4bd05b504de01c80211a06030c90040fb86ca030c01c80211a060aec40781d5060e0e241e192428187002c01c80211a061e7c3d18e4f00c21dec0088075018607bc07d857d0fb63a146f28951026e2c9a07dc80b00d200e40108d030f3e1e8c72780fb057a0bdc19c40fb818600e40108d030f3e1e8c727879500223cfc39d84a5267d030e40580390042340c3cf8aa880d3002c8cf8cb100720084681879f0f46393c030801100ea447403487ff0dce18d411882bd22022164495885b162e225c45e88af20862c9c5618f8b1306030c39d92a51019030e42c8bbb10ea412435694bd03de279c5518a7902a203ec424406980c200e40108d030f46002c88e919f19621e7c15d82b50f2a203c32e877b00ea4cfc3b78069220208e2034c0471c9e030c3f182f306164eb413a80690396528213ac16514e60e1c1c6857308ea0e4c27585b909223ebc42c885b1786265c403905681870e241c883bf02ca030c47041378b0e375c59940218072002c01086650ff2271c79e8137102908e618e8b26826f4c742b691d8804300e440a82c107c608e4030800b0fea1fe44e38f3d101609d401081370d6e1acc201835d0726068c341863b0c6a139c7d7813b018e004c05c80bb0fca1a14880892b10b622f44578540826f205401c82c104ea0084005880b1e7a271c3fc8061002201d435d8401094a18d48ec8e4f06ba2f5c39d8faf0ada305409b8e750c7213ac94b917f08ba1f94179904884eb002c4058f3d138e1fe440a80390ef6004413a83650d760df42008e4f0ada30542ad9269026e33c400a84eb08ba45f499142758016202c79e89c70072205416080610ef6004415e840303461a0c2b08245007633c400a93d712dd091657b8b51155e1a1ca854239807208e440a8241858220ba11cc0390016022c2b68c1524d204c43fc40d38b3a1732030c6570b3a202201cce5901a600e400587f906a21fd46788cb103b6004403a812b03564a1c578801103b6002c01c8cb119e21fd43fc835101a601d409581ab250e2c9c01c8cf100c208c40ed82bd0016034c65880110fea1fe41a88075025606ac08a83750c864a1c17e823911f218d439d8b17246a32145e94239a46a2a4a118c0751d0a18d459685871675018600581db0072034c6588cf100221fd43fc835100ea04ac0d5811506ea190c94382bd00c208e41188587166e429c55142399542429c594423185fa48d46428a7912ee24ac46d91a483570af417e80750e462ccc5928aef1516161c66488bd246a091413c412b857a0bf436686870e46288c07783e50f7606ac1cd83e50d0e1b3417e821321a2470c45e88c1141232a4464889716422bf452a8a15150a364c1b7858d0b1e00f40a486b881a7204c0ed800b007232c43fa87f906a2271c3828cf101a6004401d82bd00ea0bf40958b33164a30e45a88587117a1f3c13c412b8d0e076c15e82fd001632c43fa87f906a2271c3828cf101a600ec40883e30c8601d4095823121a2230c47287cf165a2a4c7118b3a8463002c3fc835119e201d40d5412b857a0bf403a812b03572a8c53c8aa10b0e45da095c2bd05fa434446188e5164e2a345ac8dbd01eb18d458b40d383b647ba01dc075057a00ec1f186bf27fd00ee01d8a9b15d62bbc57482130b0e1a1c331403b8ffe14b401d8065166e2aac5a685870d0e470a032c73d231d00ee1cd899d134622fc41b93f1082e0b446cb8a78807303d401c803b1cb22c9201dc0f5007200ec577824100ea2ccc00587f503b60af42c380650e323bf41ba8a8b0c8648d2032c07501ea00e4599858703b60af4560803b15de0e54a00801114c22764510824100161fd41638723154e19ec0778f4316a2393c67d864304e900ee03a80f5007209045818ac100161fd43fc8011223a0d5c5458723154e0b4c0778231162a2d4435f8bef0076393c5928a091e7d00e6120800b0ff21fd416380f503b60af400880750d0e019488e83570e4603bc11886bf17de034c0958aa1165a00e426b412b8d0e28240d5885910b623945e188af02562a7450d8b0a8257126c6be8d8b14f1034e55b8a7b1c8a2a5a032c0110d0e090400587f503b60af40328ab7156a034c38c8a970c52470c248849b0afa04ac55d40d3956a090403a8abd01ea076c15e800b2a2e29ec1ba86430cae2aec2c3923480cb0044343824100161fd416380f503b60af403a82d90e323bf41ba86430cae08e4742863507462c845948a8515d22bf452a8a15165a16341ca873d1706267451b8a4f128e034c0f48d9300c90e8e2c38b3b14b2274459b8aff15d62a1c5c18eeb133908e615e86df0d0e0e8c1f2823915fa45dc54042398d0e08e424c849b092a29544e6885d12563ae446588bd1c79)))) (q (q (ReplayFast.packedGroup 6 0x167417a80d721e631cc6c282bd03c203dc50b8f210d9104ee60387ad16b61a548a08d2b27ed044e1348b0d002a2a545ad801316921a545588b2f1f5e044c57c941f02021be4300841106ba24946bf82f082273ebc1348b0d002a2a545ad801316921a54558803916a61be45fc8b6d0bd63d8415b85230c9d00e659781010936084c6be90c312521f644628296802b1eb45ad80131692184c13485fd0022301c7978b1f16ce030459e8b0d165e2d4c24d8faf15621eb453a89ed146a2be49fb8015060e0d4c01c8113117a30ac635924b17c9044e3ec8213093e2ed41f683eb108608e43be8cd28073362c5e08950802b2ac457c87ad163e2d9c0608b531f5e2cbc53a89ed146a2b2c3288ced1ab21d0c3a280d9133a211c45f849f2901004e3d68b5b04d22c34558804b13da28d40098b67186e27bc35987cf057a2be41c98acb05a207bc50388b5115e32bc5dd88971712231c46d822d19de08bc54a85fd002242ac59791690416083c20a80f7020a06d409d881d1052061443b88a507b652ec137816904be0daa009c269161a1cf4350801300722c7c99587ad04d2004415e87ff0f5a17fc65580148073004c15e87ad0ffe1a8400a85ef00260af45588cb11a29004e13487ad161a1cf43508b5b00721a640898b2f058e004c5ad403986ca1ffc13487ad0e4600e4310808b11a237fc2f782690b6a045ca0f42c7a3062c7a009c01305b22b2a009c5ef0ffe1a840098f450ff20d844ce880082271a843d68b0d01162c7c08988d71c7d0ad60e28c8e84d317e415a8acb196226a438b8d0f056a2b2c5ad87cf138617e45b38ab116a6084c5a48b6115f227fc0f093f716b64a443fc8a95058e030458f82d116ce1cf43438a75146a235c134917d23e626744d1846f08ce0c044a38837213a275a163c3071e060b1c0bf42d9860e05fa163c30713ee020c19942b593521c5c5ad8d0f13860c3c16c80130c5630dc16382b485b326a438b8b5b13de2d846878b4913862d4c5588b67261a2d9c1878d0f1bfd0b4e39987370aae143a163c9c700162d6c56582c70e2212140c18c4c858f002c31a8012856b235c75042a78cea400a152c083065d0a5e6bc8b2e84f3035c85d42758b0e2c9a125c0e1027509263c28732848b07540ff8c830b720cbc23f848e83ab0cc40ea8334823b124c21e8589023a133a11cc6450c8e210a118c30b1e1d07563f091e5091d073e3f0848f035711fc36441a380d61dac8dd41959f5217a408682490b9904de3218eae82630bcc672412b986e2b0a07dcd0326f20852009cb6715f22d240098b6081170044045863300c1022e7b6808b017316442f19052811700441bf85e31eda022c2c88011016a1b8425980b90fc9022e2c880110bc63db43fc83510c661c8c03086e1096601a624787e480c316442f192030ba6196476493b7091616e200ac01516c100462f18cff002100e65b38b4916a6052c343917c802b2d9c57c8b49280a2ac2008c0150bc616740088c490072545c78a86350bc643ac2ce8e8700162be45a48b0d15962ac40f78b1f14d6232c0308f99129a22e486e8a0707262b8c3598625094a51049d084b30a66173422d86550a25018600582f514ea27b451a8af90e761d0439f84a5057a42ac1ca8dd10c4a1a2c34492df167900e662480111d0e005400580390e0e2b2c17a8b6715f22d245868b5307561cf45c08687133a28dc4a38a6b018e1aac22e80628073002c0088b67002a2be45a48acb0027226c55840118bc61fd437c85e329fa012c2ce8e87002232b42e88f7b0ba64c1432a8a3f0972085433986f9001604ec0c38165002618d492193f704c2506c49183e126b23642008c00b1596002c74380150bc653f437c80f70022257408c8b6715f22d4c51a8a75161a2ac473483ab1a3e0b4445e88c1117e0fb41f58caf178623745fe8cf7083a213c0b78dca8023002c2f193f70c6a06545ad400b8016004471c87f50ff21c4401c80610b3a3174098803a80c301a400880390016301c0308e39002a33c43fc83590fea1c4c3888075166a2c145548b4b15e22b0c24d82130116076c4ae877b16b21b74061c98912a1022e10982f5160a126c57889dd14ca289415e942f072a4fcc31488bd11821a343478caf11922f0c4788f1906da516c67b82a5029e0a9a034cb2700c3004401c800b0ff20d643fa8711180e38e435d86bf10ce1a543fd933d00d100ee32b85cd08aa497a01cc039007625e400580110ff2301c71c8811102a47642118c148077002c0088039196225e43fa87130e22301c32b865b21f62d2c5828aa9151a3f5c4a78ac28073004400587f50e22301c71c80390d761afc433869520424cf46818e408073004400587f50e22301c71c80390cae00ec1ba90c9039d00ee005925c8073002c00887f50e261c446038b4b160a2aa45938af10c3a2a32010c77f1d6d00460058039004200ec6588cf1002204543d187a11a06390440a40118076002c3fc83510fea33c4658802100c200e400880750e461e543c987c31a06085434181a305c604ac0d5403b804200e4005803b0f1a1e8c3d082c500d3340c10a808b199d00ee01c800b0fea00ec40a82c100d21e4c3e18c7b042901a600587f90fea008401c95170e460d5c720808b1d8d00ee01080391a061e54a8b80610cba002c3fc87f50e46092c1ab879f1c9e) (q (ReplayFast.packedGroup 6 0x240c615886b025228e40758a5108da108216dc7eb131a225c027805100de01c4039804d06b653643f38227012e024c82182331f4e08240f084110fde263447f844314d21ca4223833307260b6a223c48f094e472453a44438d32024c04c87850e023fb437a42db812e02642218a4907a20b6c53844438fd6325c79c443b88ee16e2211c699084510467d3835b044e410c027805100de01c4039804d08225362211c4b30dea173441985d28823031c04980950fde261c4c78ca9185632840948a3901d6294420886a90b61108671085ac8823025c04c8bb7149a1c041228a6886b71be437d8a4d0dee29a45368699012e024c04c87ef131a36e444b88ff1f4e134c0f0845d19a21b2213ccc0509a1081e7d7811385fa2dca060c7b7262e4cc2055c695015502f63108113169200445b28279040e030457189ed14ea2c7c3f48987130a31ac5c48801100a02f43a3874907260e946b58113169227b451a936f05ca0d5c629842f15620f8c17e8f250d46082c7b84357838a19fc1a8c7890fa109e60898b4900222d9412bce0716c1088e8a98ae281830304103c73b0ffe04260088c9a81834dbc1de82068117201440083af0e8e212a008c08b10160042045c0c100223a3c06080110e26271454a808b0fea178c597810102122d9c58f8b0d06a20d5c5658af905ea0eac6c0410980221c4c3b940c181162c7c008814b01821c1c084835106b61fd41ab8acb152a178c57c82f5165e42cc1d5839516ce3b5c571410980220424060cb4901162d4c060868711ae088c59785e308422d845ad87f901162c7c586801106a20d6c5658a9504f222dc39e8b668447022c06088d716922d4c3438b0d02962c7c008849b0446357438c8e67152a01245658411190230cc48981e117ce39ec12b422396a62c340458b1f0182235c5a48b6116b6108c5b38c370f9e545c5718acb152a035c11144238e7a47e2045c621084617bc58680110ff21fd41a887130e0e2b2c5a4808b16a61a1c59788d109361042211c5ef08435484008441180220d6c4838a9488071b4c6be43e18eca490a1edcc6b1c310f269f285d6878b441402d8edc8743195c74883a0876f1e5c11f43a38f3a08521d0d1df21f608521c3cb190e7a2c4a1becd8d1a050dd63438b2286d71e544444361945a27945bd435d8f0e08fe11f881286b31a549a543398e1e45aa194c73504ba37bc1b642c784fe4aec163431d89b61ea2181c2751255092634c824885e329b416ec00b14e90b6e39e824485b31d3ca6e42d3931a23fc7e442c78d4a418214bc43b1f3d09a616f81cd220a10c402d92c284bf01ac0338640836b10f430290030a2e23dc29f847311d2128a089c075022618945b3411380ea1c8403a82470226097c0608b5b036a18b212fc07516ca1fac9b7898703f631ac5b793c4822701d40088b650fd64dbc4c38c6b16de2d6c9e281e103fe0a441038112848f01d41348af90c4a097c5b28247159601d44188b6684bf1a4c03a825f002109a613482478d2601d49b781ff048d09be4da821484d301d413480112672261c635807526de18945b380bd077a2d6c931820684d301d4349825fa6de2d6c0dac1fb0369091e98c93c4848b1fa460c87be836b498c9e241838d1605a6181885a8277221c0fa412597fe24ec00692070e2a34f208ac82b108e21cc41184392271044e2b58ae2818703842dc40bda7f22b8a05cca8f15e6332459440a38ae6120c27940618d2a3b6c3ab89f50d822f8c39b40398d2a3b6c3ab8d750d823e4c2418479011a3ad4169401381d60912008cab104d22c340088b6101de2d9c009863d0bde2d4c0518117152a00e43058f6d1c721fe457c8b490d0e18cc03084910172380c314832912a20af412380b5837e383a051c269161a2ac40088b61002618f45a980ef16ce2b2c606870b169207bc0518b2f0936044c7018af912a232bc8d940a395622b2c0088b61002630343858b4903de18f45a985ef04d22c340518a95016a00f422e8213076d028e009859100222d8431e8b53181a1c2c5a48687156207bc1348b0d0bde03bc5b38f4515f20eac7708c27112625444ba80158986380a009c01116c2004c65a80151596030446b801116c22d4c0098269156238e45a4814b03de1a1c6ea8c12802b2c7c0088b6101de2d9c06088d716a6004c1348b0d156229d44f68a35002a377c6558e39152a2be45a4814b007a1a1c6aa84ed0be61d1c804401580222d8458f80c111ae09a45868ab116a62cbc01c849b152a33f4385814b1bb6380a009c269161a2ac42f185fd152a004c01c8b5280272ac41348b0d0bfa2a5401e85e31f5e2cbc58f801116c21bfc08a8acb0cee035c3498f6108ba0404092401184d22c340098b49002a17bc6038b5300222cbc24d87ad16b6060c3098b670d2a2ac453a89ed146a084c01c8a95022e2b2c17a862111a202f4346868f02262be49fb8d1f07da0fac0618cf70dba2de43bd881f0e621ccc051826508962e82089c113161900e659780390fae1f6c4a241138bde3d146588a95129e2b2a008c013169200542f78c0716a61eb45ad861316ce09a455880110b2204ec1098cab159602d417a847f08d6285c07b82bd06860e8446788bc802b004c5a481130bc6301c0608b3d16b6060c5a98269161a2c7c00a8a95156200f43098b670d2a084c09d8cab1596) (ReplayFast.packedGroup 6 0xba416981290e061bf453494d90fd626345328db91e760cea094c7ed131a23fc014827914aa04a451c85e5021612440b082d324f60b8c52680930132133422e80c285a700a41718a4d00c228f4049809906b504a601482e3149a018451e8093012a0264094827905a62952174c27914aa29241748a3906a60b4e3f88093012a263c650812701ee0b4a1a9c2e3149a29241748a390052018451e8093012a0264094ca510fd60d4c4c6898f14ba23fc65083470252124406b84cb25d22902174c02904f20b8c5268061147a024c04c82e906b729441a987ed14ba263438e834685d329542f2927b05d20f9453a8a450cae081497042e980c228f404b80950836237445f82d301ee35dc1a08a4105e60b72169cc5f14e909662b88214805301bc038804f00e601340288f6b05a629a41748a7501f6291401483e307ca0964524402985a629a453a87f1132220dca3e8a4904b23c14014425985c61fc44c688ff149a026404984d10922263c650827914aa018451e809510c60b9c51c80490252095412c81e1069229046d280d70726294421785d90ce60c8a174c06f00e2013c039804d00a20b4c53487f1131a23fc4c78ca104f229540308a3d0e1e5364174865714e90b4e3f88991106e26346dc827914aa025c04a90450ef629d45328657074220647178a4884f30b8c526807300e201bc028804d009e16ec13c8f6b180a526213cc2e3149a024c04c827905a61f7c0308a3d09221bd4378877b0e06165c53442d385c629342dd8061147a024c039807100de01440268099009e0d6ca6c82d30fda26344c788ff19423f2492084d1082a11742488a390be2102c3818a690b2e1dec37a869914c9102e378869b01850d6e1718a4d012602643f6898d11fe13440308a3d0922126c1a38a6085d329541718a4d0126025404c835309a22944248832324f6177c17485d6865324c463b42e3865229a4171877b0b2d0b8e0308a3d05c62984384807300e201bc028804d009e0d6c3764329809e01cc0288071009a01bc0308a3d05c62984384851929b90b8e1948a751492110c1718a7100e601c40378051009a013c22342e3993e0b8a07dc40b1cc61e4c07d42e3812e025420d8f1b07c629141718a74888729245348097013210843f583e5131a291453a8db90f7a0dc63bd81da8653025c04c8329148a0dc453487eb131a36e43de877b1bf629d21b8c7ed065229144c78ca100c228f41b88a39082a29542f0925d14e90dc617384428653018451e832914e20dc4534871b0fda018451e82e700e601c40378051009a013c4c38ca907b629041a48c2304a653640f08be10e761d748b5878714e90dc60308a3d012e02643f58987131a0f6c6dc8a410f7e1cec39e8a6514ba1c541b8432988aa0e4c61f83d500c228f4292832914d21c6c1738ca70ae90ca617e809701321fac4c3898d119236e43df90450e761dec53a832914c911560308a3d012e026453a880d0e761fb44c68db908aa1efc53444558e360b9c34f856f005210ba225c71503fa0cb43f08d13091d06b60228355039a30948b981ad24860b849644447925a5372221c355239910863f68c9728f905660ac806c882b024c04a8eb288230d54833435b8d3253721a9c093013211b460887ee869b1c3c66242d394a229343f4846d05a50b768d181f92485018616e8a6d0fd2263444b806085d303dc881423381ae349208bc3ab1e7101860378071009e01cc026805100c251c47b5406180e601c40378051009a013ca6e81170d320b74536806114ba08cc534874f1efe07841744233812e026417487eb03c226343618db919a1018616e8a6d00c229c404b80990fd626346dc823320b629a2119c09705ba29b404981170fd6263444b823304121462124c74f04910ba63f58c0f1f4d01861748a5d0d32045c0308d351ce900e676d86111a6a1d5c3608d75007239dc2914061844e045c1748a5d11de0182174c7cf022e27bc52482e914d21a8434c8227012e02645209043112622546578971140e1efc8228a450e761dec92886eb0e622e7c3bb42e9822e089c34c87850ea21ccc39887cd0f963434157852105d230fc77142db850e39d208bc2db14da1c1452686ff14d2013c028806f00e201cc026835b29b2089c08b8a412086224c44c8895195e24044b88fc908da29441a68a711e7629245038c371489045e16d8a6d0e0a293437f8a69009e0144037807100e601341ad94d9012e024c04c8117041208cc44c8895120225c47e4846d14a2247419dd05b14e1045e16d8a6d0e0a293437f8a690d32024c04c811711322254480897109a2124437a877b2089045e16d8a6d009e0144037807100e601341ad94d9044e025c04982331f4e045c38286ff14d20cec47e8971069a1acc538434d812e026482d433b949a024c04c84d10922472400841178e0a293437f8a690726045c3f18307064a291419d8fc908ba11b452885ef0b710cee1c988fb120631ac41b833b14920f447468a708677025c04a83e50829045e38281e10dfe29a404b8093012a045c198834d06a6292451c8411120621ac41b812706761052208ca4d0d32025c04980991f921344236849114a21bd448e877b12da29c208bca4d0d32025c04980950132031c2088fc909a211b4354849114a21bd408b877b14721ee460b81288823031c049809511f6))) (q (q (ReplayFast.packedGroup 6 0x55e1a5805b012e055a12fcc351685025e2f4809682af016c12f929b05b207348a880250696055a12fc05b05b207342b98bf316ce01ac012834b18de0e4c690402d93f600b20d3c1a70ba509662f484ad133653142e940b187a23484169836680b70b6402d80b0836b083c10d8aa6822301d41a583bb060e318c1fc81111d9a07040b280df065d01c6157828280b700a4005807500b63a14012834b097e07342fd82e302221fb412c8987130a0e4c94d8c6b124e33cc2b9807124320bf4321892b100a2cec5578b2d13d22c74231860900ba05440da425980ea055a088c3bb1e2d016e075834b0bea096468e82e9253612042dc805b0fbe0cc4a0c85251aea0e4c08887ec835f17d417440bd8052322c17840b185b2097c03581cd004a0d2c25f8633016234843f683bb017902c61a580b105b2097c2b982b104d2149429985fb039a14bc341806b035e1f2c2748c150ab219b409e83530f0a1b1491f43539c2a129c06f41af85620d2c13482d904be15cc31981cd0bf61a0c292853300d6009438683530d7a031c09e81af1b1207221a9d2a10f121f140d8843085630d2c13482d904be15cc0e685fb0d0614cc0358025077610b41fb82150aba1f2c386820319c1097e2fd929b05d202c41a584bf06a615e4158825f060e4a721a9c34b0fda02f49fe8b6706772d84192ce07169102f64c38b2f005231ac4f68b67163e2d845718805230a01748138e0705fa0e9414b949e816302f405889ef16cd02f605e8b5a84d315e413442f1a24e49c2174c25926490b661e880250696073416c42e3839a0df4941413f839a123c1a582e3047e04f460a8325027d0b6695682d8834b123c3f185f503490b8e84490fb1b110b6640682d388660a3c69042b18bf6073490c8269085a025c681937b036219b212cc48f0fc60696075843a82af097c690413fa1f610cc684842c81c71cec27a8734812f15e490c8269109900c67648d4b066500be0d28682805b53e410a402b891e038a005c00b006200aa005c00b145a315409f8a21005e00b41a182f317522892018c00b145a49ec2be8096805728d4508800b145a04fc510802f005600b403a8a190b0200c44fe81571402096450687ef1806261c4c281e1185631ac5c485a90b560d0c22e846d018e0bcc17e8a1d140a1a4c3648d1906661cec4cc8a3084b3096450a813f144212b401882b1143a1a4c37d8d64856328440058a2d006227f40ab8a0100ea28642c0802f005600b43f58987130a300c6158b8903c216a42d583430d52031c17e8a051a3237dc51841579306002c62a8a2c8063002c516803102ae280213cc59d16fd042e38484ad0bd2042a018c259142a04fc51080310e124bac5124031942201d450c8581005600c450682791859096612c8a1084f304fc510845d08da2e5450e42598b76002c8fe8a2c847b15e438690b4826707f41a482e70e1e096c129821f260e112c9f780490266215a10fc3490e1e07f4173825b25360f3c3b18bdb0d961a5c977848301be012209fc02f005a00c409f898d130a2f0c5c483430fb21b6a0e1c5db2025055e3f589851712260a09fc00b1fa1045e7e581fb1ced002e0058a3481df002c00840c381d6382c16e8045069e070c2478d89027d02663ef86970185025e3f78dbf2071025637d8693095a32e427485510b3a12da049c2ff285901ce3808d33056631c2038c80515c101be5918d7d15110186132815d02ae140c03640518ea22034028852b187d01460778b6507a630fc1e087510f0e4e0429292a0809f1b1c2248bd8809b1ba4970401980520064015884480530bc4027805100de01c4039804d29ba013c028806f00e201cc026809329b21fac4c28b89005208240308f6b18161dec04a8a451e4a37bc53a4095805201849f78097149202545348117013229c208bc3c11dc50266702804f00a201bc0388073009a024ca6c8029041201847b58c0b0ef652c404a8a6919be3ee47154097809e0144037807100e6013404994d9005208240308f6b18161deca58809514d21fac4c88837130a2e247358f39084229141c983e30712337c18387511482045c5384061812a29a43f58985171200a4104806104f22922030c029041201845228f251f2229d2030c061147a1c0c173823d0f0a1a64014821f097601b40e587d3191e096204ac7eb132220dc4c28b890b2e1dec53a80290412025c04a881307c6106c7928a4907f22912049c029056229a404c809314ca1a543f5898d1b7241143bd94b10e65024e0498061147a1a4c04c87eb131a23fc37e91751f91024e0308a3d0d2602645e38a41012602547ed8a5105a628e43f680d719490b4e0308a3d0d2602645e38a4105ea00a410487ed130a26445c48837068603dc6128a491cd6045c52284a514e106562ce84ad0329026639d82b114d2025c04c8244856301cc038806f00a2013402782d905a629240308a3d0e1e00a41048097012a29d415883e30836237445f8e6b01f62912158c2b111110b4e0308a3d0e1e00a41738a7505a632248b591cb07fa0daa169c2d307c22942169c7ed00c228f438782d314920b9c662898718d630ac8ca8d4714e227ac40280c707263924a458a4101ae28e2169c985171200a410482799cd6291407d8a748253176c24285cb1de900a60308a3d012e01cc038806f00a2013404c804f0052) (ReplayFast.packedGroup 6 0x1f9e0fe871714b51f7e08284548fbb0fb41fe47d58d321e5c3e4ceaf1cfa099c68147c781de381c59c47c59a760bfc19f47c39a7608721dac173076915ee38a86950af511ee1f2839508f6264441b841905ee261c657831902de252c6b788c906da31449ae47c18d1e1052123c0ef1672310c0778b39048e20c455e424798fe2b540778b390fda261c61587c1060e15f440087470cb6091a3e0cddd0b511eee02e87ed0a3e465c4c347b9819616b23d4c98519e626346dc8fbf231239cc850433181de2ce40fe8331018e356a3d3c0750f4b0e6c0778c6f16711e5651382010efa171235ec07501de2ce43d689d10d7a2bac2738b110f270c1c34a817e8d7b0fe474e83bb0ca2099c03883a397f6290c1d144a392f22cd221bcb5300ea2cca123cb3100ea2d22003c107068206746e14005848e2b2c3c58b1f152a035c0088b6505ea27b437d86cd097e2cf446b87930d7a33cc3ca8b2f020246dc07f871113c6171c11c83fd11ea128c0028007188a10da3cac6fb0f162c7c17a80d70f261a4c7f784ad0de2082415f834301ee2134989479397121af218ec31d10211e2e2e592d68e330d2438c4777891e05fa050cc6b124e028204cc5f50131038e3ee887510ba2334473899d06da1814403825d01c51dce4fd8e63042a1ba49bc476f954601d4558476d925e26744b2476b84360fac19f4763932220dc4c28b8907da058c20c475f8b3a33923aec7b10042064620b819108391d2e58880d7174d1cb68208ca28e47084c71a47218376107238ec7452332200a38cc1fd121a45843638531091e392423c837e8e2f17f497747138f3e1ba2388c2f520f913ce38684850bda15e492184f303f6011a385c9af1db51c1e1aa8ede8e0b435c55446ff85ce522a37cc05f03ce52aa288c1fb1f950e0e1c185108dcf08542b8865526cd1b8e3a18b548dc307bc2a54091818e024236fc01f003616ba365c00709f644e2362cab701ae2a02053c0a702d6054a35fc0d7089d112e2258b9509064a6a35ec913115e3d6235dc415114105760ae838a8d7311bc6d546b7879e2442355c56700b2244215bc2b704411a962488cc08d4712c4976467f8d2e166c4a4467b8ec620d22b7c0d101b215ba33bc43b10fd19d64c389850ce22e2426b466f84021fba336d22b0f5e358a332c34b1c7512be2578e888133121404c8c2e844b0894a58878b0e6519860f78c3c88f703bc7a840b181de2ce4598866115d602c459d8c411622073459b80ef16721cf41a58ca9185631ac401839308f60cd40638bb700b62bfa058c34b039a02c2330cb37154603bc59c87eb132220dc330866307260f1c7aa83e515a9198e3598b348cc303bc59c8b370fd6261c6358b3129522cea15ac7d10ae215dc15a82148cb7339459a4651860e28ca31fc8bb1bd517063ed8be719e617022a6cfe9090e027a0c0c12707a605bc0c044ef890a13bc279854d0d8a42fc91941178e2a18fc08b41298e2a04a408bcc79022d0c9e34a83268c7b0d3c97140138b96004a316c69b1de518ae2598f4e8c5303ac1a781fd03a918766648afc8c2b3b0429946138d924074365461181da19aca39806c8c1707f438a8fca8c031a546ba86c88bff1c347e545fd8d2e037a0f5c1eb076236922fcc1bf100117de5b28b4918162d4a2f9c77f1e9117be4088e9f0f3e1e7474b45eb8506216a2f1d4c50ba1174e7548455198117163ec8985171208042318ec107c11706a7085c68b6b10541f0441388262cca2cbcc39164916265da82f08b072eb458a437586ea2c922bacbe717122faa2b7c40b06b515b61e9835a818304045254093a2b21de2005c00b012500a600580290181022e014808a86c300a41b042c780520b1a2b5c029201904560058029022908e600580290471113e0058029089d0086005802900411196014800b08c9157600580290f4d0c260058029061108a60148228886f002c21b455980521f222abc02914a5153e0148b98808700a402145438052002c7c44541801600a42a74201801600a4100432b8052002c19545338052002c62d452d801600a48724033801600a4019452b80523baa290c0292791146600580292411145e005802924c9141e0058029232513b6014800b1fe113ae005922c89cf00a4005861489b700a443444d78052499a26ac00b1965134e01487c6899700a496c4081801600a404044c380164362260c029001652f225ec029001652da1dac029076912e6014800b24710b5600582d4896f002c6d944a58052002c984449f801600a47a3449980164132249c00b00524a62246c02924e10ee601483b88917002c7b744818052455a23ac00b0052276a235c00b1985118e005849e88af00a48404455805242f2223c00b1f69110e0058f708877002c414400980160022218c00b103d108600580291ebd105600588228817002c40e43fd801600a45bc43e1801600a442143d38052002c42743cf801600a4416407b801600a403d43c1805220aa1bec02910950166014805886d700a44234367805220821adc0291ad50d4e0148f6485e3002c40d42e9801600a467442e380522f2216cc02916f90b4e2fd8e94855f0abc5a742b18052002c24d87c0855f2b7c57a91c315590a0e17e8ade84d31c2434c84d482af1024396405b8696016c04b81cd0bd200940ab864d0c463a6494d847b0659)) (q (ReplayFast.packedGroup 6 0x3fd232dc5a90b560354296452f81de2d5a23dd2dd0a5e11ec8d192e522c6496231fc0ef0fd62bd2277c5f509dd18e603a80728bdf12642ab45d390ba18340eb85c3888a10520d3c26507120e343f0830b274a2e5c22881a68b6f1d9c0474555a2c6199a27fc91f00d90af615e8ade802300445b244b7800e0ff2251cfa10a6502a60548fba89431f5c3538c4688f703ac9aa41ab8d2e06aa209c6d30b8d102617d8414879305bc18c42c38d323b64204426d8db21b7434684a0848f01ec49c417987760c1c199832f0692080a058c69d0e5e15542a983c90d9d00b601690310dd100b686d802c80e702c455e84a315d611ec0398ad4816301cc0778b3909462bac0588aa304da1fac4c8883715aa1e9450184ff167501ce59a82c300e617bc59e40b1882610ac20980b10e7623e2058cb3102f22b541238b330d0e089c18780ef1672128c57580b107ca1fb417e8d9d130e26144c88ca9171220dc3e281e7096e24aa0bcc4130a0e05e459a851584ca39d2283c1f91ce9104e1368b3b082607f40778b3909462bac0588b3b0fd6261c6358c2b0a0e1cec63f8b3515aa1a5418386c908ba16c49f38c6e8a0f03bc59c84a315d62cec3f5898718d6463c59a869515aa34ac16143478ac61df43da42ef836e03f40914247858603bc59c84a315d609b405885a500e6274413c8aff0fd2261c4c68c6b1b720d1c59d82470a0e2cc43498b950dfa2f1c29884890e763bfc177877b03161edc3da809b0ac60202283c7c704d90d1e3e78b3486634b9c2e642c381de2ce43f482c3068e2a8a161c0ef1672128c575826d0fd2264441b82c306622cec7aa84ff8726198a1ebc6ad1ac6079c3554347930e30ac0588b211b3e031c1988b3b068e2af473a8639130a2e242518aeb07ae07e498d8ef71b2a2b521ebce751b3e0f5c063863c88a739d402e845d1cfd0d1e2518aeb01de2ce405882c304da2c843f689871856264441b9129130a2e246578ca906622cec23d8ad51aee29dc17a810512960d1c28a83cb08a652ec43c894109fd114e0778b3909462bac13687ed132220dc9dc845289ff2744598873f08c9114e05880ef1672128c575826d16421fb44c38c2b068e44ac4c28b89058635dc0828fc5132220dc8948ca906622cec71684ff16621cfc25e87a90a6642821a3c0b101de2ce42518aeb04da2c843f68987195e264441b82c305ea252c4c28b891aee041453b8fc5185644a4679898d17860cc459d8e2d00e627441b388790376106c9dc80811f7e2cf427f8b31166a174c52b8b3286630b0c0778b3901622c8471684a315d609b42d289d10fda261c4c2899118562e2441b9129243e0cc455e8d770f761d2c96587f529750cc60778b39016209b42518aeb16421fb490a8ad5167a264441b898519e6263444b898718561f1c59882c31c5a0c1c1988aa305a23d546cf8393166a031c19981e1045e0824109820f16662ea48e4879708a612448ad85c70abe14d40cd8506866303bc59c80b104da27442518aeb16421fb490a8ad5060e26145c487c716620b0c7168331069e3bdc1a29135041212442738347166515860cc819d1f1d0b0e1f182c289734dfc623426d966e12e41368abc8973128c5758b3708f62b5425c914f167512e62518aeb01de20c459c40b189462bac0778b3901622af425c8831167512e631a8b10816302c45988b1104da2cdc31a84b881632c441368b37167a10ac59d80b115aa0c1c2b08b330b6e49ec32d45b796761af459a456196222cf42158b3b01622b5418385118b963c3a136c0ef16721fb459e826d130e31ac9568b3b094631fc57544b98f8e2cea209c7c716610d3638a8510858701cc40a8b3c856701fc3f6426d81f62b5203fc991106e26145c4898711920f9403f422b84ce1a5473e40b189461e9c5754073967a01cc1a6881280ff0bf41cd8e6b1e360db410482c280e72cf40778b3909462bac0398b370ffa190c4e8865707fe2c8456a82fd00fe2a8c1158b310f8e1fac0588b3b130e261457f8cf3202209b459982b30b86124487f93b4856718d4742426d8fd626145c4898d178637843be84b88457128c57584ff0f4e2cea058c0ef1672128c5758ad508f62af459087c70fd62cec4c28b8919922a1c136863f166901fe0778b3909462bac23d8abd044e1e9459d84ff0fd626145c48cc9150e18d405840738ffa0f8c0778b39167a0ffc56a82fd00fe2bfc2bc8a6700e62a8c62b8b3280ff03bc59c834d0ffa2cf432b8b210b6e2cc41ff8ad505fa128c57582b305320f8c32189d1097e1fbc4c3898d130a32a447f8bc3171233cc7358cc91b2a404408381050456158455187031666104c6f0849b09ae086426a853d00fd15862518aeb01de2ce456a8985171236540828107199239ac4c38caf13a2082c503840b157a21dc9568b3b073651ac0dd9112845740443e687d30e7615843e2840b082a20ec1f084970b8613443eb803f04561ab22dbcf8d16690d361a68b3c89ff128c575842b12ba2af423d8ad4869b340c3cf8b3482b30b9c1a6406184ce0994030821509fe16dc0ac45a187ea16823fecd0316790fee2b88577042a4a6ca7c83fb05be4f8a251c4a316791fee0b181bc8ff325fc87d823f0f420852225c34908950a4e4f78bf1052634fa3fac3c110f906be0e685f10c6637e494d8c53035e012a3f9c2e72209) (ReplayFast.packedGroup 6 0x195c93d88258bb2173450b84510c06490a411c98519e626345e189b9275208041958a97156e17b42bd48218f421ec4564871f1c262ad23d8cac515822b0c4a0839312ba2acc3d08ab51eb639d41488f35024a2a5a2f3c77b15861a542f387571cea3ff45ff45e78e3e1fac4c38c6b0bce2b14560877f0efa1dec321881907c6264441b8c9915921e8455a89b9008620041fe87b128e9179e3bd85e71cb22aea050c5810141179e2f3871f104217ec2f687e914f62ebc55c48218bce2b0c3bd871f10461a5438f873310422ae43f489871856209422e8daa904b1b04364871513e9208634a84850af6287a2f3cac30ef61c7c5608639156e179c41288210d2a1cc451f865701a5209656188230e3d179e5608ac30ef61c7c2f388238e7637dc00745e7956e1c7c31c85e71043397455d45e78d2a1ccc39886570bb2206429194d50702179a252c4a518ad207e4c2868d19e62f9c19548158b02161c55c8c5f15751f7e03a8ac28f4325e45614653820e17120c2c58121c2201209ec3550866061409e451d8f6e14743de42298fae08a2029c05500a5000617c8000815f1f6c05745c18fb21702184c49b061115be3d0856e8c9b351497646418caa2052301c0672a31144e301864082cb180c0b2450f8c06144a079c6030a1d01ce07980728c6318c4039461b8c3601ca0adc15b00e5057e0af80728c5f18bc03946278ca601ca312c64d00e5188e31380728c431894039459f8c4601ca2ccc62100e5142e28580728a1b143403945058a0a01ca2c9c59f00e5153e2cc80728573164c03942298fb20ae208ac01b0229014e0298228800300042a746a38bd25322071c0e30e5d16263ec858884bf097c3a541ad8bea06b2232d10708c9096608387de8217042c12c459b9c4e149a159c2b30f4915be04686a289d3006c2b740c38bf6030a211c59b08450b4e16984e88a8700742a1452d803e14b2290c01d0a4119a60358d06847f19a411f41af869606ba257c69d095d068634981a080731a5401c481d8d364b1a0abc69902ad0b1e00e82c69037164496948158b2229ba074c5f101d1204e34c88aa838716440e147e7869e1f9a407c78d235102ae3ad80aa828f01d40a3480b8d262f1a404cd050f49201e67187a48ffb11e483c461f8c3e01ca0ecc1d9104d1fd6a628b9a8bef1a6437540ef81de17da309c0ef0c2517ae07785ea8f8f03bc9e0428381de0a0a1b0c0ef06c1051e0778146861b03bc186437781de0dda3e2c0ef27991eee0778de68f6b03bc7a5436381de0d8a3d3c0ef15591e9607789e48f0f03bc57a435f81de0d7a3a5c0ef16b91cbe0778b628e5303bc584472781de2caa392c0ef16351c7e0778ac68c9f03bc548463f81de1c9a293c0ef169d145e077871e881f03bc5a2438381de1ca21acc0ef0e490c7e185838a8567007c4e4805d139902be302860d032e02ba157c45505b20fac1a2407f893a01fc9d442718b96020c9d785b8847f12a42f485cc836303bc5b18ae1168e3d34557411387061baa071cb5104e22d1a03fc40f0f0101d6077823f0f0e01d40398e5906ba24b407180fb18e206c403f8af5159a2bb43a58ae880ff1e1c11f8e5906ba24b407180fb18e206c45fd807500e601fc5708b2d168e0f942c3868706b2470c2bc8a67155d01fe03f80ef0f0e08fc72c835d125a038c07d8c7103622fec03a807316562b7c5a2858707ca1a1c1ac8b91055d01fe3c3823f1cb20d7449680e301f631c40d88bfb053201d403987ad0fda261c4c6807f195231ac5e189bd15a62b5c2c38687022615e45338a990426375c7f08c1d0a8e1e040458968836303bc5fd8b4f16a22bbc1598ad881c703ec18f835d0f0e40840d88aef01de01d4039831f0f0e39641ae902103622c942c38ad905fa2d3c11f8b3f16a227641cd80e3042a062c3f68e8b130e2614a3587490e8e2e24679892b05731a24345851681c71e1c07186431021038e18f878706ba40840d88ad916a20e6c03a80731cb22c942c382fd07c60ae434280e2857303bc18f8b4f16a24a1499e41b180ea1a6452b81b11a0632dc15c91c90c9e1144293431f81de0f8c1ae87871cb208fc03a80730d9a0c7c395892d06b215e431f828316562bd456f8b450b0e1a1c49582af117a33243978a908c7f1e1c11f835d07c60c7c395892d06b215e472c807500e618fc4de8ae115a62b3456b85870d0e1fb4a358987131a2614635892b17860bfc1808801219a1cec3a3835b0f96102c38d849d15325384391463f8f0e0d744968e5925b61e1c11f835d07c60c7c395892d06b2396403a80730b0e0bf43d28aed0d0e24ac4c3863e8f4b0bf42bc86cd1c262d1c34391c322ee2abc549872f8e3601142fd916e86b3396403a80730e5e1e941ac8ad28f4b4b6c1acc58706b2044a3a5c2fd0d0e4492397c0ef13ca0a0c5958b0915ea2b7c5b18b450b0e126c1cd86871256216c42e80e312a2250c4cb88cb0c8a191c2078d93100e0dbc1e9874902920d6a1acc6cd0fb20dd434389d50fd2261433a8cf317ed044e1ac85dd02262b3a1accc0116e50c7e3c390b8847f1e1c11f86950f0e1d3c398835900ea4bf42b88f93063e3e3410a840129cd14265de8267042a167437485090aa653142eb43598e9e0d620aec30b02b91af639980610e611a9e0cc82e88ccf340c75743cf8f020f3c4b5466381de))))) (q (q (q (ReplayFast.packedGroup 6 0x21b40a9860690871a6431a8b1f02ce2e1c6cf83c901b22b2a155c011165e2c7c3f48991106e261467989871f5e3efc15545618ac2210c20d42ab99e62e246158ca913da0aac5a986870efe21a6679801113da49b42c282ff0b8211542de862085570d943ff86cd0c4216f4423853305960fac1558ec1082e05c487187d90772219613e891490971474425484987fa0f4c1b3855708de478a3f1c51f1b5516b62a78b7e872313047e942bb8e7e1d042d687db1abd090e34484e8811f12b42f082790e12196442681610486348c18593e50576023c1c845158c864012211c90b109106760ce801087930c1c1e3851501250b8e17186dc86631f8c19842a98d3234aa0cec635163e21941548b5b10d21a543ab8b61161a1fa44c688971b72117400686c10792078434a845d0d822be437e8ab105a233bc1178235152a082426385e5084606743d1c48f1475114e37e8274855318d458f8faf055211742d942a996c22d6c43482a90d2a1d5c36083c98c7e530473a42a98c6a2c7c1e48faf0c4216cc5978635163e2c343f4898519e615843668757131a225c6dc8af908ba00343d181e115621fcc168822f046a0aa426385330f790f265978635163e1fa44c8883715f20f246c78ae30dfa2ac4800845315950f2631a8faf163e2c343f4898d112e36e44c38c2b0b661a543ab8635163e2be422e800d0f46078455882d1046a131c1e4819c8cdb1a1c6f0849b0cd921be17e8ec1000e14ca435c5b3163d21665a48b1f10b22c32434c6350296219458f48678b024f3a432c5b30b021882431d2511ce921667d78df490af089c31f484f89d602043a0884b8d561ef2424c5571089211e2c08f2a908b159c04087be9087191c0c78dc2895f002c1f043c99cea130c0ff91e6873f0bdc1cf83c882271a543cb873301ca044c82786fd095d154e2a992ec8813032407c812285f30be4204483f829e4c0a41ac3e720a920ce0eb82f1001210c4168895f00421edc28e874c905f393c5b944d796522d343f08bf70ce2135a416c55301e5192e9408bc50ed5091e123864a90570bd412748298fda261c7278f368c5b1434316481b8b9a174425994c48ae715cc0af8788880b16442ec865708091fd6475917b0e6d06e620b8419036e06e23f9c7f1130a33cc5868b2f092f125c3228ebc8fc34f1c56e47dd81e61ce2358cbcd0d61044e07287970225101620285d0833b2ac44fa8d871eb902760ce809c837306e404040dd815203723c8c3eb0fb91c6e8c086388d7b12b42f087910e0215e477f8d230b3a13c43fa80468c5b11dc316454d972a10ce23f808284a71a4c37d84ad1ac909462cf882725360b943aa83570865012612882530e360122152c7e10d3a0a920e7c1fd039e153232ec6bd1709182e1dd8117136a168410a815f192515ce03983c58a1a1a7439842418e9207c4356413d8e060b9c0e687f310c645ac1e2878f0482196409e42b5982a0ad2022c639008a07342fd8ed30c1645cc0c385130cba15cc90c460b8bf607343058ed28af715ec084460b830e182a3fec7e10d3a01cc1c7460b8bd201148f0860a8c3709949d285a10c364eaa3d1c69319e91e7e133879f0e651c4e374871321ed1dd61fc8e9e8a833aa42a086dc84eb1794426859d04ea178a383c1cd0e0e168441383bd0c311c1e2858603104d1ad60af81b2822f1a643cc81168a0307342fd85008cab1cc425d85058a0a01b2070c84d0d69031607080c487ab0b9c1ea8ca6896b01d429740d38caa12d40694697820e04141b040cd8f4a0f4c1b080cd06b5140676985012786129c3fe460b8bd21402277c7a31a890f561ea8706869b0ef492142758bca058209ec2e726ce17942bb85d1027a30fc6a441178a161cc2084c11704ea04245b3852f248635a41a642758e2a12143058b690fc219ac8548774821318e4084869704ea13ba34bc78b169513be2978109049e04a417a8b27151a1fac080898516e644d45c486d282531c543c5804509dd042609481c30e2a206c34b93c31052317c08448298e760d34921469b882a243a261c9eb0c4105a60b484c288b71a6c259859d08b5209e2cf87d18c4601b233dc1890dee3dfc33d90728c630b7c15d87d08c27059405b444d8af2371a194c70f05ce07146628c8e857f250473a829100d60ca434986310c26113424442558dfe1c3c173833900921eac15f825490470cbc19981fd06c511362268e5090431a5c23f86c08c631a4c37e8ece8c5f18c43174815865e0cb407886a8901b1674a6447df8a9e3c3a3d8c1ab010518be317806c8f43059406f46a98d9e529c14245ad81ae0ea46ec89cf06b61aa422185ac82171c0408545ff901a18bc61f45e79b6a1c7a2bfcb2d0afe1cba279c8130ccd0ca637d8693065112be15b91c8886b195c3208bbd040a0852127c24f0255057605484148257057438f87a1156a1fac4c28b89130e26b40958ab32202365407b892b102a18e2095c12b02ba2afc5618075158a2b24703871e82bb1f7c0ae4099886a18dc3b88098886b13cc92187650bfd0576561882115661ec456485e70e3e1e8455a8ac5158226e431c87eb130e26346158c6b124e36e45e1807d1d52208c55c84e7100a026c8c28abb1bee0e4c1ad86570e76354c2ce84af10321d9c0ae8435081646b44f544af8e56285c3ce8b71095d208e31c88231576) (q (ReplayFast.packedGroup 6 0x24ac2be85810b462c4c3528b1484ff0cb45768b3f15ae2ed44a58d6f04fe4d72196c687065a2d3209ac7ef130e32a466e898519e62e247d784d7132220dc4c28cf31712261c464892b06ea0cb459f813517ee19d2196c68b0d121a1c5778ad9072a0f940b58e6a85e7078c00d80390c7218d472782f32202452c58b42f380720bcc74f83e31cb2195c0f1801b049e18e431a87730e5614d42ad87ef130e26344c28ca9185632bc5e18b8919ba2c5c04a82f515e22d545a08b4b11460d04940884901ee03f42ea85e515190bce0f18e4f003600e412786390c6a3ebc179914f22022dca179c7ef130e26344c28ca9185636e447f8bc319e6337458b809516aa2d045938b4b0cda16f49408bf70c0e2bc20f1c03905e64a1c0f18adb00362bc45a0824f072a440438d83911b490bce01c928701e90a2695683d90511091618383631029006e00d87cf0a5d066e34a879701ca202c39982b72392430422887a3209d006e215801a80af1a1c0cd91e30d5e1d0415d852100ae3d720cdc4670a5a102c16783970322108a040c991106e26146798b89131a2f0c47f8db9130e30ac65485810b7a1ea427580810f7e066c299866d0c0d066e1f58ec10fb20f5a00dc7cf00362d020b5c2fd106a280c1b781510ced006e57880390c7203d495683d905122b6c47c873b033616046fa87ed1ab6261c4c68985003630ac4938b551b72060c2d4884720d6119c0b58151029e127c20582cf0846091429e87b6833700e431c80f5255a0f641448adb11f21cec2c087ed1ab6261c4c68985003630ac6dc8b89030616a42338b55231250bc17e8d95015244840cd85b4851323e431c83c7060e39d414490a91d461b3c178c4010c250b6e2a483ce85574a9c06d428b8b0230ac49385ab014e41aa0c4c75717fe062434a87330e620a1c145401d803e006c00e917113710a4640389b884f7322c4e6419d85ee0e548328d6e82d311a422f816906b5063e2338415093e08e483540958b024c02029c03d204500e600880390c6a2d6c956818f0c42014c58f8b53159606745a44053a55a1d448a7869517fe025473880531ce9068e39b80f30522481a0cec68709b1063e01c8b5b0ea21e1434c8733012b0b6c35940538522197c39b920701e500e6008818f04f6014c0ce90ab16b6025401c910103462d4c62b8ab08347067402982f316b500e60ce805304f6063c5ad809500721c543f5898517121b9204ac6950eae17847f786fb095a02543cc8edb02c2055c24180f31ae9063e13d8053033a2d6c3ab8695031e0f2415593bb0b6e0bcc3ab85e1034639d431d859d034d068e34a83cb0906068a13fc15105e1047e1688057108615846d68f5d0a3a212c02f856707ce1ada02bc77f0fda26146798bf7132220dc4c688971b72261c61582d1108615841e9887712160cb402b8397108a107413f81bb046a3e5408f86d5253d0cb61ad82bb0fc62682179c7150e150aee89586aa84f70044029819d16b609ec57c87ed130e26146578b8905761bec38a86e485772b8c01c8edb1ec62b2a13dc05316b61a543ab86a1033a12fc31a87ff0c420f240c78b5315f22c7c5b08b2f15961fac17a8987131a26146158caf1b722e2467983a9000e1dac5fb83d31216256c155877b09d61f8c3a6856704f50aae34a886285530bd490886710d1e10540828412831f014c34a87570792067437d8c771db6120c23c83cb0e160c2c4fa809280a700440298af882af153c31285cc80a7014c5718b490c6a2c7c0ce8b5b05561fac4c28b89131a2f0c4c385e105fa365473580f70412055c0c78b530d0e330424885d51cca18920c7d313011e1e6c4264157833a2d6c15586350fd626145c4805315c639ac1048d9516922c7c2f0877b011e2d4c34380f715c60bf44c3892b0afa160431285d0811f12b45c640539692023c5a986870c4218d458f87eb131a2f0c5b0815701de375c7548ab1131a36e44c38ca900a61a1c2c089ed185624ac2c282f305ea196c5658a95078e141c917415796920674155863516c2023c5a98b1f0c4216ec25f87eb131a2f0c94086870b0227b44c88837130e24ac2c282f305ea0bfc565815707da0aa455882d10e46063c20d42a9878e263c65085071a320cb4063834f05de2a520abc77d0b0226346dc8987124e30ac6548021048e181c21884670c1205ac2d7408f969218d458f89ed033a2d6c15587eb131a225c6dc8987195e30ac5b084ad0d320aa40478acb156207bc7ca82090dea1dec0ab8dad13560aec54a455f895a17da155c2ab002218d45a48b61165e2c7c3f48991106e26146798b89130e30ac7d7855f00ee1ea43a0873f15c6004457c89ed215644a417e822924d9157e5a482ab0abe004431a8b61165e2c7c3f48991106e26145c4898d1b72261c615819d097e2b8c0088af913da42ac89482fd000e213e427873f09d5157e008863516c22cbc58f87e9132220dc4c28cf31712261c6158ca91f5e3efc2af4843873210740b78dba8c0f0f4c42480570845157e571801115f227b4855912905fa21bc0038ec10df22122155c63516b62be45b08b49055600445978b1f0fd226144c68bc3130e3ebc2af8b530d0e4a04434455f86ca004431a8b61163e1fa44c28cf3131a36e44c3892718562be44f6819d097e18842de88471086213c32287a913c6157c2ab81050a7e) (ReplayFast.packedGroup 6 0x119423780d10b5d09fe00e801083e30ec40f8909a8453160418c401d801a00e400e8ab916262c7458c92f90e7a2b9c114858321ae2a7c4288c6d15a108a600e8b1300722c640068b1d15724be45738b17076e2c7a00ec229003a2afc0068aed10622d1a00ec229007209fc127801d001a18e42c08b5f15ee1fac4c38ca9195e0bca114c0390672093c1148b430ff22cfc0068b470c7227542c08df718de1fac0df87430e8a0ecc4c3898507420dac5c48cf305522c8a114c03906ba0ce4127839d1c0e2d34343824f13c208a21dfc3a116b10e760068b510d0e003401883a124222cb21aec339076e00e40188e0716a90ce65a4827f95960a6c00ec7ed130e30ac6578c6b211e09fc654801d045109fe3ec87d70d161a24795827e865b12d40084039807212d401c801085830ecc06c9016848701641ad8911081615a42308495099100e601c832d163d00e601c82430c7201d4127858110510a4e03a8b4a85130acc103427580ea2d62121c2431691056e0ad8e2b0ae5090e01c8acb053627b45a9868704531fbc4c3888f0fd2261c635908f1952264c9ef835b08862dcc17d852d2936306a103c2430fd100e601c84b5002200e601c810b80ea00c412780fb00ea31041ed8ada80732c7c103803902321eb411485e5021609d43f7898705820a2414942c1801a30ac6548b4705822c2a13ac703102609d2160c00d27463e92114cb4905362b2c14887ed130e26146158c6b171233cc8478ec3165e3ebc79582f52422001c114429b801a2d9a149c6250a9e206a144c7ed0522090e2278986840f00c405ac7ed016a261a085c59d021500e601c8075162e18e407d8075049e00c454690f315b50626286845a827b18942d6403980720042028c3bf082d00e658f8b4915962d6c54a8147027a2ac2018cb59001b00e400687cf0a5e00c4956800d801a01443da8051001a353c1ec4051801a27bc103800d13de14bc0c4805115522d048a79101162e2b0c56d81ef0b021fac4c38c2b195e223c7988847073a090c18d413d97961b8209ac1e5045d01460068d47051204d400692ad00a21c9c5978abb06ba353c3fc82f51f5e20ba028c289001a18842c3805116b6453c3fc9101105e14ba028c00d145201446a7835d05820a4a09ac289027a0f4409a800d0e1e24ec3b0833914160a6a1e8c00d07a21a7c6294135801a0a241608d4f02690b0600681cd06aa35c209ec02d001904d609e8289001a28a409a852f1c9e18843f78987162e30ac2c0892b0d02130c2d4846d0d890a6e00682e714261eac89982c10aee30fc30b429395962c7c0a588671529062600685ff0ed218ba09ec63505120a4c58b828905262d0414d8289027a003451482930312188209ec00d07aa0d5409e44178b4210ba0c4c58103110a6e144852f052700343c2875112f90a2600689ef040f14bc018c00d05360f643fc8d470f9e0a2431a8e4f15b6081c00683d907a20a6c5f88e75051e290c6a382930c761f3c3fc8e9f0cae39646a091d90aa24d9c8c680310bad0f660068d4707b10f9e727870487b30a6c12783e716860bd41ec8b4d0d0e2d5414d800d1e760e847d78b7287cf18d41ec829b026a393c12786390fde261c4c68985195230ac5e18cf307ce2c5c04a8b41164e2d2c4238bf70b7a4bdc94094dc87cf261c09a800d0c723a7c1fc8b17220239921ecc29b0ff200321ebc985171226346dc87a90c2a1eda1e7c6950c36142c30143cb8e12157a1e4d0850c3d0f1e15c862c87232c942c393d881670bf42c0815101f2032c05942bf86aa140214dc00d13de2d6a143cac5169a0bd4794418989be46f4582413593de0032092c5811d5503d62c381010ddd00e66a3800c80370d9c1be879107fa221c19f820f03e9003609a801b007218e44ae89411ce206242978c41001a049407a80390c72160409a8d9907261d8400d824f195e37cc0f0813881eb00e4006807501e9068e2848732824b006c4158038801b006c01c824f026a18e431a812515ce16044ae8941159a0e4c3f782f7130e24ac6158caf212e2bc40f0800c824b0a6c09241898eae1a540c48e750f3a0a1c0d1429b807218e42c0813512820e4c4ae801b2202093c3f69063130e30ac6578095062e078414d800d801a11742d4429b803600e412787ed130e04d44a083930c7225748808adb285e0a6a092c135007225041c9895d00360afc1278635162a2c645688f351b4a2a7c0f08125162d0dd61ba87ed130a2e244c68db9130e30ac3d4861509d50dd63f184cb074e3b1215fc1350d26250415f87610cf50afe01c82c507c604d44ae801b12820e4c31c928715b644041278635057e31e40b38b17188232bca868af1053723241b7814f06da32bc3f68991106e106420b81bb053621dc44e819c85e7228c3f689871856025465482f3211a2dcc17d852d09710cb603a8b16863319c43e0892a85e71f643f68987195e30ac4239111211a1a2413fc4e909420c6a09ac0390c7218d409a87250b02103c3c387a50036093c17a827f00ea4a1c61b874b0a4e0af4325868710b621741f28395128622bc46583191c8e0db41d480d11f9e12f444e855684ff04d429741e383e20e9c6f9413583c6006c01c824f0c7218d417980750fde261c4c68985132232a465788c917862e2441b8cdd186e440409a8e9f1cb20f8c2db877b04fe))) (q (q (ReplayFast.packedGroup 6 0x2b42185c70f0e9e11c4410830a88e3172c6724461802a12d400a8010832f12ec27f4045832e1812006c00d0089116e006851288a300342bf4447801a5162071c00d01c510fe00687f6886b003429c442b801a3fda211c00d272d105e006905687cf00349b143dd801a40f21ecc00d0b350f560068d9a87a30034a0443bf801a34a21d9c00d0cc50ec6006933e86ef00341bb439d801a0f721acc00d22610c4600689e88607003439742fb801a2bda149c00d15910a3e0068a92850f003458e427f801a2d7a13ac00d16a1095e0068b0a84870034596422d801a2d1a0d6c00d155d06460068ae0802b0034000801513aa2d1c55f8b3f04862d0c3f58987131a26446358caf178620dc812822d0c720584761836b07820d9c43e81ad15da4d0c5c0875d04ae2c8c2c393a905f22dcc18b8319058e41ec16881910e41095e0068001002a2cfc5a3824316861fac4c88837157e261c635902513aa08b40b08ec306ce06b45768b8126861d744c28b89195e00742c885d918be195c2e680f70d0212441a191b3087e084c16341ad801a08b431c8015168e2afc0008b3f04862d0c3f5898707b62b5c1fc8e9f1646161c4ea8c6b204a0584761836b130a33cc5c4898d178600743408b730ce20c64231832b020a2a9458086d3035a01ba121c00d002a2d1c1168075037e09fc00a822d00ea00047278681048618e48928b22848700b4116c015169103be760821b01dd08762df8c1c802b0054127822d04861fac4c38c6b043a381c6ac8af2843b003400e8001002a093c10e87eb130a2e244c68bc304ae195c2c885d918be173407b849119820a1c29c4257801a1fac4c386870c7236a45964243845a0054127824304ae195c878827518810a1e1f18d7684eb0f6c7038adc84af31041218015045a0004127821d0c72381c5948587050e1cf449f4243802a0004127821d001a093c17a86391c52161c1df8b2c845b000400a824f043a01d4121822d037e095c3b9859484af01d4127863918821a1c6548c6b17c20c441814243802a0004127802d188201d410e86870c720bd41814241801a09d2116c00d04ea005210ec00d16a20a4c5a692f915de25e45a540158536095c14d801503df1fac4c38c6b045a2b2a00ac01d0b322b2c1ac8b5b002a0a6c00e8c4113da1a1c6548caf07b62b8c10e839d165e49ec2ec81ef161a1fb46c9898d130a23fc147824104850a3e54a82f51d7d090e34387ad06d60a3c846892b05f60be41218461092a13e442a439d873a1fba147c7db051d0e764c286870b0e374a13ec749100609f4356435980022d4a147c48b03d2379210ec34d0dfd07be946891a802b2b2c10e829b000200743f5898718d608b43f5898719522d4c55881ef19222d846098c6b22760f6c571908f19ba26345e18897081a3b0c1b388a9036240d400a8b0c84df0d6406cc7890f961f342b880d8843b0a6c0008ac3037e0f9a0d8d2430c661d5417281b106ae323c3c441b18af2274a017c5ed0e0215e410e9243052a0a3c3e9878f038a00ba000c00d03622d1c000824f04de0edc9a1839d0fda00345a383b726861e5c34c8075049e00744c3898518d60f6c5c4880315ae1cec8e98269086a26d4827866723920f8c1048681067d0e760068aed00ea2d0c5a38aa50fd631b44c3899115ae31ac41b88031eaa1cec1f18385936a199a137cb41036309bc70381b084d31c24134840109e50e0634c91c9276a08243748a468363003413787eb130e26145c4898d112e0004127801d036200c41db879715ee0eac1ce80c518be10d407b94591aed031600684910f2e1a644c28cf31712261c464824f0c722cb482785870e723af42e3825d0c8603dc75783e307622b843958381070a4d8c25885cb01890ec617b8c4e873b00343cb86390e120e742798b2d07c6161c17a8d0087571a648e493b504124cec33341b1801a1eb41278aaf27462d641db86990f2e2bdc0d88f95041247243768383094e12ac18583258e561f22137c26f00020c9400e439d8cae20e2192c24f0c721fac4c38c6b195e0f6c1928b5515ba0edc3cb8af3086a0eac5c08b2921f236a2192c07501f62b6a137c00d000209d45af4001801a00041928b6682c31d0c6fb410f82c2204c426810f0429000600085990039045e08b826e85e7176417941b1801a06c457b435d8f0a00e2000c00116c20ce60a38b5a85e71c0c0b08f7510264acc426810f821e1742000c001169109fe9a18e8a80030034565801d16ce37dc0068b670fd6261c6358001045b356457c4001801a2d9c55887eb130e2d6c34c8b610f0a1cec39884f518d644ec84789ed1d860df4456898d112e07bc2d2840d206a000410e8b0c80031fac4c38ca918d644ec8478ec3078221cc1b58927195e31b40f7822d007a0be40008661091644e210ec7010af23f349214051839601420f8c4c708e1036616f8214807315e438087ca803b00e400e840f01b200443a5800d0e5e1c9429386870e7a1c7c8be8801133a251c48b8c91098218e44f5872481b3003400e872f081e1c7c01c874b0e7a1c9413f8639100226740f8899711c6267c6dc88bf1166245c4a385810d9a1e9484882f3111614bc1db8787061a226c2f382f5224203640688b9d043a12643448e6b21c60d6c20a879110e213da179c44705e6036416085af05f6119c21842f386ce) (ReplayFast.packedGroup 6 0xa6c006865724be3054408400d86aa00cc131800c812b12043048151081501e61118b5a8077056404a8365002a03042068033007602844ec8b25014a161c5a982f501ba1fac5538987131a26140f58927125636e444b8b8919e605844c983670d0a0dc409d80790c8a3dac0cc81b5059212fc11787b70c7e387203cc9d902760f0446a887306d62a9c17a858702fa01e41f98d77067e041410581530b86183a0bec9d906ce2a9c17a8f6b033206d4164907d029b404411781050a8504ee32381071e4d0376050809516a60fe4052803b0182089c17a8b250b0e27643f5816116e6264c4c3898518d62e24679902506ce03741c9841115164f640808a77226a41f422b40dd9b4a0b1c40140a5886e028601d809506ca005435080c1081a1fac4c3898d130a31ac657892717862e24812813b02c23b0c688835b06d602846a9820d0b0e4ea417c83191256053423180031a220dac17c83c110c20df4443836711a607d40be81c50636029406e907d07e5028609d8095007603043bd820d0fd6261c6358ec302c240944c28b8906ce008405081db1562041c73440a181821dec3f58987012a00540ed80a0841b2cbc4bc8b2683330ff4164884a829b161c03b8647029a3fca050c0330ef62d6c01086950c8e39740508b0d04c6214209dc0c10fd626145c4803b012a0d94206863902762ac459789ed1cd20bd4100810705d2315a0bec37d06d6221c17c926d0d1e13a40fa831a807702543ba8b53012a1dd410685bb06ca030420687eb02c2261c4c6898518d636e444b8bc317124094761803b156239a44f6821306ce0bd419f88d311e606641f982e900f23a6c14f86dd02fa09b201dc7eb130e31ac7619025130a2e244c68bc3195e05843ba80150d4200cc11389ed06d60bd433881cb152a00ec07a8b1e80770d3401d41cb85ea072a01dc5d90af616442d282270d4204640e6825500760f8c4f6837d07820bd44438861067e037410c81f519a909560e683550c32490a106c63916a6189404a863906ca030420687eb130e26344c2898f18d62f0c5c48ca1204a04ec4f68ab11cd2084c17a8c57132603dc0cc82e91bae083436e868d092246140d385d506b621e42f2840b0ff6102454a413b81821fac4c38c6b204a26145c4898d178632bc04a8639002a1a8411389ed05ea264c7ec82230b322a5458f854b230a069c1be81b30275069e81291851d860d9a04ac09502b304ac5654095818210340d380950fd6261c4c28caf07b62e246048ad915322b4c880810d8426315c10086a71d6102560d38015018200cc0ac810d0fd605844c3898d130a44046358caf07b62f0c5c48cf30ce2264c8128c0915a60cac1b58587159e0aa41318094834f1fac4c383db15b60e8457141598c72122a086cc6d15b103060198b4d158a09543f58aab130a2e240ac8a8f021a0304594410d80662b143f5898713c204340198b4d158a09543f5898517122aac1098eb101ee317c5b0415980662b1412a87eb130e27840ac810d00662ca45a68ac50fd626146798987155627842cc8bf70b0e0bd462b892b013a17120acc033169a2b1412a87eb130e2aac00a815913c20bd462b83e3034e04360868b18834f17942c89243069a2d54033875b034d09560198ac50fda261c1ed8add04aa21440198ac513c21fb44c3810d821a297a12ac25500661fb44c28cf3002a2d8431c84051652161c1b982638bda15ea12ac033158a1fb44c383db15ba278408c81cd06aa2d8431c83f9089e10b41a68b1884470d5438341fb8bb615ea0f7c0311d5a1a540078712838b0df41b588870389072e1be836b06ce221c0d981c583ea349c20a41b384323aa41a180fd004105f626287bc82b331b456e40f59f3a08a2019c0f5096a00ca085c6930dee1e3418e82c481eb042c01940a3969627745938b0505622aa204ccb27160a03d4546409588e22ae2019c4610066025423c8b5a812b0ce4019c0110066011e0f7829a8067088c1e7846116a627b45658047165e00cc1948ab1012a0ac458640958b0e15e43868099163e01746af87ef08ba2a544c282d3250633cc28a4033965e161c4f68b53095a2c343f78987131a2614615889711fe2f0c6798bf71ac2191c01984e109420c24558403396a62cbc586849b0f5a05f40ac8a95156200cc01e821120461b72023cacb04460f3c02383f7012e028c58f8ccb1529011e23083cf0446011c5868acb03662c7c2c087ef1abe261c54a8c2b195e073425086e7012a40bc5d285a91562316422f82f50726150c18b41b384c62d6a0acc159061649e431b81590ee201b40fd825482fb17c40e6863324f2490c62c876505ca0ad410a410d98561afc4f540a38cb207140869367036615dc0be845a812f07143198c29191d011e258870d0396028c0238097097a49e42128cf88147178404c870d0af213c405184a908b6085416f8050897b4a0c0e68c591099072e2f0809902b20b9c4aa845b0396305402844b982a216d2258c1c50af219642f0868284c718dc3b892430d2a1e24834857104c60852256c70d01b22d6a250c15924f21bfa1e7c0110446118414d8acb079e20c457c43cf96b61d3c2cf83cf104d088e14d8223002111365868b5b0e9e113224fc44d0c461dc2226c44d05ca209a245c7ed130e0f6c57140d98e9e036223cc24913ea3df2238c28707b6)) (q (ReplayFast.packedGroup 6 0x1df41f040e1813a011c0958303000235643c340c983c207d442b86c281831a1c8e240a9808e027405480c100f214ba060c0470256027418180010f0e0af41ed88bd17a245a2054c0470256027417a852700661d2c1818001061a1e1c3d28639081e317c343873d170603dc4ce899f117e254c84d885d1b7235dc0f4858f0b1a0dec2188790813b011c0958639013a02a4060831104ea0a1c3f6858105ea261c4c28b8919e61dac064824317ee001c15483e08193011c00a80c104ea00cc13f863901520a1c2c0809d02561fb40188695001e1a8417a89870ce224ac064839503221e7c2ce80f50546095c6af85e1051e08fc07040f58182011c095809d00660054350827504fe02a414382f50c7216043f689870ce224ac064839503220e9c3478caf075226346dc8311099613a41b58cd5110a07d462b8dad07c607ba064c68f0fda26346dc82f5062236943b18fd301a210c4419802102a902a600a8047025618e401980c1062209d413f87ed05ea02a412180310b0e00ec0078695014a095c4bd81ac8153030404e8047025600540548395032201e401840a98182011c09582f51fa600c400080c1013a09d4023812b05ea1fb44c28b890ed618e44c38671119232bc188801500f206442238359033a02a410c86ba8183011c0958831013b0004023812b0c7200cc17d8aef15e627043f582f502c2261c4c98c6b204a0dac04e80f515cd027600082fb0fd6261c023812b07b62bc4566801500f2011c095800105f600cc5798aef0fd6261c6359025130a2e244c68bc3195e0bd44c986390ce205844e080150d422ba42c3803b014a2b9454d81cb025229fa03cc5910cae2092039c68721c20192023c0110002011a02ec3bd12e50036754800c80030004297897900020042006c2590db9001634a882700d6180c3ad850b0c35000600087f90019000614d8033001a1034000807900ba2b2c5b08a9513da2ac43f68987131e31ac6508073163e069c4c98879021a0014586407380662d845658073165e017454a87ed130e31ac812898f19422614679898d11fe225c03c8ab113da0034000840d0f162c340b085990fe63b0c07f836710f20ff40de82c91a4a3c4c06483150a860474892405d95960274039803316c227b459785870fd631b44c38161185631ac49390251d8601641e0890910e6030458f89eb100a017489c8313052e13ec3228a2e818327b40198b6100f22ac43f5898718d6409404e81611d860f044398367130a33cc5c4898d112e249c6368073165e161c00680010f161fcc17a892b02760ff483e8e9b041e041411781530a861114306409d9596073403c807300662d844f68b2f15621fac6368987131a26145718c2b18d6225c5c48cf305ea264c0608b0d0b323ebc58f809d205e069c00383fd126e41f474d820f0c920532060c03316c201e455887eb130e264c17a8c6b204a26145c4898d1b7231b45718073165e27b40068001097e1e2c58f81a7000e02741fe8ec1033102760398b2f1f5e00cc5b087eb130a33cc006853513c61ea42d080f70e762d6c08b86270d6901e65658079001a0004039803316c22a544f68b2f0fda261c4c2898f185631ac6578b8919e63284812800509fa2c3417a81011d7e1c4404e859901fe05843f9856c813b2cbc7d78b1f205e02744f1801920bd01e6565800d00e6000415f803316c227b459782f50fd2264c4c3898518d6249c1ed8b8919e6409457180790b0e05843f9912506ce01641ad890910da04ec1fe907d020a054c807860c80e72b2c03980c1036a0034000840d152a00144f68b0d19960bd458f87eb02c2264c2ec8591130e26144c78c6b07b62e24650902515c60d9c43c87fb021e2ac401e8122821f03040398a9519962c7c2ec800d0002164432086fd021e2d6a091c12701ee174416b884c80e72b2c00680010182166409e87ed131e32844c28b89130e32bc63582910c4a153c0da86a1081a0f6c8128a95161a2c7c57180d72a1a152c17a8993034e46141c9887906d61fec0868885024607d407b81d10bae0cfc25983e300e60c7a060cacb001a00040ac81b513da0bd43f581611326261c635892707b6409457180590782242443980c1163e16042d98d5b052e44e40bed179145d0306320817d0b4203020acc159001906d60198b6082fb17940e6878b0c821644921834d00961684070806704c202241c6816527ca092a0acc6250a9e179440d410d81ae1cb411940dd9d823be2052c213130e2614100892b17121df432983428077449440f87ee801b00cc01d827f04ea0a4c006828f0fd626146798b89131a2f0c20680a506ca043412180dd0c72161c07f82f507ce216c17481010da63a0a086c0a500761dd414d40a5807609d4149800d051e1fac4c28cf31712064417b80dd0c720294121858710b60f74080853a814b00ec050c3a100610036019803b04fe09d41498311081a00340d687eb130a2e24050836501ba1dd417a810d04850286019803b04fe0a4c00687eb035a09d4188819105360bdc62b83f100620e843ca8242801b00cc01d827f04ea0a4c18880a1002a037431c877505ea0034052824281bb00ec14d40c1869a0952050c033007609fc13a82930622064417b80a10486005414d8639001a02963f58257130e26344c28671178633cc19540a1839a00cc01d85e5002a) (ReplayFast.packedGroup 6 0x2b8c5a98b610fd6261c635801b0b322c7c81489ed204e46141b5836709020bf44c28b89131a2f0c61586a1017e2c340608ab119ee1292060c59f00024a6c724919d091e03042868b5a818318942a7861f0c4603c48f49116817f000447689ed097e016c54a81b308862dcc34684730f721052054c00115c627b45a9801b02662ac40548b2f0fde0c2422640a99562084c17e87ad13da103424f8b0d00961fbc4c68985112e23fc5e18b89176a46d41f783f101ee02b454a80a9254d02b600081cd069617940a040a99f0a03e401e827705aa15042a3853d09a1029e0359242813b07f431f407d84f6272203cc70d09620362011c001090a008c0e14049800218dc921806b03fe1dc40d5848f01063362019c001069207f40ea80ed20ba073a013c0010696177c00940239ad2184200dc29b27c2006c14d401d85fa04043f78987131a26144958bc3171233cc2c58bb9236a41f41f8821908aa1b5c16d85c880372d2400a801d16a627b45978ae30d0e0bf43f5926d130e26145138b1f195231ac4958b89156209f42be8587043a086426a888124462f84648873b037e2d845d9801a803b2d2414d8023215600745a98b1f15c62be4343839b05fa06143f58987130a2644a358ca918d623242c28b89106e09f41b6836f03b23c92011cb49003a2d4c58f89ed15c61a1c6fb82fd0fd606fc39e8747130e26345b08585125623fc2c0802300662c340a58a9519b601240138ab0809300040df834904a1011e00a8805076a27aa013c1e5004e1a6c2d3403380020d2c1284023800218940df85e10af212c43418023084e0942011c73b06a206fa00ec29b003a1fac4c3898d130a32a444b8bc3171233745a986e515c62d245588e031c0e103417e868704263f845da80ef0686375c49583f10a8e110405682d507c204d420a401d85362b8c3f5898718d62d247038b61003a31fc57c401d80021fac173898718d6490c6fb85f9079a1cec1ab8c52803700041a482a505ce1f9424782250a1a35d43328048802b0c3c000c033002a1d2c1818001061a1e1c38f87a5002218e417a807906ca006c3928581100a0b044ce8997134633b470f88bf11c620dc06b80d1003a1c9c7e280230f4e0b4420e81bb10ee21ec43680a70ba5008e00a8303002218e400d872500020c3438f82f5003a06143938805133a245c1138023087a36aa011c0150e3e0bd41818001061a004431c801b0e4a387c00e818503ae1e1c402899d117e1c9c7e28ced01a2035c4d188370582011c35087a50862102c43c8881037635ec0fa401d802a006c392871f006600041818787002233b406b864f018e0c3440289a3106e01e4023874b003a195c0ca85e5040a114c3d3835f00960b442718142803701e400e80470d261a8400a871f05ea004431c80330e960c0c000830d0f0e1e943c5872900fa1c9c2c3809d0f4e0b440548b81146e008c4ce899f134622cc45f885d1b7220dc8d988f11f8a075c4d0841d0a7a15940b7801a8153007400a8011008e1a4c03c807d0f161cec089852e813b011c00e80790d261bf42e58d672a1e490a03ec5910bb2195c9d084b30b9901e602386a1002a0074019874b00021e1c38f83030d9a0af41ed83e5117a236c80089b7017e09cc8714047802a00740088047057a14bc3cb81da808f00540088639060600cc3a5840f0e7a00043c3898102a21c7c5c1899d1166268c41b8d73073e0c3441a8997118e20fc1f281e3117e251c17a8a3711360074366846510f2222c0dd87c302360cf200ac015049e2b2a00ac001008e01e414382fb006601f412187ed130e32bc17a83a9130a2e247e28c2b084609fc18880150d420074366837480fb011c03c8287053618e417a800105f6005435087eb130e26344c28caf1b722e241d4809d04ae0a8c03e88f106220d9c4b18227006609fc00082fb003a1b34265912107aa268429e878280fb011c14d87eb130a2e2400a81ad00fa00c400e84ef0f2e0eac5de92b280fb26145c48987119232bc02382f500020bec00a86a1003a1b340c8844706b20e5403e409d808e0a6c00e80150df64bac0184079808e00c402380790486000400a801d0f1600cc13f87eb130a2e2414d86390b0e0bec7e282f5131a36e43668113018a1cec1d587a90c2a0f5203cc09d002a011c00e8591053618e403c82310ade18ac292850e813b011c17a8001006609fc00a801d0fd6264441b89851712261c4648caf05f61a843668191088e0d641ca8a0300fb48146b7403f8f2e03944da803e808f20c4000801d002a1a4c3f5898718d60f6c566880115f21cec57880e50f3e1e5c01fc6670aa61caa00ec0330002011c31c812b013a0c0c3d28787061a1d2c29382f5007e007439286a11ab206144ce899f134633b470f868d0d1e22fc6dc883701a2102c218888101521a3c03e81f50b120304011407da43e01f4060c77d0f2102a63a1874509d100fe023812b013a0bd429380330e9600043c387a5060618e405487270b0e030420780e1133a267c45988bf11fa254c42e8db9236605b43b58fc50d0a1a3434781e101ea1ca424d852b007e0d1c1f08697110a118c75881f50da201f201fc72903c2103c293874b06061cec3a187450d920324066845d110e33dc2b18841007e133207ac6851f8a0bd43b587a50606121436386c90e2a1cec3d3802308c6)))) (q (q (ReplayFast.packedGroup 6 0x9d40c88311003618e4007825701420bec3f88987131a26144c88db9171220dc04c82870546015422382fd016619c411480c506d6017c1a3400f800200740c8801b0c72028401d82870fda16044c380d706ee0bf438a892b00621a14007890c80ab05241cc817480770bec62f80f7019d00ce013801d04fe09d40c88311003618e404e8243006600ec12b40338002007404e8243004e006c13a819100660bec13f83110c7212fc04a82870766261c4c68985132232a461589271b7233cc41b8bf700aa08b43f3811f0359015600a8cf317ee161c34386b9030649b4182805700aa0e642d98835031d025600080270036007413a81910066069404a409d8002009c00d801d04ea064401982fb0cae179404e80af050e1fac4c28b8901ae0ddc6ca834f01ee00c488b85d128ca494c1ce91b0815f00042f2865718be4b7419184492989027600085e50036195c013801d04ea064401986391d320bf404a82870fd60ddc2c089870fce24ac343822c812b000416e8376806709fc1888639005a038c12b803b048500760008027006602e400e80af0fd6261c6158c6b012a3ebc04e80f8812b0254013801d0fd6263c65089b3003618e44298161130e31ac05c80f90b0220146ad9377077e4fd440080d501960a042ce836b026208a204ec5a926ee200422e86950e761b2404e86c0812b009c00e801b0c7200cc08c80cd02c21fac4c3892718d630ac07c8581100a1b7c9fa88010502025400a880510020a042c08acd0136356c1e0805910c224248d680da815f009c00e80b90066006c31c80c110a603d47d787ed130e30ac635892700fa03e46ad85a9100a46149bb83bf27ea200406a80cb08ba1cec14083c106d61804439822909ea4adc1b480ae81eb000400d86570bc23a6400e80f5017103e600e803327962b9a060c001097e009c00e80b90066006c31c81190fce03e47d787ed130e30ac635807d01fa10fc0608c7f27ea2a6c17e80a481fb30ac03e844f163103e600080b90bf6007400d86571d3203d63f5898718d61d7c9bb40c1804e007406087eb131a225c4c38c6b15b226f45668a99013646146e282130e3a03be1b38a6281832d3456e87e117162aaa00ec01b12f2007400d8033018218e456d87eb02c2261c6158c6b204e2c5c2c086df20520dac5468b4b05fa02cc18c401d8036009c01980c10c722d3456e89e116322a3c2c080ef165204043f7801d130a03865c48cf308250306000801b081a02e401980270c720d2c0e6802d01821fac4c38c2b18d60384071807d1f5e03d46ad8805018e0e4c98384dc81eb2c5457d803b161d038e0e686570bca4d9c5ba925e81c3009c3f5898718d630ac019801b0c7203243a28df68183006c013897916a902e601380e1017d012e7038b128067009c00d86390066030407187eb130e26344c2898f18d62f0c5c48cf31942012c05c80f50b2e26cc07c80fd242a2ba401dc2fd007503f6540861d15c903e65668a7d159e136c56940f58bb218dc9bb80e997260002025c001004e00cc07187eb130a33cc5c480c1003618e4314863f00964da49f880f501f210fc2c383d9120a4d7c07b80e9064d03e600080c10c52009c01987eb130e31ac011937681eb009c01980e30fd626145c493f126d2030456c89bd15b62a640118309087d038e0608033090a1fac4c38c6b0002490c73f93768183009c01980bf8fd6261c635938881732b7457980b90133383462f403381c2009c00d86390182038c3f58987130a263c6358b8919e6328401980bf01ea26cc04c8a8b164a0e4417e80ff0202191483e83d30901026607180f50c7225e404c40f58002038c2ec8c5f21123b549218ec903fe0f3419940bf80361fac4c28b8919e6038c31c8ad914fa03d405f8ad326e21f5c20140f587422b6a019c0e301ea00cc5aa40c18002006c0708979004e098c02d87eb15b62a342028b4b130a2e2406040f5969a2b745478aab05fa084c98a91b517a22ca2077c3a116a9038e00085f101d60d2c0e6813f02860b7402540e180361fac4c38c6b12f217e206ccc870001035e31c858101c5034600080eb0bea172c80940cd93c2081c58c40c9937a2b745689185008d009e00d8075004e00c2062c2fd1e4a0d0407e82d8804f006c013807527d902b697a8000805b016c0004027803601d45a580010036009c056813300ea00b43f7898517122b6c54680c195522c9c17e9314804f000408c80ad0266006c03a805b0182009c05140c1803601d43d686390fde261c6158b1717ea081a05fcad3159e161c2ee40ad803602a603a80b480370a6c00d93e080f300043a78695078a123c2c987e480370a6c00d8b5313da2b8c054807916c21fac4c3816118d6249c81380ad163e160404ac4812052354c1b582fd0ce22dcc114868f02a202548bc92b6815b2d6c5a98b610fd627b40198ab105fa008c59785870149008e0008637064e029c011863e80f300040548ae313da2d4c00d8133156202fc03c8b2f0fde19bc184877b16b608f458640799562084c17e8b1f0b0201e4586804b0fde261c4c28c2b12562e245ad85a90d0a46d43a7845d0d9203dc0f080ad254e2a5203cc07916b502fe024801a81532b8c4f68b5301522d843f58987131a26146358bc3171233cc81382fd0b322c7c814918509020d9c05f8b2f000e008428c40bf8152) (q (ReplayFast.packedGroup 6 0x6443fc809905f500ee000800300ae006c007800700721fc44c28b8903220bf434986390dfa202c5ca81fd0a6211748d8803b00be0a1c0278581188e1bc406382091c920d6202fc0011016021402f4057801e00e40038003012a00c201cc0070c72000c0c88311001e1b3411682fd003609fc3f58987131a26144c888c91b722e2467988370072090c2c39125030600c4344801d05f60d642238d95041205ac08291c90732126420a84910aae448411c8ebc80730004001803900361fac4c28b89130e0644007800705fa015c1c1828d00da15f45d4803080db00c43cb8d0107c6195c7574057801e000c003801b0fd600e412b89851712064417e801d05f60d642238057045a09fc3f5898517120bec6ca80f70412264441b898d11fe261c46482fd0c720c44366892b030600c4344816b23920e641cb849118be4874143836b02ba46f202bc57d006200ee000838125ce2ea201cc003045a006c13f87eb132220dc4c28b89130e0644007800705fa18e418886cd0072090c2c3892b006200ec0d683b705f6111c6ca8f5505a2041c08283990bde0f5a01dc7970c72090c2c3892b0d0a1c246b680571a0212441f1813708a100e6001800f000e023c018401d876e00c200dc0030482001e14d8003803a006c007803900da000c3f6898718d6200439d80a1000d000e62180ab0006200c73680ab0072003c00e86930036004c4b3803a81570004007803900060074349801b0e76202c01d93ec80db003c00e810b0071017e000880b172a18a41e8853108fe01b4247854d052a208a009c0010dfa2e540fe832708fe03b4009403980064f82009c48f1e01000e0098039003a006c00787ed130e31ac00183b71002001e00080150c72249c6358c2b0e761b8c56d880b05fa201414083a516aa2c144ee8aa9162e12041b5858113d604e46a9885f125616cc8d681e108be001a001c7ed130e31ac5b78002805324d43244003802600e420687eb130e30ac6358003163e20146fb82810192000400a801b003a003c40587eb130e31ac8148df7100a0a0461585810dbe26144938b610e8612046a9836b15622c3442f85b305fa27ac09c845f02d246b40f08007815e1052001cb5b0002000c01c801d001e202c3f5898519e62e244c68db9130e31ac61580130d9a02ac5b0807d15c62ac458f8faf165e120417e87a9000e00a2001cb5b0072007400787eb130e30ac0098b610e861d14637805f074a02ac03e8001002a004c00d801d001e202c3f589870d421b341b5885f15622c3458f8faf05fa16cc6ad892b0272117c34881e1000602be0ee82aa815700042a786250fbe350c055848f0bae14341e440ab8002153c6a185e502ad017e00087eb130e30ac009840d003a003c4de8ad100be02743ef845d0312123a050c19b000100a630a8028802737dc00787f900020074007801b007206843f78b5b00d20004243847f091e11744c688970026028466c8b6103c22ac45868a9527d21ecc78940a188660002034c0011cfe490a009c001069617c4009403b81ca1e5c399803b056e413c8e4405f802a2b4405e8ad28073003c00e8039000201a437b869300be203a01ccdf7001e007405086f700721a4c39d86c108ba02ac092886a8157000403486f70d26167405540a1801e028400e40ab9a863592050c6f7006700cc413409d802a1fac4c38c2b18de0ed42d8406980021bdc349880b0e3207f410f8d510ee1017e110808907f605ea01cc00f003a00be37b80332485007600e80390ff2003a00ec02f003900e65ad802f807200bc05f4039805e01d49f04037984200da017c00f005e0edc19d402f807201d400d802f10b100f658f814b0cf900be000801b001e017c01c8075081a00bc3f58985131e2e246798ca1035e2b8c5868ab1165e2a542c382fd1b6e040407f803d0c8a328c83e8180807300bc03a803900362c7c2c08b491bea2c3201cd28d001e00e43c2803b80021a643998777056e207201cc59105e500be31c833b007200ec007802f00361e1434c87310e66413c15b86f480770004007801b0b321e1434c854f007651040c480688077000401d800e80bf00043c2808512f900ee34c83c500d1006e007803b0036017c9f68095800218e437d86930f2e02ac76590c10dd6471c25584a70fb9006e00d803b017d023e3cb83cb011e195c72f8eae80bf4f8401dc00f0ff200ea02bc0010d321e5c6b684a70eed00ee6b48b5b001e00ec02b805f012a049404e8c7708ba21aa04ec01b0675025600d800f04a60cea02fc00100361fb44c38c6b001e112c5b094f31001015e00d800f0f160cea01dc001001e00ec37d8c770156120c3e8403b805a003c01d801b0fda263c65089b3130a2e244c68db9130e31ac61584bf027a2b8c5978b4916c23ebc58f8a950e7a3cac81387a9127a0aec17e836701ba12da01dc001001e1a6415c83c700d1006e6b4801a8073188c715401b801e006c1ae93ec8067000434993be805f051c007401d837e50da00dc00f0ff2003c00d87ed130e30ac635801d16de00043808693277e00bc20f845d104e04942d48b1e803b003c3f6898718d617e43c28b6f0071006e13c86bd1099003e00e8033001e090c00d803b0321015624e845506a644ba01dc28f0c72161c13a810105fa009e3f78987130a0384495400f803a00cc147802704fe) (ReplayFast.packedGroup 6 0xdc00d87ed130e30ac03e8639020a2be421b8b1f09ce2cba051c02f0232033201bc0a5006e016c00180d100be028a052c0370e76024e06f8002806f048c049805b003600bc08c87eb130e26344c289911952225c5e18b89106e00dc005873d0e8a4d045768b23167e2a942c382b11b8a084c0528041045e0bfc41e88830165002e654803718d62d0c5798aab169a2ca412f87490e8e022c5158687042625a436d8547093a1e0400582a1055a05c41b54123805e18e4a7d409380b6006c01780030132047c1c380930c720acc091873d15da2c8c2738b3e8247016c08c8288812700bca7d405b80b637da031c59d020d016e00180630bca167402d81330cae178a02dc119000600bc031873b0126016c06687430fd6261c4938c2b18de0a0458f85810dbe023a082c02f16c103ce1408ae713922c6454f8b15075e1d0c077c0ef1b89037e04c8035009e048c09d80eb0d9211f406f40938bca18942cf8827024601b4073812f025a1754364844901bd018e0318df6809b1674026406380c6024c058c02f070e160408c80cd0e7a1d0c3a289d50fda31bc4c38927011d024e001801b005e37dc31c80990e760ec44138265010a1ff40494063805e006c0018099017a047c2cc80630b22490c3198085020a039ca348df7076203f407687f5035216dc23b87330e6a02c4079415d806a021a0adc73b022e0ec20acc09905721f92047c1191ab605cc02c836b1212217c8d6808e82af2a6c54f8aa709ce2a820aac49d00150006122800082a71aa400041518c1600020a6c3310001052e32e800082930a940004143904600020a0c777000104fe0bf8000827b38cc000413b8e2e0002058c0b1000104e60bc8000826f2da40004087810e000209ac3fb000104ce33f8000826318a4000412d8bfa0002095c63d000104a63288000824f1f1c0004123a7fa0002015c02b0001030e0618000823f0b74000411d8cd6000208dcc630001044e19380008107020c00040df81be0002088c48f0001043e4058000813f027c000410da3aa0002085c5550001041e4a48000820b42a400040fd8cd2000207cc1c9000103dea41800081eb519400040eda3f60002075d1a10001039e98d800081c71eec00040e1a5fe000200ac0150919037600a83b881b7458c00040d7a2ca000206ad09f0001033e81d800081933a7400040c599260002060cb95000102fe0768000817b03ac00040b981ce0002059c01503ed02be00a81f2815b0ccc00040ab866a000204ec32f000102661838000811f005406d40858786000203cc3bb000101b60ff8000809f07f4000403b8692000201ac34f000100be017803381f6000a017c29b0002000c183803500761eb408c803313da2ac458687eb009e081c58f805b165e0c240178b52807b00f4000405f8f26000202dc00101d64b749218487114d015e00085931c4900ee000834f03fa1c5c0564033806a1eb408c80d1007600ca01cc1bb032606348354033800200d43f3803900662cbc5a989ed15621fac100877b00f22d6a019c70d006500e6312854f0d4500d614d803900361eb408c800300ae1fac4c38ca9185631ac02d89ed16922ac457c8b0d163e2d6c04d8207292e00d43118b531c561a643c2865480b7000400d80570fd6261c635800301d617c40008307248617e41e190a904ca1de4049827108b2457202bc7ad0232013c01d80010072006c3d6800301d6015c3f58987131a27b45a48ab115f22d4c6548c6b112e2f0c3438fe11bae380c045854712d218cc98d878103c2277a02bc00101d6000c183924321520d7405a404f8002000c5ad803d82b6167c413916304ca1b3a01cc29b000200e43d6811900060c1c16e803b93da081c58f4039800600e401680308073000c05a802d8002520c413401b8002000c08880010696000c18383bb065e031ca0c801b0fd2261c6158236803700041a580030036167c9fe401b800600b400d803b00720a6a01dc00106960eec31c8c6307f21944a348071066a10a407381c10f4100e65a48001005a000c02d9419163e1fa44c38ca9006e00e45864037806e278201cc40d007100d62368ca904261a1c6098c1d0b0a125423a401b8002000c1dd80350536000400183bb003600d61fc8410804b30ac635804680370004016802500065064428840d0232006c066858100060d943f48e070b66261c4ea8b0108d230ac63580470e8a200200dc7e9130e31ac2fc8001004a00b400194190fd226345e188ff130e32a442880350a2e00ec00d8b2e807700041a583bb060e1794312882700ce017413281f905c218f41fb838f04b604b4753403580020eec01a860a807331bc6fb828100060d943a3846d013900b60008003022250641a583bb005a1fbc4c38c2b039a316421683f70dce00f200ec7b10001006e5a98b49161a19b45b0400f88f60002003c0010692021a001c0030322003c0038639007200ec121805704ae006c13f87f1130a26445c48cf3106e125c00e82fb06b2111c6648d9504120a3c083804f035a0b440b884ec809f000437e880b03fa13bc1769288807700e435080070c72000c0c88311001e015c12b82fd003609fc3f8898d130a26446dc8b89106e00ec0d6804f050e0a8c00e82fb06b2111c1688a03041e106c0b883970ab2058c1fe856309962682027c003001e001c3f889851712))) (q (q (ReplayFast.packedGroup 6 0x65a005c0b50096009431c800b003f37dc00f83868037017409c400b9bee006c00780610fd2261c6548cdd132220dc4c28cf3131a2f0c44b804b004a18e402d800b15122a9459f8aed16862c8c9a0919102c203fc5fb909d29b20dac10b8211110a02cc7ca400b80360094030805b0fd2261c4c88837130a2e244c68bc300961cf4005405b8006003c04c805a80c3006c0258003004a18e404c807902360fe401b805d02720bac05f80831486059202dd1af0d3a317c1b180f8809702a4012c0b50676009401d803d000500ee00f8b1e805f1d4c0854025804a006c0078363000602646fb8c6f0e760e4c0a491590ef251a407140258036000c6fb873b012e06c4137401b816a006c31c802f003f160400183650fd2009463785b3130e0ebc1d6801f185631ac49389eb1002147c02c83c1121221cc89c843902f900be017801b00ea012c58c401b816a0cec01787ad00361fac4c38ca9185631ac66e8b1f0b0220144008281089e00944f5901f0136032c28f856b0cb60bfc88740258fd2261c6358025100100de1fa8267025100962c0800306ca1fa463785b3130e0a0400f851f004900be6fb81bf001e00bc3a187450e7a2a244ea8b3f00b62c8c3f4898d130a26445e18b8919e620dca7986390b0e03fc5fb803715da01bc08086d3093a009c17f830109a61154165909c806f2c8c31c85870006003c04c80790076027c08d83f9006e04a42e58149010601bc030824c80b700bc3d681bf009a53ea017c1bf001e00bc31c8075151e27845a68b430e921a1c0268b290fd2161c4c3898d130a24ac6358bc3171233cc5fb80ff00b62bcc045896900fe040417f8301055e170202dc003021a490a026c003001e02648d7869d0106490c62f803fa10a03f201bc10d027100bea7d8003037e03dc921402da9f6006e0168002801f00bc01b827f00360bec0018099001e016c01f8093048602bc4c689851b72225c679829b009a09d40ae8f0f035a0f544d0853d0b960a1c2de80310a66028482e87591f4202e40f080e6809b024c057898519e6263444b8db9006e090c01f805b001e006c017827f05f60c4408c85f3009a06b41ea83091b8a1df40518256809b00dc0078003013200d402680cf0061016e00780370e76016c05780ab010e09d2057c037076502ae01b809304861cec02681ad007e003c00d802f04fe0bec1888119131a26141848201112e33cc12b877f0efa3714051c0d100820a1c41d85bd07a5024e01b800f00ab01540014087814200c202ac0990ebe00c2026c093001f00dc00d802f04fe0bec11687eb130e26344c28991195230ac6dc889719e620dc00781ad01460f544d0877b0a7a0134121829b0c72015405580af050e1ae42de808703da128a057c02f006e09fc00d82fb001e06b43f58991106e08b44c3898d1b72028c1ea89a10a7a0b44654800300aa02ac7aa839302e2225c04c85a5027a078435882350a3607c2055c3eb07da14ca02ac037003600bc3f58987195226144c88837001e06b4051827f05f626346dc89a107aa1dec29e804d04862e245e1822d0622084c5f080ab145632fc0f283ed06020152026c037045a000c14d85e50cae20641f183ff0156013413a40ab934e478c28d8086814700dc00781ad003600bc3f58991106e26145c4898d1786261c116827f05f60c44001873b07621cfc3a0808707c60a6c1f583ed070a09d434382130146375c65f82430efa12742578a2a81471a1c21a8dd6810f006c01b82fb005e09fc168831100060d947aa817101b9003e01b8003007e003c12180a30b0e09d414d8087050e00c4134842b0b65021e0018099023d003e043803f044e006c01780370fd6264441b898d178636e44c28987045a09fc17d83110006026400782870b02016c055827500621e5c2f2865701a61cac40c40ab99521a1c1bd8be123c6216c2c2846705fe10ec21888870f22079c0574087807e00d401780370fd6261c61580030e760ec402d8087014609d434c80a5136a09a43cb80e5050e199c4f58733209e031c1bc823b0155028e01f80370486161c01787eb130a33cc4c68bc3045a09fc18886872502177442d825705fe0c0406182870b7a023e22a85c0810f00bc01b805b00060ec439d822d010e1a1434382750f2e068c0724087805e006c01b87eb007e000c04c800f050e160413f822d0e821cfc4c38927185626142c2885b05fe16cc2d5842b0aba17a4321880c80b700dc14d403f806e18e414d40379bee021c01b805b00061cec05187430e8a1cf401f858701621fac4c38c6b124e03bc40480f30142023c58b40f3810e000c02d80370e7a00fc2c387450e862c7c047c08f100903be05e924300d601b407340b1810e000c017803707620294058403f8e762c8c593803f165d028e0438037005e000c05180a50762033634985cb020d029604c8699027d021e6fb80a500b6166400d80870fda261c615807d132220dc63580030c7200dc08c873b0e861d1457c876f16b6026c168859f022e0f0406d818b02be21f406281bb1c5d021e0438df6814b18e40824087806e000c04c8035010e048a01bcdf700b600dc3f689871856249c03e80cd024a028c3a1874518de023c05240df813603ba052c01b005e029401b80cd18de016c3f68987185601f40518157131a225c08c8b0f162a0ac407940cd80b6) (ReplayFast.packedGroup 6 0x144400ac015003e09fc13a800f051e006c3f6898519e62e244c68bc3130e001431c82870b020c440118243111a2fdc080929f0da6009c24e858505fe0b6421880210db1008e005801500a9007e00a82410009006e00f8031002b000c0028639002a006c003800f0fd6261c63588050726002c04c8143018e30ac4f58b16803700540038003000a18e4005800f01321a5403a87eb130e26144c7899118562e2465088371c0a050c06380f1018a0f8c395853500c601f44f58b1515062b9c58c8407020601340b0921f043615b200ac003000a007c003800f0c72002c04c80130286008c0278015080202fc00e808302ca035200ac01f000e00940018005002a002c00787eb0026008c084801b0c722bc4081898f194226cc0278099028626146798c9907120e2c0a28b270b0e0f7c07f83730eda19148c8836707fa0a64458801c804b000c07d80048047000c0058005001e0d8c01986390132050c07180bf00460bc40a940238c7202641c4838b04d602dc0448164802b003c001800b013246bc08e8e050285004e05380da800f000c002800b001e01e408d83f9019204a40038071002603c407680151cf210bc3398816802b002c00180c9000a0fe4094800700e201e401b83a28027002c00180c9000a0fe4094800700e2046c03c8639148610bc0bb8165010603b49214007800600141fc8129023601e4005800f013201d400380f1015a03b473c8285102e023416f8c590cf201443b89380800f001403a800307f204a408d86390016001c0bb819f0ee2059409a863104d6020c076400780f202642178c5905ca3aec14280ad017e3c42002c29b16b6003c3f5898f1942002c00289b3130e249c6358c2b00060d940118a95165e00942c3800715f2040c0098b1f100a37dc4f5901f075a1cec3f180cb08ba0d6c08a8c7710da354c3f986ca8027003c001801306c600cc9214007804a002c002800f152a000c3f5898f194226cc4c38c6b06ca10340038b6102c200a458f88051bee012c00a4029805a000a012c00b000a008c597800f152a1fac4c78ca11366264441b898519e6261c6358003004a00f40178af916c23ebc8db9191009a026c8c2810106b6278c014402f80061a4c0ac401380261cec087402d8d2600ba012c05b0005001e04c80070d26092437b874f0f0a0adc7ff81510e621bcc7658b711059008e0018099147500165ad80250fd62614679898d1786002c0078003013227b45a98a9516c200145978ce5020215f42c980270b8e278c07f87d905fe0c0424e845505b21dfc36c40058fd6261c6358c2b0016003c0018099000a00b4011803b163d008e012800b001e000c0119243009e07ec042875b1f0606ac1bf80e0805b00945b08003001600140b08b5313da1fac4c68897130e31ac6158365081a0324558802304262c7c38e8046800b1a5404c8005104e02141328fc724490096012802d0fd6002c0248b5a809b003c0018099036e0fb417784190726031c0a14049930e31ac615800f0006026401e803b900a0e4c0e38142804b00945ad403380d601b406b402d96b600b4001840d0f5a002c02b800f0fd6263c65089b3130e31ac615800306ca160440282071bee407c49e851f002900b6005802500922c5a012cb1f003f002c02f80028037003c546400b801600c400d8025000602643cb8699003e14d4192401f801600b41438025003e09fc007828f0fd2264441b8639045a261c61588470036000c3fc82fb0066012c654831106ca00ec121804d0e820202026c2fb04fe0c441ad80dd07a606e414c83e30ccd00ee3cb8003001e0a3c18883650cae2ef41028eaf042a0f8c16181b90fb2219406e4033801e0a3c31c804b00060c441b2807707da14a40dc82cf01b9006e0058031001600b4012801f04fe003c14782870fd2261c13a801b05f618e42c0822d0d0e2dcc0258991106e2614679898d178623fc6dc8c2b19520c4401d803304862fdc336884f0efe181a025c581127900ee005822d005a0a1c012801f04fe1fa44c3898519e6264441b82750c7216043438b7300360bec019898d1786249c01d877d082e151429f86048077002c012801f04fe00b414387e9131a012c2dd89870c72000c1b2803a80972f0c940822c807701ec1238873051500ce3438639001e0a3c61585810622062c44687670486195c40c83e30df2161417f865a8037003c001811b01e20fe404c801b006100b60058003005a0294018402d801600c4005822d003e0a6c31c82750d0e09fc007828f0fd62614679898d17860c4402682430b0e03fc5b9928105fe0c04047402580160a6a00fc00b0062002c03a829a801700b40058025003e18e2005c0030016029405a402d806600965ad804b00761fa44c38c6b100200b402e800f004a0d8c005800301321cec0ad89b502be31bc1c987791c9a09942c9809d0c3e061c282405d8006002c02dc7e9130e31ac5b78150805b1fa44c38c6b0bf2012c01d87e9130e31ac016880080972d6c00180a5001500be04c813e804b2d6c012803b0016000c34c87850976209a012c00300161a643c284bb004a003c0258363005e003c1b1800301321cc409382030106140c06b404b828e002a012c0b50016009400186990f0a12ec01d8826804b02d4001800b0d321e1425d80251c5602fc09c40258976052c2d08139017e)) (q (ReplayFast.packedGroup 6 0x4c00786390f2e033439280a10e7641744008167133a267c4cb89a3112a36e44718837004e1e1c00f82d107c60ffc395840108360b3429a92770e5226846d6856500b20d9c4b588790f06014c01c401380120004001800d004a004400587a7057a003c31c80950e52004c01387870506469446e88db11be22fc4648db9002a26846d685630c29004e0048011001e1cec05040118012006c0058699001e0044009872b002e472419084ab0705005e007800b002600441ff822080270024007801101321f52008c0090006000401282bd001e103c00587a7076e50143c3400b80121a64007879700161bf406084ef1d961934333844909ca09a40a084888017000c01280010012003c31c840f0016029439285810026002400782690017000c0128001081e003c31c8011057a002c39285811002267445f80130012000400787970d321c243768209004e39ac3c3400b804a000c0008009081e003c34c83b700161e1c3278065133a22fc66487270cae46bc2ec814c802738fc3944011804a000c00480010e761cf4087840e801b1b34004c0030002009429380290f0e0044392800d0e52005c003800f001218e43d38801133a267c48b88951b7237144d084c7203d002600080030012013c00b80110e4a003c31c85811002267448b80130132006401a80eb012203d200cc003004a0014000800f0c72004c00b8029100226740048695001a1ca43c385270c9e14ac0318726802700940008003000a149c0068729002e00a43c380110e4a20044cf8db90be60d1c4cb88c70b020af414180130bd6260400a81df0d1a12e200bc01b004a0004293800d00221c9400480290f0e1cec2978695002e1e9c007863f05a2084c31c86c30d82078422e822f112630ac80f401780020014004852f0d2a1cec293800d0e520044392804f0d921174291800f0c721cdc398825d0ef6004c03187270936407c15389130c8a2f9c6798e8327520b8a009c001000600a43c382bd05060e6c1f2939118fd0036000852f003600040128003000a12fc0088725001200a43c385270d2a004c3d387c50426003c31c80630e4e0034400899d133e22fc4a98db9134236b42f9853d002e0f842318b9d02aa1b6a00bc00100521e1c1f6930a801b006c000800500060094004869500521f1400780630e4e02640088e210c721e1c3d382d10a4e1c9439d87450e86006400b835b003a00342ba8913112223644f581211b890076000802500121a54008872500521e1c293877b0efa1dfc39884f507a600cc29488371265005e0128001000600a43c387a705a2026c00b909c8033006c0008003004a00143d3852700521f1400780090d2a018c3a187450e4e026471086390f0e00640068575132e224406f400d804a00040028527042600a43c382d107d6007445f89531bae1b7400686d2803b00040018005004a00a43c383eb125e25c44ce87bd013600ba00cc01b0006000401280050e76002434a80290f8a018c39380991c42149c3d382130ef61df43bf873109ea006400e88bf12a6124c1a287d905fe096436d401d8002000c0028025001e18e401480110e4a1e1c293892f008600cc01040198002001400180250a4e1dfc3be87430e8a00a43d3878707da1e441e983671076026c020899d112a3712009c0030002002434a80110e4a1c5406c81370e76117400780230c710046000852f0036000c000802900221f1402f80088023000400880090d2a00a402781310c9e0064394802b0e4e00b415e80990026050c05f905d003900b600280250002000c29380290f0e14ac4ce918e8057490c2ec806701d1006638a8485026d0046000800300360024014873b00221f1401680ef002618fc1b18113104200aa008c001000a009400187430e8a1cec004869500521e1c293804f026203640d586c90c9e1ca4088845d001e18e48d787270b0e040424d852b1afa402c46e89250f661ebc2b188ff178614a484e84cf0dba086c00c4009800a000400180250a4e103c008873d0d0e18e40188725173a45f4400830105fe119c237899d133e265c00489531b720a74471890906f60d8427d80338b02011495b4031800214bc012800100620264293840f0d0e00a43c380330f4e0b44109803703c2004c07140378006009439e86ad197a08ba019c001004a000c00280110c7200cc39385870a4e103c343873d00521e1c113800b0c9e040401b8729093614ac66390c311ba26742e08337243e022c4a18887134900de0008031002200a42f6800b0132490c13280851ff20e3c1c48d030b9e40cc39540338002004401880991e06317c9218083298a00fa018c0010006009400280110c72103c39e80290f0e149c15e828300ca0e6c1f2898100e626744cf899729da251c4a98db9118e2f841bd836d03a61082017c367109611ac29b8604805b000424280690a5d00a6000852f004f25e40074025803600043a5402396ee407a00dc00106590056001839b07d2053c1b7400f80020042005c0bd0b96047c2f89243022216e48fa812a800f0004297400580021e92001c3030003000400280308003002c0018099002a003c00d8005000e1fbc4c38c6b100a0e4c0a1800101e203540874005800a002c0018099002a3c3c0078007003e1cac050856f0eb202ec06d8142803f1e5c04c822b0ccd006e00580030132) (ReplayFast.packedGroup 0 0x7000600240008025000a003400587a70022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h81 h91 h110 h112 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z892 u81 81),Z3947,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1576,Z2273⟩,⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z4020,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,(R u112 Z2479 112)⟩,⟨⟨(R u27 Z484 27),Z3658,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4106,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1883,Z2679⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,(R u57 Z2070 57),(R (R Z2830 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z945 u81 81) u91 91),Z3967,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1616,(R u112 (R u110 Z2356 110) 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4038,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,Z2541⟩,⟨⟨Z538,Z3718,Z538,Z538⟩,⟨Z1297,Z4123,Z1297,Z1297⟩,(R u70 Z1935 70),Z2695⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R u121 Z2109 121),Z2849⟩⟩,⟨⟨⟨Z163,Z3357,Z163,Z163⟩,⟨Z985,Z3983,Z985,Z985⟩,(R u1 Z1655 1),(R u110 Z2380 110)⟩,⟨⟨(R u65 Z411 65),Z3577,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1156 71),Z4057,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,(R Z2588 u122 122)⟩,⟨⟨Z578,Z3769,Z578,Z578⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z4148 u53 53),(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u7 Z1973 7),Z2766⟩,⟨⟨Z771,Z3913,Z771,Z771⟩,Z1511,Z2188,Z2886⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3417,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,Z1696,Z2420⟩,⟨⟨Z451,Z3619,Z451,Z451⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,Z1839,Z2623⟩,⟨⟨Z625,Z3818,Z625,Z625⟩,⟨(R Z1425 u91 91),(R Z4164 u63 63),(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2011,Z2790⟩,⟨⟨Z845,Z3931,Z845,Z845⟩,Z1533,(R u112 Z2254 112),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3953,Z898,Z898⟩,(R Z1585 u91 91),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,(R u57 Z2496 57)⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,⟨(R u121 Z1252 121),Z4110,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1890,Z2683⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3860,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1476 u125 125),(R u57 Z2078 57),Z2835⟩⟩,⟨⟨⟨Z88,Z3325,Z88,Z88⟩,⟨Z952,Z3971,Z952,Z952⟩,Z1634,(R u110 Z2360 110)⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),(R Z4043 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,Z2560⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3724,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1307,Z4128,Z1307,Z1307⟩,(R u70 Z1944 70),Z2699⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2857⟩⟩,⟨⟨⟨Z189,Z3376,Z189,Z189⟩,⟨Z990,Z3989,Z990,Z990⟩,(R u65 Z1670 65),(R (R Z2406 u48 48) u63 63)⟩,⟨⟨Z424,Z3591,Z424,Z424⟩,⟨Z1170,Z4061,Z1170,Z1170⟩,(R (R Z1820 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨Z590,Z3780,Z590,Z590⟩,⟨Z1412,(R Z4152 u63 63),Z1412,Z1412⟩,(R u7 Z1978 7),Z2771⟩,⟨⟨(R u112 Z778 112),Z3917,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1516,(R (R Z2195 u44 44) u59 59),Z2904⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4007,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1704,Z2425⟩,⟨⟨Z460,Z3632,Z460,Z460⟩,⟨Z1210,Z4092,Z1210,Z1210⟩,Z1846,Z2639⟩,⟨⟨(R u6 Z635 6),Z3824,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1434,(R Z2035 u48 48),Z2794⟩,⟨⟨Z854,Z3935,Z854,Z854⟩,Z1537,Z2258,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3957,Z905,Z905⟩,Z1590,(R u110 Z2303 110)⟩,⟨⟨Z315,Z3508,Z315,Z315⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R Z2511 u53 53)⟩,⟨⟨(R Z521 u91 91),Z3696,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1274,Z4114,Z1274,Z1274⟩,(R Z1901 u69 69),Z2687⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),(R u121 Z2093 121),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z3975,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1638 u128 128),(R u110 Z2365 110)⟩,⟨⟨(R u1 Z386 1),Z3564,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1142 71),(R Z4047 u63 63),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z559,Z3739,Z559,Z559⟩,⟨(R Z1319 u122 122),Z4133,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2863⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3384,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z3993,Z998,Z998⟩,(R u65 Z1679 65),(R u112 Z2411 112)⟩,⟨⟨Z431,Z3602,Z431,Z431⟩,⟨Z1181,Z4079,Z1181,Z1181⟩,(R (R Z1824 u44 44) u52 52),Z2607⟩,⟨⟨Z599,Z3786,Z599,Z599⟩,⟨Z1416,Z4156,Z1416,Z1416⟩,(R u71 Z1994 71),Z2781⟩,⟨⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,(R Z2219 u123 123),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z4011,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1715,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨Z469,Z3642,Z469,Z469⟩,⟨Z1215,(R Z4097 u53 53),Z1215,Z1215⟩,Z1850,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3828,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),(R u112 Z2045 112),Z2801⟩,⟨⟨Z863,Z3939,Z863,Z863⟩,(R u27 Z1546 27),(R u112 Z2262 112),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z913 27),Z3961,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1610 u28 28) u64 64),(R u110 Z2309 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3514,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z527,Z3712,Z527,Z527⟩,⟨(R (R Z1292 u28 28) u58 58),Z4119,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u6 Z1915 6),Z2691⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,(R u121 Z2102 121),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3979,Z979,Z979⟩,(R u1 Z1647 1),(R u112 (R u110 Z2369 110) 112)⟩,⟨⟨(R u65 Z402 65),Z3570,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1150 71),Z4052,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,Z2579⟩,⟨⟨Z574,Z3754,Z574,Z574⟩,⟨(R u27 Z1336 27),Z4137,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1965 7),(R Z2752 u125 125)⟩,⟨⟨Z751,Z3907,Z751,Z751⟩,Z1506,(R Z2167 u122 122),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3403,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z3997,Z1002,Z1002⟩,(R u65 Z1685 65),(R u112 Z2415 112)⟩,⟨⟨Z440,Z3614,Z440,Z440⟩,⟨Z1193,Z4084,Z1193,Z1193⟩,Z1831,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z612,Z3792,Z612,Z612⟩,⟨Z1420,(R Z4160 u53 53),Z1420,Z1420⟩,(R u71 Z2002 71),Z2785⟩,⟨⟨(R u1 Z804 1),Z3927,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,(R u112 Z2250 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,(R u112 Z2470 112)⟩,⟨⟨(R u27 Z477 27),Z3652,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 Z1225 57),(R Z4101 u63 63),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1863,Z2675⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R u112 Z2054 112),Z2805⟩,⟨⟨Z882,Z3943,Z882,Z882⟩,Z1564,(R u112 Z2266 112),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z894 u81 81),Z3948,(R Z894 u81 81),(R Z894 u81 81)⟩,(R Z1581 u91 91),Z2276⟩,⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u27 Z486 27),Z3660,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u57 Z1234 57),Z4107,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,Z2680⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3854,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1466,(R u57 Z2072 57),(R (R Z2832 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z948 u81 81) u91 91),Z3968,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1619,(R u112 (R u110 Z2357 110) 112)⟩,⟨⟨Z368,Z3522,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4039,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,Z2547⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3719,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1300,Z4125,Z1300,Z1300⟩,(R u70 Z1938 70),Z2696⟩,⟨⟨(R u71 Z720 71),Z3879,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2112,Z2850⟩⟩,⟨⟨⟨Z164,Z3372,Z164,Z164⟩,⟨Z987,Z3984,Z987,Z987⟩,(R u1 Z1658 1),Z2382⟩,⟨⟨(R u65 Z412 65),Z3578,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1158,(R Z4058 u53 53),Z1158,Z1158⟩,Z1803,(R Z2589 u122 122)⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4149,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u7 Z1974 7),Z2767⟩,⟨⟨(R u112 Z772 112),Z3914,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1512,(R (R Z2191 u44 44) u59 59),Z2891⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3432,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4004,Z1034,Z1034⟩,Z1698,Z2421⟩,⟨⟨Z453,Z3620,Z453,Z453⟩,⟨Z1202,(R Z4089 u63 63),Z1202,Z1202⟩,Z1840,Z2626⟩,⟨⟨(R Z627 u69 69),Z3820,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1426 u91 91),Z4165,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2017,Z2791⟩,⟨⟨Z847,Z3932,Z847,Z847⟩,Z1534,(R u112 Z2255 112),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u110 Z3204 110),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z900 27),Z3954,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1586 u91 91),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,(R u57 Z2497 57)⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨(R u121 Z1261 121),Z4111,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,Z2684⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,(R Z1477 u125 125),(R u57 Z2080 57),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z3972,Z954,Z954⟩,(R Z1635 u128 128),(R u110 Z2361 110)⟩,⟨⟨(R u1 Z379 1),Z3547,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4044,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z554,Z3733,Z554,Z554⟩,⟨Z1312,Z4129,Z1312,Z1312⟩,(R u110 (R u70 Z1946 70) 110),Z2729⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2858⟩⟩,⟨⟨⟨Z190,Z3378,Z190,Z190⟩,⟨Z992,Z3990,Z992,Z992⟩,(R u65 Z1673 65),(R (R Z2407 u48 48) u63 63)⟩,⟨⟨Z425,Z3593,Z425,Z425⟩,⟨Z1172,(R Z4062 u63 63),Z1172,Z1172⟩,(R Z1821 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z592,Z3782,Z592,Z592⟩,⟨Z1413,(R Z4153 u53 53),Z1413,Z1413⟩,(R u71 Z1988 71),(R Z2776 u53 53)⟩,⟨⟨(R u112 Z781 112),Z3918,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1517,Z2214,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4008,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1705,Z2427⟩,⟨⟨Z463,Z3633,Z463,Z463⟩,⟨Z1212,Z4093,Z1212,Z1212⟩,Z1847,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3825,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1449,Z2038,Z2796⟩,⟨⟨Z856,Z3936,Z856,Z856⟩,(R u27 Z1539 27),Z2259,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z907 27),Z3958,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1595,(R u110 Z2304 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R u121 Z2516 121)⟩,⟨⟨(R Z524 u91 91),Z3707,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1275,Z4116,Z1275,Z1275⟩,(R Z1902 u69 69),Z2688⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R u121 Z2096 121),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z3976,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1639 u128 128),(R u112 (R u110 Z2366 110) 112)⟩,⟨⟨Z391,Z3566,Z391,Z391⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2568⟩,⟨⟨Z564,Z3741,Z564,Z564⟩,⟨(R Z1320 u122 122),Z4134,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u110 (R u70 Z1951 70) 110),(R Z2748 u125 125)⟩,⟨⟨Z735,Z3903,Z735,Z735⟩,Z1500,(R u110 Z2144 110),Z2875⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3385,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z999,Z3994,Z999,Z999⟩,(R u65 Z1681 65),(R u112 Z2412 112)⟩,⟨⟨Z433,Z3608,Z433,Z433⟩,⟨Z1186,Z4080,Z1186,Z1186⟩,(R (R Z1825 u44 44) u52 52),Z2610⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1417,(R Z4157 u63 63),Z1417,Z1417⟩,(R u71 Z1997 71),Z2782⟩,⟨⟨(R u1 Z798 1),Z3922,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,(R Z2220 u123 123),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4012,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨Z472,Z3644,Z472,Z472⟩,⟨Z1216,Z4098,Z1216,Z1216⟩,Z1851,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3829,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R u112 Z2048 112),Z2802⟩,⟨⟨Z866,Z3940,Z866,Z866⟩,(R Z1558 u63 63),Z2263,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z916 27),Z3962,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1612 u28 28) u64 64),(R u110 Z2311 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4035,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,(R u121 Z2528 121)⟩,⟨⟨Z528,Z3713,Z528,Z528⟩,⟨(R (R Z1293 u28 28) u58 58),Z4120,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u6 Z1918 6),Z2692⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,(R u121 Z2104 121),Z2845⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨Z981,Z3980,Z981,Z981⟩,(R u1 Z1649 1),(R u112 (R u110 Z2371 110) 112)⟩,⟨⟨(R u65 Z403 65),Z3572,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1152 71),Z4053,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1797,Z2580⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,⟨(R u27 Z1339 27),Z4138,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1967 7),Z2753⟩,⟨⟨(R Z761 u48 48),Z3908,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1508,Z2170,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3408,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z3998,Z1003,Z1003⟩,Z1687,(R u112 Z2416 112)⟩,⟨⟨Z442,Z3615,Z442,Z442⟩,⟨Z1194,(R Z4085 u53 53),Z1194,Z1194⟩,Z1833,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z616,Z3810,Z616,Z616⟩,⟨Z1421,(R (R Z4161 u53 53) u63 63),Z1421,Z1421⟩,(R u71 Z2003 71),Z2786⟩,⟨⟨(R u1 Z806 1),Z3928,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1528,Z2251,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3471,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,(R u112 (R u110 Z2472 110) 112)⟩,⟨⟨Z478,Z3653,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4102,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2060,Z2806⟩,⟨⟨Z884,Z3944,Z884,Z884⟩,Z1569,(R u112 Z2267 112),(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u81 81),Z3951,(R Z895 u81 81),(R Z895 u81 81)⟩,(R Z1582 u91 91),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2488⟩,⟨⟨(R u27 Z490 27),Z3661,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 Z1235 57),(R Z4108 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,Z2681⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u57 Z2074 57),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z950 u81 81) u91 91),(R Z3969 u53 53),(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1624,(R u112 (R u110 Z2358 110) 112)⟩,⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4041,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,Z2548⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3721,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1301,Z4126,Z1301,Z1301⟩,(R u110 (R u70 Z1940 70) 110),Z2697⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2117,Z2855⟩⟩,⟨⟨⟨Z187,Z3373,Z187,Z187⟩,⟨Z988,Z3987,Z988,Z988⟩,(R u1 Z1659 1),Z2393⟩,⟨⟨Z417,Z3579,Z417,Z417⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,Z1806,Z2590⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4150,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u7 Z1976 7),Z2768⟩,⟨⟨(R u112 Z775 112),Z3915,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1513,(R (R Z2193 u44 44) u59 59),Z2892⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3433,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,(R Z4005 u53 53),Z1039,Z1039⟩,Z1699,Z2422⟩,⟨⟨Z457,Z3621,Z457,Z457⟩,⟨Z1204,Z4090,Z1204,Z1204⟩,Z1841,Z2627⟩,⟨⟨(R Z628 u69 69),Z3821,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1428,(R Z4166 u63 63),Z1428,Z1428⟩,Z2023,Z2792⟩,⟨⟨Z849,Z3933,Z849,Z849⟩,(R u27 Z1535 27),(R u112 Z2256 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3955,Z902,Z902⟩,Z1587,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),(R Z4027 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨Z507,Z3690,Z507,Z507⟩,⟨(R (R Z1263 u81 81) u91 91),(R Z4112 u63 63),(R (R Z1263 u81 81) u91 91),(R (R Z1263 u81 81) u91 91)⟩,Z1895,Z2685⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),(R u57 Z2081 57),Z2837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3973,Z957,Z957⟩,(R Z1636 u128 128),(R u110 Z2362 110)⟩,⟨⟨(R u1 Z383 1),Z3550,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1130 7),Z4045,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1780,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z555,Z3735,Z555,Z555⟩,⟨(R Z1317 u122 122),Z4130,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2738⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,(R (R Z2141 u44 44) u58 58),Z2859⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3380,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z993,Z3991,Z993,Z993⟩,(R u65 Z1675 65),(R u112 Z2409 112)⟩,⟨⟨Z427,Z3596,Z427,Z427⟩,⟨Z1174,Z4077,Z1174,Z1174⟩,(R Z1822 u52 52),Z2594⟩,⟨⟨Z593,Z3783,Z593,Z593⟩,⟨Z1414,Z4154,Z1414,Z1414⟩,(R u71 Z1991 71),(R Z2778 u53 53)⟩,⟨⟨(R u112 Z784 112),Z3919,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1518,(R Z2217 u123 123),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4009,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1707,Z2434⟩,⟨⟨Z466,Z3635,Z466,Z466⟩,⟨Z1213,Z4095,Z1213,Z1213⟩,Z1848,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z641 6),Z3826,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),(R u112 Z2042 112),Z2797⟩,⟨⟨Z858,(R Z3937 u63 63),Z858,Z858⟩,(R u27 Z1540 27),(R u112 Z2260 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u27 Z909 27),Z3959,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1608 u28 28),(R u110 Z2306 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4031 u63 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R u121 Z2519 121)⟩,⟨⟨(R Z525 u91 91),Z3708,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1277,Z4117,Z1277,Z1277⟩,Z1905,Z2689⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,(R u121 Z2098 121),Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z3977 u63 63),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1640,(R u112 (R u110 Z2367 110) 112)⟩,⟨⟨(R u65 Z396 65),Z3568,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4050,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,Z2570⟩,⟨⟨Z565,Z3750,Z565,Z565⟩,⟨(R Z1321 u122 122),(R Z4135 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,(R Z2750 u125 125)⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,Z1502,(R u110 Z2154 110),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3995,Z1000,Z1000⟩,(R u65 Z1682 65),(R u112 Z2413 112)⟩,⟨⟨Z434,Z3610,Z434,Z434⟩,⟨Z1187,Z4081,Z1187,Z1187⟩,Z1828,Z2613⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1418,(R Z4158 u53 53),Z1418,Z1418⟩,(R u71 Z1999 71),Z2783⟩,⟨⟨(R u1 Z800 1),Z3925,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1523,(R Z2221 u123 123),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3458,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),(R Z4013 u63 63),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,(R u112 Z2466 112)⟩,⟨⟨Z473,Z3645,Z473,Z473⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4099,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1852,(R Z2646 u123 123)⟩,⟨⟨(R Z656 u46 46),Z3830,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1454 u61 61),Z2049,Z2803⟩,⟨⟨Z868,Z3941,Z868,Z868⟩,Z1562,Z2264,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z3965,Z921,Z921⟩,(R (R Z1613 u28 28) u64 64),Z2315⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R u121 Z2531 121)⟩,⟨⟨Z529,Z3715,Z529,Z529⟩,⟨(R Z1294 u58 58),Z4121,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1921 6),Z2693⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R u121 Z2106 121),Z2846⟩⟩,⟨⟨⟨Z161,Z3352,Z161,Z161⟩,⟨Z982,Z3981,Z982,Z982⟩,(R u1 Z1650 1),(R u110 Z2372 110)⟩,⟨⟨(R u65 Z405 65),Z3574,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4054,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,Z2583⟩,⟨⟨Z576,Z3757,Z576,Z576⟩,⟨(R (R u27 Z1343 27) u28 28),(R Z4139 u63 63),(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u7 Z1968 7),Z2764⟩,⟨⟨(R Z763 u48 48),Z3911,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1509,Z2181,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3410,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4001,Z1004,Z1004⟩,Z1693,(R u112 Z2418 112)⟩,⟨⟨Z443,Z3616,Z443,Z443⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,Z1836,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,⟨(R Z1422 u91 91),Z4162,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z2004 71),Z2787⟩,⟨⟨(R u1 Z808 1),(R Z3929 u53 53),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3472,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4018,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R u112 (R u110 Z2474 110) 112)⟩,⟨⟨(R u27 Z480 27),Z3654,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4103,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1879,Z2677⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3839,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1459,Z2064,Z2812⟩,⟨⟨Z886,Z3945,Z886,Z886⟩,Z1570,(R u112 Z2268 112),(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z896 u81 81),Z3952,(R Z896 u81 81),(R Z896 u81 81)⟩,(R Z1583 u91 91),(R Z2298 u46 46)⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨(R u27 Z493 27),Z3665,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u121 Z1249 121),Z4109,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,Z2682⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3859,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1471,(R u57 Z2076 57),Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3324,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,(R Z3970 u53 53),Z951,Z951⟩,Z1630,(R u112 (R u110 Z2359 110) 112)⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4042,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,Z2551⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3722,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1303,(R Z4127 u53 53),Z1303,Z1303⟩,(R u70 Z1941 70),Z2698⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2126,Z2856⟩⟩,⟨⟨⟨Z188,Z3375,Z188,Z188⟩,⟨Z989,Z3988,Z989,Z989⟩,Z1661,Z2395⟩,⟨⟨Z421,Z3589,Z421,Z421⟩,⟨Z1168,Z4060,Z1168,Z1168⟩,Z1812,(R Z2591 u122 122)⟩,⟨⟨Z586,Z3778,Z586,Z586⟩,⟨(R (R u27 Z1348 27) u59 59),Z4151,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1977 7),Z2770⟩,⟨⟨Z777,Z3916,Z777,Z777⟩,Z1514,(R (R Z2194 u44 44) u59 59),Z2898⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3434,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,(R Z4006 u53 53),Z1045,Z1045⟩,Z1701,Z2424⟩,⟨⟨Z459,Z3627,Z459,Z459⟩,⟨Z1207,Z4091,Z1207,Z1207⟩,Z1844,Z2630⟩,⟨⟨Z633,Z3823,Z633,Z633⟩,⟨Z1431,(R Z4167 u63 63),Z1431,Z1431⟩,(R Z2033 u48 48),Z2793⟩,⟨⟨Z850,Z3934,Z850,Z850⟩,Z1536,Z2257,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3257,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z903 27),Z3956,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1589,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4028,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1745,(R u57 Z2503 57)⟩,⟨⟨Z513,Z3691,Z513,Z513⟩,⟨Z1269,Z4113,Z1269,Z1269⟩,(R Z1900 u69 69),Z2686⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),(R u57 Z2083 57),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z3974,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R Z1637 u128 128),(R u110 Z2363 110)⟩,⟨⟨(R u1 Z385 1),Z3563,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1139 71),Z4046,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,⟨(R Z1318 u122 122),(R Z4131 u63 63),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u110 (R u70 Z1949 70) 110),Z2745⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R (R Z2142 u46 46) u58 58),Z2862⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3382,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z994,Z3992,Z994,Z994⟩,(R u65 Z1676 65),(R u112 Z2410 112)⟩,⟨⟨Z428,Z3598,Z428,Z428⟩,⟨Z1178,Z4078,Z1178,Z1178⟩,(R (R Z1823 u44 44) u52 52),Z2606⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,⟨Z1415,Z4155,Z1415,Z1415⟩,(R u71 Z1993 71),Z2780⟩,⟨⟨Z786,Z3920,Z786,Z786⟩,Z1519,Z2218,Z2908⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4010,Z1057,Z1057⟩,Z1710,(R u112 (R u110 Z2462 110) 112)⟩,⟨⟨Z468,Z3641,Z468,Z468⟩,⟨Z1214,Z4096,Z1214,Z1214⟩,Z1849,Z2643⟩,⟨⟨(R u6 Z644 6),Z3827,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),Z2043,Z2800⟩,⟨⟨Z860,(R Z3938 u63 63),Z860,Z860⟩,(R u27 Z1545 27),(R u112 Z2261 112),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3261 u125 125) u128 128),Z35,Z35⟩,⟨Z911,Z3960,Z911,Z911⟩,(R (R Z1609 u28 28) u64 64),(R u110 Z2307 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4032,Z1105,Z1105⟩,Z1751,(R u121 Z2522 121)⟩,⟨⟨(R Z526 u91 91),Z3710,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4118 u53 53),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u6 Z1912 6),Z2690⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,(R u121 Z2100 121),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,(R Z3978 u63 63),Z978,Z978⟩,(R u1 Z1644 1),(R u112 (R u110 Z2368 110) 112)⟩,⟨⟨(R u65 Z399 65),Z3569,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4051,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,Z2571⟩,⟨⟨Z570,Z3752,Z570,Z570⟩,⟨(R u27 Z1333 27),Z4136,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1962 7),(R Z2751 u125 125)⟩,⟨⟨Z745,Z3906,Z745,Z745⟩,Z1505,(R u110 Z2161 110),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z3996,Z1001,Z1001⟩,(R u65 Z1684 65),(R u112 Z2414 112)⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,⟨Z1191,Z4083,Z1191,Z1191⟩,Z1830,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z609,Z3791,Z609,Z609⟩,⟨Z1419,(R Z4159 u53 53),Z1419,Z1419⟩,(R u71 Z2000 71),Z2784⟩,⟨⟨(R u1 Z802 1),Z3926,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,(R Z2222 u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),(R Z4014 u63 63),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R u112 Z2468 112)⟩,⟨⟨Z474,Z3651,Z474,Z474⟩,⟨(R u57 Z1223 57),Z4100,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1854,Z2674⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R u112 Z2051 112),Z2804⟩,⟨⟨Z870,Z3942,Z870,Z870⟩,Z1563,Z2265,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3966,Z931,Z931⟩,Z1614,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4037,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,(R Z2537 u81 81)⟩,⟨⟨Z532,Z3716,Z532,Z532⟩,⟨Z1296,(R Z4122 u63 63),Z1296,Z1296⟩,(R u6 Z1924 6),Z2694⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R u121 Z2107 121),Z2847⟩⟩,⟨⟨⟨Z162,Z3353,Z162,Z162⟩,⟨Z984,Z3982,Z984,Z984⟩,(R u1 Z1653 1),(R u110 Z2374 110)⟩,⟨⟨(R u65 Z408 65),Z3575,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,Z2586⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4147,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u7 Z1971 7),Z2765⟩,⟨⟨(R u112 Z769 112),Z3912,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1510,Z2185,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3415,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4002,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1695,Z2419⟩,⟨⟨Z450,Z3617,Z450,Z450⟩,⟨Z1198,Z4087,Z1198,Z1198⟩,Z1837,(R Z2620 u59 59)⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,⟨(R Z1423 u91 91),Z4163,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2005,Z2788⟩,⟨⟨(R u1 Z811 1),(R Z3930 u53 53),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,Z2253,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3473,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z4019,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨Z481,Z3656,Z481,Z481⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4104,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1881,Z2678⟩,⟨⟨(R u70 Z670 70),Z3840,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,(R u57 Z2067 57),Z2813⟩,⟨⟨Z889,Z3946,Z889,Z889⟩,Z1575,Z2269,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
