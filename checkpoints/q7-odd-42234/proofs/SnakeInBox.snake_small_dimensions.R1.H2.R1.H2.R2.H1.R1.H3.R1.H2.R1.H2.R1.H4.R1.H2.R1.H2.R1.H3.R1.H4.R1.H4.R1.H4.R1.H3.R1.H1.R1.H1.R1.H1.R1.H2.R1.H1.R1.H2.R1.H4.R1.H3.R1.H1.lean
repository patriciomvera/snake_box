import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522857) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 136351522422836) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969646010416) (lf 15504007331)) (node (node (lf 385041) (lf 3424599) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 12101532530700077023300) (lf 1117024664621220008)) (node (node (lf 10256524826167014998022) (lf 57349) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1482931) (lf 16040714439) (lf 9372026984762097385646)) (node (node (lf 14832378013) (lf 1106044) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 977398781112287384) (lf 17249059064))) (node (node (node (lf 873787397950718084) (lf 3522869) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503532199) (lf 126457259802696) (lf 15503532199) (lf 15503532199)) (lf 15235375299) (lf 13208337187768711561254)) (node (node (lf 270353) (lf 3359079) (lf 270353) (lf 270353)) (lf 12684992683) (lf 128107668906181) (lf 925803)) (node (node (lf 10330428896601853558792) (lf 13422362629) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363446580124630417428) (lf 5839167571) (lf 1153054011328954544)) (node (node (lf 10805829783) (lf 14362484822) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 6241869909) (lf 3383707))) (node (node (node (lf 1237127) (lf 3522881) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 128657222615126) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7822338331541218279556) (lf 8121032807)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 129207314784459) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 1015813) (lf 50031738707987) (lf 50031738707987)) (lf 12819308711) (lf 1531274456545771540) (lf 141303956185305)) (node (node (lf 88521156264080) (lf 98966247473176) (lf 88521156264080) (lf 88521156264080)) (lf 4094074925) (lf 745559) (lf 3178773))) (node (node (node (lf 368645) (lf 3162443) (lf 368645) (lf 368645)) (node (lf 8560118009301034123400) (lf 131957099724906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520195) (lf 62129453998121)) (node (node (lf 83418980840616371454885892) (lf 3506553) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7583703085) (lf 13758980293) (lf 132507192090831)) (node (node (lf 2214830107) (lf 13422878792) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 119311441649815) (lf 8255266907)) (node (node (lf 12013887651) (lf 117659019165736) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 12913288354633530064926) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (node (lf 810742502202318980) (lf 116560715481146) (lf 810742502202318980) (lf 810742502202318980)) (lf 1441184869865881632) (lf 7047241765)) (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 12101532530700077006856) (lf 7181262891)) (node (node (lf 10671562903) (lf 139269) (lf 10671562903) (lf 10671562903)) (lf 1532083) (lf 7583965263) (lf 13577312605488242360368)) (node (node (lf 8117414157133615939732) (lf 10201735192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 67624059232283) (lf 1794139) (lf 3187075))) (node (node (node (lf 303109) (lf 3506491) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 13422788680) (lf 15503581351) (lf 15503581351)) (lf 4899512387) (lf 128108608643239)) (node (node (lf 1319057) (lf 3506535) (lf 1319057) (lf 1319057)) (lf 846773498580123812) (lf 8560226109437932765320) (lf 876589)) (node (node (lf 119307280507029) (lf 14362001413) (lf 119307280507029) (lf 119307280507029)) (lf 99517816152213) (lf 6107619411) (lf 811091)) (node (node (lf 12819095703) (lf 15436226662) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 68725718605853) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 139652339056726) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 62129454243913)) (node (node (lf 801725406134829203) (lf 3359091) (lf 801725406134829203) (lf 801725406134829203)) (lf 11745452199) (lf 129207314768067) (lf 69826572574767)) (node (node (lf 120407194837147) (lf 1187847) (lf 120407194837147) (lf 120407194837147)) (lf 12819259543) (lf 121510599237781) (lf 140754200363192)) (node (node (lf 3422855203) (lf 117657945423896) (lf 3422855203) (lf 3422855203)) (lf 8389107741) (lf 712783) (lf 3211543))) (node (node (node (lf 9887797121271134814212) (lf 3211601) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 136355548954736) (lf 58827831894059) (lf 58827831894059)) (lf 118211393151171) (lf 132506789404841)) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 14832738501) (lf 132507192058031)) (node (node (lf 2214830101) (lf 14362402902) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 118761685827734) (lf 8389369917)) (node (node (lf 29139809902627) (lf 131952670539816) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 6241787937) (lf 3522851)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 128655343566906) (lf 56628003266595) (lf 56628003266595)) (lf 5033746499) (lf 860229)) (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (lf 3288703013) (lf 119311039013063) (lf 131407411962027)) (node (node (lf 118208171532435) (lf 10200743941) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 7583965257) (lf 141303419363537)) (node (node (lf 270367) (lf 12080783412) (lf 270367) (lf 270367)) (lf 94905178115550791936065562) (lf 121510733373595) (lf 3260675))) (node (node (node (lf 1351813) (lf 3277119) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 126458065109076) (lf 31338833174565) (lf 31338833174565)) (lf 46734412161093) (lf 131407143297191)) (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 1663051) (lf 8389533773)) (node (node (lf 6789122479188201341064) (lf 15435874309) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 6107586579) (lf 1859763)) (node (node (lf 2214846489) (lf 16107315312) (lf 2214846489) (lf 2214846489)) (lf 4094124077) (lf 8389369933) (lf 3293453))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 8121098345)) (node (node (lf 46731190509587) (lf 3506547) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 5167996997) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 10201653272) (lf 102815008776339) (lf 102815008776339)) (lf 101167016493206) (lf 120960776315028) (lf 1153058409375531192)) (node (node (lf 87650737709102135901454371) (lf 131951596797976) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 1040415) (lf 3408153))) (node (node (node (lf 1286277) (lf 3375445) (lf 1286277) (lf 1286277)) (node (lf 10994736881380318609451) (lf 139654620758136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 117110136316053) (lf 3506557) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026295952) (lf 647243) (lf 131407411994831)) (node (node (lf 6241361941) (lf 15436144742) (lf 6241361941) (lf 6241361941)) (lf 16711622837) (lf 119311441764505) (lf 8523735103)) (node (node (lf 29140078370853) (lf 102266661453876) (lf 29140078370853) (lf 29140078370853)) (lf 17114325179) (lf 876643) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 139650460008506) (lf 11342766243) (lf 11342766243)) (lf 13624713411) (lf 1892455)) (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 368677) (lf 128106595147913) (lf 130857656139946)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 31339638464533) (lf 132505178579145) (lf 1153054011731804368)) (node (node (lf 4228112407) (lf 13422960712) (lf 4228112407) (lf 4228112407)) (lf 103916399648939) (lf 120960977551514) (lf 3449251))) (node (node (node (lf 188423) (lf 3408193) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 14228095060) (lf 57727649128457) (lf 57727649128457)) (lf 97926090784102505085681668) (lf 1071984270166769830)) (node (node (lf 1812127763) (lf 3162479) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 120410416455883) (lf 13429788193594112835628)) (node (node (lf 7969822190145161576584) (lf 16107044869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 51132995624981) (lf 206716307046456)) (node (node (lf 270365) (lf 1187964) (lf 270365) (lf 270365)) (lf 33539064504349) (lf 121510733455565) (lf 3244303))) (node (node (node (lf 237585) (lf 3424585) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98530627489893313900199942) (lf 8121032745)) (node (node (lf 46732801155093) (lf 3408249) (lf 46732801155093) (lf 46732801155093)) (lf 3288719401) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 837756402579759250) (lf 12080701492) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 1761367) (lf 8389615675)) (node (node (lf 15235063971) (lf 98967321215016) (lf 15235063971) (lf 15235063971)) (lf 103915929829532) (lf 8523571279) (lf 3522841))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (lf 129205167038635) (lf 8486466157489704943750) (lf 1117024664621465800)) (node (node (lf 7822230220957683957892) (lf 3408255) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 14027448523) (lf 140203773452495)) (node (node (lf 12684861595) (lf 16107233392) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 136903762026697) (lf 140754603065534)) (node (node (lf 88253503491431971867082756) (lf 119858847760436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325151) (lf 6913024067) (lf 3408169))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 774711505958748292) (lf 12080611380) (lf 774711505958748292) (lf 774711505958748292)) (lf 1441185969646010400) (lf 15772442819)) (node (node (lf 647185) (lf 3473751) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 12101424440460528091144) (lf 1925227)) (node (node (lf 10256777031044682629126) (lf 1105925) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550840499) (lf 1071971074416656582) (lf 9372022478413690945710)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 1117012018962530456) (lf 17249059056))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 128656283091016) (lf 11745419427) (lf 11745419427)) (lf 1017924579749298371) (lf 13208364209916567142438)) (node (node (lf 401425) (lf 3408231) (lf 401425) (lf 401425)) (lf 11879686309) (lf 128106595131529) (lf 8389533803)) (node (node (lf 10330428900450345598984) (lf 13422862408) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464594523139899412) (lf 6107603027) (lf 1007715)) (node (node (lf 12819112095) (lf 14630469649) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 8389369947) (lf 3178761))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 131955757547606) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 918844288368394372) (lf 7047274569)) (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 120410416439491) (lf 62129856897103)) (node (node (lf 10404224882845128286226) (lf 1089660) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819308695) (lf 1531270608053633044) (lf 141303956185273)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 4094074909) (lf 745551) (lf 3195157))) (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393167559) (lf 66527500509225)) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (lf 7583703081) (lf 14832738507) (lf 132507192090799)) (node (node (lf 1946378261) (lf 14227767303) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 14497276102) (lf 8255266875)) (node (node (lf 15235113123) (lf 119858042454056) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 761937) (lf 3490077)))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 811077)) (node (node (lf 1433745) (lf 3342687) (lf 1433745) (lf 1433745)) (lf 3288703019) (lf 114912455614661) (lf 61030076801067)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 1466531) (lf 5436448841) (lf 141303419363561)) (node (node (lf 1302559) (lf 11274616849) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665770) (lf 6241869907) (lf 3195139))) (node (node (node (lf 565253) (lf 3522875) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 139651399532616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412128323) (lf 131407143526599)) (node (node (lf 1450129) (lf 3539303) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 8560262138234951729288) (lf 1024113)) (node (node (lf 119307817394327) (lf 14362386518) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447573) (lf 5839151171) (lf 811059)) (node (node (lf 855771900802187414) (lf 15704342545) (lf 855771900802187414) (lf 855771900802187414)) (lf 855786745484361882) (lf 6241820749) (lf 3195149))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 126458467762266) (lf 101716168335497) (lf 101716168335497)) (lf 47833655337027) (lf 66527500755017)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 981897982156300482) (lf 69826438324327)) (node (node (lf 102814874558611) (lf 1105937) (lf 102814874558611) (lf 102814874558611)) (lf 12819161239) (lf 121510330671253) (lf 140754200232120)) (node (node (lf 2886000675) (lf 119856968712216) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 1040471) (lf 3227927))) (node (node (node (lf 1286289) (lf 3342673) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 16107143280) (lf 58827831861283) (lf 58827831861283)) (lf 127007486173379) (lf 136904835915977)) (node (node (lf 117110136283283) (lf 3391869) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 990906280989769924) (lf 140203907735759)) (node (node (lf 4093911069) (lf 14630469639) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 14430027926) (lf 1711436586065559612)) (node (node (lf 2751766563) (lf 136350717116456) (lf 2751766563) (lf 2751766563)) (lf 11732696719070832476190) (lf 193520221159456) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 10846892702916925472774) (lf 131953878499386) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5570617411) (lf 860197)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (lf 4094042157) (lf 128107132035271) (lf 131407411765419)) (node (node (lf 14429642899) (lf 10201636888) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 101553901283135817486237712) (lf 141303419363505)) (node (node (lf 2080595991) (lf 12482723857) (lf 2080595991) (lf 2080595991)) (lf 94905178124557991190806554) (lf 14765744330) (lf 3326211))) (node (node (node (lf 1613957) (lf 3309887) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 128657088397396) (lf 26940786663433) (lf 26940786663433)) (lf 5167980613) (lf 1071984270166999238)) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 12175256455500821782594) (lf 8389533741)) (node (node (lf 7969714099905612644488) (lf 15436128358) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571348) (lf 102157552558725185994768402) (lf 1851570)) (node (node (lf 270367) (lf 16643981329) (lf 270367) (lf 270367)) (lf 4094124061) (lf 8389369885) (lf 3326221))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 14630748250) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 7584161865)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 630859) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 11274616839) (lf 120407194820755) (lf 120407194820755)) (lf 104465954029718) (lf 118761551593620) (lf 8523849851)) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (lf 103916332548268) (lf 6107619407) (lf 3424537))) (node (node (node (lf 1417349) (lf 3391829) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 17046683772) (lf 129204361732267) (lf 129204361732267)) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 647239) (lf 131407411994799)) (node (node (lf 6241624093) (lf 15704342535) (lf 6241624093) (lf 6241624093)) (lf 12416524441) (lf 136903762043081) (lf 1720444884832075838)) (node (node (lf 3020234789) (lf 109963242962996) (lf 3020234789) (lf 3020234789)) (lf 140200551866543) (lf 811075) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 116561655005256) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 13208364209916567371846)) (node (node (lf 927837191354318982) (lf 3457381) (lf 927837191354318982) (lf 927837191354318982)) (lf 499757) (lf 119311039013061) (lf 130857655943338)) (node (node (lf 31338296188951) (lf 12080685108) (lf 31338296188951) (lf 31338296188951)) (lf 33538661720085) (lf 941365585509941392) (lf 1153054011731804336)) (node (node (lf 253975) (lf 14227767313) (lf 253975) (lf 253975)) (lf 103916399648923) (lf 120960977551514) (lf 3482023))) (node (node (node (lf 319495) (lf 3440961) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 139652204838996) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 1071983720075411622)) (node (node (lf 3422773267) (lf 3244399) (lf 3422773267) (lf 3422773267)) (lf 4228243495) (lf 129206509478091) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 16107217008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819308723) (lf 46734814781461) (lf 25233924152)) (node (node (lf 270361) (lf 17046683665) (lf 270361) (lf 270361)) (lf 68723570860085) (lf 121510733455517) (lf 3260687))) (node (node (node (lf 368657) (lf 3457353) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 136354877866086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217785703672605851654) (lf 7047028777)) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688745) (lf 630853) (lf 110621361578709332567638062)) (node (node (lf 981871590655615122) (lf 12482723847) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 5839151175) (lf 8523833451)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 8523571231) (lf 3162395))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 1646665) (lf 1117024664621465768)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 14027448519) (lf 140203773452463)) (node (node (lf 14832345243) (lf 16643981319) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 119311307448473) (lf 17181958334)) (node (node (lf 95119098552483) (lf 126455917625396) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 6913024035) (lf 3424553))))) (node (node (node (node (node (lf 548871) (lf 3195179) (lf 548871) (lf 548871)) (node (lf 810740302977712260) (lf 139650057355316) (lf 810740302977712260) (lf 810740302977712260)) (lf 1441185969645944864) (lf 15772442787)) (node (node (lf 385055) (lf 3391835) (lf 385055) (lf 385055)) (lf 1053937981860438178) (lf 12101532526851584983048) (lf 7449960523)) (node (node (lf 10268893331) (lf 1089543) (lf 10268893331) (lf 10268893331)) (lf 12148170915) (lf 1712209) (lf 1974385)) (node (node (lf 14832345237) (lf 17046757502) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 1117012018962432152) (lf 17249009904))) (node (node (node (lf 73733) (lf 3391803) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 131954818023496) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 13208364209366475784230)) (node (node (lf 663569) (lf 3424615) (lf 663569) (lf 663569)) (lf 12685025453) (lf 8560262142083443769540) (lf 1024107)) (node (node (lf 10330428900450345582600) (lf 14227767301) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608667668) (lf 5704933443) (lf 1007699)) (node (node (lf 10671579287) (lf 14630920282) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 68725718605909) (lf 3211529))) (node (node (node (lf 1630343) (lf 3359043) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 136353804124246) (lf 97318121824421) (lf 97318121824421)) (lf 954875284410613892) (lf 7047274537)) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 129206509461699) (lf 62129856897071)) (node (node (lf 10404368998033204142098) (lf 17046683653) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416508055) (lf 1531274456545656852) (lf 141303956054201)) (node (node (lf 2617548835) (lf 109961363914776) (lf 2617548835) (lf 2617548835)) (lf 8389107765) (lf 1040475) (lf 3227925))) (node (node (node (lf 630813) (lf 3342667) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 15704490090) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 14027432133) (lf 140203907735783)) (node (node (lf 4093878299) (lf 14228185172) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 14497276054) (lf 8255135803)) (node (node (lf 8338730055520019054755) (lf 126455112319016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 761889) (lf 3522845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 119859250413626) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 811045)) (node (node (lf 1695889) (lf 3408225) (lf 1695889) (lf 1695889)) (lf 3020251173) (lf 128106595147973) (lf 109412288176132714901618730)) (node (node (lf 14429659287) (lf 1089553) (lf 14429659287) (lf 14429659287)) (lf 1466515) (lf 62127843418185) (lf 132507192074449)) (node (node (lf 2214846491) (lf 11275477032) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 51133398278171) (lf 3219847))) (node (node (node (lf 1122437) (lf 3178813) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (lf 5167947843) (lf 131407143526567)) (node (node (lf 1712273) (lf 3359083) (lf 1712273) (lf 1712273)) (lf 3288719403) (lf 8560262142083443769480) (lf 925773)) (node (node (lf 119309428007063) (lf 14630469637) (lf 119309428007063) (lf 119309428007063)) (lf 103915996881045) (lf 5839151123) (lf 679987)) (node (node (lf 1318945) (lf 15704662122) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 8389369941) (lf 3244301))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 128657491050586) (lf 128105521160359) (lf 128105521160359)) (lf 56629748359235) (lf 66527500754985)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 1053955576194228418) (lf 61030076833871)) (node (node (lf 120407060603027) (lf 1187975) (lf 120407060603027) (lf 120407060603027)) (lf 104465954128038) (lf 120960776315076) (lf 136904768684216)) (node (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (lf 95509714816837451367415836) (lf 712735) (lf 3277079))) (node (node (node (lf 1417361) (lf 3195219) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 139654083887216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023044291) (lf 136904835915945)) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 1695823) (lf 140203907735727)) (node (node (lf 6241394717) (lf 14630838362) (lf 6241394717) (lf 6241394717)) (lf 12416622761) (lf 119311441764553) (lf 2089087)) (node (node (lf 3020202019) (lf 11275305000) (lf 3020202019) (lf 3020202019)) (lf 12819325103) (lf 1859683) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 136351925076026) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 97322144410151951708749891) (lf 565285)) (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 401453) (lf 114912455614601) (lf 129207851638955)) (node (node (lf 14429708439) (lf 11274616837) (lf 14429708439) (lf 14429708439)) (lf 33538661834773) (lf 132505178595533) (lf 141303419314385)) (node (node (lf 4228112411) (lf 12483436602) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 120960977551514) (lf 3350935))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 131955623329876) (lf 31339370061861) (lf 31339370061861)) (lf 5704851525) (lf 1071984270166999206)) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 12175328513094859710530) (lf 1024077)) (node (node (lf 7969822190145161576596) (lf 15704342533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 1744981) (lf 2039929)) (node (node (lf 2214830105) (lf 16644186232) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 68725718556749) (lf 3162383))) (node (node (node (lf 7379382255801213173892) (lf 3375433) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 139652607492186) (lf 128104447385737) (lf 128104447385737)) (lf 56630687883331) (lf 7584161833)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 6241787981) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 11275395112) (lf 120409073901723) (lf 120409073901723)) (lf 104465551376534) (lf 120960574849172) (lf 8389615723)) (node (node (lf 11476967587) (lf 10201563160) (lf 11476967587) (lf 11476967587)) (lf 103916332548252) (lf 8523571287) (lf 3473689))) (node (node (node (lf 1679493) (lf 3424597) (lf 1679493) (lf 1679493)) (lf 102815948431523) (lf 8486466154191170060422) (lf 132506789159081)) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 7449731143) (lf 140203773485263)) (node (node (lf 85837127663781805736280084) (lf 15704580202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622825) (lf 119311441666201) (lf 141304358887615)) (node (node (lf 3557105701) (lf 116560312827956) (lf 3557105701) (lf 3557105701)) (lf 140200551866527) (lf 811043) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 117661166649416) (lf 11745435815) (lf 11745435815)) (lf 13624729795) (lf 13208364209916567371814)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 128107132035269) (lf 129207784521898)) (node (node (lf 84626873552489231146975240) (lf 12482723845) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782372) (lf 1080978823360118928) (lf 1085498367650955440)) (node (node (lf 516127) (lf 14228267092) (lf 516127) (lf 516127)) (lf 103916399583387) (lf 14698496154) (lf 3514795))) (node (node (node (lf 581639) (lf 3473729) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 119861129461846) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747289283) (lf 1908841)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 120410282221763) (lf 62129856929895)) (node (node (lf 1269787) (lf 16643981317) (lf 1269787) (lf 1269787)) (lf 12416606375) (lf 51132995510293) (lf 206716307046456)) (node (node (lf 88521290514576) (lf 17046839422) (lf 88521290514576) (lf 88521290514576)) (lf 68723570860077) (lf 121510666272924) (lf 3293455))) (node (node (node (lf 630801) (lf 3490121) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 15436054630) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113812943986883) (lf 66528037642313)) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703087) (lf 761933) (lf 132507192090855)) (node (node (lf 981886983952629915) (lf 12483354682) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639541) (lf 5839052823) (lf 8523833435)) (node (node (lf 12013854883) (lf 109962437656616) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 8523538511) (lf 3195163))) (node (node (node (lf 918828892453732484) (lf 3359063) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361715875) (lf 57729796874311) (lf 1080992019110232232)) (node (node (lf 47830433718291) (lf 3473791) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 13893198023) (lf 8855513644349823500462)) (node (node (lf 10805813397) (lf 16644104312) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 136903762026649) (lf 17114710206)) (node (node (lf 99517145063587) (lf 128654940913716) (lf 99517145063587) (lf 99517145063587)) (lf 4094107681) (lf 15772475619) (lf 3457321))))) (node (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 109963645616186) (lf 810742502000967812) (lf 810742502000967812)) (lf 1441185969377509408) (lf 1053968771877191842)) (node (node (lf 9961593105864873607174) (lf 3277151) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 12101532530700077023240) (lf 7181459499)) (node (node (lf 118207768879251) (lf 1106053) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 5436465225) (lf 62129856716849)) (node (node (lf 14832607389) (lf 10200743953) (lf 14832607389) (lf 14832607389)) (lf 33539064487979) (lf 1117012018828214424) (lf 3162371))) (node (node (node (lf 172037) (lf 3440955) (lf 172037) (lf 172037)) (node (lf 15503515811) (lf 136352864600136) (lf 15503515811) (lf 15503515811)) (lf 46734143692867) (lf 128108608643271)) (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 7969930299079227113608) (lf 876621)) (node (node (lf 101715094462613) (lf 14228168788) (lf 101715094462613) (lf 101715094462613)) (lf 103915996995733) (lf 5704933395) (lf 1007667)) (node (node (lf 12819095707) (lf 15435874321) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 68725718605901) (lf 3227913))) (node (node (node (lf 1122313) (lf 3490115) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 14362312790) (lf 92919941079177) (lf 92919941079177)) (lf 954875284611965060) (lf 66528037642343)) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 129207314800843) (lf 69826572574799)) (node (node (lf 102815008792731) (lf 17046741118) (lf 102815008792731) (lf 102815008792731)) (lf 12819259559) (lf 121510599237829) (lf 140754200363224)) (node (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (lf 8389107757) (lf 745503) (lf 3277077))) (node (node (node (lf 630829) (lf 3178833) (lf 630829) (lf 630829)) (node (lf 32438747504683) (lf 139653681234026) (lf 32438747504683) (lf 32438747504683)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 14832771277) (lf 132507192058063)) (node (node (lf 6241361947) (lf 14362001415) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 118761685827734) (lf 8389615709)) (node (node (lf 1351717) (lf 128654135607336) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 663585) (lf 3359011)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 6644342821)) (node (node (lf 1302663) (lf 3440993) (lf 1302663) (lf 1302663)) (lf 368683) (lf 110514274869385) (lf 131407411962059)) (node (node (lf 10671546515) (lf 1187973) (lf 10671546515) (lf 10671546515)) (lf 12550824099) (lf 7583965261) (lf 132507192074417)) (node (node (lf 4228128799) (lf 12080021521) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550600218) (lf 104576584816600607743361050) (lf 3227907))) (node (node (node (lf 1220741) (lf 3244351) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 119860995244116) (lf 26940786663461) (lf 26940786663461)) (lf 5704818755) (lf 127008828350631)) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 8560262142083443753096) (lf 925741)) (node (node (lf 119309428007061) (lf 14630821978) (lf 119309428007061) (lf 119309428007061)) (lf 6936804533563976614036) (lf 6107586627) (lf 1666398938913718322)) (node (node (lf 2214846489) (lf 16107044881) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 6241820701) (lf 3260685))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 131956025983066) (lf 97318121808009) (lf 97318121808009)) (lf 47834058006599) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 3473779) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 1679437) (lf 61030076833839)) (node (node (lf 120409073885339) (lf 10200743943) (lf 120409073885339) (lf 120409073885339)) (lf 104465954128022) (lf 990910679573102740) (lf 1153058409375531192)) (node (node (lf 6644129827) (lf 128653061865496) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 1040463) (lf 3375385))) (node (node (node (lf 1679505) (lf 3227987) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 16644014200) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026328720) (lf 663631) (lf 140203773485287)) (node (node (lf 4093878293) (lf 15435874311) (lf 4093878293) (lf 4093878293)) (lf 12416622745) (lf 136903762043093) (lf 8523833455)) (node (node (lf 3557072931) (lf 139649252048936) (lf 3557072931) (lf 3557072931)) (lf 12819325087) (lf 843875) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 12483264570) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 1603338648525766692)) (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 4094009381) (lf 128107668906183) (lf 130857656139978)) (node (node (lf 7895918115861830975622) (lf 11275378728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 29140480991253) (lf 132505178595529) (lf 141303419314353)) (node (node (lf 253979) (lf 13422362641) (lf 253979) (lf 253979)) (lf 105016045559963) (lf 14765744282) (lf 3416479))) (node (node (node (lf 73735) (lf 3375425) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 136353669906516) (lf 57727649128485) (lf 57727649128485)) (lf 5704884293) (lf 1044962122311188646)) (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 12175328519692063703115) (lf 1024045)) (node (node (lf 7969822186296669536392) (lf 15704563818) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846776247694688404) (lf 51132995625029) (lf 25233924200)) (node (node (lf 2214830105) (lf 1015825) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 68725718556701) (lf 3211535))) (node (node (node (lf 7379454313395251101828) (lf 3408201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 128658296356966) (lf 128105521225897) (lf 128105521225897)) (lf 56630687948871) (lf 8121032777)) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 663629) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 12080021511) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 12013838499) (lf 139648178307096) (lf 12013838499) (lf 12013838499)) (lf 103916332482716) (lf 6107619359) (lf 3490073))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (lf 129204227498147) (lf 8486466157489772093574) (lf 136904835670185)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 909391) (lf 140203773485231)) (node (node (lf 10537361557) (lf 16107044871) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 136903762043033) (lf 17181958382)) (node (node (lf 3557138469) (lf 117659824472116) (lf 3557138469) (lf 3557138469)) (lf 17114325167) (lf 7181492323) (lf 3375401)))) (node (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 119860189937736) (lf 127005338443943) (lf 127005338443943)) (lf 15235342531) (lf 108202919607636519910162470)) (node (node (lf 139273) (lf 3539301) (lf 139273) (lf 139273)) (lf 11611234469) (lf 114912455598217) (lf 1071985919098699946)) (node (node (lf 10330428900450345598996) (lf 12483338298) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782356) (lf 1080978823225868432) (lf 1153054011731607728)) (node (node (lf 10805829787) (lf 14362001425) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 1810525) (lf 3547567))) (node (node (node (lf 1122439) (lf 3506497) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 126458199326806) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111747322053) (lf 7584161895)) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 129206375243971) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 16644087928) (lf 50031738724379) (lf 50031738724379)) (lf 12416606359) (lf 1531274456545771588) (lf 206716307046456)) (node (node (lf 88521290481808) (lf 92369177608216) (lf 88521290481808) (lf 88521290481808)) (lf 68723570860061) (lf 121510263619740) (lf 3326223))) (node (node (node (lf 237573) (lf 3539273) (lf 237573) (lf 237573)) (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118210990497987) (lf 66528037642281)) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 14027432139) (lf 140203907735787)) (node (node (lf 1286173) (lf 13422362631) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 1540278906820018198) (lf 8523833403)) (node (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 8523538463) (lf 3244315))) (node (node (node (lf 253969) (lf 3408215) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 44535120453641) (lf 1117020816129196200)) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (lf 11289668610479358230546) (lf 16040714443) (lf 9372026984762365821102)) (node (node (lf 12684894365) (lf 1015815) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 136903761928345) (lf 141304358969585)) (node (node (lf 99517413499043) (lf 131953475846196) (lf 99517413499043) (lf 99517413499043)) (lf 4094042145) (lf 15504007363) (lf 3506473))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c015802506ca245457e8749126218f433989390a222a245c1848895f30d5c3a5424586b6091448c83db16a909162b2856f124a15cc4908901128a1d041ab835b06ca246448a8ae106022bf41228930920300ac013877f128224e42d68b9891eb2e5c2a2482d90e623b444642458056009c4168939128216b42a2887110e621d43d087970f3223d444688ef0ee617ac3b586bb0a0a0eb438e8245066120b601580250a22192458e4801882e11ca3eec9290056009c01287dd0ade24940dd81250fa21e5c43985450b5a25023fdc4490ad51f7649487db81f615923dbc3710e991e360dd8124879b1e7c400438991ba1fea1c2c7cf0ed5017e47a87a1112a185a000c0fb004e00940c981bb070a000402f87b71279017e57c87db0f1220b402f835b123201865aa85cb128a0fc4580405f827a1c9c030805f0052009c01281250fa21f4c3cb8799103220ec190891916aa0f6c20183ad071224741e68ac50ea62512000c193070a2be43ee878d0f920004480810297032c9c56d438583760e145d1893c951300ac0148b048f6f0da45c04385837603ec3db83db16aa0e1448c47cf9512206a1c2c3db027a0d6c5cf83ad070a2acc48e47b7972a06ec0c980fb0f9e2ec44a287b717570d5c015802506b60d9448c891515c208843a489310c7a19dc4908aed9756114c57688a88f6f1f3c48589030efe250449c835b06ca246448a830115c22d541058221043a0fe41f889310136247427683b50f6e1e844508bab163618fc48489250af224842298b938c4217b439949098b5a2e4c5ab4837951221d23dbc05f121200044808837080a0b7404387b70f1a1f742e081449763172c5ca4baf8d822eb62f7861a975718f410582210cee24c44908453175317bc3104b658bde1b0431f861c8f9f009c01281250f9e1f4c3d0879911ea20ec5b24b5d844218d25adc02b00520094570837104161d2431e8b5d047e2d6c4904b9197222472562c30915892d9609e8403080e2ea44a2894116ca0ed41f8891c9753017c484800112021dcc2ee85d505662d825cac1bb172a2e8e1b48ba2974f1be43bb4ba588ce18ca5d1c027004a2e025d0c22116552e7e0148027004a04941928b9d970e1f425cac93d00be064c000890102061f243c687dd028a050c49480fb17292e6e167809a973315142888b9790ea17ac3cc888e972b00ac013894115ae0ed42d189250a8a2e4e43c876b0f3a23c25c8c3b512812e3e3328746971b0dc43a54b8b970e20e25c4c7d70f3a2e225aec029004a18f433b8b5c9713238439d4b8791da20625c2c64b0e792e0e42b889791da225a5c0c73b16ff04945bec8e116f7224c3eb4b7995061b045894b7796d61ce25bac6710e8d2dce365862496e31e6446d4b6f901a2db647287da96d7236c46e883a96d319dc58d4b6789ee1dca5b2c3ad078a0ed448c891d16c70c0c1d24b61810e05143db8b5f91ce1f7257cc05f00022be25aec23f12292d5e015802716ad2d6e242891508a608844984b5991be229c30e4b578a42150a5aac30106e20d3a5a9c3b50ed52d463cd87fc969f131c2ce4b4d8b5a15125a5cb450e752d26236856a968f1cf45a2c76b168723645a0c8ed11d52cfe2b7874c95fb0dd457e4b3d8ade1d2a57ec2210cda0d4457e846d14fd2cee2b9874696732b9411f4b3396660c7259bc4c90b3920863cf882096632cc44394b358f4223d43b94b3390322cc63cb8b2f91b21cea596c73d11b223b440c832096570c041b6835096531e7443c4b278a86226c4638876964b0c84591c8791126207a590c857163f23b44394b1d8d8212243b98b1110a92c6e1bd874c96330c8458bc617162b2af440e4b138ee6235c588c8f711e92c2e2f78b0a961f186c586cadd11ad2c2e01580290c2e2b2c39e4b098b461daa583c4510c352c162f786169607216c46388de960324743ac894095ff235c39d4afd9206008c57dc30d061600823f8c8d50fe12be60a1876502892bde1c58af58f42208a579c90b12060fbc1f6809a95e300a4013832095df119c5734ae595ca1ff2576c48510bb1e7442e4aeb88ae13dc30d485191aa2142574c4490c352b9e2b6856695cb1e6c46f873c95c71cf4564cac910312b86180837106a1202645e880895bf0bd41dd831c95bb23dc4504adb886a185a56cc1870b7a138c34e4ad78ade1592569c50115a52b56140869e915b23dc4564ad385a6026a568c77f0eed2b3e3008020959b17c4346439b8736165a565c897159323b446c48a7918e229a563c0cb0a812b161f883a495870fd43be4ab78f522ada560c18707492afe0ab8596957b1e6c44d4abb8e4a2ae621a853e956f1abc0344ab587e21df2559c30907492ac62fe8732955f034c2a04aad8c7a1d1a555c61d04160d5254bc00d03ee2a5a554c30f06220082553c5750acd2a9618483a295471edc3d5c0690f1a1eaa550c78901a61e1e3c3800c953f180c264869c953b180c30280209537036c54cc00d152f01a43c388e50f512a563da88e510cd2a4e263859294ff1cc453f4a9188ce158a547c4c308452a3600680870f16239c3db4a8b8f6e021a544c79911dd2a1e20d84190d2d2a1608685669507191c39c4a8188ce29fe110863694fb194439c4a7b81e2154a53cc6470e6d29de53b8a5b0c7e29a253bc6410ca2296253ac02f018205dc0ac808900f9) (ReplayFast.packedGroup 6 0x21a587cb0f0e6d32f65a18736997701ac03785bc9973144465bc1bb0bd532ce18087329123224c448479787e21e5a554c01d02ae30ea3d0c4a713311a464a6890f0d221ccc6128aa88f2f1e5c3d08cb3196b1b7c3be4cb3954a022c036828503c632be0f087328f431e5c045808900da01ac3be830907460e943d0815b003632bc39947a182ae1e843994cb197da2f7a612c4c90b3a0e8454f479780da01ac3cb830307b11e5e036806b0f2e0f62450cc9913711e86046808b129a243c5678a9d0df91e5e4dc83ad0b3e1df439986bb196226d43c286e50dbe26b43aa876b11d223ac3d087971142236461289a90bda0d3410586410c3932c6046808b129a243c3bf8b5506e20d3431686fd0d222a7406183aa995f1a441424cad8e621a5a5a9c75916a532ae3ac8bde9907320c654c6df17cd329e1f88778994b19d44c64ca381e204ea650caf90ed5327e3c0871e98b302b4053863d0cae316264ec6ab1371326e35089ac99331aac4d84c979682223264ac7830e8d324e05480a7021a32461bb8138991f0084567830b0e65323635e8c8b8bee186a644c4491899321e0758336990b02a4053835706d22624086857102712f1e0868bc6990702b4055871e990307d430b4c7f8d220eaa44dc577113531f6559899498f702b4055871c98f302b40538c7788ce19ac2b984ac98eb15cc3a64c7381b20c82638c8fb114b23744524c6f83ea0c7458a8ada96632cc42a04c6d8bfa1a5a635c10d131131a61b4873a98cf006c00e860698cb0dc44c84c63820a03223d4c7a90d5201a2567c94d121e17fc5674c5b894e316a630c0a9014e0d5c1b481391311317e1d6876a98bb0b8c1204c5b886a266262cc4af1331315e43e88d698ab198c39e4c5382660d0c09d4c518a4214fa627c6fd0eed313635d861a989702ac053837517b131261ba8350988f195c5e08ada988b172c4de4c4386f61d22620c5210a8130fe113863a987b089c31b4c3b899a167261cc3e1186f06ec2014c3580360074420c6070e651e7e3cf884098671b2c30d4c31837601241b28124985f06ec08f4c1d86e23072601c0ab014e300a616c6410e6d30ae2298620982318f43288c10985318f439b4c278d961872612c3570e75308e32c8736984310a42258484983f14ac3c34c1d86020cc260dc59f183310942aa4c178b5e305629285271531304e0658bb298232fac4d84c0f9292242c04e80cf01ae2a62606c66517d5302e35d871c981306d406a811e980f0f6c1aa4c05801a1fbc3c5c8e70f152a8e5518086852f0a5c148840898070dd41314c018d1a134c2594bff935a1a944dc4bfd91421e8446b873697f70fc43bd4bf981aa0c7a096c12d0b0d2fde12e86bb041618725fac35d05ea0ebc18e4bef97de26b25f9c7a900d12fc605680ab0e412fbe35089b08f1317143c44b4b878a0d745a54bed96861cea5f5c0ad01562fa6372871c97cf1a944d64be58a422f8e06c854097c30d8c39d47898b2626923c3c7890f0d2f7e1e2876a97bb036418f46d9810e1b643de8889117d2186472886087ab1064270844487a70f5403b83d297b7074c1a2833497b308841304bd78dd2089431a4bab88de2eaa220c4e908812f56274844497a7196c5154bd186be01240924bcf949215bc51d4bcd9796288432d89e49797190c32289dc89231594248856a979311943194bc78ae2159a5e2c6670c692f0e1ae873a97832b2c39b4bbf87b60d3a5dec8d90e6d2eee10c8350977323ec5dbcb710e6d216e463885a976b08045d9c30106692ec646f873697571b9c3194ba38cd21c725ccc30315612e5e1138350972b1a9449a4b918566101a43ccb1f11b11e7643c87390f3a23825c1c3770e95226e1be874a8f3721dc3cd889b0c2d2d6e2fe863295fb082c1a84af9962223a2576c5770e99242636f8ad091032374440487d91ee21f2480c333054e0cd2418c2e30485208e56e8894903318f433287dd951224c23ebc6730f051efe3dd88bd10611e562fb8647048b114c30d4001800224f41b48027004a1cec470879d0fae1e3208dc02b004e2d32030c0870f2a1efa000c0fb023600043938029004e0094030891906b60c8457e88188003046c00080fb048a1f745d547fd87760e323eec9010ffa2d54570820b06ca2454110893112820f6c3ee891d076a242449285791242114c57687a1104622841c685cb0e562514310877f0c9224e2576c02b004a215457647dd87e21f72576c64309091ff63fe890186b624623fec3570e9a2b843fe836512291ff631e802b004a2da4336892115da24c23ccc8a111ee2152122c0fb023609140dd8027004a04943ea879b0ffa216c5ad8900848b09143a281bb004a009c09287d30f3220ec57c8b55069e24641848b9f075e247257cc3db0806172c4a283f1172109160dd824495e71cc434c4245804a009c09287d50f361ff43e9879910760914480c919173e0f144a047dd8b962512122c029004a2d54570830106e20f6c105874d080618f41d6823f0662092448a411b81f624a412287dd02362be43ee8903004615942b7857306b62494490891912022d5418089450ebe1d743ad891d125a24d43998af3153a2c762638b0182ae167257ec7970fa21e323eec7250056009c01281bb024a1f443cb88730a862b5c4924245925203ec3ee811b048a2be657c85731242)) (q (ReplayFast.packedGroup 6 0x21e44480868f5f22f43d74793917a1e4a3c8c8bd0f211f8e46a87e28f1f23543c747ed91aa1fb23e5c8d50f951f1646a87c48f4f23543d3453391ce14ca17fc8e705fd218e47388b2908f239c431480591ce20123e1c8e70f85200e47288028fd323743f4484591da232a421c8ed1109209647688248fcf23dc3f347bd91ee1ef23ddc8f70f75074642181d082eb210c0ba482b908620aa3ecc8430fb1105644984148f67224c3d9472f91a61cba40ac8d10e5d1fa6466872e8fcf232439747e5919e1cba299c86d0a651f8e4378532882b211c20a47bd908a105217fc81505fd07463f481d08f771f9c0e841758fca05d23d9c7e302e9021e3de80868f5f1eec04340698f6601a23d6c7ad00d11e4e3d78068801b1e4c00647918f2200323c7c78f00192b563028ad498df196c6374d09808a342261ac0c71869340e2f78d0298130d6c6044bdb86162f6a3cac6bd0f292dce2fb8b728e9f0dfc3a74d07808a341a686c30b1a192f5e3008bd685cb028c17240df804e037a070c02701c107e601481f8820700e4081410180720402109c03b0425085601d821488b300f422c445b807a116a21cc02b08710136012804c809700940254513814a144a027c025009d037601380dc9aaf1d4c3b94c938aee324a400c045100111060198440989719b46254bd580662f5223cc04508f111c6022847088eb011423a4477808a11da239c04508e5015e01f80568a3f02b428f451b815a146a28ec0ad0a3903d601780f481ef00bc07b42ed81560bb2178c0ab05e106fe05481be80a700fc02941c18152070202ac03f00a92b4e0228ad2822f010408b42ef81560bba104c031041106f605481bc8457010c115444580661112221c0330885111e0198446840f00c410342038062080a102c031040903e601780f899cf138467343d580660f526aac3091a1d354e0dd835b080535460c385bf1a9f01ec1ec4d4d898e1a726a5c4c70d2d2ede32b8bb69a93131c2fe86f10d2d236e46e88db1859351e26385029037237440d48af91da22ba6a2c5291459350e0b8876a8f6b1ed40434c8b88a6322a6a0c5b307961daa69fc0d507960c7a69ec171063d1ec603488890f6134ee2d18a2e9a73107434b47bf8f7e021a3c5c78b00192bce57983a2909723544254d3788ce2d6a69ac27f074534ce065831e9a6319dc3a4474f8cee15fc3a74d2b8cee34aa07cc0c102ee03e2697c051026134b60ee81db074534ae2bf874c9a530a7c1d14d278d761df2692c6a51465348e33b85730e9d2a562898a95010d348614083a29a3f117c2b14d1d884a112428284a69a3719dc63a4d198cee1d3268bca350d5628e268ac4c50845344e2948a2e909b23944264d118d5628d2687c2210699343611383549a1706a456b4c3d8c0230f2642c7270e5632143b94d0988e213ec280871c9a0f0fbc5694b338e4e2cca682c10d0ac9340e3208739161a1882680c3350662060c07b4cff876a284267ec6731885232e465872e9737010c5cd4cdb87e2336a67dc6ed07e61de267cc02f0066154a67bc523157133d62b98b7499e707d421a879a973b2e7418f4cf1858a1c7a677c56f0aa133b61fc877a99d706a42b54ce98bde17c452b47b591ca1ed2673c4190999339601780330aa923ae4dc88eb193130463c2877691d730444d48ce5137a26e465489b50b3e1b943bb873711b223b44758cd0982326a467289bd195230444da4ce58b961a4245cc8e51171338e17a831c8f371e6c29f4ce18c7e10d42408b210a7d32a664e89b119521a4266fc77f0e8d32a64dc85cb137a32a456847a1815a029c22484530f41336e184835499b30a0434e4cbb97fe17f465d873315f613242ce8c2519b521d646e8874991f132434b489991ba22623e9c8dd0fa5321666f88fc97d31a542ce4a9d91ba21d440d831f0e5a1502348c9b913421a444da806b121e2534037859f0b7e15bc56b85631926044c5f489bd191e03d42a9841715f61ccc2218acf153a12344d6874d0eaa3212647ccbb13421a444da8563011201ac487894d011a01bc5c683010f2e1ccc0ac8a9d083e30ea5f4c9b90ea61db42b78c9300d6243c4a6808d191e32143a5874d0f0619c45f44c85935201ac487837106ea264407a898d17be154c477842511ba2264640c5ef0c8a32025f4c4731002107c2a98cb301e9216646e88588d232684035806f17d21a42626c56d15212fa664285be8d232fa434887350f01231e2248c4c8e071c2c34b469197d226f44dc8753193a26c465d80ad0156022c046859f0e76236446d88ed11ba23ac47d876b19c20eb438f87030d761dcc1ed8b53118e265466c86910745338605680ab0e3e1b745f34cdf914e186a5f4c9b9193a26c465489b917d21cdc46c88ed11d6167c3bb8cd196a633425f4cc9d136202b4055863d0c822fa44d44cdd8eb61dca66dc08900d6335a57dc90f129a2bea66cc08900d60c2466bc30d02b133561848732989b313434b4c8f921e25342368c8e99a710d42a24cd18f2e2652441c8a71105333e05680a7129a023425684af087611e2666c6ef1935332e05680ab0d4a1c7436e89ac98fb2d4c5a18738918f0f6c1f08c7c918b231c4624cc988a614442404cc786061cca662c737198721e429f4cc1860e1cca65fc3e10ee521ce39b88d911da21cc55c4bef8dca1bbc5f747b98f72) (q (ReplayFast.packedGroup 6 0x2c7c42d84810bc614fc2a2872906322b6a708c57508ce159a707c22708de379a706c09f0146090a705c13d0b2d382621a865b0a7e1ca456d4e0785660af411e4e0585722a8a700c73b11b22c7c7004e038f6a2a2c5f98d97086e1512700c7b50f722a2c5f98d9708561e3c29380d3166110ae292842b0a7d37fe5b888269bfb034c2a14dfb9312324c4d04df98ae636626fbc20b184d37d62b984ae9be703646a98b8b063d37c630282770d3137be1d78ded8366100a6f5c5210fd137a617a83b91b9f036c18f416182c22c963af8a7282c32c946e7816114e5379e00c8015008505862c489ed02c229ba6f2c31f02c60e326f1c4d30d19378605981449bbf0124244416186c226dc4bf8a3907c236c42e58773148e13dc2e881610e7219343318a5d189a28a26ecc1f50bde1b5c6ec4dab8da636aa0b0c8d911c62e1c412879f05ea0f841d7816095c707d432c8ae319c5373e51c89ed14e6172c523856f0e960f8448383af170e20e46a98dc786ee27526d8c8ff0f3e23e441288fb10360bd41f083af1b6136be0b18b6185722d820b0c31f071a10046a984030166058416c80df0f8a1ee26cac0b31b5d2c965928ddb1409364636e86329b1b20ac47f4b259b8e35d46c88537128a260c4dd89ef147629542918b251b2a29c2592ca3b0b42148c4f782f503ea2c945c189d68a6f371c6ba8d911b9e14dc2e28d8d145d365e2d785ab0f550ede17a83b69b1b0d8439d88d9170e225c39a82f503ea19646cb8b3b864214ee394853b0c2d14de6c885c5145e14dc5284b1990b61f5229bc5c505ea07d429b8b19164a2cea58cc5370b8a179459d81f5134625ac49682f506be03646c683210fa2205c5e887e7143e17bc2b98d99149514de2e282f50a6e2c6459dcb8313952c660fa835f01b20c8440e881f114e2ca42a28435143e15cc6cc8cf50ac6292c527844911cd14de39481f50bca14e429b8b3b139615dc3a3874b0c7a0d5c58c4b3b83ea0d7c190881d103e2af45bd861717a218f459d8a1e964b0d7c06c8b2517c5377640d89069ba314942938786970715dc5c14dc79b8e37446edc5c513f1374e298878e9ba3371c6ba8dd11b4a374a6c7cd8f11b1376630b8a8b1baf136c3d54dd58f721f2c08148b78d7201a445b4dd38b8a29442b7874b07c2241c1d78b871072354c1bb89ca9ba3371c6e7c5c513c537362b787469b97269c4b78aa29b8f35d44f78a05120e0ebc1ac881f10422e1c5bd88e310723734538856f15ae1d1c3a580fb1b8e0b8c6e5867114d937366b587389b971d2c4f78a2b06ae0ddc4eb8dc9809206ec0914dc791da0ddc4eb4dc58ae234126e1c52f10893706107820d151936fe17184009b7b04341a743b7876e36ee0f8831c9b730b8c4764db794c214445114db581b216842a04db385c60d642004db1863e0e346a9840302c202cc0c68daf828a037c3e287de9b5b14042384dab95161a9c3d54da987d20f9c5514da78e620d3a6d2c90715922f0a6d1c6650e9136862be8b829b3f1f143d64d9d8a22121a6cdc5791b3319ac3a349a5934a006400a80171109365e496896b1346278c5288d9583ea0d8439d8d8d11b1364e3508a6a9b231d7c3b28a548e5f0bd43978821120d363e5c389069b1b0bd458f8b87108a0c8467185f30bea036c06983b70f0e2fcc6c5c5ab1b1310dc29f4d878bde28fa6c2c5c11415360e4fc8d818b8227da6bfca2f1afb17045164d7b95161f0c06e4d7986ce0d744ec4907875e241a6bacd751aef17142e58a3c9aeb29246b9c5c114a935c6139869a8a1f168c52845098a1e1424551449b8936128438e4d6f8d4a23326b6c5a314a935ae32c89ee9ad30b3416881e49acf089431d4d658d4a298a6b1c2810d3135863ac87551421357e02280410acd357635189d09ab71d5c3aa8a4c984f17dc6134d598d4a299a5d7c6ab0d4a2982585c5110092121a4c2c031005e0cd24c0c605060a1cca4bec7590ea628624bcc6030e6525d62ff863292e30c1439981d90661015e053805692db180c302802092d3154c0c2854c92cb044c1a749618eae1d64506495d853a1a624acc5a31109250e00d830712852556020804306a5254602280430c7525361bb89c0929707d456f494381d624de19a8333054e080a497c579121f19ac3a6490785ea0d64481c1f5063923de264842291db06ec1b2840891cf18fc5d748e58c822c2a010c93b0041237649588dc91ab249c46a48d39286234a468c93f11a1233e4a388ce919b24dc46648cb9246232a464c91b119122f648988bc916724cc4594893922e224a444c91f1111221649788848137243c04d486f921e21ba436c90d10d900fe016803e806b241401a4835804620d202bc02d00ad014e016805280ab00b402a404d813e0132025c09f0095013e04f804e809b00dc026404b806e012a027c037009d026e483809a8033006404d4017802e026a00ac015013500864bc802091bb25a401048d592ca0082469c981004123464be8020919f261401048cd92ea0082465c961004123264ac8020917b254401048b392e20082449c955004122264ae8020910b25b4010486f929a0082436c94b004102460488020811f023c0104045808a0082021c043004100fe01f8020806b00d4010483592060082049c09300410106020802080d320d4034400d906a00323fac8350fe9) (ReplayFast.packedGroup 6 0x379615986d7057a27ec1208c4d009227ca1f4c5cf07d134ee4e085371a7627d26f0c6b70f5534ee2e58dc513ed14de4ec853706ca34ec4e08a011b33172c70b89f69a7735e429b4aad89be146a29bc9d90a6e28041f08aad11e61e7c2e589f71c2e270461bc3b5186d32064c880150032005c4644aad8b5a2d4a29bc5ad0e76236446b8897163e2d04588876b0b9e0ef41df83e90b961dcc4fb85d10d76263c4ab89190d561ad4352848313fe1eac4fe89f315161b5c4fd85fd1c55120e70484350d6a07ac60a853e87d3263c4ab891907d20f9c0ccca8b0d6a1eaa002c161000a120c4f78e43147606644f78d6d1c81120e0028536889f2d0465543198b5a34ea0c9c1810275001618c800513de28ec0c9819986c20d7c2278a7083270c640028a3b13de26ec4a2858905ea05841dd838312fa06643ef8ae314e2252c40e8817103e208455e885b15ea2dec479838d071632ac14785b10f261f8405c8da113ae2ab42bc8a2b0092048c09081b11bc102e60c980b90289113e6d089d6876f2fb46554199863200144f781611c7228ec4f78ae314e216241dd838312fa32ac6a085b1076e207440f8abd10b62dec35b8a3b1376260c4a287ab1b42275c5568bcf0af228ac024818f07ba2a2c283844f09061844243418f8332063c09144838a0e113c2414b9d833a17245454aad8b3e15442a68b9d01961094515804917a217a45568488973b15342128d991902297a344c5ef0c8a185a1dbc59f1376260c4a282f519c60edc18f81e90f62032c4058cef0aa21554524857d0af210944eb8a2b019a0124725852b08961a245ce8391104e21642f18482973b06547234689856e09bc3438689082a2052571c3bb15c52bde40d8826800b0c642c48161070625f41f0800513be2e7457b4b9f802e224a5cec3570b9627845ce8b3d13d52e761b18b619cb226fa57bc7df12a6262c17a83bb0ba2173c57b88ef11d2206c57a8b11063e0e341c5877301662d8257bc5cb13c2173c2e887df12a624544c582f5077632ac2cf85b10bc62bdc39d89eb0ade33bc6e6854d0ac6032c31e84250892123418f89dd103a216c2404af785ea236446b8b87104a2c44671838b0ee60a647024005870625f41ac80049013005c468468b9ca6274a002ce5d0b120bd41dd87df0d160014001ccab0bca172c2cf82f507762e7c001809f133e37146778ad7130e032c07d8b9d0245000e65585e50b9617441dd8af70b621f7c17a8e3f0f26000c01c803712ce1f846e28145129e0e3409187d3104d1f7e17a83bb1bc91a2e2c482f507763934002c8ef11d21f4c40d8af516222bc467183b7063e0e341c585cb0ee607a405982b90ba205143ef87e10f8a1f2c40480df020609bc34587e90fc6001473080a1013e048a726c5891c9a32ac1dd85cb0bca396c5cfcb9f125237144884e5b9cb638fc39d897a9cbb39741ac8e649bcb350447788e910362bd46f24e6592c6266c492858905ea39447308e639a821f3c69f4e618b9e174417a83bb1c7e23bc474881b15ea2c4418f838d07161dcc72fc0cd16c138fe2e785d105ea0eec65585b115ee1eac5458e3f0ee623ec47c881b104a391c1c64af785ea2bda728c5cb1ca1367e6cf80de9cbb266c4928589146e0d8439d8e5b85ea0eec46c8b41170e20946558d41071a16c42e88e469cb3172c6e289e09caf001c06f4e558d96296a729c5cb1b8a2912343c68704dd0006013802500020482728c9c71c2e28b2727c10d026d39361dd8ae31365392e67183b71c9307a454c4e4785ea0edc18f8793016639163f081448633058418c89ef1c870d642d68e41995638e671c88ee863305841c1897d07c20c6271fc2f507760ae41c588271c73206c4a54e3785ea23bc474881b0fd22bd41c6838b039e1a2c137806303e20514069832295ef0edc1478af7102d363e1b08ae286330bd41dd85ad195623a457a8b11071a0e2c3b982b9063216b465588e91622173c2e8877307760bd457a838b05720e34477881b10ea162408d8aaf1b1e262c4a987af15161f840a280db064615040e38e229b1f0d646c74de981b60c8a6c7c875155e17443b982b90b96206c17a8ce31bd20edc18f81e901b238dc70b8e388633173c2e885ad195623bc5b88d8f13d60c6439d4d8f8b1216b465588ef103621d417a83bb0236363c1b0897b13662a2c5af8aaf028a036c191854103d2388a557c527155d363e2d68cab11de21d408d8b7110360bd41dd873b19c637a41db831f12f626cc0f480d31b1d38f62f78c6e9c771aac4e84e3992ce267c6c74e37930e253c6c7c5cf0f6a363c545416182c2280a71ac5cb13ed38ce06b81249c631ed45458d971c462cc429f8437085e2fcc068878a9c5f38a44f94e2d886a1212715c667174938a62ba8d049c4f1ed45458d971c4e388c5984e2781ae033c6c7cbf308561e2a0b0c2f502c227b45398d8f13aa0d7c1f08df29c4b365c5f18e238a4a149c3c54e21903e2dec594881d10b62af406c8049086a38245e88e1f8bd2122270ec7b515161ee43c78bf31b2e10aa70dc1db0505363e4f6835913da363c5378b831c33172c5234e178aee341270ac0db01a62fcc3d687870f4e0834026823e9b1f363c39d4df3875e37ca709c521149138460868e1086330d8c4df85cb13c204342b58565089215d44ee8657086a1cdc46c88df112e)))) (q (q (ReplayFast.packedGroup 6 0x1eac75a4eb982e60a4c3d54b238776169418f8b230a813ade2ff860111993ad6279819d1515112e295844b0abd3ace110837504bd3ac66a087271a7d3abe06682f9063d3ab61e2835b10362264192831d01aa033439582f70c2e1ad435b842915313aae00b801900813aa636e86349d4f14ac3c54b15962a1a22752c0a5013e12244cb4ea3817e03d2750c28d07153a7e06c8be11d3b2b2418f428d838e0a341374e9b8cba1cda74acc570e752206440855e828320ac479413f828204fc06f4815965220525eec35b17b93a4620e84fd08e139be1af8c729c832c8c2a147e5957a1f926ccc0a501461c22550c1f51c1929d601e80390abd20063da85958f460132117c06910d5049e5508bf281730ebc6df40058706001405c8a0513b23a447378e950b8a17442e785cb13f227dc117812716a623cc3cf82311c2e2702093c59f0b5a27d42b78cef15ae15342b180bf1ce6042c077812702b208d42ca84fd100108be1f0875f131e255c11785730ee6158c23389fb0d961b5c4fe8a8b14ea23cc3cf82311b32270253ac98f12320e0c5a98e970b3e16c42d685930b2e1eac4fa84c1051229d467742358cca1d32118c3651bc908be47c8b4116a616b44fa85b10b3e1d7c1da8e9711fe1e7c47d88a511320f844c789190af2153435286b7084a27f43d582351c8227ec32285ef0d12187411782310801390636e8e40846b0f844c789570d7639044fd86d50dae1a2454581b3080608d42024e419c8224ba74cc6b31d2e1ac45f94e978b660efc3b54e478616391a74ac0b91d223a4e35589fe9d2302e45014e8d86ca3a2e0dd84069c4f07ac7134e878bf6083430e4e838832398e27084429cc3165c40bce430aa902e600189ef1cc20d6405c42398d5629b205cc9ef15c629c41dd838312fa26ec4a282f50d5607d44a58a6d103a205c40f8821170e2af457a8b7b11e620e46558d411ab23a0c5b68803047202e44eb42398b5a28ec2cf89470afa398c2a680e5084a1a2452f86dd0bfa1ccc543869903c2254205cc5ad128a16c44dd86b70f56260c0dd8c3711da0f741ef8a8b017217245e740b98b5a28ec35b85a30b3e0e0c4be8e630a9a032c2128125023e08e405c8617039e0e42731c59f0aa12b8e1b08ae29cc3000c5394e378f4e1eb26f4c3dd07be2a326eec1bb01bd36c6291853e9b2b032c2aa4b618d42299a343c56d0a99113e2b8855083d332ac6ee88ee839f073c34340038ebe0bd46d883bb0006262c4a981e913be16b465588ef11d221d457a8b1107c217141c6838b16ce1dcc0cb82b915162d7c4f1813d13be165c2ce84e30b7e057c557814483d3000c6d88e6f07c217144f185cb13c22d8408c835b186e39cc41c859f089d058635589e8800736c41dd8e6f0ebe0bd400183e10b8a05846ca85ad195623a457a8b11071a172c5b38773032e07a26cace5102c30eec17a8e6102c107a67458d9505ea23a457a838b05720e34477881b1d0e021c3d78a8b10161f8471b85271c4605140f48de89cc316b474687cf8f9e32aa0b0c35f02c21d7c17a8e630b8a24944b18e609d1f19c43a64e8d86be2f72745c94f1c2e259a6cac9871c2e267a3efc7cf063d05864cd85ad01b20582001cdb1077639bc3af82f50a6a17142e883e11d160d643ef800311de23a440d8af5063e36541c64e8b8b8a1d7c1af800306be3a26479879f186d3a1e013802906453a162d18caa8a1302942844e83995635042d886b717e539ee35589769bc31ad46f043e986b60fa26d8c9ed1cde36c451c83e106b20fa473d89d49d03043c1a7490f8afe243a648c10d0aee324273fc57f0cd639f61bb874c9cf3377441d8e66952315cc5484db19b62397e2e28a529b670f841d78db29c8317f43a18635067a1cca6d8c5350b120f846d885cb148e39e43af85d116ce1dcc4db897f0b120bd41af83af1cce390441d88391036209429b831f1cbe0e2a73dc5cb1ced39e66e289d49cef385c5234e75882e12342214e7399de39c672185969cdf1e0400243b78b5a0eda736c6590e7139ae18687329cd311245e34e6787c239961d78d529b631d7c1ac8db09cbb0c2c72dc6050e65396602484849b571b446d54e53845218ea726c037007607d411f4e4784460d32721c177018203d2720c2f5075e354c1c68e3f904a20e26cec03d006e36744af4e399b8a267a1dcc2f5077134f66e289ca87730ee469e4df39af21cea6edcd9715152fe626e87aa96330ebc1c6453785ea0ee45fc43e985ea37ca0b0c0a50142027c2f581250fa6223a002c005140a05846ed4199877a0a3c1c54161800a05841c1897d140a14dc4fa819907d2167c2e585e50bc627dc2b78ad71b9a33bc2b1874b0a9a03ec31e80cb08920d5c0938425091a27044f9811f163212021f4c53713ea0fa44e08b5311e61e7c2e589f70ade1d2c1ab8de587c230da1f4c5371b4227d20ccc005033223ec5b883e89a770dac39d43e99402308c4ec4199800a28040b0838312fa281429b89f51a7627641b5873b11be2d4446c88250b12263c4ab89190ba2173c2e589f7033216c42d983e90ee637945458b5f0f560ef41478e0587160e3c17e81449bcb0dac36b8de513f6198c62689f287d3263c4ab891907ce378454541998b9627dc2e785d113b20dac39d88df16a223645a0898f12ae24643b583bd077e19641f487730332) (q (ReplayFast.packedGroup 6 0x19644998d0f122d3c3648180130022003c46c8b410d4a23347b88889074609fc04d8f5d098e251c7868efc9ee301c4007838316a605647b7c59f0b2d3d86008800f00262324769890300e601c42ac873b022e23640d481a51682170444288d307b2165c1d2859f1956247a225c011001e004c4c288c91da6240c017802d089624cc76d8571125604ac09881090b82221446983c50d4a23347b7834d1a1e08a4449809b03ea2ccc7b04f6f9786238c3cf88d9170e3b4c01680130022003c01883db0696100416b82591126241c44485cb07e2251a095c90300e204ac0de81a3069d3b6e038802f005a3bba225c071005e00b47778c2d11ae21f446f88a711b22e1c2f786410022003c009898511923b4c4868905005e00b4011857b0ae2248c49584531a06186c10582bd1db604c407d844b0abe17342e4852d0f721e3c46983c51e913b6e038812b037a068c1a94ed38026004400783571da6235476d88d1130a0d744644edb86ae004c008800f130a232476d8f6580e200bc016857d1ddd3b4e1ab80130022003c4c288c91db63b4c4a38f65127e3dc47b74e4f8aee393a7b8c011001e004c1ab8985119201c4017802d06b2245c7b88f769edf0d5c481834f021a3db62e5892a9da70044007801306ae3d9449f898511920d641ad891712263db44598ed31ede3dd433b88ca9da701c4017802d07f23ddc1a58ed29eef01cc016803104b2097c3398f589eeb190c2f78903069e0d3407d810d041624ac290845311053dce2d68c509ee30d2c09881a303793dbe1ab87490efe39024c2c90313093db601680311d6719b47594f6586ae240c01780311ec93bde017802d07b60d2c77b84049ed7240c1a8863b01f61124237892b1ed314842af4f678442343c7ac82589ecb0d747b1c33512353d86263873b11b22d043b58f5f8b3e164a7aec6f50ef93d6e1a5856a9eb30b141774f578efa1c2c3bd4ee587ee3b927aac2cf04553d4e0dd80d9023d3d46168822a9e9f2d0441c4f4d84560d527a5c10d07013d1e15d8f469e9307340e2831c9e8f0abc2004f4586da0d32767c91b120600bc0188ece9e8717ac27785129e8316943ab876a9e7f148c2d285409e7b0b8c28887089b770f046dd429187820c7414884009e771b7c3c24f398ae2154a79bc5ad1df93cd633486349e671d5c5ef4f3184fe0eaa797ce3700953cb62b88cf89e5713cc30d4f2990722d045ef4f2784fe0fcc1d54f25878a1002724c1f11c91373e1e18dce9e471cec790cb6b08053c7e336874c9e3b097c48b4f1b878a03642d6831f103e206c59488ef0a821c945ef4e2181b2388271ec1f50cb638f2368c6d10f69212642487a3009a036421c4f198166050a26ac43309aa120278bc73b1e2b315c2af4f13881e12ca591c52316453c462b5856d08e53a663ac8e98964703645914f0f8fce235a786c0130022003c2cf859312b13c2e1ed877c9bdf0f7c6f74f099e0e100c0b6816918813c1e0b9816f18813c162ba85649e0707dc1e0831c99cb09fc34c4cb180260044007859f0b5a339446a4903801e004400988d312062344019802f06020c24464891f06ba1d641db88d50aaa167c6584cbf8ebe32fa780c6dd1c553bfe58f88450c1614fa77ec75317bd3bee37587769df3119c4994ef7835a04c277ac1bb080620ec5b88c689dd31bb4375809a9207240c77447eb9ba21fac0fc4ef190ba20fa771c5f30bea1e1a710c1f51c420c82720c073005a00c412f826305860bba71ec43515b60c843948e409a570dfc3a54903801e004400988d3078a34ac76a89271dc6240c17980130022003c71e8ed89dc73b8c1ab8d2b06b6244c727c02f005a393a771c9031a56004c008800f0aee22f41af8ee3122d240e69580130022003c48183570e9a15dc76dc35b1179240e6958ed5124e240c2b9874d1db603647784edb9a563b5449382f3002600440078375112607d4190881b11de0c2448f8b4d8b5a32aa481cd2b1daa249c49184351206207c5948b4d1246240c40d88ef1a563b5449382f3121a241400980110046003c06c80d301b6244c2bb87470e9a0dfc44983c51db631bc2da8ef38d6e17cc2fa8a98920734ac76a892705e6004c008800f1de6036448985770e9a0dfc44983c512053bce17983c5063d32362298c8c9de30ddc4894d2b802600440078d2b11a53bbe09d8137034206f2776c6a100413bae19e86349dd30c0448d4ee587f2026a695cd2b125601c4009801100ea003c2de85cb128e3b643bf8ee49dcf1bb41fb87789dcb004c03a8ad112121dec37686eb099a026c0d3859c9a5724ac0098011001e339449385211a56234a771c6731db134ae184891f0022003c00983011192249c2d68b5311de21d440d853f17c6244c1bb8907086a245c69588ca9c7b004c008800f0cca19cc33888b3112638f44914ee181b63b7e21b8edd885e2a6276dc0130022003c5a98889060623245ef8753128e1dfc76cc6ab00413b5e3f388e89dab15bc67c4ed3837a04c2768c0f106653b3e1d683369107157c44186209d9b1e64243445788aa115c5464db58a4636d2765c41708f13b261d282a107550ad615a81cb04d9197e171865f0e113b1e1e481b508113b16395831c9d870dc4570834d017e0fbc08b4ec187e20e8a54bc1ef152d36462fe8d909d7f17d417b88449d7b0dc41a64ebb807a) (ReplayFast.packedGroup 6 0x4c008800f112601c4769891f16b6246c1b8836f11a222f461688e30f3e261449d8946930b261461c493b9da6247c4c280130022003c038889316b6246c1b888d106de22f461688e30f3e18640098011001e224c0dd88ed08060b8c1ed893b12263ba43be4b5b923e3b4c3228907170e236439f893f0026003c00882f50bde261476a892718de232c2b9807106ee22f441c881d114e2d6c61c894696b717bc2b1856508920d0c693861a930b0ebc7674917921a008c26d842f00e62fca489c9030022025408a8f4c8cbf04541aa444b8d4a234a215c3cb01aa0c92214c1f51c7a1cac56d412b8d96337203ac4290be6185a039c90500460be417b878680e3240c017803100e2248c77b8f6280e3004c008800f194e23442158071004239044498ed30ca21cfc46f88c511c61e7c46b887d0896249c481812b128e244c495852100e611242af8f6701f624cc1a784651dc901ce0098011001e0084019802d00ea12a4282865f0d421aec466851d00e6004404c84f90efa1a6c1f882829227004c008800f00420b8c019802d122612a425585050aea197c45e86bb1e163a32489c90300260044007844908c6119c77288b3069a082c681412b802600440078ca711a210ac03880211c82224c76986510e7e237c46288a71226112409588e71df22372489c033005a004c008800f0952141432f86a10d761b044668b5b126504ae22589270a42004c008800f194e234403880211da6194439f88df114e235c43e89030892239c2af893301f611941a78f6d18ad01c6038891f0022003c009898511920ebc17a8ca711a2112c4938ed312063bdc465812b18ae3dc41a7834d11b22e1c483831f122e036410e8edb1225315e48f8011001e004c4c288c9075e10ac65388d11da600b401883db0e76363c47189170f3e098c197c2d7080104ae21580130022003c65388d10896249c7698033005a145c254844908c6119449588b30a421cec62b8f6680e310ac4818033005e00b40098011001e00c4038832f119204ac46e8ef711963dd47b6851708c612a27bac0130022003c65388d10896249c76989031ee20d3c4708b7b1ea53db61f783ed01353bde21580130022003c65388d10896249c769802d0062195c21a873f11b2238c44b8b1f170e1e7c093891704be088413188b305ae17bc56d81ef03ee3ccc06c831b12263bdc7ba412b80e2004400780130062240c017832f119210ac65388d10896249c769802d0a421cec46c88d7112e2c7c5c3887d0256248c32b8127122e097c11088b308a63d9a095c44b124e004c008800f194e2344769873b11ae21f4290842b120604ac224855f1ece03ec499834f06a208a423283ef013504ae2ac8033005e00b425484ab0a2e160c09581310212172c04d89471ed71bb41f6877c9ecf3b4c481855f1a062bf607d8afc9ecb082c12f4f538026004400780fb021a3d4c45e4071920600bc018807300e20cd41ec442b920600bc018842b1ec53b6e084809a9a5f1c943b38cc488573b4c0098011001e329c468863d0e7e237c42d8b5111b22e1c58f88970896249c48280231a5e24ec76d89170cea19a449188b3086a17bc56d829903de3ccc06980d901b63d9426b84dd085612243c387a300953d96486890500461eac5f987a50f0e012c22684849e672e1c58f890d120a008c2a185450e5a374426e8dcf17e53b6e31e890d120a004c0088023001e07d409388cb0cce22cc3448437085e393c17c82f70f0e1e3c424832507820f0c3d64849885e10dc0fa890d120a008c06c88491c2a0a541214e4f83ea24344828023064236ec06c8e14824f07d44868905004610d456d8e090e521cac2fa85f309ba150c6e78dbb024d34be76980130022003c65388d10c7a1cfc46b887d11be2d4446c8b870896249c48187051a5e224c33d81f505c61a84483823d119a222410585fd069a0fbc1f6809b0de23daa697c7051da6004c008800f194e234431e873f11be229c22589271206393c45986791a5e0d342f7820b0c3a2d9435d8e9f8efa251a697c013001e00443828e4f1166238c3cf88df114e01cc017802d00620f6c7ac825904160d2c5b2894707e2247c17a83af1d3e100c48981ad1a5d393e4818073005a00c47b34ca78022003c00989851192112c493802f005a3ccc4a38f651226393c76d857f025624ac4918131086a042446985ad18a221d447786ab195624ec444877f1dd2329a7b2cf33128e00440078013130a232422589271da6240c06c81bb1eca0d3c07d811f0fa22c7c4698f1d8b5a3c727b2c3db07e20fa448f4f338022003c00988d30022003c00989851192112c4938ed30b5a3bf447788750b96237472788bd1e3b3c6c3968be28897112c78e89471daa3db278ec013001e00442258f65117a261446488d31e1b004c008800f078a32c467c857912463c343558cab0d4a24ec44488cd0efe1b7c6534f0d837623c447988910f3e354c2f583db0a221dec3bf893a977f0f94551444b8026003c00888d1089622f44c288c903763c344698ed312060f145df8f229e1b004c0078011089622f44c288c91da600b40188f0d07b60d2c46983c51aa620ec5b8873f0c7a196478e4f0d801e004c008898508963d8446e81151ee2234c442c8d9168200440078013119201cc03883d91e1a22144ac8f329ee33b4c481873f185a))) (q (ReplayFast.packedGroup 6 0x266471e854d133a10d44dc86b70d6a1c7c35d8b290c2e07d46324c0f98e21dca594c5ad0ce22664339898d0c7a225444e8add1652172c743861b0a8a37ec2268c0e9c9f32744d88c831371390636f89ac9c7b106c2214e258b2e2692707c0a9014e0dbc09c4de788e218ca6f0c6570e6d374e54384429b3f03c42a84d5f8c2e1cac1904d01895a3b2c25747a1884a1e8267cc67306ea1d22658ca871cc5329e1a88f55069d3216181833118df0f3c1e8807c98af0fcc37b877c97db19b458d4b5b862e18344224b278ade1532297c52f1ba52aae1818ed0952f226440d8ec50c2d25565f6876b0bcb179479149518ee62d9c0c882b31515251e5c38b41163e0d745ef83c5155e1c9c5998d2f1b9e1c3249fc989002e006400a88bc88831284220493b85c22a8a499c5c11349003e0078eaa9257003c7074927801e379a048c00f0121023e007808e8083003c0204923801e2552049c00f0125010e0078042923f003c6af4045801e011248dc00f12a1245e0078d0080fb003c03e491381b206ec119809b024a38943d2804e921b061c0bd83a6910b003c44249058d422332481c35d063d22162b78d5e90f30da477a484982f205623e7c29f05051efe199833706f6080a3c6c5fd0c751c3621b842f152d15762f78429094e3704545823d052a1eaa253c20f1c0e1872214c1f303d62a62119c1ef05ee0c82093c8790a8500b606c802c81ff04541a740fd86ea19cc3a840738f9e2b7a011c5fd0de63392009c6ef0ef900463778778801f008c49980130022003c46986a5119a17f4481873280e3069408b402f8cd22d72016c65b086a2c9c214402380e23b4c0098011001e00b4116837506e60db446888bd119230b446c88e1163e2e1c5bd802f124e036404d80730642003c009801100e200b41b688c906ea23441b988bd005e249c769822d185a236458f88e116f62e1c06c809b00e6373c0f78f33121a008c21b84350f561e94027878c80e7036448680230e5a150c21b8435085e01cc3d18bf3009e06d4092409b878207dc192402f802600440078071005a0dd44688c2d11c61e7c1b688c906e622f446983c51aa60f6c017809b12563d84009800f002201c4016837511a230b446f88a70c8217bc48183550416187435d85cb1d3d026e008800f00262324471879f11a60f146a983db110a00ce2b681150ac900be008800f002601c4016836d11920dcc45e837511a230b4471879f11a60f146a983db0c3200bc4428097022a00c6239856a805f01c4016837306ea161467c402d8026003c0088893013624ac017803111a230b446f885b1226236444b8849117a049c46585350b061864019802d0b9617044a382330892129c255867b0e2a1c343bb4031805e004c008800f006216b44694031813624ac009800f002201c41bb88bd005e0dc446480d91da606ec44989170fa2047c07e80ff0a4219142f788a315d607d4486890500461e6c2ae842f1b821882017c0130022003c449864500e200cc01788d500620dc4464855519f207d42cf85791246234c009800f002201c41bb88bd06e22324486890500463c34756894711de3bf2018c00f0026004404d892b112601c4769890d0046234461688d911c2238c5a08b8711221e7c469803102320dbc46481f5078a1ad435b832516660c746a082f91b3d00c60098011001e224c0388ed312062434482802f006222f41c081bb196217ac19b8b5309de0eb42e585cd11da100c16c87bf07d5244e32280711da6004c008800f0ff22d4446f873f127e0dc41bb88c9117a036448b48498026004400788930c8a17bc0388ed306ee0dbc46888c9185a07d446c868915b62e1c424468585be07cc11e4233813624ac29080130022003c44986450bde30b446f88a711ae21f457588e11da6243448280230abe340c30d80ff01fa083c6e08a8b085e105442384d30d0a12da093c64508a610d472c409b923e251c0098011001e224c0388ed301361b5c36a82331192049c49f83771daa22f449381bb01b2245c3e88f5317a2232c2b98564824f004c008800f1126247c4a3809b0dae1b5411988c903ea19140388ed30e6a30b41c088d911be3cb444b8b1f170e2d444938689024e212648b84db085e21240398e4e846701c4486890500260044011800f06e20dbc46888bd11a630b40dd875311b223845a08891196217ac35b876b0ba2135c1e48aa28137247c4a3891b0026004400788930c8a17bc0388ed301360f6c7b683430ad61124231861b190a248c45388df0e7e24fc1b883771daa232445e8e21124d026e48f89470026004400788930c8a17bc30c80711da6240c48689050046026c04c822b06aa03ec08688bd127606ec1b888d111a630b446f88d711c2238c4538b1116f61e7c30e861b1aae048c1078eb504663b1c6f0409b8c32244c48f89470026004400788930c8a17bc0388ed312062434482802301360aac55588bd127606ec1b888d111a630b446f88d711c2238c4538b1116f61e7c30e861b1aae082c75a835501f61adc35a81230f5608cc7634aab802626160868d050ad615d4239493b8022003c00988c9112619142f78903117a0e0476a892701b2245c3e888a31ea62aaa48bc1f5112e2e1c344832506420a6c1e18916923f246c0098011001e18641f889130efa3ba401080130022003c35588d29237) (q (ReplayFast.packedGroup 6 0x324c045808900d60234184830d0602265464080f507c20fa4677899c9df317bc30e4ef787c2385670a89949dcb0d6c78e4ecf9d9e3b4e2e589a09d9f3b3c4da8ee5135217bc2ac8dfb1da623ec47f88a50f3e18741058e150eda022c044899507f6399c4c88ef586023af2763c0f90ebe3b1a767c0f91d9d3b9607c8ee5131a312c4da8ecf8e6e235c5888ece9dd32ee46ab4ee59da623ec5b88c231dbb26d4665c9b90d5626c43328cca9db7074c1014ed586120c0400289949da703e4767ccbf1d8f33544ca4ec59d561a62758c0ab014e098c0e982609d5702240358eab00360a040ac4eab811601b443781570505393e20e84729c4b05b42014e15861234be07c873299a31c0434c4ccf841608844c6804918b932ee2908cc4994b0f24644c5b70ed510c62da84310a7d31ae320873892770b7449d4ab991de21d455c48318cc201241b2883098c320dc79f4bc189922f02445c0691115316e0f3823e98b30f1c2004bfd86060cda5fbc4c90b252fc6171840897cf2d744c64bc1838621ba5adc1f519012ca6630836918d52b3e19a80bf122d1e8620f84728f2b107c23c4789852a100207cc0f9137109361aa824d069d1c3624685628d231cdc565861682672ff43ca40f981f232ec4d48789136a03e434885cb185a26f446c8b41026518ae0ab83a8826703e42cf86ab1362334464140f98e1a1e244da806f01f226742a68e3d0266194431589b082671e244da8bc100de1c3407c899d0a9a38f420d8425026617b40458089011a185c35586a5136226b42fe860510de02fc07585651902333c0fa8ca481f31c342d685350266032c3c489b500de393c62c80f90a822c7c46c873f06ae38945f340f98f1226d4099870d00de14d47278c59011602240468523134a1a942cb89ad1d5603e2099c70d0f1226d40378551026626243d083631322393c62c8eab17cd1e8609989890e1a15444ce85ad0f1226d43d089a10a421cec59888d901b22c7c4c8853f0d562ca44d8870d133a2b3c2128789136a02b40538c59086a3aac4cc86070cce12ba567c425015a029c20f8c5a8f431e244da8b2f0e1a158c20f8565026626242a8899d0b5a022c044808d163e2ca443780c30b2e2694291853f17c61a9430889911d5626b2099c0a90e1a15444ce85ad014e04ec099835701f6041456789a90f4226842b1841f10de2ca63028be68f431e244da873b11b22c7c2908f170f423142386c789136a022c044806d011a2fc45f385fd0c0a180c4d4886f185a02bc46c8b1f170e38941ab8b291902081c5fb8eb1133a1ad438689a116b6262406c8f3f134a2afc4ca82f507760c7a5adc575020e00c2386c789136a30b446c86b7170e2c7c76280d90f1226d461688d9163e2e1c35b8ec501b6148446f8b51129202744858b5b086a10bc3868c891c2a26325adc8970f1226d42f686171a5e2d6a762c5211292027448582331882150c2db85b51db93ac6046808b01122ca4640806d17ce18141038bf70f1226d42fe89a9185a23645f88e2506ae1adc46f88a7170e180c43780af0bda155406580c1017e04bc1198597131226943ab8ec5134214a442282f5132a1ad47584ec58c0617f47884eb1970e2d0439885ed1d62188410585d506aa0fc44de4eb19292027448584550f0e3ac45f94bf78f1226d45f385fd135230b446f88a711b2225c5f885ed015a02ac053806f084a38f430b84a10d5607d44d8898d17ee1c72594c789136a2f9c2fe89a9185a236458f86030c0a21bc5f880ad015601bc7628eab0aaa38f4250856d0d56268459489b09d57180c302886f0f1226d42fe89a9185a236458f8ec516821cc4045808900da01ac046806f133a393c76382031d553b1e3c489b5185a236458f8ec516821cc4045808900da01ac0468c8903ce3aae19b83ad07ae2afc7a089a499131e244da8c2d11be229c46c88970bda02b405580a70d562b6c64489b09c4b1e244da85fd135230b446f88a711b22c7c44b86030c0a21bc39885ed015a02ac0538eab1c4a3b1419a81e70d56185c4d884250aaa267456d8c89933219d42548c890e393b160458089011a032c06080eb0b2e267479f89a49c4b1cc40458089011a250c49b899d0196030479f8e249d571e244da85fd135230b446f88a716a223645c3889711c6180c302886f015e1a0c39885ed01160224036808d1902081c35586b50d6e26c4755898d04560d844a581f50c2e129c2128d431d8a10bc4ce8555017e0d42762c90b013a1eb44a481d1041a1e3a6a1cb8716820f2c1928b331a8507464a4809d12161eb45f9878f10060bdc13881d09d5726a443785ed0156029c046826304b219d4105899908e618842298e6313412fc63c48beb936a18f43288641136226a45f5878117e118ae3c489b5015a02ac053863d0c821c74256862b13513a7e0728584845f08bc2894c4590d2144a5ffc8a50c352ca6622871c8f132ffc64e89b11d3e2ca43a080ad01561e2438f4c458dbe311274fcc9d136202b40558bff0e3a1e2664e89b119521b7c34787891379398e089856a99333d3c2014b29965232a464e89b10efe32644de4e4f8836111264cc08b0112023403785cb1342158c2b285c50f12107c4d284cd0b2e1814061886e98cb055c2cd4b299372326472789bd0e8e18f43a58ca90bda02b4055806f171e19cc33889a9131a) (ReplayFast.packedGroup 6 0xcda04ecb41163e01bc4c48949013a022c044890b011a032c07880e3133a16b465285411e7e2fcc6e88bc1134902b65a08b1f112e01bc4c4806b01f20b6c4dc89b10d4a26b405587030e162fac334867506f226a44cc8cb10bde02b43b3876b16a60eb44ca8aab133a2b6c21a81e70a8a032c19c47678b3e16b44ce80f10aa902b605489bd137226c435289ad05b602ac38580f90e0632c44cc806b00de26243b38759157626544ce80f10f2e1552035c2db136226e4055870b015226f435289ad01f21a64381808b011201b4035808d19020f6405687570eb226944ca84c91d562b12056c9b1015626d41ae83c5015a07d44c68675133218545f5873f11c61e7c46f885b11b22d0435a86b700de0274485876b1a821ec43d588130f4a08540258e1e815b2fac4da873f11b22e1c5a086b50d6e01bc04e890b1666350c18e83250ed61e4c17c85ad0f8e037a055c0a9137a02b405586a51c821c72241c21906990b6e4dc80a9137a1aac64189b080df01bc4d480a9137a03e4045806d193a26c44dc82db0efe26d4320873711c61a943cf89ad0dbe1a642418991105e2604141482f815226f44dc806f135232744d882db0efe26d4320873711c61e7c35289ad0dbe03e42418cc71321120e63d877c85b726e40548c8313790856201840905620b92053c01b042901be2418999014e264403786671362074464d421583a6245a0e8c301156101be665882f0906266405489bd02322fbc03740a79dba02a44de88eb0dde1a0c417899d01b2120c4cc821502321cd41b1806f0c7a19bc333898d136207d453e88d911be238c44b8b1f170e2d443568d5f064a31cc11e842f05261cac39682f505f20b6c2a085af03a101be07c80ad014e01bc3198ba508c2160c22284ae91d726b424188eb133120be2418999105e26b4475c0a9137a02b405586a113621b94333871c905f120c4cc861911d60464035882f003a10ec4bc8555060203d2417cafb1561120e45080a9137a02b405586e509062e8c4c64483905e02a44de8c0d136a0da439f88e116f6237c5a888d916822c7c44b81bb1372085402486850246049411f80b103ea264424189a116a61a944ca8b991359268604e890b0b6216cc3c987c701c1120e4a4809d1216035c2d68482905f02a44de86570ca626d460689b0842b02a44de8bef042a26d410580f90c6a199445042159342266410a8049015226f41b48657041606ec39f88d911c2238c5c38b7b0f3e048c07d882f06aa0f6c1f88403132a0ed44dc482f811602240468301061232044838994842b0da410589490156029c045808900da242c046898d042a0c0457d8309061632042058995040e097433489b1075e29f446c88e3170e1e7c7578f491e8e0a5e6028212842b02340458089131a31e464080a9137a0da44d089990cae082c30c8949013a242c0dd873f11b2237c47088e3170e216c5bd879f18f60d5407d8c0919260aec10a87ef0fe61fc4417819d07d6021c5fa84f309de0a5c6eb84809927399470a4c7b87b60fc4732899498f30da410580ab014e2cac1b680fb04c20d3433483db136229f40dd88e111c62dec3cf811f0806312e06583ad0665268610589a101f202a44de8bc5189626c24d0c61911d602a44de80f901160224046806f08ce11844d085c1134a165c2c984cd0dde3b12625cccd0c752f163728bc498071b5c6ab82bb1df12f9e00e80f496b732843b940a98152172c6fd8ca91342324c6974b298afa08d2540c5ab086e3312054c0a913522a0436089b10d761db405680ab193d1b1e14a829b0811135626e84d70bd502a64da8a810d76022c044808d17ce1cdc46f88e316a21e7c2e589a101522ca426a83e30d920acc4d8840718f606ec3348989131a04347038e0f16b513562e589a1136a02a45948a810d762f9c39b88e30f3e23844488b7b11ae2c4446f885b16a2252404e8ef71d8e2d9c2e88087102634142b28563131203ec23381bb0246266420384030092135414982e48153172c4d089b515021aec5f38c0313321b1c4c4810d0ae226746258771086a1cdc46b8b1111b22c7c44b8949013a242c05485450a8616bc392872916ce2b6c2e882991c0502a621a873711ae2c4446c8897129202a4053809d01160224485808d019604c41b78373190226340fa80d30d2201d439185f516ce1e3c2e887b898971b1c4c489b515021aec5f3873711c61e7c46f8b510eda0f8c36482b3136231ec334898d1daa0d9c703840103ce07d41d6899106de0cc2363c9b50b962684601899915021aec5f3873711c61e7c470889116f6237c42d8b5103760da426a89b118f619a44c68049024a048c05885d10b9e1b1c1f18b908d8f252404e8dd489ab06ec54086bb01f2252404e890b0d8e1b242888ccf0bd618ec2e8877108922a2c203840309aa3ae2601ca810d762f9c39b88e30f3e237c5a888d9163e03e44a4809d1216119c5d28e2b0ada15d431d866f136226744c4820b131a1b1c364836905c63a34342823d07ca389a5f3c0f90c7a19645f34a819d9e3b4c31e806d1e1a2a044da8c4b135219144c6837518063ac41034c4b950226d46258c79131a196c4cc4a818c7a03e432c86410cae26344d48a8113313c3631e80ab014e3c344da86590c8226344d4836d17b13c3631e83710e9a15cc4cc86430cb626a4625898c9927))))) (q (q (q (ReplayFast.packedGroup 6 0xe02585c9d5161629aa6cac59f1b294026185808e9d6f15b475b500783760f143558214a00b0fdc1fc8018a007154c4b480f4a0031554094854c9fff19bc2308a7e9ffb0dcc7f94ffb9a4a28e27fcc30b0432197a7fbc01908d215aa7fac3f9021e0d527c4c6f91f113fce1fc8ff182120d4a79ac6e51e693e667cc8a429fdf11b402241dd822a07727f6ceed1199197e1fc865e9a0f11bc68383ed07de3f4a7f5cc630c6d3fa63558a729fcf11b431d4fe582263f125b0cb6114d93f8e00a8019119d38ce0da8e329fc31b9c3748d928fdb1fb43d64fdf822a18c42b54fdd875a2c227edc4c91e593f66180836d1a1d3f5e236846f002a01127eac019002a005c46e4fd39f0e2664313856a9fa308a4495856a9f9f02c40814fcd8f0a1dea705cb53071a167c7054fa3876a30dc7d188389f971bb4375800e9f931aac52e42ef84c2097c15182ee9f8f0c041b68cd89f8b18042ff8040922f245c07b807704052df63528a2282430dac024873f16fa04827e1c7d911e52ce61b5804916713f0631a822913393efe27d84709f7b2d0c5a94fbb84520fdc1a641dd8df21bec6c941d783ba075c12e4fb9860e0c1446746d18da61b4278ac5211e2a1cda7dbccfb0ef21bac6c94fb584420d427d9c71705513ec62cb8593029e130403e4bf9878a1d4c41d88ef11f63c942018bdf052a25440b68bf8971710045c5831c9f5f0ddc1ba80529f5b15bc2b14fab8cee15e47d4c3750e993e9e2bc867119bd3e961fb8ed2877b0e4c1c782fb05fa0efc1de8a989f472d045844fa185c63a326d6c6351b5a18da13ec27d002d3e7e2e28a489f3b1bec3bc4f9b87da005a7ccc6ab148d3e5e3528a469f2b1a9452046d98ee62d9c36c478985361e227c9c39f1e2d3e4637086e300292c262c4896116113e3e320865913c9321632c89ec80d701ac642400f80d6003a495c06b1255005e0358016802b01ac00a401980d60062683c06b1a0d014e035805280ab01ac02a4ad380d62b4a03ec06b00f93e362908f0f0e753e2e33386e71f13119431c4f8780d6249c00a8019002e011431c4f858dca2f14319846513213e0e03585bb0b7201f20c0c0f103021542541c35d15053dee1b780f11ef53e061b98dbc9eff0d6c757480980d600644044bc18f161eac17b8bc09efb1de4631835498df01ac6374f7b9da20cd47bcc2a71eef061c1eb4b9f80d600645cf4c8380d60d4431b8c830c693dd627f8f718b3a15ac2c98f6d82f637027b3c4510a0e121a7b1cc711df13d867a98a730eae29527a9c7530eba294a799ca6b0ea629b2796c69d0d2e0b341414f1d80d6005c00a801911113c6634b8f190d353c6e36f86970d361de478cc6051e2f0b2c1414f11830a0cca786c4fd083a132a262c01f098a0a1277bc66d0c693b76188830f11913b56238801d022d3b4e37d877c9b8306946e04ecf8ba22a2a763c1a70b2d3b160a783a89d8709e434c4ec18f021c6275cc2c50e393ade23185629c2b38544ff4eb58d9627f2758c3f907ee3202286c50d08661202755c2d704c13a5e2c781971e31393e5868ef89c83082c77c4e2b894219fa713c8ef10ea3142710c1a90191387e38c8aad89f22ab270dc00513e1050e14e82ec817702ec0a14e158d56280a707c6a513f937ee27184cc9bb707d44ed4dd78b3a164c0bd81589bab01dc2df4dcb8d56284a6e0c0c302b136ee035877b19061dda6c9c06b002a003a6b3c9fb1dca273254dc52503de2a6a6a1c3d50b3a164c0bd8d2f89d216fa66cc21d0699333e06c835b185d33360c183d899970b2c34c40b9920e2e2c05c4ca187ee3282654c6f50eed328637b8778993b0b4c37e4c9b8d422992649c06b002e006400a88d2991b12ac25684e50889320e0d48ad298f71dfc63cc6ab1485318e168892698672f244e4492780d6249a604c35f1811000e189800292cb0c344b24c0d80d605dc03e4c098cb63882214c0290851115e01e845683331d640cc40038eda000a602c03b1b8104ce325813296470bd45914bef86123b0a5f5c9311b952f261ad8f1a97830d646dd4bbd8eb23a5a5d2c5f718652e8e3248c8c973700f475a4b338c02359a57dc60519b126f6377878c851f0c2476041cf851e073a4dcc2c91c3526d627e8e4e8f9f07543e749b18bfa3ada4d6c6ab14b126a60358017002a006445949a19b2629924cecbc9133101c60618070933301ac00a8019002e246a4cac0e5019126460358b9a924f005c493498d9c3229ca4c4c2e3170e20e447649498fb221ea485c34d11d70f6c3b948a186e20cca437c5a316a520be18787328ecf0d741e28b3317bd0b6e0248365048503e618483f1069902b6180810d06de0d42055c01b01e902a63628dda813b0c0448b8acf0036329a046c0f101170de419a40898afa01be1bf874c80d70b6c03580a9137a1dfc450406d83aa080a035c9b90d562fac4da806b06ce26340568bbc80d701bc4c489b500d60b6c4d889b901561c2c35289ad01f21a643818beb01160224046873f11b202b403687570eb226944ca84c905020c0c755886f01c6318a036cbeb136a0b6c03789890e7e236407c86a5135a02ac38186b50d6e1c2c04e806d0b3e16b43b3899d19621e5e2bd855080db0b6c35b86b50d4a26b407c80ab0e0626d45f5873f11b202745a0870b0d3201b43b58b53075a265414083030406) (ReplayFast.packedGroup 6 0x40c2876c671211a43ae72e90e38352069c047830d0191433603590591dd20f5421d849d09d239d486690e2a1d3005c86f50e3a1c63e0a0a0c1410715439e3988591019121e61e28878a1cb032404750e387f20fdc87086f520ba437a870cd471be2437e64990d9802a3b62866c06b20b23ba424e84e91cea1b7c6a386df15a219d41ed83f907ee324c00a8f1d10122e7c3ac83b506ce2552865c06b09d239d486584a10ac5432e27484470a8e158a846d08d07f533c61698cf0a0b3433403590cb0a8e416486c86710cee41ec86ec7831719416681990cb21b21274866806b0c7a10947c1854b0cce19d482683db0f0241641809054a1b301ac774c4e91d063ba42215055a12a415438f82a3054a0bac19b907aa0ab1aec82a8772a1a7324c00c8017219f00546b750cd80d6433400e84191a75433686590d100d63e0c2a3854b0b7613a422184a3091a158c86690d3219e19c433b866b21b1436e61a8158a1b306f41788c5321ae1ccc3038c6703be078c0ec811705522b841e950d786160c3404950cf8b3e0f6c0de90cf18a6435c60886f909fe319c69d50d78c7a199c37586070eee078c0ec871705520eb484a905321ab1cdc46c8b410ed621e44ea50d3a1a2339c00a8d3aa1a3025c0d38ce70b39433e1ed83f9037a1ccc629830b061a22f444488d311a20ed443c50cd80d6432c2dd8099012a0b4c673859d02b21ddc61a866b0cce1e12865c3d500d5422e04c83fa87ab0f5484550c38ce240ca858ca39148e32ec537508b97aa3ba600e8d3b8b3a2af60bd81a702b12aae637833680d7413c763908b216201ac1ed842517ee2afc7d885970b2602440498279072e3a0c250849d1926433477486990bda17f435580210ce219d440488932186432c7d98abd040a237c5558d3b11793ba646780910126324c1ed863d0d7643247748808a19b0fc484550cb8c7a185c35581e71f660082864c6710cd61c02863c69b073e166a862ca9300293cb671e8f2ca187006400a863d0d221cdc471879f0d56008438f867505ae224c0fa8c811b3e3a3445e50c18b26165c741909720cd35c61698d711e3142fe638812a990f0c1c64350bd8dfe266285dca1514020bd41c640e981d603a41e982a900f942e61f489d4a16f1a8c53440018002244258cc2f5163142d65dc9082a167001450c50b1a11601ac857c59702ae42ac2c950ad8f021c7c33c50ab99ce10640494ddb9bb627c275aceb513f542a620b8470a14f29943658a5ca14b0de4199508ba09e165c0d390970b26138420c908aa147081415450a1802a008284fced911a542766b788d2a13735bc649505591f62dc482a5099a1321d7c3ad8a10a13328643b18a66a12f030483850959ac2285c3b18a64a0f74134002907b13e141668298d790e72236444b8b8720b2424e50b8a03120e27b281ac07900f60f5a035d03500d63b1c7cd4e2b83fe0aa24b8c74312e12aae5558d9f06f238aa81ac06b1d8e40d400b41339452299452e8a47026629aa848c3430f061d2a847c6a514ad423616282d3193d40d604a9035003e006c2cb815920e201e4845d067088509ee13d81e4a1130fcc1fa8016a06b40d403583d50b3205547cd507f8eaa41fa843cc2313dd42164be875f142d420e3b990450d82411a665c2d31995420641287fca06b007c22283d520d601e400d9034a0ff3954539507d847229ca835c1a70b3141761fc83f7002d01ae035905d20d6128404b801b0b2e41c42a8507b800641e650b90778d4a284283ad06d20e700146e5507182ee0562837c9f70b962812836c005142d41ae04b806b003e006c221807920d305642cb4c2b9492297c6158a2aa0cf12842a8506585ea1ff2093c1270e6d418e2fb861ca0c3283c4fd8e651399417e51a852114851c36250870ca0bb01ac04b801f003611141ea8079206b05642cc406ba06a007c03586710886416e2708592a0b333a482bc6170d4a27f40fa89e6a0ab1cdc8294e558ea61d6c532406ba06a413c2cb83f1029e007c31e85930972131c27f84f908861284333867500fa007c22184251d6e0f6c2a887810e3e0b5c151904d20a601ac02fd0531af2414446b8b711622017c532812b14b9017e3aa805f00521a944d5897317f227f2035c0f100d60d5c72a873ea0a7298c745c6a514dd395646b88e316221e7c72a812b208d395674589ce80bf33a402f86911caa298a828cd790e7d413e1ea859280bf017c3b9504d9ab229ca825c69114e141265d7898ca08f172c51f504594da410e2e58a42a08329642298a24a07f40fc52447558ea61d54533503f9ee628ea81ad035098e40ca81ec5cb148940ee3008732a07308640f250378be21a4281acafb20672ebc4d0503194d21aac537502f8d46324a816c07d2057130434b4ec598de3b12814c1a9034a0eaa813ca5d0b4a292a80bc1f506b208fa727c641202e3be25c2c20b044e086452f89ef1f1e393c61141b186c62e120cdc1b10336048a812c20f20471b3c30e4fe3802e3f8a810c435112e2c7c353901f95b62a6e5578545153614fa80ec6e10dc6364a658ccb10d2d406e628853f0a4628f280cc2770d39405e586873ca02b0bf43f350138e620cd2088c1110ad53cbe2b88d9e906706e40dd8f2e87d720cc1f5501181e23ce26dfc3671b7d05760bc815ca01f3fbc319500d8c763f142b5500b820a)) (q (ReplayFast.packedGroup 6 0x44128c3d10d088219dc58b9075162e110425090dca30b08a41a65183a23e329a8c0c09121d145f62c9859719ce025c84b4b1788822c5c335910c962f2c5c88651798d1e1cca58bc05f08822f548bc84250c7a19dc8be8a17162e29728bec44100be45f45ea517f93ca241c4fd517d8cee3d5c8bc84251b9626b435589e913fe2c560fa8b15120d45e6886867722f2152c8bdc30106e22ecc39981d9126d45e62508d4d0aa2260488f8b54a2ef14843cd4b1793da280c2f781f5162e241a590ca07142e283c5048a131642282a8bad16f146145ce3f68a46a2e316b4535516f8b5a29728b6c97d0ed545ae5a9916995f232fa8b3c6c1197d45964be876b076a286477e89f0a2c71dac1da8bdf13e145862b1877d0a0211ca664ca5d148e29ac6648a28a2bf0ed41e289f0974742548ad8ba2a2bb04246c9515b8ed633fc3518b53142545665088a6513ce08c44e751578d962c34122515587c2281a8a9c9271b260d4a8a8c3ad01960cda8a7ca13000627fa8a6c0c30081452e50b85ad141145261f08a0ea07b40f45385147834a1662709ce131475451665f90f484fb09f4865514386ba28128a0c30106da0cc289fc5e30e11432e34c8c6321961c0289ec2950e1144d64e38db913bd0ade1c8838d056e09ba590c51108a63dcc590848095e32bc448c4bc197822a2a3f6c5ad145907e63f681f8a247049c0b88cc49e1f3c3c39b4b3393322ccc48d4e9d9d3a1ce2890c605223f02fc02051118d2e0b3434e504f8d360264141448da24e1bdc22280908883110488f904f2242448c33c8d43087e1234250863d2222167c2a58f830ac644e48189135131944ee2e58a72a2730804870513783f60792888c593098e15448609111012a1c0289ac73711b244ce5a0912ca2631dac897c7591b9544b6355912b942632ac4ff51298dee09cc34c5009861a4022893cc93224b005c76c51238882017c7e651218cde4432827d11f0882017c33d80130cf617f483a91191982427a5eacbd5209d447e2209032a2371df48728592a2330c1481d50e589fe339a5c2c2a1066d2b8e1ab8352888b181413e86988883111422084250c7a2e142748bd50a963e0c221910b093a199c57190e522321a3c878911aa2334064047911782a6167280cc605203143965718781213237c438f808f053a1a6408790e495c71e0457186e31f221b8400b88cf11a6224c44488d1210a0ed41b383e112a92b8e38f829d05460b9c15286990d361cc4263833715c52e165c28675221942660a48153221e01f2805c355069a402c0204b85888a110488a8667091a1284827843f0aa242642c991172232444435d86930d1e426421f863d0b2e3034060808f170a44760028c719416172c50c4b8583fe07941058b85142a296c5388ef918e232fa5c2c20b0e6e237c46b88a716222e1477c8a0e970b32fc5c2511b800a28544ed8ddb141e35e439c8acb95961a2288cd0c1209d2b8e5718c92a22f159c39981130c0a010288ace830cfe444e36e8c6c95c700545cf8f1d10122b8c64051118b2e430460680c1221f37c4047509986020c2c18688c911a6224c44483b51b1e234282ac6a514b911068868d43093a11143c090990c7a413422090531a9a167c82a510d9d06110c882c4e90b2541562a58f830e6e415446c8b4100d644061f08a16a1fb0f8450850df83ea280a864c01502b135362c990c1012e339a222c05f1ead110686b830b061a0244047909a87ab07d481b406b8ed61a9467f405f87aa1104880806b09d2017c70c83d51cea11142218f83093a19ac13c8d4d21fa181486484c707de0fb486f50c98d360b4c8648b01012535361f983f51a8e3532880c06b09d2017c87fce19206543de18191049c3319c4221487984f21a7202fc3d500be110620d8cd480bf01ac87f90f709d2017c885854b08820f54212863d1cea110c251866f0b760f6c1f78563037a4404629887920621cdc46b8b1121061d4c70c487994e229cc502887913ad442e33a8442a20f172c5204d4d9a9a437a02fc05f220e0f52884c73306220c3c48f5107861219ec39985fd2065017e03584e90886199c24e84a321ee43fc7c1854b0b7611041ea84250c7a1e04678910100bd44161878204a1cb1cc430290e480bf0f6c1f78309037a314c1c0805f04f235347aa83512207364c80e84c70d35017e02f904ca2033e0c1818c6f1556079c14f81ff0752055c46888b30bde1a426a3c6f51a8d25b6355896c95570c0c55550ff97aa01aa87ecccb04f21a6434e84c70e0143ee1cf859ca1f306a46c950f787e20f52220c547088143d62e58a0a82831d641da8141195543ce50a8cab14012d165a28736a1e31ccc4c08307011d34ee00e84c91a7543be51c8521148d43b61828307123d43ae47788e916e22c4439b877314e1439e0c28187066d43861b68bb2a11b11cc04b84fb21192e8e5328a29148e29745d18a6aa19b335c2ce50cb83ca024285aca091476000c4fa50918f3a314282cc36f176535c635188cc87ab432c82c806b09d239d42128ee90942128c24e83d50a963e0c21d90cd21da35c2825cdcb142d35c6875904b216a37c41fd8ccb1ae2024484890e6a097412c85ac2d307f5353613b80170c0a3532825c3db0c7a351c6f890e113220b146658d7101221e342f687310b2219ec064834304b2079c8259085216a) (q (ReplayFast.packedGroup 6 0x2014423840d056a12cc566454f8c7a414446b8b1111be229c46c8b871682225c83f82251af233a433f91a50d4a26ac4b9893514ae27f44f3839920ae300c1f286b70d6a0f140fa859f084a0c9406581710a9e1eac2b68a8b0bba29028d3c56d0ac5469631e905111b22d046bc8897170e1a9467489fd13ce28cc1cc9057078a07d429e8324a34703ec09151a18226117c022519f86ce0da44df4ac995922fd28cec0eb0aa9466e2bd8a7aa333041402051918bf2186a8c0c56b092e159240bd1331f06205a87bc0f321ed455e1dd82f5071544ce7c18596a22b28a42d68a1a9f370fbc7cd42d5861e0eac16a8155002d18ae188862aa2230c241d447018992108c34b85010e01442e5b88c28a1ef3e0c2aa507b88be108a25ec5970b26053c25e807ca093055c55f8ec9074a16747c181871fdb138c2df4eb5802a2022672c6e319c934d66658d349ceb26d42b54e198032364c0184dd5898e1b8434b4c578a9a15540788584962f1b5c3da4af9898600624b6c07b1ba908966bc905111ae2dc45888224888f2d8c1d482cb050911063c78806844b1dcc75a82250256269c4b7893117f22972112c9ab12e624d45fc8a6480bf067c220866500be08940099032844b067c220822509d2111c73a8fad0cca224e82286ab1319110602f84410ef63d5c3c2449d803205542ce4441833e0894274859f00be18f473a896d088210642ce817b1b8215ac57c8a87222a1aec24e843b0d023f64449449d884a18f485886ab09392be62748e75083216740bd8dc10ad643dc826496d844a017c6a18f8315f21644764919b0e6225b257ccd43033e08947c1859d02ae2be48c8841b0bfa18047f64af9833e089427486671c7a33524b6c2792331067e0cf8d428f330f1450047038b9628b2250ca7122d6285224eca69146a417c66243a18a22286a1ccca671dfa27f20cfc22509d2167c02f84250c7a151c2dd854b1f0612841cc877b1eae1df43a186bb1cea3eb41d08b17003a106421d859d0cfa37040ac8097012a067c37e8135153e0154150829d053e0ce412c820b093a291c5148a5d1f9a1e64664449d935a3be489988a2874308942748e750732017c7ab8f830e0612748c08591206605540ab8c571a8e0e844b68c928e073a0c71e859d074240ca1ccc4a1044a13a473a8fad0e0616ec1cc8441003a106420d859d02b2025c380904887330894381805f20663e0c1cc8279153d1c0e250822509d219c43398e3d1d0616ec02f859d0e0633546e08b5520f51c0e25086711d0608942748e751f5a19cc71e8e191f06151c2cf8a8710f21c0c35d8b8d15f13f362f7824495f341b4859897d22c62be48a244a180be12847e6805f1eae1286112805f094219e421d8441073240ca857c217226d0e667c183990e6218147648157213d0e6643c82790b22131c8888ec907320e9a250c2250a8e13a42508e750ac512861128f830a96167c31e84a1087619fc857904d2312455a857c41b08322a1c54f88790d760a7c8708893a07a1cdc46c88d716822c448b2914514e5128611284e900be109431e84410942442c44990aea33716748888ec9062242aa449cf8304f2466439886051d92055c44951999f061a742c89180888f19ac223519785421a728cac9e914d6284c4ff89d103ea0d7c039519190f240ca552c6a51549461e16682c90c7546061848ec8a2230c3c13a83aa844b089420c8592a1ff280c5148a3913da30244ea4df7914e37da87bd1891319432e35291009a431a948c34cfb93ea07d44ef4cd18fe2084a64fc9fd1466333c4e74bd59c1e280a270c6a514710f568888018844b0f54112859309c243fa552d10714cd09f63bf8cfa844b0f54220805f154a2afc2c985971f620e6c0aa82a7044a45e43be422589c23864263844117aa1814112827c97ab138470c909e954b110402f8fb104f22a921d0c69d07421cca579c30f1a410e66188839901223342565c30f17a90f5664f83d50882017c55f85930b2e3ec427084c702aa09e4565910b15e60e8c187918095e709e40aa8abf07360a9c57990cb0c0a427a579c15518ae43a2565c4a1193e11047d882790b2e05542c984c707aa017c212863d0cf62b2c1d18af321ee1c3c1544acb957e0e6c15388930c0a358c6b480169127234446488b3112641440fa8acaa31f225c34450afa32a414a64fd03323221104857830f00be44342c9918f093a439413a83a3054a327a8cad05111b2225c6749057213a185a8c9c219069a094c0f2519180be446a857d0af0881463e2c9859709c2053c03e4ae38082010c57151158cce19a488a518d86221cca1eac3d5088231962fe8cd487ab11048c686671d0618f4250866918ca45c41ea4ea7951614b475343d5884a0f528c6c4410b2e055c7f691718c0220ba112c60104f6089400b50df84ea079285ec30f20b50f5646888c911260f54466509da1be27b282dc0910126023c85e4d29a2e228d25eac28107551286220805f06062f5425084e90a963e0c6378d2915553bb677689b08943416c250910ca0b72f542a880eb01e6110402f905b060631bc03e83a304ea09e484e515794de29cc52e8a4714ca28a439b85f722ad462e2d68a32a3131a94883518794c6308c4f3514798062a8a13dc27b002d40b636f902c8e031a5c8888700a20b451c08b44418882461c3388e191d06) (ReplayFast.packedGroup 6 0x30e2004c00914de0b546b24bc181ae047a16ac67f00120b545e050fb861243ec8d391bd0dc21b8c75a91bf82aa3b2489951bd9ac62344647c603191d43ee1f783ed1d6a131c3708e71a1f61a6a16ad03d0ada0b548c04bc1801239c45e08a5a9ac718146b14bc1946e29bc4f5863d0d6a1adc2e785d11781469e1889048978328040fa89b312f624f43cc8359234e2f0444c881b0a760c925e0c6b703ea1d4c2f791a71036229454b87e9064a083c21782f901b62f028d3c75311de2fe4007c3e3001d45ae40d8bf89ce3002402f867f1ce240f42b68c230aa603ac83dc981123d39c60048a5b0cfe39c44f5506787de0fb475a4e7194de1d4c02f8e7109821464275859f207a308c2ce813d20ae28541f083b516a645ac47486bb15ea1a6c132838ea0af2bec0ab88d09ce329bc35b8a3700be26cc4bd893d0c7a40f42d685cf0ba2308c35a905711d628545a988f30f3e08c471489d291d729bc3a9816b1ce223aa82bc6b711f623e44528b41041e46c2738c9b312f624f435d86d715161eac0af807d0b7e37c455f88d09bb33e0c7d84c238c06132483d4bb98a9a15542bd8e70922b3e0c87b80f320cd124e87b807c83e73504551416b860631bc8d540098cfe00240b5876f03e629743a989e506ce124c5079149076a2552249c67f001205ac3b781f314ba18f44f2873711b22d0435b836711ae2c445b88753126225bc4d3849307c6469a3b7c4c10a3210fc2dc84ea83e719fc0b5863d03e61d4c3b789ed0bde308c46f88dd114e2ba20f9c63d122a18f45dc863d0e6e237c453805f0bde19fc004816b0e0a18f46ec81f30ee2415c8a241f386ce17bc46f88a72352236444b8a8911c61e7c5b891ad237607cc002906d17f227c20f9c683233607ca8ddc0a10146101a838c59717ee46742aa909920e107ce46f88a7041e17bc8d488d9112e2a248dd89d5236a07ca8ddcb41234d37661b388e30f3e237c5a880090c7a46ec05080a31bb2101c637830307b646aa8ddc3670c7a237c453820f0bde46a446c889715122d045b8867f02d6124c3b8861b0892237435b91a78d6a46c246ed1a71319124e02f867f001205ac3b986bb11ba124c5fb8abf1f6237c44648bf911a5124e33f87810b3e3e0c13c86990e6246ec1d682a50ed61c7c4c68493234d2376637830323762afc7d886870b9623728ddd1bb1f052e7e00a8b9ea37709e434d8591075146e65de8da8a36f030419b51ab874a0e8c0a791aaa36b238444881bb09a907ce2e888df114e083c2f791a90b9e2a2c43186b882d719fc23d87050c7a07cc4d3896f126227945188a5d0ea61cdc46c88df11ae238458f8b4116a22c44448916f208e173c2e8876b0d6a1adc0b591b51c0e0dac71489cc9c0f381c6ab82b1057608f28dac1eb0c2a1514662816f182905ae4b789a70f6a05ac5f541f38c7a07cc48ac91512a6262c4f691b38e6e407646c88df11ae2d0435a88a71622300c35b91b085ab045480e82d483e718f439b867f06ce07ca0b5c86702d63c1e28985ea91ef180c47b42d58ac61594231845f0226111448f41f38c7a237c453820f0bde46a446c88971512238c3cf88d716222d4458f847b236626dc51c85cf05aa07cc3b791ad1d0e3c1a8d9c8e1112246cc05280a1133616b42f551b391b2225c35b86b50c7a237c453820f0bde46a45448b4123631d4c2e785d115161eac8d7c5b307921daa107c20f0dae3be28d6c8e30f3e1e228d5c27900f9237613c8df1153e2372712c8e30f3e23645a083c91c4a1daa8d4c03d007618826ecc98f06c22a82644c605061e2bcc6ea8ce50752069c00b4c598dae2efe1f1877290a3130427542df85be3162112c3cb191101b614f806c801f32945df40098012295c1128ce9001e19fa16ac3670ba2173c2e581f30ee61b5c3dc885123521e2471841f386ce17442e7877107c63a1c78387b903e60a5414d87a7048623b4026400f8c7a1cdc46c88d7162241fc53289e70c7a37642e58a41001e0dac6e289ce801f172c52088df114e46ac3b986bb11c61e7c2b68dc5234e1c3475b85650892117c2a68113022a340c0208f83001e082c173915904ea0fb416a51ab8c7a1dc482b91069bb3237c4538c030d6e2d0458f893512e626ac51986b51bb20d5c1b589cf060246b45b391ab1c5229028d6c93512e626ac1ed87711b7a186c52084f32357177c5458ecf0f553c1e2e88e309d9f16dc783876a9bb328cc35a88df114e300c35b8dd91d9d46a6005820d08b21882767cb671682329449a897313561eac7674dd9946624d44b989ab0ee23762004d055044a33a433f847b0c7a00244c5895305fe0da44df873711be229c613820b015a432e2e589e085ff1b2c3ad87391c9e236446f88d7114e2c445d2812b09e60f8c0ce80870f721fcc42882130ab60734422400999d211ec1b3873911ae2c4409588df114e2e9446c86cb1c9e083410783130b12432c0ce84f3115e00ec3ad8b9b0f7221442ad884505fe1a9c004455b89e6156c2098458a1971a944db42ff8706432a004c847100a0bfc00484b30d1a469635482b4a0af186c22491a69bb31ce446b8b1111be229c46c8b1f0c363a1c6ab84f3033a38c22a7c6d51bb1089683f8ce90c7a1624112905111b2237c44b88af114e153c4db8a5d14ca44048538c27174a42741c183e30d5213cc5cd86170d4e)))) (q (q (ReplayFast.packedGroup 6 0xefc50a831302cb10d42f786b50b5a1adc1de87bd11de23a444c8875114a2bd40b243bd886a17bc47d88f9113221d4452882502cb2b6c29f87530fd614940e281c71df21dc427b83bd032e05921dfc1f3146e29bc0048675144e296c4d9897b127a18f41df8a011c8b10d42f785cf0ba21ad42d68e450d6e23bc44c8875203d39163a985ef0d6e08945f987b50dae23ac45188f9182b3be458bc2bb0ee523ae21a8897163e407a430c5450a7e036c60a43bf8606002433a81f3144e28dc21a8a6f0ea6296c2f7863d0d6a16b435b83bf11f623e444c887516822b6c2a2876b03ce45423dec7530b9e17445de91b917e62c5c3b944b7886a17bc11281ef17e6374443087e705f21e1c22687bd09e212da1dfc2570b9e174447584c103f7415c2ce41f383f641fc67480090cea08b431e858903e625fc4db8a5d14ca28a4853873711b2237c46b88af114e2c446138ba502560aec2798b9b089a06743dc88470fe230040e5821283e70efc0fd8009185241fc0cf86750c7a07cc35286b70c7a235c58888df114e23645a089ab12e624d452b8a110d6a300c2e785d1177a2a8a10bc20b1f7907ce46b8b1111be229c46c8b410d4a26ac4b9893514ae1ad46018e451f0644cc55f8593097a053c0aa88cd00fa12e400b82e9042e3f6c4fe86b703e53f6e0fe855501e201547dec36d04b1391635288b50512235c58888df114e23645a089ab12e624d452b89fd0d6a300c0f9c5cf0ba207ca45ac3cf116308048a043bf83f633a400486750c7a30a446f88d71162229c588894112fe26dc52e8a65145228e46138ba50256311c21a86a70d520efa458c8d91a4a2c7c352811b135625cc80e8a56877f0aec0e28ebb1736388c8914251812613320fdc1fb00be09448428683001219d411687050c7a3ef41df894112fe29745148a39142e17bc623873711ae0a64722831305ea07bc45a87e71ba2137445886b89c8b28e45148a5d0bde311c39b88d90532237c4538825163e10d450b89b712fe250434187050b12173c2e881651b16448c45b41658e5a149c3f581c5038e3be43b886d707260e2c3d781651c893ef67c191330b2613046068554877f18f439b82510c7a0efc7de85ad1f2328c44b1899b124a4072126c6051baa093400b4253830a439c1298332918f007c3018fda877f24744ad8993203a283a126c6e3088907ee02f8251210a002433a863d03f629744c685ef0e6e237c46b88a716220c6c1df88d302260c342b5908d04990efe30282771be2375435d86e30ee6324c1ed900923250cae07590e08637180c26488c7084507ee1288f9100be002433a863d0636165c19581fb018215520fdcbf705d601dc83483d303f50cae2c982eb00f641c41008c570d761a4c2aa90110e6e0aa4195805511be235c12c88a7162244da18dc25105124214004863d0b3e46dc39b88d911be235c5a088a7162245b435a85cf0ba20c6c65583bf13f6263c48c8957228d0c6e48e89f112b6264c18d8a0ea36f18f439b88d9168208042cf8c5f22813e4612880090cea25b45fb82eb00ee01ec8db8f9120d146de30282771be237543718017201247127c8c5970b26054c2638f91239541a6047906883f707ec13b82a8a26f082c6ab8ef9229122d64a0897f14ba28a451c8a030bde10d46238737198a07bc46c88df0a4e14943c78dd1163e216c45a87a30a8a1ae406c91c0a0932d4c507503996a6281a720c307236d2ff65a988889513130457d48b38982061403e425184ae002433a863d04a237648de8a8914ba27ec3a9873711b22d045ef859f157e165c2c988b302aa131c8e14a899bb209e481c8dd9237a0bac03d828904ae2a240ab83112092167426387810a361c7c1f78f909513232401a883510da234c2e785d10ea61cdc46c88df11ae2d0435a88a716220c6e6a0914684a3002433a863d0e6e236444b8b1f168209445108a3114ba45bc21a8abb0ed614fc2a283ad019614ec0f3831b17fa27ea128c63d001219d439b88d9112e2c7c5a088df114e39041288a891f612b8e2d688d495131cdc46f88a70bde46a446c88971512235c5888b41163e095c89b828104fe471c2df84c10b3a055c7c988c911aa232c43688d315c6173c2e88c4718061adc0f78e30a38f06140a7859f0b3a131c71088c91dfa234a710c3112092388400a51378e6e237c45385ef2352236444b8a8904ae44dc8e385bea26f053c0c3911084a318f400486750e6e236444b8b1f1682237c4538e4104ae09447d842578c0613246ea8ce509390946181863d001219d439b88df114e17bc8d488d9112e2a2458f8b411c8244dc1288257239247342608331073a16728e6c07d18de061419c51378c7a002433a873711be229c2f791a911b2225c5448b1f168239048e4827f05021e0431e80090cea1cdc46f88a70bde46a446c889715122c7c5a08e41239a1304273859d0e3e1b8489b51cd80fa47340a7859ca39b131c34991cb8a3642b28e4cec5238f130457d869b0dc21b8c2ce913782ae0554649886d20393b161818ec500f939064b691bd17ee2afc7208a21146229748b789fb086a2aec29f876b0a8a0c6c29d4e4184f2471c302830f1be244dc35d8e40a38f23244698f3711a9471610c9136a07318140fd830f2071470e3028ce5002d470602584d7091146f61e782eb04f2080415442d586ca) (q (ReplayFast.packedGroup 6 0x2a0e7ab8008916b1a6434b82a1053e132445a88dd91a62b8c5fe48b59c82165a141c00905060f440a78ac48507094c004828304f20f3c147428380be1b7c03e84c110a2431c38a877884a725b400486df11ba19fc45a88c71506061c6e7869905060c141294e57a07228a2141c1870506024418382529b9f061c3988252950725b436f902d0b7e18142608f190d363f1c14148b5860622d40c38252916b25b445a4107820e010246ec96d00121b7c33a8dcf150623746ea86991eae417478b4dcf80122a0c0bd818715892a0e4b68009116b1b7c45a48dd8e62181410190e6916b40b42df860509821a6c7ab8f930b391fce3968dce8cf3390c2a842ff82ae024a068c35d13f5002600480d120f90b764b28259213d05fe14081e481a3002481886790cf603446fe82dd14d605fc5018a8311be229c473844911b905fe31e873705ba08b431e88d71622067c0bf919b13aa0da417f8e55116a376216ec63d0e6e1aac4bb8939135e18f480e40d1801219ec33c90311e0e37f4116863d1a2e395c39b8a0311b2237c46b835d163e2e1c46288a71622067c0bf82ff1cae29ac47386c10d5a280c1ae8e4f136e25fc4a087250e4e373c7818bf3131a11ec2ac86c10d5a173c2e887b501a20b7489f42ff94d61b0472789b712fe17bc23d8b790b9e17444c682ff07b60f8c0438a65234e1fcc611909f0386084a783cdfd0c7a345c72b8a6b0e6e236446f88d7163e229c588819f11ce2d940bf898d0606082c53586c10d5a26dc4bf894108f6156478387730b9e17443928e55184603442cf8abf1f62427c1008279109f18140f240d18a8233142178459109e214c426806104221e2c35780d117e53c1e1ed8f449caf1aac4d7893912ee46ca715c6ab0ed60f144ff4dfd9f9229620bfca6b22ce285a0bec17d02fe0cca68fcd1f21d920264e18b5313a9120e44b8adb03ee2c7c40487630905367e05b80de9b1f149c06e4c898af6367a606cbf31603374480a87868e1f2fcc3d587b510d206cc78342758d9a3caa10bc27503fe3eca004c00914e2297c5398fbd11de1c3c1d686a514ce085c81a901f07a645b42cf8bf70b26017c7dc90710aaa467435d86930d1e03c419688cf13ae07941b4839b8416393a10bca73075a1a945338a710736376415382a5079e095c502914316022afc2cb8217119d2c06538863d0e7223645c38a730d4a299c6ec825700f6167c3b587810e4e3a7418e80cb03ea27bc33a8b010b3a131c28d871f0d761b8c3478e4f1fc63884105808f061e437a580c59102ae4064467439b94e228ec5808a730d4a299c5fb8abf119e0a041cd824d02aa0fbc1d54b0194e60eb43528a670b3e1dac12b8c0d18de138c57d8b01119d3036393863d140a450c39c88d9163e2e1c55d831d145607d433a89ee8e1f3ef4477883b104e00245398a71128a26ec31e8dfd191225f450c83b50d4a356435a86b7203e14d42cb813d177a2fcc3d687ab10061f14407870f140a450c6c782f51d3a401c72b82b68e1f164c260859717ee017c838870f0d2615548ce8c0d1c56233a80fc00914e63ef44778fed94322d4c2d68a3a9fb7001c17d81c707160e461c883df028932260048fbd11de37f45398d59157e2fdc4678281191137f65398a710c7a167c8268b531bfa28627dec009221629c26fec2571f7a09346fe8b1d119d3ef60aa8fbd226609e431583a9061e233a7dec1550b3e29cc4c18945137628ec39b88d9128e28141818b63075206a414088cf019216740c28fec9bfb09347f188cf04fe18aa678c30f0751305e160871e96770b2c1d248eb85ea1f9a45bc897170e2cec422489598ce4632404c2f503de23ac60b884489072aec56d85af09051ece18b8126896f0ebc1ae84008927172c50e4483853222da1dfc0a5014217aa0b6c16d04290ef68ce83bd0dc21b8c7638808877b164c260907084b30c2c241421782aa09320f9c51b19e106de052809f133e114c243414986ba27ca088c3170a8500260f98a6f1aca07cc53783bd042e43ec0048f8322662fdc2c984c100fa05240a6824d11a1002650a8a010ea6296c2f780090cea26cc4bd893d0c7a0a24175805f0b9e17441df88ef114a1ad418d81110b6612da088c8ef103623c42e885cf207a0a2417a83bb0ea6296c4d9897b127a12dc3458dc51a7e03540db805506ae0c8c3d981e7027a09642ce8b4f043a086449389b5022223421dfc5cf1402285417a8753136625ec49e90f30b3e16c42cb91b90f7a04f484088f8842f0ef40048675042e3e0c5fb8593221a1304249421783e600241de83bf142a29bc3a98a5b0cea26cc4bd893d0c7a0a24175820100be40f42e785d1202201544e9821711e2224435a84b7036e45a42d985eb0d76141485644b797e636a43da86d721d5085e35a8bbd0ba2173c4d9897b127a1ef45f988fb0f6a229436b82171df10efe8de8dd8877b07cc5378a5b001219d4513863d146e0efc1de8a010d6e24f44bd89b3142a0bd43a985ef096e23bc44c88750fd21ad456d85270a4a07bc3c787ad0b6e036c66944b7942a0bd41dd84350bde45b42da84b70c2e225444f87e7104214e419144b79366089449e8bf310062db417a83bb086a1a0c2f7897b0b1212dc0f788711ba21fa441382b7032e37f40a243bd83e6162431e8009045a24f44bd89b314b619d45138a6f146e) (ReplayFast.packedGroup 6 0x274a428c05f0e2a28545378b4116a6167c4288bf700be1b7c7a248eb8ec623aa657c309195d252e1b0894a9a9b269c65ac1b7132d32be1f88fb71ef92dbe35487aa825b2dbc096411f80120cac08f4c298aaa24dc19a81ff1f052f0648389de96df1ddc8c08efb1eae1bb487c427587f2094e8648019187504b63bb8efb1eae1bb40e28e18823f094c84a811f19d2002431e82750e6e236446f88d7163e2d044538887128225fc4db8a5d142e299451c8b6f050604b429086750fce2bac4f682fb204a1aa41b38efb1c62062c7738c9296df1ddc7ab8efb0dda07146494275823e002413a89159df61ddc7ab86ed0a7b0fe46494483970e0bd41ae83af1bde21147a48ea684eb00241299095185223645a0806b0b3e353465741c58352069c48a859c823f094c84a8ce90c7a09d461488d911be235c58f8b41114e221c4a0897f136e297450b8a651472047c14185210fce2bac17d81c5025b297451c852115d61a9c4db897f128228a42298245086a1aa42e68621057a448c551411f84a6002413a8c2911b22d044438a650c7a225c51c86a714ba26dc4bf894111c222445bd88df114e04b42418ce90e0a165c2c98f57122a069c07d8dc10186425c424815f16de11ec33a89ed021a0fdc1a18367204a1aa44ea8c93067206ec27681e7023e1c3c29e861696df28e431e867f145226d456d856303ce161c1bc8338910f425403587eb8d4a462a13ac12d0906002402f88b10b2e46745b78158825b094c84a8ce90c7a167c4438c2911b2237c46b8b1f1682229c035894112fe26dc52e8a1714ca28e40968a472162148421a87e715d628a417d81c58cea27b41b390250d521734718412d84a6002484a859f110e30a446c8b4100d6299431e889714721a9c52e89b712fe2504470889116f6237c4538825163e120c67487051eae0f6c096847b0cea46044f680fb021a0d9c8d6902513aa09d40dd8bc10e1d04b651c8a1714ba25fc4a083130c7a19fc72b822d086a2b6c35485450a7e079c065872d0fd607141358621071611241d6856b0ac604b419c488784a6002484a859f090630a446c8b4100d6285c52e88df114e3e0c144805f19d21c143b685891eae0f6c4438e4107f232d2720d09511b22d040358a4714ca285c4db897f1282238444888df114e1c1431e847b0cea466c4f689d521aa40942e483b3236a1c3a65aca4714ba2d042cf863d0cfe395c10084530c42082c1808b2b21c23dec05f8116910f26dc4a088e30f3e23844488b7b0ab240444ea81bb236a0da420184070bd60ecc27787930f56221c40788690bc2144c04288dd8336012417244838012017c38b825319d21c1431e8c2911b22d045c388dd195e32d44a0897f136e285c5018a651472241c353848313da19d45144cb5a12a01ac8a586a513fa2d345194caf8b2e155484b8b6f834e3d5a48ad1811ce923764128b8716820f4c84a863d0b3e01ac4a0897f136e285c5018a65075e241c5fa82f50d5227b40f386751cae408451c8f83055209941c583db1ead23066b18090917739042cb425380122b8c48a871511ba017c00486df04a61f8e5fb859710a23c5a129c63d122a32bc12980090cfe08b438a88dd00be1b7c2cf8f831be232d478d87e28feb05145b782e48fc71cdc471879f11be229c46c8b4111ae14d436f86830e0a1db42c48dcf09da351c2638dd50892107c022859d195a17b423a80af212e030c7ae85591e720f6c83091a90c36188415e86db041622fc46088bb06a21fd41ab8213001607340e287e30fce3c1c4db8a17140637bc0434f078eb23c1a6e7c0150032373a65ac00907ee32d2657c8dd0ede245402f80090dbe32bc5fb8f458b2e3c5e84c8e41a12e1552657c0091eae23747c1800904a624541e986750dbe37c41028fb304e6167c31e905111b22d0438a8d3b1b9e125c1fc8014892f017c6a384c7092e16740608552928f0fc465a48dd80123d5c00488dd07f2093246ec0090c7a251c657873711b22d041fb88dc995f1cdc46c8b410dbe167c4b68caf1a76373c78c8f170982164434c807d0e620614720494784a6251c0044ae38dbe1dda4a3c63d0e6e23647ab83f5049a095c7a28abf11a62b8c4a34f458b3e35447a283111f272fa43994f45928e234a5f4c15717d218aa4a3c86d1192235401a8835128d3c6e1fc8f569e0f1d9c4f84caf8c0a32bc34c4e41819206a41fb910295071a6439883aa91bb2fdc7ab88dd1d8e431248ac00906570fc47ab425384a618f402f89150e6e0cac458c07721ed0cae02f8009065613042dc859286571b7c03e91bd20e208048de86df1be223645a0859f11620a8454f832b1b9d2456129867f0ede2a0c48a807c95070024129867f00be30a446c8b410ede1b7c5418f071c821dda783c76f0dbe41c2720c71500121b7c6f8805f1eae167c33f80091eaa34ec6e780eb0aa60c1c7fa83f7092e351c00a4dcf97fa234a541c3f102d522d6514911520710a0e6e78a4684a7002436f82530d32375414188b5150641747ab4a8380ee3c5c5414dcfa2e62d4c5054253850622d403b88c704a6181454980090c7a1cdc6e788d8916b0a0c129805f001222d403e84c110a21c5478d48b58c7a002439b88d916820a0c1298e410dbe37c445a4e4180121b7c6f8863d0e6e236414182530c062a4c6e7ca831d8e2d0446e83f70029))) (q (ReplayFast.packedGroup 6 0x26dc53589ed148e280c84e85ef05ea241c1ac82e3075e20745c38b8b16a2229c41c83df07ba090c57588ed100107a633b86ab142627a469481e913fd389e31e8ebd18f23444552c6ab14261d6471342dd90322a9481982dd17ee002433b88190c7a3dec773903997ee164c39989b50c0a15ac731804085bb206416e9032a05b29ac3608a72a043285c51c8a7313aa280c88083e8a03318147b6856b0f42140482742dd80122a9433b88190c7a0dd416e4f7b86160c3484f42dd92da3b9c46382dd1ef6181484f8e63136a1e842808f189ef71ccc665900921ae3862773cf7b1d7b02a451c4aa590aa206483a4971811e024c048825288ef23dc261847690ab0c04004837110aa206455289710e663b9c633805f11623f2430381df03b22b8475e8bb307f203c408b4fc986021ccc2618421200a3db45aa4ee78602260448a89790cee443477387410aa603ac88f804315c13b9e7e4877a9d9b15e486e4aa59d9a2a94773898c954b2a94773c56f21b93b361808371130224544bc8677221a427c5dad19d01d62ed47c14d1f9d9a186a590c04115c1215659088192066406440c885492e3002440c89710cee071651187410ef632743bb81c519520b4c70c49718012206433e85732302158c68f8f6d08c6117c6dd87330e86407c3028ee712e1407e88f8936a03b10d451550198012260433b881906021ccc301909f1cc6044c4da847315c2167404b8249212e438280ac2a3054a0cda7e4c7770dee1bd41fc8c631b262b82441cb5501f6220a590c819001218f45908a39015219dc42acfc9206502a652385210bde29ac4db897f128228a421a84530a22332467085c90b9a215c42a889715ba2b6c7e6829901512c8640c90331032002431e8fc90cee40545048a07086a2c8280ac75918f234443558e27944a34a421a8e2718753f2648a80089827079c6094fbd8eda3dee355904490333dec52e8009103224247de800914be19cc4fd89a712de24c44f28a0f229245fc1ac916a9f7b2064004867312293ee68238a5e9ef7206400489090ce63dec48a90b29ef73dec0048a17103224243398fb29ef7206400489090ce23dec7db86731f6643d27dbc56f14453ece48a8004970310d419983310196079c5c04f7b801219c47bd90f50c7a124c7d8c3b507c2172c494899f12ce0c6c5164f7b8012206448486730ce218f45118577122a001448e899312b6281c8a589f11bb6270c8b28cff9d5a23ba511cf7b0ac924561b88981060245ec3998ca70c06447a40cca570012288c3a0891519d219c431e8819142e29cc5328a29214e32fc47d88a5174a09142248563148d2066511805f00121d0448a86730c7a20642a6859f1ab2425467f806b11d22c4488386cb228933fe84a8fad089201ac47788f3114a1e7c5d28dc522b1288e5118915001219cc7d88a17131a15bc67f4fb1922a35640048673122a288c8c4856f0d4a284467fcb8d0009288e52b8009122a33a433986710c7a41347fd881914ca28a488090a720da04ac1b888fb1132229456d8fcd1f2e079c70b809c9033002448a8671209a3fec674863d110e23bc4748899114a2c4440c91a919fe288c8aa812a99ff1a9450889ab19fe43f418d4f7d80be1532441c8830abe082c43f834d05e621127bdc563136a3db248ac0090efe1ddc3768efb0ef624541fc905d200a433a52bd05514ad35be00a80191add1e763ce8c40993b1ddc3bd8bff19393db62c98f6d0b3922060d588ef01f622026f5cdeb14893dd627f84cc9e8b335c86b807909993ce60dd89ce9e370fdc3be4f1787f21df2261c097003a130c0ac859c9e0f0a9c0bc807c9dd3112447b4ee7a06a1332753c50109fe108c0494e41812e025437e4bff8a023dd207acc230ada4604399855312d243b46c9810b018a03d2004c08b00122ffc7208e318eee38c429ec77b05a614f2720c00901162ffc3bd877705a638c41fc88509c631bd48194d658d320a841eb4d21834606a409c4c3b8ed60ed46e54c0d8b7216ec2b691810ac6370422f8c3a97ff022c3c24ae389824262468d0c11175214600c801522491f8e1fb8f568e2b0fd48d3808e8e1728c48b790488b0b05e41eb449789c61672220c75922ad095e1808f7a83f7165c2aa81a7212d022e004808b1ead047e5ff88ee8117002408f808b07e60fd475a8a6f03f6359210bc3cf042d07ee263825703f509be77490c08117047c52d8009011611041378f5688833d5c385863d14de28dc50a8759076a16b43b588ef16e226cc4bd893d07b60c6c513867507f20fdc75a8d21098e3c644b68592863717bc3ac85ad0ed623bc44c86b511d22bd443a843515b614fc2a286b70e5a14941c6838b02c6071c606408b823e29bc352808a84df0fe41fb8efb1d69022e08f800914c62b8c0048f57023e29bc531800910a20c6c451805f0e2a1b7c52d87e31f0634ec6f888d1011619fc24b83f907ee3ad2045ca631a763e0c6f888d1148a017c2f7863d0cea289c2298fcd17520af41378201060e03ac04583bd8b0a154a137ca1514020bd41ed8a630eb225ec49e859f1f0634ec8798141051237c446888ef039602bc3f4826f0a56110218dc8a31072017c00486df023e285452d85ef0c7a1df41ed81c5049a38c450083bd20220c6c7c189d311a230dc660830701d60d5c8098201126d38c641c8e651b8a) (q (ReplayFast.packedGroup 6 0x23bc2f787e90d56417a415c6ab23291ef612387bd135a231c70b882b1a21231e68888c706fe389a463c5ef1d2616b41e2913111de21d477289c30eb20bd446847bd8f7a03d41238c75144615dc3fe882b8b5a20ac477912c905721d47498ee51c751ff61238d108f7b091c4d68247225e17bc1238d110f7a372c17a8e928f7b16b48b188ef0fd2148463c424782ca1dfc77d8ad10a7a05943bf80f50e920dc40b2877f0ef63bec56886ed01ea1d244848247110d1c362b98e19034e06a473a859c848f23bc43a8d2506ee0fe47588ee5127d05960b2824706e20dd483a424782ca1e0c07a874882cb091c3de816506ae45d470b8c0882cb091c0b28a17147229cc8808371140641b41f4837f13a905963de824702ca25f41b8870d0b5a458c47788750ffa28148598ee506fe275a3fec97d0b5a458c479879f06ae33844f88de512991c363868a3a8f7b2c2c12342dd86e2280a123c2dd048e1ef45078a5d146227ec17a8bc91c2e27323dec24705ba03d43de8a17147229cc8808a0307d22bb44ea47bd848e0b743de8a191476281417a8bc91c2e275a3dec24705ba059407a870d0e9a25f42d6916311de21d42b98577023630344ab898f13e227cc1f08e448e1b25f450489251336258c4fa82f507c2165c09e87fd104a20ac35a86b711f223cc3de42479f72263416e80f50e1a091c3a6470d92fa286451d8e13140a0bd42d68bdf0bde3b5a123c8150b5a091c2bf85ef1a3e31c216ec16505ba297c2e5870d147d0b760b2870d05b9220e0608333066a40d4783470d81ea1d342bb831a85bb26340b280f50e9a0b7418dc3010b2e1ccc0609013066645ec100858485bb20544be857f048e25144c189bb143229247098a2b076a17bc321845306360f6c441424799ea43d2060c0c102ee03da0b2c2dd02ca03d42cf8a5d209223bc43a8fb91462091c3868d6700df15dc03742478b3e091c3a6835706fa3022123c96d1eee1d142b985771c690596123859f01ea05943a688c706e233844f848c781ea05943a68cf301ea1edc0b2c24712da0b747bb859f0e8a15cc2bb8165142e1a9450888c7181a27c2463c8c71302222418383330e66447c73a901882cb091c2bb85730b3e16247238c0d171600144f98a05140624644ab898f045a190c0b24e47848e15dc2b982dd0e8a25b47bb8e349c8b0ed4321831a958f0bcc3968ac7066538d61808333030a03dc00e8e63022625942398ae1059e025c1fd4295852a0b92123c2dd048e03d4585874c90ab03d473e424781ea1d1442a8c710b02167c40a82470bde347e68f8a7313ae28146cac2f51791347e8428e3505ea23444c6424792da3ddc18083330662061407b85bf0036007405f84e909ce080c5708b55048e0b3c25483fb012e11e242acc710afe167c40a885505e61cb417a906f0afe25b47bb859f06660cc40658129030a038c2a08ae10b7e21d40e984e911de010c4c68477110d33d624986431f6133866708cf31432285c842916311de21d47728e17138533ce1ba800499c3282485a837f171530366068a091432285c4e190851993458c619c8371dc930365c58c0d14e6440485c4c0d85ea25f48b188ef10ea046c5e4894f138a261c3218e4513ad23468b188ef0fd214846194855902a23448428815131a0f8442a42dd81ea0b72604ca0f14ba297c8a489cd1d12412216ec59f0e922c2c67a87470aee0b725c5ca391476271c4fa91651e9e399a16ec37106ea0b743864b0b86e20dd488e48d194e6384c515897d0bde10d42864855892617bc21a86430a1a0ed42908929133e259c18d48158e0628ea16ecbcb05b92006290879b88a61444670472f803a3dd42ce470d800a283a286c8150a7d0b762f780051c3628244ed8a071bb6270c21a8c090e5a1e6a14bc5ef0e5d09be5028a2b13de384c67940f5903203d46fe41e994d60b8c4ea8b0b1de223b20e2c7770dea14f207ac819001207a4137856f15ae3eb414b81c50e1a3adc22f854d0aa6303488f8f830c0a44a407a42978012215440c82970cee41d214bc00903d23edc137c00910aa2064137867720ea0a5c50b89ed1406427417a8a6b0c7a241c1ac82e3075e2e2c40e8b8720660f6c5a888391eba1dec3be823d11da1d0c37b820b13aa3fcc649429790322154004826f0cee07a42bc86ab142627a44ff81f506b22004039426f84de28a440c8a6b03d214445238a1710aa280c17a84530bde26dc4a0867d045a18f41d782971f9a347c45188a9114a2e1c42e88911186067c664850d227a185441983231b2a17aa14bc81904de29ac0f482dd0d761af43be8a6507ee0fe414b8c930b7234ec263851f08ea140a400c59f1ef909be355826e852f3b1c468426f85ba2064521881910aa27fc8208a2512ee24e4509800903d219f4116863d04de3f344518b41033e44ac2cf85970a9a15542be8e4284df0eec17a85ef0eb218f435d87770efa1d041ed83f904de15342a9859f0196458c0a088ef0572206c45287e906461884295852d03de0a5a16ec98d001207a440c8dcb12fa215435589ff14da0f843c190831b4223fc4e8879f06b637920f4c2dd0012215440c880103d1389e35585ef1426417c4f489ff0eb21cba400c009038a46042b98113022a158c231845f1b76364c48f874307ee391a0e2c1c5001107a631e8e2708f619dc0f48a1712fe) (ReplayFast.packedGroup 6 0x1e8679c8db70bd515862b985610f42107c530821901253dee0ef8354991b12ac20d8c8c99b30c241f68cd89eeb42fc5d24f659c2e011a380c7010c06181484f91a702ae2d3c1f683ef1b193b762b189b50b251c06380882f1db90b1e16382609dbb463484f4bbb821a2eea69ac2a71a6937ae2b98b818cee1d1a590c04712cb0c2466a837512f2181458e896502ae044c1f78b4f13220d4258ec04100860d423efc7df0ed51e6e2f78643170109be263859a8153312466d40478e6a303405480471eca40cc460870318be1c547ea40478152011c7cb8a40808f02a40238f990e6a3034467830304de2c82054c79b01521cd46068b1d04fa1dfc77d8c4921a52c760548b1c99cb1dfc67e4b1d931a172c6ac425987e209623cdc0a920650cb619683a881531cd460680470152233c484879a919f0c0c302828119ca1a64370801702aa0ea45448c6e8f373dd402380a904df180c39a8c0d060609bc3cd83ed1db91e6e3cd8b1d00291e6e1f7810f16a909be13788cf0122023c6f540a98e6a303405487030f36317e460801721122a0a3cdc0a90e6a30343818c2b11821c5442840a9808e1e0c48a8d1706f6317c3a58581015216b47de879a9eeb1cd46068f75008d1c066a187009eeb0c0c590ce6b12f2010c590444798de01f40a784469ecb09f43bf8efb18923f5266dc9271b26336a7a2cec905093c4e5398f1313ad3c9e1e28db89e2716b45e4872717bd24ee288893a9e230c241a6493b92761c22783c455232107c63d18bf3009a07c41214ee9841603e2738c5ed19a931261fa877a94c30c24624489398ce39aa023c0471126011c39a8c0d14c240cc615c7031182324c54dc3f515052306460831102ae3c9a541c15515961c52530c0470e6a30343558a608e2b025455d871494c31a945308703153630ac42886f704fe23040ab8a82985702540aa91a71596008455dc4c909392a6e1f983f510a1230637b827f1182180c264869e8e073d7426386f51ce109be26386e112f22b5404940479dd241bc774898d1dd2011c3a9826f0e0624a44cf896722e628fc5ef85ef11de226443a8ee513920ddc7478a1d086a190c35a86170d6e2a6a381cee90b96011a137cee90e06011e52f8a3b149216b42f78f070e4e2f244eb83771d1e28ac22984350c862aec8bb826f10e221dc0f3867315ba216c61584850416011c12f4f07947616b45ef88ef10ea40fc772843513ae28ac778c3771d1f15fc7474ee98e6a3034773c77f1a633bec3bf827d0ef60fd46988c929bd7172c7ea4d6f812a05542cb859d09c635444b685bf075206146e38d6f099a007c1424d6f89920a040474d318efe09f43bd890921120fd46b74b258eb22c92606c16514b617bc0b28a6f181a059451b8a15148a14844bd893d0eb216b45a985c911de21d46f58f7318820bf417d85ad16a623c444888ef10ea23a43ac8d8b086a10bc58087c110ce1aac28985eb037606e406e4c5f86f634c2563cb1f1682211462f8ac69daf3b5c6c9892715c13b767e3891485bb19cc16e4ed787ee3b1a75ec01500323af2763c77f0dda1de2465c0150032005c4654ebd802e2352758c3af05ea2f7448389be9d4f1dfc67c4e93854a1c7a744ccf9000930360b28a5b0bde3032723c0db0b5e1502606c165148a28dc2908a15181a0594537454f8c8a153a722c76d210536561c18fa296730c446ca4833814220ca331c663167134ee8048d3a9c6b190c7e64e27861a3fd22aec6450ab9120e01d848292270d6c489400f8ea6003a710c35b200d371e0ab8e2092a3028c4a8414185ea05026b0cd6122b501ae6b0806a918f1d7c4634d958e6242f2223c303088d363600c90e89067009441941218cc604826b3cd931fa5300e3208c029a770c247a2420f8c8a083a68fc54b22f909ee187827a99eb17dc8124cf38cce3e12460c6f71181338669d8bf698f31d648324c3f8c0230fa495c2291255131604c84c489a313447894c1f8eda4212609c3031db9303617a85ad0eb23b5c6554c098142028c2044bf184b208641fb82ee97171b147a3861c9617236c4774aa581660ada4a6cb431785248e3be834f0dda1bac8ae48c787c232fc6c68b188ffb15cc2b291a10ac51e6e51d8a6d1492297c709879b14551ef65b681448ea32d4c7a78de48e1b1ddc3bd8efb0dda1c32351ca3b140a29cc50c8d9513ad18fe2968c1e86371a8c8c542dd86fe1d420dfc1e7067106260c481a3037d091e1b88748805b0d7c01641d7914a3ab45d481e71ec9059612387bd1472059416e8a6b142e371c1d782f506ae06ec06c831f170e0dd441c8bf113d905963de8a3902ca091c07a874d0152275418d81d681532974535863f0aee15fc05441d7942e280c1d782f514ba29ac31f85ef147203d41f480d903760d6c1ed831f0efa207440f8b870d76229c5bd8839199e049420480fb008e0b5c171834f06a627b439881d7061a082c10e8d431d4e248c30f8ee90df91ef63de837101ea1d3412388c70aee15fc3fe8aa518f1231e12389ad048e231c6e5431b86020c6c441859d12da138c7bb8f110b7d231e3fe85ad0f7a091c07a8759187623bc44c8875118e31d435585ef0b5a28943218adb1826334a463c2470ffa16b43ac8c3b11de21d43de88c705e61cb456388830a82032c19a88d1854e3ddc2cb48c7848e1ff42d687591876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd944668835006a21b461b81bb076a32042fb883b107e0bd440d87e911223dfc69f852b09aa392a0f9d0331f4e1bb476382c503e61c7c28d84df0b2507ce2dc81f2966745fc5074b2180be1552569c579170126c611083751906343a4ceca07142619844ed4917922e24da486c4c91bad1a7e379869e920b16742c9817b098509f602382c304fa0fd40aa8013092e0c3c1d283ab133a076c77a449782aa0fd404a839f0606165c4ce896d1bf509f61618047092e19943bf827d1df61b947c3482f86fa243a24bc2c3008e2b3c4178497002d05f60be81bc905f011c41782c3159e24142ff89b10042024c8174905905e011c1618acf121a00644cc80210dde2412486c0470126350c486482f808e0b0c567801b02ae2afc00a859d098e12e44174acf87e63b4a554d135146907a64f681e914512a5637c846b0c652a3e176871c8dff02540478311073d18ae5eb8016893b384c59d439f9e8a0eaa016c9d113d200b451242c3808e0b0c30085fd093a055c55f82d10b3a25b404c84b90c550b460ab839f157d0b0e02382d10cca1bfc161822712c926766a88596912b01e46a746ff808e0b4433282c30dce2a0c319859d08d60bfa161c2d10586011c33283ef0dfd0b4602382d1013233542ff86010bfa024c0ab8abf0b3a138c417c96d0c5716fc14281870c55125e81984c70de22b521d3c4ff09fa30fa168c04705a217f44178acf02ae0e7e24b8aa885a30b0c7cd82d12066011c33582c3112a05540ab839f153e0e9a44ac0470cd60b0c2ce859709c613242df8ccb030a371c04783a78a2a2c82168c2c3008e1bfc1d382d102aa011c66388950b3a107459c43a782aa0e9a37fca9513222b4c31a43a7808e331c2cb859d1aa2138c26485bf1586061418880f71b8d0b0e02386ff0cca469c1d38b5b17560b0a1d3c6ff234e011c332849d074e025c04c86e712ca2674319846b01260c3c10d86650e1a342224ec5ff0897180422589b0874f011c161c66505860c3c5eb801702aa3b241d283ab03b60e9c0c38596874f3bd41ec42c3a34e011c3328b3315862a3c1d3841d093a1674374814f0c6a16fc16184e70e392b0e02180450c6d2a3e2c9859702aa2a5420e8044874f25b402386650c6e18cc3748c63050a05546638d51074d24362358a8e905f2b0c02346ff808e1bfc5e591a71a862d6c4868d49105d243602386ff234e2d6c6a18bcb182620be417896d20b63fbc21184e30b7e24348c382849827469c0b2802317d3006400b851497972afc66a8b5b8bfe180428a46ff808e1bfc66a85ff0c02469c0494b3b947628ac50289ef005a275a37fc047234e2b0c02386ff0cd62ccc168846116721cca599d1a702ca008c00c8017008a2cca37fd033234e011c0b2802300322c82168c6370c660b4437f4b339fd62cca590c47116661bcc8934acf808e2afc561c6010bfe3bb254ac63718c618ca541c4ff09fa18ca4b2c6350a0218da4a4c37519b124d627e84a4919338ec4ea48bd81ee18ac1878090914b1d4c5ad470d85da0a7415283a282cb03040aa91a71596023a060c095012e2aea023c0470182059438685730ac615942318dbb0efe22f44648d928e1b011c06088a50efe04b43868746914b03040b288a5008e03040b288bd1c3223264609032917b025c56183f515063902452c7032065225604b8d6e90471aac512470181b20c8a2b0c93512e626ac5514515808a01042b544e187f6454a267c2e9043a098223ec70b14b90cb6339806e818303040b240f796760ea2060c047018215cc38086710e9a0c2466a83711f5e03dc646889508c6117c0228f9b03c60e8c6a885931a86133426f8df481ef011c22387fc818303dc023847d0606385c1b8809d22f601b4060832c88fb011c23e8a731476281470b89d718663c4a23ecf6508fa41fc07b84cf1462271c4ef8a1b13ea193c51c83c512c6266c49284bd03ea33fa267c0f7099e383c1cc89ce88fb03dc7b284cf088e0c244bc847d146224944cd8963138e277c50d89f519f623545e583651d5a469c1ed8bf8873316b41cc447d808e0c244bc8cd5088e40e42cf8d5117d211f41cc88bc899f28e44ea90ff140627b4514872d005903de0238f8501ee2c8482644bd8fd61daa23ec44718263e4c4644447861e396a1cccc331df903de38080471c2e01541ba8cd9061219cc3828cf919aa25943a685ed18ce41fc2b0856b022a38642768399159e079c10081fd088e010403c84cf0972145425e80f70a06167c19986bb0e260eb4130820b14ae3fec270876b168223e42e8877309c2273c3b588ef11e22294448861d0c4a00f41f181bb0bd6029423e8a9489c328a4532864315b6208c6134399808e3354380867306ea1d344b28c670ac215ac07d8e17073228c44e689fb14ba3b944a48cce8733011c66a87010ce60dd43a6896518ce15842b580fb1c2e37dc47d88f90fa62d0464f84e11e2216b41cc4f1193aa333c5014df7808e3354380867306ea1d344b28c670ac2385c2b580fb1ff641fc6fb85ad073223bc3e986a5193d0e663528398939f1a944e74df7a14e27545018a2914ca1dcc667864307b61f546fb8f109f4712b425584e50a393e5e1be8aec9efb3df45704f858ae634627bec99116a93ce649382ee9a330dd468c470182ca1c048194dfb850a0e9a6dbc59d1bf6165a530d1a30ad5) (ReplayFast.packedGroup 6 0x120c0638b3b01ea246c7c1813305fe1b344778b710e6e1cec1ab825700aa3e3c3d0c2eb0402098a366c59f00d50bfe063891b1f062cec2419095051229745148a650bee192c5238a1712fe26dc4a0859f0e6e236446f88e11682229c44882450b9a1aec36786cd0f6a095c3be880907b606ec86a85eb0766142c5f941338b3e04cc6b082ff11e21cec448825706d235743d0448392362cec063859f212a120c0a4d16311de2dc439b873b01a2192c0a44483a12a29744a089b7148e28a45328a03142e17dc3258bc308a6236446f88e3114e1e7c64586210d9e120a59dc91b15f33e0c567ca57157b0fc41848ab51d921bb43758abb82aa336a54aca5d148e28a453286411915295e054878517f5246e06385930b2e26d4819891b0ad6030c0d28fcb156a3a0c45d491b8b263a0c48d49dd8ed21002314c6291405246e26681fb1235247e3148dff1785246e0548c57018e13342cb88bb0aaa1534721812f19d23fcc3be820b0d76295c616864116b113368198593099a165c0aa8af9157e2ad4375812c899b13342c9809919ce02547b588ba899b02a43c285930132339c04a88bb07e61dea241c6cd09050bfe46c88df1682229c5d140c7818e0bfc26685fd1baa004c3778ccb07f2359a466ca171cca280a266c3d305ff40cc372877d07f2031c17f90330dca1df446685b90c4e359c28d84cd1d71189e04c846f1cc607a2266c5b9123617fc31384cd1ee1246e3be89910b7618ec2368db719ae1cca42ac1531b6d031e06385fd05fe004c67083d31baa11c44de83f913210f4e37782878eee02a43c240c787a6031c59d910d05e225d2063c2f1119a16e42cf80a907a60bfc3be8287018e246c42a83f703d23e1a48dd0530d2a35e459740c787a60a1c1de80c6850f025c14343bd8efa0fdc1108f8709fa18e2063c77d05fe02a47b6859d157a069c84b80c71f6a0dcc1de48cd85fe164c74181fb0fc70bc43be47178ca229aa324c5ff0c02023a1e9c2ff015240cc3728f570cd21ddc38b805f03f616ec7c185b90fc60fe412981e910aa006c1e9864890ab095c07583bc8e5f07ec3be4695970e2d0403590928c532c6450b452b9d3e1532222c2eb0e390cf62ff8a9485ff2b3c55a83f106121be48df8cda85cf195c32c89dc81d30b9c062c51b0e3902a606280a90cd624bc07485fd0dde3bac55840e9818a3e9c81940c5815203a456b8fad08de11b417f80790dde2ac400980c5110a342c22240799eda13346db80791b810bfe0548fad08da11bc2b7917105fe0b4448f42ff81522ac437785fd088e230418882ff1576246a178c6e520650b1e10f8638855306e4201429f86062aac1e7829f07510a1e3be81a71b6e167413ac41d12e909463bf8da2840b1b9456840e9815219e407485fd0dde2ac4735891b099232b2074c251015203a41028e83167644342ff8905200a1ccc3bd833d0e8618da102c0a919aa17fc88640e986e20dd41bb82a901d21d140548629174e205c3bd807b00ee09d2074c0a90cf208142a68553200616e4721801d1b6e1cbc04c8ad1050e0bc407442a986e20ddc05483f105521d145d38c490c52336a154d1a7200509461288e83119a151c2c942518152094415480550a560b1a314c3f71f3914ae05486791f4a14ac3a4877f0c520bc434a83011162250c7e48b1c8d2b0f4c32488168cf30c2c81d4649850e428a0f4c1e91bad18a611082ee8a5702a43328741174e1dec3bb900520ba0fe486c853c858f02a43a689690aa60b1c80183011f9240ec58e42c7861a39ac05f862906a10aa61f88cd5061218041a78fbb00e20e7a128c0a90afa08d481941e995f20e9c12840a981521dfc0f482a90ffa397481942a983d23eb42b78fb707e2335420f916083d302a43bf81e90af23eac2958715122a0b1c1ab83770e863ebc154864915263d742cf83db232a1aac05cc9ed142e02e450146499d963e8a154c2c706ee07a47d5852b122a3974102857905510b1e0f48fab0af20b1c3a6447780e20d52163c0f5156a335407c81df1ea107a623b80a90a5630ac50b8a4714522974229877f10aa07a41ba82c683d329ac52e8a290c9224540f483af140511de295847701520dc472e8375040a1dfc3a288550e2a0aa48868bf70b3e20aa154c67901521c541e9877f0aa6400c7218e6b0b3a1a3c34a877d05520fdc178447781521dfc295871510aa03d43a68e5d17020b1c48a881700f601dc28f847708ea351c76c830d1cd6329c7b6810f0d1e3c6c6c942c78e2a03d43a68b811cba0b1c1808bb512f22c725c0d10d0a8e2fda163c0a90efe1c5442a80f500aa2fc440b807b00ee147c23b84751a8e2e0416390091d02023a5c0c3f907ee3ce242ac7150afa215238ac3f11182111c7ae871496b70d644df4b3b882e443217fc6f5098e352c2ce860305fd00fe00a8019007d1c5638a8cda8cf344cc7c18678858f1df407a82c71eba13fc59cc59d186a375a163cf3918c60b1a53dc57d06fa29ec466c05f0e9914ae05484df8efe40ca19dc57916d102a60548ca1067631241f88f5d19b50cee054877b19420fe43bb80f50dea1d2400a833b22f2375a054c0a91df640ca0f9c57d1a5502a60f980a9189d04b600b909a815304b46d080a8825b04b46e640a983e633e4054877b212a0f6c1fc900520ba26a400a893f19263f5478e8ed7173e)) (q (ReplayFast.packedGroup 6 0x23644718b410f3e202403588cc8a3b08847c441e5806215ec12e85b90b76167c0a483d30152031c0458dc50a3a094c1fc877d0ef61b9438881e504ed147628b84af094a014423282768a37069c246c1c50b3906c63cc81b113a50526063803102922ee223cc285051d11d628b893487a7031c143c6ed1e3509de13b90528117199c045422387ee088c185835484ef3e3c828869511b109ce1b98051099d096e4c78aa11315031e06390330152146c3588c1084971bdc78d41e580a2340208fc65913d1031e81980c70e06147a063c031018e10ec81986b30062031c21d848d2065031e8198031015209cc7c185b907a6047c8cd81e5003a03ac2a9856d0496096c06386f508e9031e28e8479018d096e0759138849723043818dc683cb047c819803103ca15b4611907a83cb00c408f919b206609cc1e985b91f0602a414380f50a3e147412d867b049612942a481e484971e5465941e591ee12a4063808f040218141828277066a092c0f2463f975a297212dc095121a11e412d80c6850f40cc460870318be2a6c31f411f850e40cc08f851b0d631bd400a81530b3a1a3c735411f84e640cc52b851f01520f4c28d859f0cf61ac435d811f089223dc359ce5d011d047e53b86b30e6e29bc52d90f30bde047a359c8df114e2eb46fe46b184e6146c52b90330a3e19ec7c18c8f221d19ee00b863f9926006476c45e18e06222a28fc097098e375a28dd03301521782139d03315262fdc2cb825d116246741398abb117626040474273812a23040ac425d977200c212dc09104e6181418290ae849b247c50141c589fa10746db41418f0a1de2099ca65142e23ac50140e98be22992063c67b00a612a2062c5ff0c020242018c0a9006204cc12d8a6f0dbe071450a80c701ea031404b824504ba167c7c185b9140243cc28d88ef0e3a206c175890713d5031605480310266096c53786df038a285406380f5018a167c7c185b901d2131c23a869b140209947ae83db028103a60748eb4818b02a4018813304b6071406380f515262fdc062824d1d69096e0548031206107160188133015223043818a9b1d6900c609980c7015200c436f808b04b6071412ec097048a3e0c2dc8df10a361c7414e82a505462a7c643808e838b096c01881c502661b7c28f8f8304ba11d66f88099098e2414049869b195a03ac3e78b8484bb00c40e280a9018e022c358863f11de236c4d4425b8062071406380a9011604cc36f825b0efa338412e847319d6031212ec6df1526131c7c18f7109f614aa062c1330dbe1df406380c51c31096e09980310dbe096c3be424597ee091212dc3f904b604cc01881c5018e0974320873711b2237c5a0885b0d662a4c26389050b3e11d46a3850522c6395c3ac89f11416114c3b3861509011ace018825d0c821cdc46c8b410d63071406380a9011604cc36f851f0b3e3e0c6f88dcf0c7f04cc36f80c50ef9147e5fb910d1175031667082c5221a07ec2dc80c484bb096c0548133006207140638a2113f6283c32b873711b22d04655859f15262fdc4d4824da21a093212dc0c714ba28a4523864b08a61cdc46f88a704b600c40638a5d1452192c5d4825d041604cc36f859d226613246f88e27011d097601881330dbe069c3be425b815204cc01880c714ba28a4325873711be229c46c8b87038a285c0458a2908a6192c4bf89b70e0a1a0c3b68e351752082c15e825b192613b436d88bf0b9a021a12dca0317ea079c84e82e904ba096c1b98054838b251c09940318d9a00c40e286b10266031c0548e190f0a32a20e2c0310c7e1b340e2851f10a21ac609980a918220c0472e897921e2023c34791168a3f02a40638a5d14d629e446f851f0d76304231fc0310d9a04cc6ec83cf00f60c0c8d583f50e06336a28fc8a7145238d452342ff8c7e2112122c59315c6165a0e2c133018e2a4c26389050b7211d428f8d468063240409980c701521e1414386f514c207143bd8ce1035200c20e2c0c70d9a2404054878502660a1c37a891b05fe1a0c2c4873711b2237c5a08b87104a216c6a681c51242289451489f3140e395c74c86b3075e2fd45de82f50eb2167c5b688030b2e3f6c09e82b6838b02a406386cd12021e1409982870dea246c17f873711be216c6a688d9168229840c586bb038a09143ac91630b3e165c0d3877a848b1cdc46f88a7118a23645a0891d12b6282c50989f1048a1ac42e487231a8224ea0e2c0a90f0a07140994a618d9a04cc14386f51b19246e67689a8920304cc36682870dea222e54d8cda8d9b02a409985e18dee3042272ce8308861a6c27285e08a571a6c14e871c849b093429580908bc30b0438e452b8a561552241c36f069d0bfe323864b144906c650090bb1c7e354a0a4cabd1f0504ce09980a920a504ce09980c71676288c2b8891b0a9205247c182890b3e02a40d8870505fe1b344778b710e760d5c180890085ff29744a089b712fe28a45328a1713aa17dc32583690e7e06ec46f88e111c6229c5bd88910f3e17ac277850b04ae186c35d86cf0efa0f6c201840707661eac40788dd1515095e224847f14c106c63c28c9c8293246c09985591f060a242cf80c70eda162459d8a23212a15c40a48a5d128226dc5148a03142e275432583af05ea0d740d881bb1d3a238447180d511221e7c2f58def09de142c44585e08267) (q (ReplayFast.packedGroup 6 0x19041c382c70d221aa40fc42c791b222bc163432f92fe25044db8c51058f1734217800d0f16219454584d104d21b3c56640c783b2324c1fc80c718d22f0c4ea82771405031e2c481d9006211d40458a470842285c0968c9307f21dec3be87110d76148407a88d911be031c58f88a704ee160c163842519ce3d7c62842c794ca29742fb8a950c822ba4252412d94ca29742fb852112fe25044db8a6b18221bf453c86bd0c8e13b446c88df11ae238c45788a70f3e418c783832e8117108401881d9091e291c141808b025a23bc3728b710efa1cec1fc835706ce3e1c16389e0891f11d4210803103b2123c045812d0fd60764372877d07f23e1c19e90d70062221c477887516e2310439d873701960d5c1638df3077a33cc17343bd8c0224da163c33d21ae1df41fc8fb5077a3db2096c785174e1dec80283f9025a0b1a045c63d011512565a08886891f11d4210848f006212540ec86e50efa0fe4649833d093e1cec471879f11b22c7c46b84ed07b6299450b897f128226dc290909501d23e3424b82f505fa0bec2cf85ab0b5e130c4f686a91b2e2fcc3d68b010f8a10bc2a180dd1d1a0b642e68a8a89871df41fc83bd0b25127e1b4835d06ce275450189ed1742086c8cc4497942e25fc4a089b70a421cec7c688d911ae238c17d8b1f0f3e362c6288f09085e2c043d4449594ca285c4bf8941136e148484a863d0e6e236446f88d7163e2d0442d86670cd222d407489ed188e211447586a7086a1aa417e91230a861eb421487c51842012406e448f8f0a30445d3853c890728c451c8b0b110d11d60188ffa884300c40ec8ab507e21dec3c286eb19b60f4e24b8155003e36da1c3c73711b214843b185f7108a0bec17e88e30f3e237c4538b1f06ce1aa478485cd19ea38721a0c5ab17e50cbe3b187e705fa0bec6f4876305fa0bec3c5800d0fde21946008269070e36fc10942c787f2417480290a084ef0c04084848284bb00f401c8f6912cd094e01e80391e2a259a10dc60104362592126c435024d047e126811f14d1093632a865113d509160f48a6903f7195c51241e98ca2194c51341e5886a289a0ecc1d900623e9402341d987ee1dec3be86ed0f0907161da8e0a83630ec43d5413399022cac5cf412d802a005c6b840c791b2235c5a0847d018e28444fe8b4d14c9031e84a85f7026616b48b140a98c82195c510408b8e6e00fe5a18886806b125438e40338cde0b1a018c0351f06031c01986df1be2323c018876f025a00fc0479099060e03ac06481a90ef900fe0d8812d0062031c01986df0152022c01a8f8303b237c42cf83d31d6a324c01f8f1d16a623bc5b8873b06ae0d9c3d08b9e825b031c01986df1e2e00cc0548031018e022c1e98035025a1b7c7c181d91be2167c0e28eb483b3145c263852a838b32044a68dce806b00cc06386df048a0f4c5498031038a322449f90c5002e2fdc0548eb51b2601142b58fd5192621b401a883506d206ec39d88d911c62d043cf81d91e3a373c5de8c370b621b1c3d583dd1739076601983d315262aec2cb41c580662a4c1e980c70dbe09146408c9301523ad42cb813d1786236441281b11e3a3c2c63c41b1806604b64a380c6806704b40548031018e022c0d885bb1f0616e4019843b0a962b3c1808cb3202a071437290e50dd6181c7b6905d1ef5071606380311e361df438e90d10a2e094a0accf8f0e7100ce0ec8031025a466c0d885b91f0616ec05480c7011632cc0ac86e50dda1bac12983f90ef61c440e280330f29071625284a90a9244e40294159860216e42dd80c700623c6c3be83f904a6056444980eb1f1214741a08c2882b316ec2618517233616e47c18dd702b225c40e2847503fe12a42a490e100a5076657c81b1825a02a401880c70116164c2cb81b119ce025c2668d1f03ca30d48558849060232cc0ec833683cb347c2cb80311912164c6738eb700e213f48728c3f17423e2488d8301068224da0d8c12d006232242cb8593018e1a1c03881b10dca1bb43758abb03f60c0465983550842077c30341b1956a1cba0a4c5170e3104b60188149087e10ec06380a9025a06c437290e50dda1bac2c9859d1eda167c2dd90c904ee07948688971201208641aa41b1825a00c40a4843f0152031c045870508f606c42cf85bb1f060a240f48f1b0efa0f6c868851f0cf6094c75b85370a3a37ca0f4c1490362151c2dd859f025a347c018843f087602a4063808b0efa43440de83f718a6094c247849f00a2435c28182770b223e240f4834b132906c60a4812d1a3e031c84a8031087602a404585930b2e339c09e80970132145c75b825d00e234ec88d83db049a06c4197869511c6147c3cf90db00ee053438e809305ae0bb410c835106ae2772197c51d0aa235e46f988e30a3e1e7c3b4832f093509361268a6e84bb00c40a4812d1a3e1e5a096c031029210ec0638ab521ca1bb4375859d05a2055409641e590aa094a0a4c1e504ba3e0c14485b90b76167c0a483d3018e1c14018847b01521ac43be86e50dd6094c01990530a6f1a5446c88e10a3e2d045c38891101201ac4a089b712fe285c5238a0306c60f748da85c90a6e1c3a34ac6950e751ac60a4825d0b3e07942dc85bb07a602a4063803101160f6c1fc82530a3e19ec39d8df30a3a1a5661680d08cf7280450a8a6f13a643cc7a78e648a3f) (ReplayFast.packedGroup 6 0x14144a789c5086a14fc2a28cbf0e5a149c1c68daf07151416332804316a623cc3cf88f1112223a458883b507c206ec2f584050a0a0b5c6058cbe892728ec51c8a09138e2d4c1f083b50ea206ec47983650f3e277c141c40504423aaa03cc25100e220541288129131a25f40218071062601e408c882f0b5617442e785cb0926267c4b38283141616fc21a88ef11d20f841da872d0a4e21d45888af5197e0e341c5854502c60ae46bd407984a22634021812900f2172c50c8b5311de21d43144079846a01c42c08251131a199402181291492282c4e4875106ca278418089b104423ed42fe85ff1f1601e2314c04300e204a462080cb0602112e5d9888311a20cca094c07104a209f45cc812884eb397c5394129a09a03162e28582818709f452a407181862ca44978055046a15bc332874904a20c044d882211f6a17f413080710e2618e42468d74818708d4128856f1aea08d459486650186031437386e90252007c00c8301128615bc49b85490d2904a64a1844b125e15bc4a18629158503164a18129018a446456141298bfe25d420b88b102521ccc18190cc8253250c2b783010d2a152461440c3928608d42b7892f0cca030c13a80c51506379a062c6010c9203140498f86818708d459482510dba1aec4978e830ade0c0461480cb0d662fbc3168cc680870dc418080c30252250c02186490e651ace826856f0d63451447d88ff0fa61e7c8ac86a50d5b27544f68c3114511a56882906b16a9189e6b68a72822f291c2d18a3c80870dc40618129128619943db856f16520c0408b8f7d06a21b9c113804308d625d2094c37101862ca449780550cca1edc2b782510602167c7ec89b11f6a133c0d48fc507f62afc6ba40c386e2094418086650b3e137c313812913623ed42cb80c31f8918a61138dac8253137c13e830106e21edc8bd812906a22d5431482290cf7069c1fd46299ede137a313c59f06e20c0426f827d1106165a05fc937017e245a2f0cd9108da1782303ca3b11de23c443a88910a7e17ac0f2850518ed17863328d910bfa260466080448b7f291c3f68a2d143a2ae414145ab83ca286481f883716a5151e709800d092b151c24a8a2c8b07294c3528a4c8abf3cfc2a1854b886a28a22a3c4951a250b564ea89ed05aa285a29bc673163514ae7648ccd0749147e3ad875d1499140e2a99003017e2b5a1a0c341176e29c227cc6ad156d0d0623d81e5147621d428181f503de07dc4f784f9147626ec4c189451c26148c6e88a55084215dc4eb80d919a616bc1a0450390ea28ec23d81e50a06206c44c8adb17a627bc27c872d1c26148c52a827d084228642bb89d70e020eec53945038e5213e629f84518b5a29ca226c44d08a22a3226fc31914a6168451c44998932015a268c78707862fca266c66d0e91130e2fe866d136112e652385c114a512a63208c2d161a2ea224fca53092f1aac527448f892a123c2a044958a46148451e448f86321684529448383fa086412f447d85b20f747464181816a05bc54c413b81e60df42be8181027511d62918a5488b721dc58f885b111a122441985ea88430dd478f804687a70f141898b0922ca003450641e5a03a28ea0ecc1e5146d04ce4ae871a818f364c49381328117004c1fb80c680630ed44f8400d801a00c4023808b03b23524063438783b61a62045c00d0062011c04582d185e21dda0c2c66d1885054e20e84708117137c006c08b02a610840a9800d03b20b4475a4153801a298c0068e8a811700340ec8ab514de1784531808b0dd642da045c1d90bc2022a01fc1551b6d00361e9800d007e2ffc3be8c11070e116c07a83db0062025c6a184750ad63dc4731810d068612e427c81530952014c23e85970b3e25b47bb85bf030a1c7412783390a3e1a5223ec053212a04f484b88490e3a093c19c869511b22d0441288870c5111d65ff877d070e116c04b84fd1671116e04b846f0c4e12e47b843d3807e0fc455a877b076f1bac3c242c78ad6398c1a5900c807f00340ec82c7007e0b461fc812c82a700c42c38a228217042c782403f801a076416381150ad611242b282d10efa00fc01886bb011633a41db845f1b6e40240a9834f008a0d5c7fc873b1f1e23645878b4108f90ede2418ce920f2161c13b83d314ba03441db89fa87a71904587403f801a0764163803f05a306a40d3848d0ad50b1e00a8be8811700340ec803105a20f4c5f4400d8062003404582c7181a3524006808b00620b1c60681d9018d0b1e045800d058e10867ae8387898e1bd40188a9312da3c62163c1d9001a031c018808b025a338482e83f919263af400a89a90b5a2c2c5fe412d8efa3cec3bd410195921cea063c0130dde17f41fc899881171c54006c00d20a500fe3be877b0dca1e12006c0310842022c0068a3f16160a0a006c0c70842022c23a81d9007e0b1c61684ed0e6e148484a8031126225bc8ba847d141e04b463488ef11d221fc43a85cd18a233a43f38657085e0bf417d800d0f22214c3e6845b0202157a197c3f9200a005458e42c78d2a30b44d48c6907f209dc4e6403f818e1084018803e825b00c424a40c781162974616858903b211d40458a470842285c09680c70dd61df41ed84ed14ca29742fb8521212a236458f88af108a0bf417d832f0b5616bc29085f711b2211417d82fd11ae23ac4bf8941136e)))) (q (q (ReplayFast.packedGroup 6 0x1be3368099043e3bdc31c85ff00de11c238ac6a3008e40cc314851b86fe19b411081090e2a146c37e46a3808e20b435182078cda0dd468d867900aa3acc1038bd8905f0dd41108eb317b20ac4103c2a3040d1a8e41686a3001a0b0c8c490208d47003416186a2905b011c414c4f1206520261ba8f1e9007088431c47ef88da25d23f6c701001a41fa3f5c5931d0639823ebc5c114811d863508a4c8e03356c3808a648a3f147c533876114a91ea618c8c6117bd1e565ef80d918c11e464eb8f13106e2f8a3bdc77916b627023bcc35b06ca27623bbc88f11de1bdc3b7c96122c5005e2a0853f01b2005a018c4df13f227d43668a030062325c7a047018ec2294a37bca6b13aa32e451446f58dea1bdc00a469f8e0228ea165c82d1971054e2fe82cb1ca6054c34f4767800a276a3b1c7d302450cbe82e832e821f276c32d8a06819303240474041821e010223ac47514751d761bd83328e931a944f345fb8bf621140e6862089a308cc04d84d10649005e00b89c6860f32a46508ced0029064e4fb8d830b96003450240ed81da064a182c305060e023a073c0e7011d01be336806e83c322f407b81e106230c440474105844219a46878fb50352320c7f08fc50c0218e408981050e923efc02a8445040e097a3a4c2210cd218e47c5801505d200d4267472f8c5a413238ac3731fe10ac600f86011b59075e339835b0e0a046411685351376260c4a28fab06ea29cc51580550e9a2f3c1e281bb0e2a297c22981d71076354c20485c90b9a1adc15887b5101a08520ebc64303ad1c563168d5881c3048c09280b101c11b8637086e3002906860d181a106a910b63c5842d0f551c4e1818ab112291c3e3a285648cab0fb4798423d85c6195411e4097812e422a381c0471ae91c062d08a548dfb29fc7da455f911e223443a8b410abe312c7a046f3944a1aac51446ed8b8228fa374c87519ed0fce1fa83f300291b364ff89c1197227ca35ec5bb008d1ace5fb8abf011d1ab62e28a2e8bf30a0467843e78dae0f9c3b945878bf2370a252c43b094912862508a6e83f71bc437980148127024c39b41e98ad61594233858681231944527408f811e0242049c1e903f50246049809100291a560f2903e8c93169451d462d844219a430346298dd21b9c00a46078bfa3aa22f0ca47147a045c4e489f713c21d5c5ef8f4f1e4d16fe32a89ec8b57293c2b4c5c1148514761b78dbc8a2b0fdc1fc851d002914167c1859289c30dd44f343e987f20052063c313075e0c747588cfa8033241c4f14017886a271200ac0150a0a3f8a00acc9319b6008475a80c711b22d040068019002e00544ac8bfc808b0d745fc402180423f5428a80210b563f52010cd93124e2b8464080450aee24fc00b8019002a221446a8021163a0d4c18483db07d22222010c0450aee24fc00b8019002a221446a8d93124e2b8464080d909c200842b988cb0a2221b441a8375173e06ec17180490cc22f443ea87d3118a216c41d888f1e7a121c4768fa109aa0a6c15f83c31d75011600b8019002a01146c985688a1b19946c844e1802a005c00c84e1110a3f5428685ab801a24ca286c015002e006427088850a2a3f52270c4e1127e364c4938ae11902006400b801511aa14347f18399192514562e58fe28a1b364c4938ae11902138449f835b0032005c00a800d0efe32bc4d288891646234a270c37709c200343bf89a5170617047ea44e18032005c00a8b1d06121382063c73b06ce0d7406345058032005c00a85cb0a2a3f52258c4b10e9513c61bd807089631f5c3a644939ec241fc7c185fd0dba3b0a228c4511475112e2a58db114a50e4e41b8bde862b035c2a042d58b8a275a0bec37d060232446de81a302f90a56336830117423f944d842838d56294a135c1870c0613a420c919700f909a64d1800d137508d65a08b1f0eae148c7a0853f053605bc26d8bf30f261f1c11a80dd062a3b8c4224235816a3bfa094c4f1096902fe1b8807080f301dc2de40718086199411a825100e204a403c8d7504ea3e5c2b98055092602fc2e289cb0a0a283205fca5513ae286429181bb0c0e2d4a03cc25100f2178482680790bc21994021825100e204a411a8f970ae6015424987050ba2173c05f89d51452152c0748a65220206ec14a8301072609a443d82830f3e0b52134ca17220225fc4db8c1f19a614fc65f826b0e5a23e4545882504d20e2a141c87b0f3e0a0a1c9c883142e28a44bf89b7183e0eb41c98a8b04d20ccc065854510e222b456684b10b390e4e50b83b1076627540dd8941136e1eac285826b11e90a564ea81bb142e4404514897f128226dc2e785d10da61b44545880d04d623d42a2850b10f61f643cf86ad045a0a5420281b1876606c2135cb5f13aa06ec50b910112fe25044db8c1f0b12032c06780d7028a09ac28682f3089509ae3968e2304d60e4c41488910bd6142c5b740bf80e21994021812900f2178403588e9162223bc43a8c1f04a208d47cb857300aa124c2d589c3140e06ec66980cb0b7e02fa2f0c6650bc102fe3b9830107b62d546878ef517b602fa2dfc6bb0ee216fc1d683330e620c14183900e8b7f45b4479879f080a100c16b836517b2276a2d5c129183e1994021823504a201c42e785d100f23e5c2b98055092616245a983e1076a23bc47488f110ea2c4457a8891077e) (q (ReplayFast.packedGroup 6 0xa944d249a98bfe18043988baf0dce088431c89a9229a17542468582935308845d083551c1e0f6c792421b975e1b9c038836906ba086c01789cf1c1e17fc8cc8ba0854b0bb4152829d0752055c2ea8582934b23645a0806b09ba1da484a88e30f3e41e41f085dd1c4a0b6620082d90f51267631489910c7100d65be80351f2a23d62e088f4933317042c149958a5223d62c1800d0bdb172c8264035975e199c2338c3d006a045447a403588ce15aa019c2211f16056c3338d0f1f6a06a400a8629058a133c01a8032865b0cb42f685830e920bd41dd8383212a01c42d181f5070917b61968313001a0012196cbaf0ce617b482685cb1f2a0cb42c1897500dd17b6006858307760bd41c1832d0bda3e52196c32d132a0d6c4e745ed801a160c58488ef175e425429487e90bda33a4372802e932b2ebc339832d139e2c8c69289758ade3ea2196c32d175d25660388f8f168d24ee3bf8004923b169411a490d800a081a47ac6290fde044a442c46d08de045431581128faf0dcc08686fd1f6a11b407547a98d4a1adc2b040718f520d5c81987d713da0d9c1ac9053140601c47478057026e011c442877f209a05f46bb4885913612e23ebc7490f520d5c81986a506ce0d648298e0f00e23a3c02b87d7146604de078857d026d1f5e35290330a6a011c2c187d70efe41340be85d514811f5e44d87d68f531ea43a48365139d1ea64f6836513a91e8e4778b710e76171452846d58daa069400d46d5a29a069400e46b18daa3caa244cc830699012e21a86570e521a440fa81f703de37443d18bf309ba135c2a2848901b2012a351c73716860892336c6d5160d194e36b8b171c9d0f4e1e28f40840f03bc825413b81b21ea2087c295040d03be09d89c301de1a8c3328e7c81df03bc2bf83d281df281c1e985771416285c0878a09086a3dcc43a88ef124e285c07786a3017e458a1e9c9c30277249c50b810f141203bc35180bf199227c2087c653142e043c4f880ef0d460f4c7d58a170cda372a087c8850ca6376c09d89c313e20d6c3518821142e1ac48af88ef064a032c08785790aa610ec48d9078821f24744c9895b140e043c756488591e61ac632989f101de0f4c50b41bd884a122209dc6a306ee2ca48254137826e04ec65181090379194e351837100e2412a282c6790e6617fc04744199302023a077c6531426285c2d18a0d0d46010c47a8a090b3e03bc70b8e7281df23d4504865314261a8c50b85a3141a003450c80430b3e03bc50b89350d4503be3328733110a03ac48680770a0a106420e85550a9a29fc31980cb01de15e435d86b0921b164c20c85550a9a15f45f34653921a286449d84dd0ca524ee2d98a16921b003450685a3142d22165fb88848ca723d45048653140e1a8c62690f48ca724342e7891d1326256c2e88652921b23d4504851108f61c142cf86a31186216448685c50b962834505856f164e39cc7d6842517da11244ce8480921b23d44868a0891eb14d48a546538ca624ec36488f492870c14399476381d61cca351c6a30ec63a9c82547638d46250c825877f1b421a8c0068a0d2096285c2d189431f4e281c4ed89c306ca06ec02485c11416242456b806b01f61d8c47746a398e225643518a0c92e30dd42584959942e41dc4a1904b12b2180c26486970dc2257608a8ad692b3250c72e894d82262b5a4a1c047141a1a8c4a1904a859710d429182cb0a7d250e50b86a51212284249fca7b008d1a8e2e28a188cdb281c4778b711bc22854351866d14191a8e31686a28cdb23bc5b88de1142a19b443a85a319ee28242e085c5141628643bf8dcc926b17f483b493383de240475f4927942e21fc0068960924308840ad8354923f13dc15987b4923717f444245b78b6e035c598487b8b6a136c43d49178d6a300c551490f8d922efa486c5cb1b8a282a11acb1f046a3cfa482c2f901a60c82480c7250e521cb445b48f58f6a13e246ac523009223bc43a87d307123cfc29f819b0196033c2138335180a316a0e2c7590389123e29a848e897b395425e46e381d6402a0c0c0270301139637184e481271cd404948d3860a407a1f3c75f07cd124e249887e86170c2c5dd46ff82a21bfa468cc250621195618486548a3b0c0428e430d8dde31b20adcfff01d70c2c0ad408f81d6023a0a5c14b011d05460a8808e8227044c04740e581ca023a071c0e3011d055e0ab808e82b70c3404740af815e023a00ec01d02b5006e00d815a919b27b43318a289197118c55348c18b82291a45ecbc9139522ee52988b58baa291a456c82f13a1224e0dd89d4911b33044bc808e9117409c518488994e629ac8168b1314f122167358e5d011d05360a6808e90ff2c944be8a1690f71484661873a86230c3c18841df8e620d440ef8ca690ef29ac3ab8f33001a293a41ac8350ab24112436c0f120b120d6006883490ab15f43a6485190f23e0a424cee106491266086837706122a1409c849915d920be70b882f208920d62e08a4e82730d3c09c81371a4203bc0de43938b5a0e4c7b9482f801a293c70b8568870b0e1418e482d81e23bba414c00d209914de2b7832d0a0615bc29b471590521a8e037821f843e146e404857900aa15bc336882e858718a431c421f8afa0dfc78f406f808e1a8c1bf890f0d460dfc023866d001a0b0c38a806f0a362d741fd87311a1d) (ReplayFast.packedGroup 6 0x8bc162810b006a33a4082832f1f1e0cac46f88a72352236412b904d001a160c5ca89cf123a01ac692410b8d6a01fc04080830f5101ae01a832f065623645a08257209a00342c1870100be2df42d185c117be25640358f951c1e0eb4181810b1e5e404407b84e902f616f2085ceb702160052197c257209a00342c185a30e02017c5be8baf1696383c11789cf0932117424c8257209a00342c185a30e022d2c707822f139e0de402f8b7d00a22ebc33a827306020cbc28b84ad08c611c222ec37900a219d41398483060209dc00a834f0a2e466422e84ac8933095c826800d0b0608bc4e7805f16fa15d4238c5c11f2908be12b904d001a160c2e38257209a00342c185a3058a017c5ca86b5175e1c141b481bb0e76170c47088e30f5222443cf80810bd61b1c117446b86f220b2162c1050c82095c826800d0e020f242c185a91689095e0828753058a235c5888c5911b22d0435a85cf0ba2095a20dc3c90b662d1a195c07102b10b1663489cf00be2df42e58e291f2906be22f84a480bf06bc826805f20a6195c39b85d1020a017c82981af0eaa413446b8b1118b200d432b8ce911be229c33688d916821ad412bd1af0f5106be00685830e0206bc23d803500be414c32b810519d22e542d18f0f0e6e2d2c17988d911be23842e08e0f1682229c4488f950ed646a41df83c904ae273c11a8d251e5e404439984e91c79095e02f9053006a195c39b88e111222dec46f88a70b46041467486b506d206ec65b85070b8e095a0d7c03500be414c32b810519d21ad4392832b058a1cdc46c88df11c22d044538b7b112206bc826800d0b06148c6928571139e168c65b85c306d206ec3b585c70792095e12b87a9057b188415e861a835f00d4674810500be414c32b873711be229c8d488d7162223645a08725172a1ad43368c59035e1dac14d83c90f5201fc8d841af80be414c32b832b058a1cdc46c8b410e4a1da42d984bd0d4a1adc2b881af139d0cfe1f28dec865726547ca42c588f600d4162859f0b163b742c142c58e4a00d402f90530cae041467486b5058a160c1958739168e237c1e483b5114e41dc2b184490c42186c35d82bd09ee2ad43d485db20990cb61b78ed08657017c1959052858b017c8298657058a2d1c195c3691a0a273a162c00d209a0a6c1e48d05139e1a940d7c105006a017c829865719d20da439f88df114e19b48d488e30f3e23845bd88d716222e5435a8baf0e0a26ac3d589170ca6203c1f281af11ba101a10bcc990ed5017e16282171c1e017c2c18baf065a081c2e2904d0656337a162c05f0b0623d47ca87ed08f6041401a8b95175e15bc2bb8d25139e0c64291813b1c1e0c041b8855f077e17142e1904d0efe3394123874900e22f3419588d5110d085e02f8583175e2e343bf85c52099017e47a8f95006a2ebc0068047209a15bc02f8537164e154c3a480711f06032c16282d90e960cfc68289cf0376012409287d3107637941038cd5042e3eb420f808e867f2ebc29b856f000a140c24c820685b315bc1bb83710a050b162b7874d0f6e0ddc281405f91ea3e5423d8035008e15bc02f874d15ae00344b887b7067e0d0c002820719aa106c71e8113112a078c1d142a5975e1dfc2f6421b8a462b1a0c7c0090e31041601a908e818b055c064403f85ca101a01ac03f1f2a03142f6402f818a00fc7ca82a5006a11ec5d78669005e18c439885ff1a1211c410d80bf06ea0412062c03f1f2a00344cc403f854a0b1401f877d209900fe235846d058a031408a8d0d007e0f8437f9078818b00fc162846b08da03ac2378449006a2ebc495801506aa0d3415580fb110a04341ab863d0cca19a44e790530e92012462a812111be238442d8b7b090e048c0c784d709de031201fc753058a11ac23680eb08de112401a8baf007e24ac00a8355069a0aac07d8885021a0d5c31e86650cd2273c82987490092315409088df11ae238442d8b1116f6121c5b3812309ae066c062c1690f5100fe235846d01d60b1408a83550c5e2ebc01f80bf1c1e0cb466a8206807f11ac236846f05b200fc06242d9a0a61d4c235846d01d60b1408a835504421d2401a834f06ae315446b8b1116ce062c471879f11b22d040358e250ed2137416c42c588d611bc162801507f241340d3848d01890b1623583db08da03ac1528baf055608a41fb83ed058a41343aa8567110a1c6c1a8870f0f01159e5d786690ace1994829456780e21d2401a8c5511b2235c4718e2516822c443cf806b16ce1da426e8ded0f5111ae15282c7175e0a943188c3f08d6414c05f86651c1e1fbc3198639065a03ac0898da7126a08a42b3870d0e8a1c6a235cbaf054a18c4038874908d600d2318c669100511ae62a88e116f615ac07d810d1b92273a152cbaf0dca413423590530c520a947ca81150eaa1aec01a89a50dce383c5d0874900e2315446b8b110ad61dcc3188c06934b04544b2cb4901d51b9e2359053175e1b948268629054a3e5408a87550d760d7439d88d70ad62c4423686310ee603ac603446b975e18a41528f95022a1b948268e17017e273c707832d040e0c241f783550c62159c1cc856f1a490a965d786e50bd9086e829821b175e1b9c04c904d0e76177c4d4802f12ca18cc3a4822708d6269407582a49353414c10d873b11c61e7c16b80990e6218042ff89a90e92))) (q (ReplayFast.packedGroup 6 0x28ba00cc3e1104a2d0400c82f5038915c63a6855106ae34ca00ccb411dfa20941f0844104ca066401a85e318f2179c5c3875905ea0c4c1c180190ae22cca2f3c1991aee19cc4ba45e38bfa129217fc6830069066617a8b87077606643558a3517ba22b20cccb411dfa137441283e118f2059c17a81990a1a0eec3ac8b870882178c01387ad0f8a2fcc05980cb0b3e14d467780df06b62b7c0e3860d0d5625dc17f8a428bc70c7c1ad86ab115914365a0850d1d0a09a2286c4cb133614344d98b8716820eec17a876d1dfa167c483898b0bc6032c18f835b130e15f44b845e399de13da286cb8707760bd428680cb120515c62f785178b1a2112288c6ab135d14361c183bb1682143458489a28a1b132c4cd8b8716821d641dd858904d21dac035859f17ee15442aa84250a1a1544041808100fe017402c805b06c6261c48d87970ae22fac4cb8641036e2c0c616450d95be1cec30988df10b63a942b684f78b96267a265cb41169912be2d48b46893b0c040568f551b79124e39b88d9163e2abc6628e471dbd10ae00680b106ea10ac339872f008e3e0c2c58fab13ae01540eb87a1140912161008301066a110e4bc808e8857003483e441782ae0ea21c2c02300290026334800884d715442a9826b08850d7e3c987ad0fc21e3c2078e9686833d84313876b14e5083e8c2915d069d040e00f86050995031610786d707c6303a061cf6104fa21fa058c0b113de030c0628a5f020641f4338858b00a6413485986710b16281453983c50af20d6432281f5068210943448a97113e23bc410831d0e4e1dac2cf85070c4d0d061848553095e390c28b852b0caa0c6e1f78014820727bc0618a05018a29cc023869f1476297c32289bb128a260c08181f506b20f145ef838511de1adc17c82f71036212454b40c5a09a02c433580c51b2211842fe80c3216603be1888732818b2d8453680b1018628144f78e7f13ae319410383af1312241a061c653017e07445b040b194e6030c50280b1017e08e2058c0b10186281452485c114aa245441440c3818602c4189849d209a27bc06189d706be28ac02489bb128a260c5e981f514e6031444e87ff103e01d411f842b0d6a1adc3d683c51d5e3d243c740c5945602c452489ef0186275c5e981f520fa0c6c539835f062601245bd885d090e12142128d750bc6179c03981250246205c07780cb01f609e44688a9f1cba031218dc44908a6143452f42df8c361ffa081c62f12f9030e081907d147602c45398451027202fc50283c505be23bc8b68f4101850b7e50281e5868228aa09cca49008e35ca081c37700ae15f42b38a73006a42cc18489790272111c8cc40b19c2e105c51d8a2b13ae15644f789bb128a260c0588a7308a22f4c0f2831b020502c64eb8365037628ec5158049137625144c18a6d0cc214440f28ddf10ae217c42c8b1f0fb20f343cf88c30d5e38cc3318125033631744188fa11e7a02c415d81eb09ee3872081c365037601243e887f91072215c7198663024a066c2428ddf0162040c279850b0f921f343d587af0d0a0aec16f431b94e628ec58f8b411dca2d4c50280ef04fa29547a0831b1e7d105e7d689ef1456275c02484490926109420b8a5f15ae193c07d866d890a217c3ec866383760d9409144178926105c212844913de28ac4eb80490cc602fc3bd8a0517a6110c0fa848509d2215c6778897170e032c6af466381d619b2249c66308da03ac249866d95622d82249c56f0aa6032c593859f13de28ac4eb8049017e29cc249877b140a06ec0928fc317bd198e2b785030ca729cc352891514cd18ce072855089ff1edc50244cb8d321a7427f84ca8c630e8c1f783ed002918be13e8f608c4314547ec461b86ca012433081bb0a222dec42e8891024a377c65c80cb183517b604783328bb31fbc884458b86ee21522b3c37d026d117622e837113fd157e8168a5c8a6f233c35945079cba1aca26bc309021a36f465388cb1f350c6e06584d6808715bc0218d29063615bc2bb8507063209f4103804703a20012021c56f0aee141c18c8047008608ba283c319021e011a26bc3ad04ad129636e8698893310bc30b448d9ad619043168a5e891719bc5ec44718bb617643da44679c8614aa22ec313105e293c2d1837523290cbe06f800715490cae5778467095a0d143888638858b19bc5ae42a582d6233c26085b90b362fdc0ab425786022282090c12115fa198a117c00504fa081a0d7ca4f115a36d44ff417782ee1b520bac909006904ee16990f8821727644f189df164626fa02fca1f13e6286c59189c4806b2ebc02f8b7d00d6414c01a8ef1139d00d608c805f16fa2ebc03590530ce21fb435a80351a4a3e9c2bc904d0376042c09d81af0ba217142e78ad71d6e160c3db81151c1e39cc00a83c50b3e0aac6db8bdf0f5204f447980d502e904ee02f8b7d00d6414c01a8d250af22ebc338822f006a3494085806b20a62ebc02f8b7d1f4e41342bc8119062617147d68583091612347218552821701ac82980351a4a042c1528f94821701ac8298baf00be2df42bc8b74806b017c5be806b20a6042c2b980350a6a011c2c18baf0ce21fb409d822f8f6e383a085c10b209a01ac82980350a6a011c2c185d51f29042e0359053006a14d402385830b4a1fb43ca806b20a62ebc3bf805f16fa19c41238e0e80d7) (q (ReplayFast.packedGroup 6 0x174050805900b62e845f58c6b11c22dec09280cb066606dc63588e30f3e0a520dbc35d131e0da44c3811d131606dc4d7823b137607944d3824184423f645d086690a2a02b479a82b10bfe46620f2c23b137600341b489870482267c6e284df03c9090611d85c104d108ee27b835d131e0da44c3811d1316020c040807f00ba016402d80ad04422fac11d864b1c52265a11dc07f0102016c041805900ba04744c58369130e0d744c780ad04422fac1ab830b043a082c28e876d1762229c61389ab0e6e238444885c5077e268c2cf86b30cf6165a0dbc35d131e0da44c3811d1316020c040807f00ba016402d81b7048208ec4cf42418b9609a414681b706ba263c1b48987023a262c041808100fe017402c805b047702b41108a7917d506de1b4898711c222441df81b704d216842e0823a836f237c1b48987023a262c0db85cb0c7a191c4cf87d7134d06de462885b036e36620f2c3bf11b6223a0dbc6bb023a262c04f80a50d7e1b044d589a7044217f431d8b5d089219bc2438996823b04744d9836700fe020402d808300b201740f28beb023a26cc3268ae5023a26cc0db898f00fe020402d808300b201740f28beb0c9a0bb403f808100b6020c02c805d03ca2fac04f811d136619341808e0d03ce0284198833706de032c4c38b7f0e7d06de03f808100b6020c02c805d03ca2fac08e89b30c9a08b418981b711be2d4412d423b9c72266a0dbc11d1cda26ca08ec9b7023a144209bc3c51811047603f808100b6020c02c805d03ca2fac11680a301420cbc4c7811d06ae0d944c38e8f132e015c32781371336011c4d1823b1e8223bc47988590f3e10141ed851d036d08ee1b2898706ae079411683ad076a30744c9823b07e226ec2ea899f093a074c056411d865e263c0f2822d023a30248dd83ad076a0f6c4c9823b8606307477a81d3045602641648630823b0cbc4c7807f0102016c041805900ba07945f5883b107e224408e863d0c9e265c3db80a1014a08ec2bc85eb001a137a08ec85907121f4c4c7807f0102016c041805900ba07945f580a3013e0284706824103ce082c180837115c20cd407d80cb023a261c74780ad19690cbe03f808100b6020c02c805d03ca2fac116831306b20f14604883b0712191412d4323887615320f2c1e5136d0a561d68c0883cb079414a42ed875a2ddc604429580b6020c02e808100b201fc3528560847726ec1df85cb0086267a0f2c9b70a220a540f289b7017e14420f2c9b70a22263c4db81e50c0e082c11d83c516a220f41ac8c08847707d4051809f06b208ea160c5c501610a564d9865906ce0794051809f0e72237c5a882410416181a099c6990e3604cc16082ec83cb17f40f28cb3131d0a362e0899e83cb0d640f289b30cca075a0f2c63d1cda237c5a881e51c19083621d855283cb18f430a873d11be216c752866703af26bc35589b6839f29cc853863e838f12343288a6c8333192c39b41959d0e08345d484f508b104e62fe8f00819b237c61640b7816e16a42d387b0816f1dac1e486b50f6102c683e80b7016219cc0668a3b0842114423a81390f2213fa09cc0b1016e04e2066c0b1016e033409cc37f0961033605889d7019a075c50240cd816219cc3db80b7816e15f4066856f0af235d421587ea819b02dc29a8bcf0b82295421580cd16c21e0c18082471cba25e40478b20819b02dc29a8bcf0af215f453985c114aa10ac058837b00aa19cc18084831ab2141c4bc8733011e1d742aa90351c7902de0588a3b016e15cc2bf854708a21e445028703017b02fc3c18184816f02dc0f288ef14e6030c2288bde816f28ac50280bd016e160205ec301016215dc05e8b6109861c0a05ec0bf027102de5028a3b01620a541808a5f008e295423a869f016e0eb41a086e911dd02de0588a0506f61e6a042c0cd016e00a4286882516821d641dd82f507062c243b5829909ba1e4c30687e1108a02f40428007038e0e420b3c44d175103360e280cd033e29c45c38b410eb20eec189876b22860ee205ecb410eb20eec3b580b7104a110463c81c7017903365a0875907761dac05b882505ea0f842208c79038e059c3068845017b1634042c0b716820a643ac83bb0ed6137428680290f62202c3c987e1104a0bd435282b7017a05140428195051902de5c382f507760c8c5a087590ed605c40138ce3019a14e405b819906b6037a0cccb410eb20eec3b584dd0a1a1f1c35b8792819b2e1c17a83bb06462d043ac876b02e213740138ce3033e1434422819906c603344bd8ef283330bd401a8683170e0eec1918b410eb20eec3b5817109ba009c286882505ea1adc75f87930f621f843e3880b065e0adc2d28b410eb208941dd876b104a0bd429c80d3108a05140ca844118f206640e7428d851a1102265c97b127a2a320e2c00d033e14344128b8716821d641dd82f5038a2944496894b1a821dac35b86a509ba16b43d587b10f5a203c40587c506ba2fd418f8613065e1ce45b58e20838b2d04742419f89962d0401a819f12121aac0e244cb833e00645a083bb0681067e00c800d033e08e4006872f0161067e00c800d08562e1c1dd82f5008e132c2a6819f0ae1132e00c82390afa275c0eb80b0838b3a145274199810a051200cc82516821d6417a83e11dfa110463c8265033200d426585e3003228c402385ef0a2e) (ReplayFast.packedGroup 6 0x124a1afc01900b20d7a025c01900b2012a1ddc01900b224721dcc01900b211c21ccc0590032247a1c8c0590032245a11ac01900b208d20d8c05903610dee02c84f886c7016400c842c8683016400c84d0867b016400c8e488303006402c8180808b016400c80448663006402c8ede83f301640fc41f180b207c2197c01900b2244a007c01900b2003a185c059003246c2176c05900322182169c05900321b62158c0191dc50a9600c80590da10a5600c852e851b00644a8426980320164214425d80b200642ae425b80b22e6a129c05908ad094600c8e22847f00646e8423b80b2365a107c0590032153a106c01900b238020f2c0590032380a0ebc059003236a20dbc0190a11068e02c80191b55054e00c80591739053600c878a826f00643c7413580321e1a098c01900b22a2a091c01900b21ee208ec05900321ed2030c01900b20182043c01900b2021a083c0590f25041602c87b080d3016403440bd80b21eb204ec0590f55020602c8bf280871b8434b403d8d4a28e4074854b0c2d00ee04089268073038c0838134806f0c142bd80f10419006601b8983008625bc01c801912f600f44a7803b06ae0d9c1ae895312ae0884180886d16563ff47dd81fd002a466405e833c807700ec4b38037130600344b58529003225ec74a8a74807700644bd81051b8a00e201bc01912f602744a98367026200644bd809d12a60d9c01c801912f600ec01b8e6d0cb2237c5a88e4d047e255c0f3886c813b00644bd811d12be195c021896f013a2e844ab835d0e722364091894f06e63ed4184895b010a25fa091c01912f60d74091402f8c5a00ba04ec01912f60414086809c823b010c4b782210cde056c08e846508c204dc01e894f06e6083c8cc8601190500f600c803d12f504de021896f02b600644bd8fb506ae0dcc098c123129d0476021896f0cde088400c897b0c6e30f431c85fd0bfe1aec4b9875b023a2e8449086fd12ae0f6c1b98773129e23ec5b88be0823b010c4b780410c521a844bb4039803225ec01c8105929e00f61b48122807300e44b1804312de237c46b885b10fa0974708895f003200f44bd403992c600644bd804312de00e44bb8e9b12be38443288252807300644bd80391bc2257a01cc03912a600644bd873b008625bc334801912f60d744ab8221174209cc7c5915c807300644bd8659007102963148fc08073258c00c897b04a600644bd8367003225ec39c88df16a200e47268956807323845bd804312de08b401c80ad021a14741b78e11044e15ac7e881a300ae11b40718130807300dc01c80a4817b00644bd804312de18f4334866f12ee05344af403d806e00f432b8e2c814b198c4a740198032027605e89668033010c4b78037007200f400c8df912be385c4a7809d12a6196c0528963086a19b2052ce17129e02744a98365008625bc00c8df912be196c01d80370ade2e3c4bb82df18b9027670b8043021e25ba00cc04312de25fc00c856f0aee1d144a7809d04a239ea04ec97f12c6010c4b789830d5625dc05f839912ad00664bf804312de04744bb80191012254a00cc04312de006432d8a9112bd00663bf8983008625bc05f89570cca00ec01b90170ff2041400c86dd0bfa17641034043826e010c05e8967013a190c322895f1bd6254a04ec5ef007600dc8d488ab079a027405291a91152217409b8043017a259c1ba8d2312be02f44b38137008600dc01e8152813b46a4454885d017a259c09b8043006e00f44ab809d1bd60dec4af8153967a38b44b1409d826e255c8d488a3112e010c05e89670c320dc45c6809d167a15cc0f3896315b6257a04ec89b06e22cf404e4123806e00e40dd8122829b11ec74d8b031b39051e1b9830a819b229c0664043826e05340a3897f130602f44b3803b006e00f40a98ba9114622ac5a083cd1dfa405c021897112a5054e05e89670c7a190c322895f12a60dd463a414d828e260c05e8967007600f44ab811d12ee0534365897302a62ea4321864512be254c2b98b6882a725fc4c180bd12ce18644518b4102a6256c2e28b5312d6010c40c87b682a70c0c30c84470e66180c0a985c512d5054e023853702ae023c2dc829f1f0505364bf87530bde186401d803d0c4a229c47e8cbf0ee6081c1ed85c512d6011c35282a512e5052e34c82811ac9051e3bf811d12ed04de4bd803b007a12a208ec6ab12fd02f62e0896b001a172c4c140a5a02e254a051c09707f60b4c0a9409f829a0322041ca5d11164122040c9610eca294a03fc28104f205440a384bf00f9017670f869680b716d46c4404f80b2009471b804e80b308ec04f89b3023a262c1ba809f136604744c58059167e19cc0eb40598146027c4d9899b008e268c02d8059132d016e04f89b3023a346c4c54059886a01fc040805b0106016402e80a317d6190c08e80a50b42116c67b40a3847604744c5809f136620244db80a30eda027c4d9811d131615dc2b78987133602f41cc898e814726dc4dd809f136609a43ab85a30146094428840a3813e26cc08e898b06ae0dec4c78f29026d02860a5807c813f027c4c781b70e76238c3cf8137136d027e04f81b703ca028c05088e30f3e101c1ed851d0477267c2e085cb04d107960db873a813f261c0db809f0142079407d81239712048a0f2c987060204744c5836d036e027c041808100fe))))) (q (q (q (ReplayFast.packedGroup 6 0x14c05f889314061de484e8e79142e0bb42b78dcd167e39c41958a2903e601d430b84250866154c4b480cb17ce02ac5e880af0fa22e1c1a041f3811227540cf82ed0ade199459f822d00a637341958a29113a2dec3ed8256833f067c176856f10120bb40cf8c4d14d616fc4f6856f0112275405c8a290f060b6c5c6909c836b06d41bd419f817209d405c819f0de607cc3c18ad283e702e40f9906d134211342238cd50c060b8e0ab8655052f2d3c00a41f38172067c76686f2833f11ec05c898d0ade067c33e8c94833f15bc4b84089833e022433981f301721e0a0cfc377033e0a5c1718cd503be0434176c0b913190b8e05c906c852f02e41bb8a7314f60c04078886d126e074c05688ba833f36842c580b90cca1e0a05cc00d097202e4254819e8173067c00680b90ae612e205cc0b919be40ca05cc19f0ce240cc0cf866b14ba02e4523800d030a14a417687430cee27b448a8a0305c6081c01d829685c7092c07c8e5d045506de0e9822a817302e4861819e8173067c3358677122a0bb43a1819f0ce229ac3358a5d0cee18f423d81b70d761b0c36280b9142e0c246b18979090d02e64f68a0306b242741718383075e241c05c881d170e0f7c5a88839023a090c6dc8594836f067c33b89ed14060d6484e82ed0e861d043388a6b05c619ac52e863d12821abc17f820701720ebc48383df07ba20745c388c510721c2420481b9036d0bfe17185ef09ae03e4029820b047a1fe43fb8389112e2b7446186170c3e347438442ed833e19c471842578092198a0cfc19f0efe095c375853c84af2b440cfc00d0972003412b819f05d740cc1759033001a0e4c176856f05fd067e26f8a39033e1bda17fc4e909c6140c2a986971302180c04742ed9ba60bb2175c95d0de9098e00684b884af00340c285c11ced067e4478875089505de0bc86d482eb1aac2d54167875a0ed412b820707e22b140bb8b548007000c0c285c1000603d463d8d7481a7034c06d81668007003405882ff040e03d43c1819f0d4a05d4001800d1f65000e05f80030325067e00680f50f06067c023862d0e29067e1ba80f5001a1e0c33980b105fe081c1f080891f56015426783611cba0dfc3988603221a067c0c987a11162023c1eb87be833f19cc0448055040e003405887530626067c40b88f905d61dcc13186bb0f9e1114556869a86ff081c00680b10e661d8c1808b370992064c09e8cad0d76231a17fc27d01ea00343c182ff06c31a940ba42ff889a3764370844704f2323c34d8157098e091e32a801481eb03d41bf82ff02ea24246ba8247040e09f43a3857906c1091e17f817506fe03d448482471d1105d652085cb0b8202c4006818481eb0dfc0ba80b10b9635d4332867101ea011c1b08f9482eb05d41bf42a3809211f4151848c86ff1aac2304361889a376422386e104f2323c468869b082e2ab474942df88d23452130c36104c103b6028837901da11aa082c10510250a8e3e5812284c319640fa8b2c84bf097c1518260850717146bb8d3d145d06165298185092d052e302814a830b160c484818505be081c141800485bf160c058837f05be28ba254ce5d0ff90b7e184897919aa18142e5894d14790a0e1418a53149e061405f86a5122a293216dc2e305be0b6a24fc11d06f50dfe29a8d7514a6385c4e580b109be06144f184cb06ca1d444fc8207030a1a943898a4c830b0dfc26f818487272c9c6778ad719622a1c890437f86fe33e424f4185893e33e40c28a2f06ff127c339877f06ea2cfc6ba42ed8ade2c9c4b485bc830b130c4e582ed0e9e287c1bf89f9030a33f444d8a4b09a2293a1bfc4c313960bb4529837f0aee0b7424b437f94a60dfc05884c313960bb43a78a1f086a406c43a88ef0d5632ac2548a4e86ff130c4e582ed0e9e287c21a8a531ea6127c16e857707250bb626189cb0506293c3bf82ed14960dfc50f8e111ae90dfe5298283149e1dfc05882ed149613c44fc8efd11de21d426189cb086a385c80d42ed8506293c3bf80b10ce6294c26189cb125a17bc1bf8a1f0c861adc35a82ed13f23e5c6ba42ed886a3bf4477889910ea2b6c0f782ec86ff0a0c52784c313960dfc74744d1900228f2261ca53098627e42688ce5092d134626189f909a2287c5b485731ae9134626189f9125a1aac5278ce509e202c47b08a4b0d6e190c35a84350ba2173c26885450a7e033c06b8525010204d408e83e30dae08447b1877289a321c443a8b1111de0c2c00786d70ee5132e06c811906b60f1454e88ef17be1c9c45e44c381b2132c50f8cd30986294a265ca5301b2130c5f28541147a1c943968d1b06ae0f143ef44c390ea23bc24b8efd1d4e02c21c9c393147912a6698820689273344091448d83760d943318fcf0249121e0758113194d120e04c86eb151d01e603d807888ef07f4870432d86020cb223ac3f108ee2b12238c08f0aa1118641a8a42868b03ac1a280c887d30fdc1f4445b8af6155a22cc1bb06d23c8439f44578c0a1a72226c457089a132430188510b25115e226801f02aa025418483ef073d11360aa913306220fbc764444194e2393c52f442d8502213a215c1570b3510a6522903d0b8200345284421837206cc3de8080880b12fc34b42a987860aa20b3c135010102de08e808080b3016405b4019803201640b343cd80b2132a1dfc01900b2) (q (ReplayFast.packedGroup 6 0x229c5bd8891037a2834181804f0d561a943b586b70d6a0eb41e480bd010201a43e288b910d604944e581bb01c217ac7a184ef08fe0af436d8bac824b03c4852404f864627e4529818514a20bfc5258641037a283418180a111c61e7c4708b7b045a07140c6859f0b6616c40f984250656155406580f1139606ec09286c7009d07ce35586b703e50cae0c2847b084a155462b832b011e1ccc07d841f0ad507ce49685b30b620274407818514a219040de8a0d06060284471879f11b2225c2f7822d031a185c3b481e7042a02340f941bd8142238c3cf88df10b623645a0822d031a24b43558bbd16a60ed42cf85b10d6e02744078215037620cc2f489cb01e203b42aa81bd143d0cf6529832313f22e6401a432b819603c461789ca8647294c52a86a50d56293452786df04322ad4506413785f204da18fc5cf02610bfe0098a5485df004c52542ed949a17dc52a85cf149a147c3658cdd1bc61a345d2906305761044259884704b50b6e3018696859701fc34b42c388de0b0a0e2ca53006a181400f80ef038a2832163c6b70721006e0bc801a838b26041634013830a2944165822113c60d9c0c28a51165e294c0098a0d038a27e41808ab10b050b2e52986a5149a022c4de84fd0619004e55a86e5149e0fc40098760858f08644fc42ad8d521a9c04042a780920382072c0e5011e0e0213fc32308e10926184863102ef05dc1d542378a5a2112050c18d030a1ce4528407f84fe09e403f80150976131405041bf8d6a02720c6c18514a206341b389e2831b0d5c0c28a51031a195c32080918122287c0198a4a831b06145288237145e137c0c68357125a1cdc46c88e1112e2c7c5a0889106d22d4c35b89cb141a0c0435586b5149e06fc3b58f6107e2248a0dfc357075a0f241fe81bf00d210d44358f42837f14fc2a280cb037e14ea11bc497031a0c040c28a51046e287c1ab8de10cae236446f8b410d4a229c526862d149617bc1b489cb01e23b4404683ad054e079c34884252022155451e859f1eee114c3b58ba91dd23d8211bc18d030a29440768369139508be2f786b1072103b62bd80ed191106360c28a5106ba27e20b1c177074502e61d782f5107620e440d8825063e0e2c58c82b9032e02cc0b180b882d30ebc17a835d11f623e447f881b16e220943cf8bf5063e1ce41c58b1908060a44200823702d20ab40c680b30fe908760c28bc314a108660c28a5106ba1cec46c808514a507ce0dd89ca83bb24b414c8081030a294430a873b11b22c7c11f85ad0a7d06be2a18a2e82ff297c0068a4a82eb177443d80b682cf0c3c0bf41438696320a08dc08707d5043e2f78ba9057a124a085c9e3001a27ba012c0250052090a05fc9cd1c52288203ac4670aa2154c27485bd02f62b02039c0750d3501be1408af3112a040a02fc6010bfe038c1de40318d32050c38f401780de005c018805580be01543be405f8df21bec0ee80151fbe259432f405587d2014e23782c6806301bc00b8205005b00340ba4017800601bc00681850ab2385c01880171d4e1dfc66f8ee70ce22e3402f8206802f00c400b8d19017e01bc00681850b5a00b40d788ee805b1d5c715401780de00c470b800d030a148c2d68535005a01540298017106e0f4a02ac3750e9a01bc00681850a4616b40b38f4111de21d42a080cb21c211dc1248ae11dea044c1f484690ac500b60188e170cfa1edc01640319c2e01bc00681850a4616b42b980730efe00c402a802d017f24545d7402d80de00340c2853500a601bc00681850a461aac01640318a6a0c0418480310eee21d400b405580de01cc3a2877f1c2e15cc02a874117e200340c287570a4616b429a80bf07e20fdc1fc8c3b05de23bc478834b10ea22447fb80170a821b340658883019102fe039874500de0d3c1a68115043a00547ae803480bf1dec02f407380de0c1c01a405f8a6a042c02f85230b5a1dbc47788f310ea1f4c3cf811b0a7e10c42e385c3084e0a8c4e08073155e391c19e406f816207cc0878535008e09f405f820700de0012087c10f000506be43a86ab035d043e05885350432043c0e88034821f14d4087822f04eb07cc058410f816214d408782658d5620ba087c10f0433011c0f9c5c5030902e60a28b5f0261014e4ff89c113e627d42d082ca807b014c01e80b915222632029c0530172011c13a419f843210b2061c20b0ff62ea201ec0b9007a09d2044ca3909be33da01eca290172014c0618a3904fa081c0cf8a0305ea01bc4f6909d0cb607cc532803d113e20840448e171cde2752044d0ef011107ce51480b900a601bc4f6865b033e427413e820714060bd40238a390a96030c53985fd22020d641d78a97104e20ec1c58db304ca1294535406f808e0dd403784cd0c5a1e0a0cfc053008e02ae05f81d12065022653280e90fca00f203ac4c70029014e03a8a47015615bc05c819f12e219c43db909d00a629744f68645011209d47d68ad70ffa39cc22486bd1cba3a8c0e78553114610948c740ab80ea291c2b780b912e227b404489d5145201247d68ad701f6198c3ea885b114e1124514805314ba27b4322856f017202244ea8e59039e109448a850280eb02e489d4053811202ac02989ed00ea196c514819f0cca15e46cd80b9125e0cac4c640ab833e0224278851a80eb067c332808913aa02e45398941045a) (ReplayFast.packedGroup 6 0x2d54037407583ba09d4184820f12f20fc4399824315622454233807519de15542bc824b1c7a08ac44a847482ef076c0bb8d2c848715f431941678c0a059a11bc30912f2111c089421d872e032210cc9d91382095c4f9420f806a00f20f9c603090d077e089856483bb00f400b81dd04fa3b9c35680b083bb00f400b8d108397171400941c5840e28520dec0b114e106be35380bc830b0d74781414d83ea098418e816f06f5029e036828e81230c041a880a7194d004e529801312c23d846ad818501221b7c37a8785189104be04e8c44815f2ad47b0409180263d8455a896080730f8c185401987c60c7a009c18514a200e44fc835d01222834009821d11b2235c5c38b110ba204bc52585cf18b204c440285ef037a1a0c0e28e4f0d76358c00c82f703de1eec78182708033004c0c28a51007227e410e88d7038a24b446c8b110ba204bc5258c590bde0d7468181cb147a02445068309089206f432085cf0262237c4538b1f112e02bc3f382f9029a0064205840d143e044c30b8ae7062e06ba057c92d082605344bc80ae8397094c17c8236838b0614528812f14961904009803913f2087446b8b110ba231642e7813111b20d742e581c5000e002c75f89330a650716009876d1aea0614528812f149600e44fc821d11ae2c442e88c590b9e048c3f8813111c61e7c46f88a711b22e1c44b835d125a07140e582a90ee6083c10941cb841600e44fc821d11ae2c440c28013025e292c62c85cf0ba2024450683db0612124c1aa834d045a3d2a0e2c6410bde0d74781878903ee0be43b88691029a10345d641bd830a29440978a4b0c82004c01c89f9043a235c58885d118b2173c098880511be229c46c88af01221db452686a9184e0ad417641ad8426072c0058c00825f004c3b68d75025e0f6c0488a0d031b0c2466a8ab10c0217fc37f81131fa20d52097c18514a2004c01c89f9043a235c58885d111c61e7c470889116f6237c42d8091141a0d7449682a90b961dcc51e812f139606ec6a9840707820e6404081ad031a3f9466a41ad830a06b4517412f821a0c24682856b08da341c6de83551a1a04bc1a28151125506b608c8ccf01f607a20c6c18514a231342b58a1f0892142c2f584d90cae120201cc18514a200e44e5836915fe00e44e581bb030a29441b48013125a2c440c683e314a61cec46c88e111c62d04448879f0d8e049a0c6c0130072272c3b98a53037606145288369002624b439d89550f46238447183c711221e7c20382b3024f1354185403982320c4c009818514a2294c0c6873b11b22d0401c8535050500e652984df00721daa048c013030a2944093835706ce0da44f189cb035a06145288737030a29446168de1012106b60c28a51043227e43b688df114e35d408680ad1c5215ac5d0820b143e11245258657175106061f0828d07fe2d7c04e828b1c09049e0c28a5100261cec46b8b11197e238c3cf88e1112217441f0892d024e06ec61c840707620ecc1cc84d50101049e009876d030a294439d88d7162235d41f08cbf043227e44e58301021a02b4093836f0302292c11389371692038a0c0c36f0eda35d4056810d0d761864095849d03be0e1c5264127815a082c086818514a22e8452587fb1a0503761f085e4809f14741f4810d1195004e027818514a2004c4e58c6911b22d0452a8a5309be2d4c3558035141a251c52740a18e52183c093401394aa061452880130c820bba009ca5501ba028400940dd8d6a294a009ca55009e28bc06e818514a21cdc46c88e30f3e060400984950a4e1cb4412832313f224b40d684030f1210841c68a0d07e214720d6c3db0a39004e0c0804f030a2944517873711c61e7c46f88a711b22c7c06e832313f2295442282f3030a29446c5892d00260dbc52581ad147a02b428e820b07b60fa4727840308021e2427681b303720acc05b41ad8026292c0c28a511b1624b457581ad037a0f6c1a6820b1a4e393a0dec4010f123c24040811d1e8e0acc72741ad836606742014181831a294a06ec04f064600e452940a18bde0bba01cc119030a2944517892d031a0c6439d83c70792236458f86b5017a1f1401c853f1b1e151201cc9f9023206340c28a510d561cec46c80a113c60de41e3892d07921ad4034886b017a1f1404088e111222c7c5278425086a10bc50f8f4300a219d40d681810386001c06e848f0aea00e422f84aa83031ad411f8eff03022cc2050c3c7125a0f2435a806910d602f43d3818514a2063439d88e11122237c5a888d9163e225c32c804d03d60772026ce091e8601341ff8242809f0614528832313f2294c0c681c5009e278c73688d9112e028407881bd075a0ed45068303067a0cdc52581e704061a2403c8c18837b0c8c4fc80a101e206145288a53031a013c4f1865914aa2d1c2cf85830d5632242aa8a4f1d061b7c34d806d10d902860c28a5114a6063402789e31cda238c3cf88e116f619640e2832313f214d452a892d139606ec36380a1168a36e4476859f0b6616c42c18a4f05ae02f436f87c501c2012450f827f09361554047860319650286529818514a2063402789e3064614d449683c90ed239b4471879f03761b1c470889116f61aac8da85eb017a01a427787c510d60a9c289404f94a6063429a818514a20c8c4fc892d05fe292c32085ef0142236446f88e11682))) (q (ReplayFast.packedGroup 6 0x1814301815100e900ee001873714dd002605780c7019a002400987571ec201bc3778a5d00761bd41fa80b1000600247b080130eae0eb403786ef14ba29bc36f88770c8e1bd40c589410eca3d4c3918109022a2754523804711be238c453879f15d62e2c08e811b036a3c8a066c0030012004c3ab8f6100de1bbc52e8a6f0dbe21dc323803b0d760d5c07c820b019a3be2063c00900261d5c7b0806f0dde297401d86f507ea0e940d280b180061aec537834f06aa0d5c1cd40af80120c2401d409185961a62037c009015e00ea023c00300261d5c39d8a6e8087000c0a0401180061e140084009801a21fc004804302ae0a0430286990012003443f804302ae0c440aa814f008e18145448a9300fa005469a8d68808700240238bf680132cdc006887f0622024400483a5075217e413c859700e601bc02140738352167445980c880df003443f831100120ea413c85f90b2e3e0c2cf83a503c21c943a981bd1476071c39b88d9163e150406580c903520a5a004c0030122003443f80730ea6002463783d10982052c21584e720561e0483e85fd031d0026006887f0122358c006887f0d660034039875310fe024400483ad06221c9c121806f04f2032c34d80c9098e40a41234009801a01cc3a981bd228600340398753037a024443f858918de0f44260814b06ce10ac08584e7001241f2039c00d10fe01cc63784c10b3901ce048800d10fe0c4432a80b1018e0324295839507de01ca063c00d10fe0244058865500820054021826e81632b5456584c71f350246006887f06221674263868f0d260eac665831a80df00340de8a05038e3a7202bc36913ad011e006887f0b22011c0ab86030d2e003443f804702ae180c2c8815507aa003443f804702ae180c2c8814f0a02015a023c591001a2bec43f40438086003443f804702ae164456a4047969e0034123887e8087010c006898c80872cdc2648603001a21fc0a781550086000c535800d0992180c43f8a7314de1c5c39b88df114e011c02bc8f709d221e403e4047889211b44738a5c8013000c7b080091d8100f65a78dd50c06055a01bd01109d204940468c6f1ef1008600189d3140229bc1ad8d94802f0a540d7400380ae05f400b8003006e01bc52c8a35008e00848a780b08043072c001806f001a3eb456b846f08da045401e802101d611747dd40178396000c00b847b0122385c0be82eb146902460488375039618640774091802e11ec30c81cb006e000c0be80fb1469005e0018017007a02447d58822812300dc037803d000641cc00680130b4620ac6e281ca802f000c688803c8007000c102806f040e00dc00280b1007a005c0378207006e02444fa80851072399c72840918006011e01b821e8007000c0238091007a040c4b84091808e00dc0c3404780061dfc048856f19f2011a048c77f00063e9c66f86730122011e01b8da101e9000e01e8017006e01bc103873513ea011c26f8b5305ea004c477881b0b8a06f43bf819b138e0d6c00180fd018d000e01e80470e6a004c2e281bd00061dfc2b98cf90121066e01e8047002e066c2bb8d7e83371dfc01e801700de081c16e8bc081df066c11540ab801a004a02bc017007900de10780ab00ae011c00981dd006e00f400b8003146203bc67282c0806f077403782070156015c02380130eca00dc26f803d002e30ec4e38a35074223c44488cb68457011c13a41dd86e202ac02b8047006e01bc103803d09be005c1da8b5311e61e7c0018d1b18ea19c4554405780ae0cec055891480af00f400181dd0156015c3c183710396066c048405786e21dfc0558057045615bc0e5422b80de1d3433e820103fa08642a985511d0613a479642198652110a0e5c0030079015e01e8057020715bc001405780de086460e80f3001a01bc81a832707ae25e41508103011d00de037837d0396159c42a857d01e200dc02b825504330ce481a826a806f03c42be837d10aa159c037803709463b4419a8f790aad072e1be81cb1d1e05f441741cb8396003400980ab007a005c51885c1145a3e5c077867304c9072e05880ab127e072a0eec56f1719017e398805e833715bc258418780de243207ac00d030e03d42f08a4281eb1dfc07a803c830f00342e0801281f72b5c07d809102fa01bc10389e9115a28944ff82570fa2021401e417d8d5600f2077c0170ab201bc10389df008e286c18c864f16a623bc47987d310b21e7c70b89c706ca01247b3819b0545024601e801700ae01bc10380ef13be011c50d831916a623bc3e9881b120e27d40be83710122271c07d825681df03bc01e8915006903be01e806f22be03bc70d800d00261dfc5848b3d11de0ddc3e98ad701f60862077c06f040e03bc49d8b3c81df01bc103803d010a1f441bb82d9084a2b5c07d80ef13ca273412b8a2081df00f403782070d4a2c543b3890909c101d61888c7f01dd01be18481dd00de113410789791cba0b8a037c30904ea0fc40378375129209641a78075073e1b5403b817908f101d601e827507e20c240378375069e08dc001406f80ea01bc13a83f1061201e4125818704863bd45aa86d507560b241158ab1073d092e1f88309051e2b140bd86d506aa0b241158ab1050901d6037827507e201d41074243830e0f6203acaf30c0a0a0456c406f84ea0fc4184820f00ea358c14086f52052) (q (ReplayFast.packedGroup 6 0x3ac4f983571af20da44e0810d02960344325844908d226d41f491431eea32b44fe415d87b60d5c6bc8369138204340a580d10c961aec2b584490a02066458783e911ae1c8c59a9142829725947da41478b3a004a0a2c22102b6122c12f8f591a1d05062b584fb092211ca09fc10d06e60d42072c6470c39000e00180e4823f000c08f413d8006110209ac00303d104b60018244824b000c09641178006419a085c00318ad042600190308207000c37140fd80061a2a07dc003070103e600189ea81df000c49e40e7800629a2066c0030f0103060018a6e817f000c3c240b380062912057c0031401029e00189d2813f000c52d407380061a0201ec0030cfd00860018a76803b000c5378a370b5a00340de85c50026007435d86e1094205940aa83db0b3a165c45284c10d2625b47628798803b000c004800d14de28dc03581bd0b8a004c2e885cf0b5a24f400e88ef11d223cc43a8af50f3e008450a84a107c20ed401e809f027a2d3c2ce8b370b2e01cc260830512da070c03e815f014e04c415586d70566005452d840106ae04545cb40a796be09440a280b30a81027e0018a15071a0e3c39682fd05f60ae429f842f079901ce2ce8b370b2e1304182896d00fa039c089809e807b000c5378a15076a00340de83e10b8a004c0048a01000a42ec772813d13a6167459b81470c5a044c7148e74804301cc6b186b3007a00844b68243166e0c441d240218d6600f44b68243166e0c440104073860614dc467896d007a1674260816b18de008201ecc8f02ad00865a780f7166e01cc00a401d800600340de85c5002629bc51b85ad127a00245ef8b530ed628040e283c7060614dc467896d0d6a0c2c155803d002a05940aa80c100e5003600180af003a0084214876d0a8e003426f800900261c1405d80a7118102ee0158931124a24a43208cba814f35f42e085c3013228fc3208c2d168a331446c88e107920f1c21b8235112202560978cb6811b163c0cb80ba804302bc00e800d00260084301806b014e003425c80091696023465989fa811b00240068013185a32cc46c8b4117be3602010c0030042003400980af003a1bb400486df011a29bc52287991402143c2f785290ed623bc3f482f5156a0712046c00d002600740538021001a004c00e800911822d2c6c04021801a004c057801d0dda002436f8305004201ac04a80f1024a023432083ad03ce1cdc46c8897017e2d1446040bf8b3e15542128b04812b0034009801d015e1bb4382806b062614d404a80a78b46098a04ac009097217044948d8713921904616836903762d1446f88e1236a171c2e183c9078e229c5bd8891017a02042f587c5023a04bc070847f057900860018429001a004c01085c1022d01be22a80951e0d008600684b91f1e0c14004800d00262d141d680211ac6023c053833680433e3c39b88d9168201ba00ec947003a03bc0578705004100fe3c4803e810729742d19048804300340098683004203ec26f807906da020c46c87370e7630b432b8369017d020e26f80091682020c5a985ef0436282203cc0091282285c52e8a390c8217bc2918099198a1cdc7878a29085e10dc47082fd05f638a444881351126219c7a14021845a002400680130042250450b8a5d14060bd41d786410bde0d7474e873911b2238c5c38825108a161c3cf8f0317ea148c29881ef052a04d440388110f820adc10a81bb027d00860068013019a23642d18c691bc22d2c71789c0803b000c057800d00261c14537850f00f2251c07e801d01f2008207ec0791b8a007203cc003001a29bc28780ef015e004c3828947142a2d4c477887500f2289c67b8a3701f72604006836d060225e4089841901920d3c19981a702b901e60018a6f0a1e03e42b6898104fe01e47bb836d0602450410c833281f3000c23d8a1516a623c444888ef10ea23a452d85ef127a28dc2918e2913a6171c02d853f1e7e06ec21780d7019e3d0c2f585c310ce04bc08e813504ce0bec0f682110f7503d60018a6f142e36944f640ef8dbe1df407783e9000602bc36f846309fa13ec33f869b0e3a0a7424140ef8dbe1df4057856b06860d24399860503e502be36f8ab5061a1b7c2fe8699001a02bc4dc81db00f63c346c8863d0cd203bc035873711b203d4180888c81eb2e1c84980cd96820034066801281df3d6c3be40af80060c342fe800d178a26f479a8607083a18f40578a6f142a143c4f58b5311de206c4838943140102be0068013015e1cdc46c8b41128603368af8b08815f285c51489ed1bc223645c389071286280a04cc65710e500de01b8f2e812b0af436d406f96a63612035c0030851008600186df001a004c0048a6f0a1e2ad46e28a15146e0ed43b5852311de21d40ec853e803b1b7c001800d00261df455a83db0042285200dc3f10612003400d809500d60d5411182c904520e8c1d5884102f20072035c01b01320fc40068249059a2ad200dc309001a0fc4035806f07e22fec55a8309001a05dc00d81e303aa02bc08a80c7806a098a058c00320a502be00183b704f501be1cf806f02c501ae035830907e20d541108ab5006a01d60588a5c80d7000c18483f1069e0d5c1aa820b00ea2ad435d905319d205647c788df114e18740358a5c80eb0bc455a406f873e0a1403b86d4803740a41d1801b0755002600487ec808f) (ReplayFast.packedGroup 6 0x2c7c12f80250d6e00d409c827b044a02840cd8f8d02d645cc77e42258e76236458f813904f62d0439580d983363cdc0b540258e7623845bd88d9170e2c7c12f847b12820364012898d045a384419789d481b3250439d872d131a04e4708828313aa196406c419b80120a2c39d411180121cec46c8b41044a1adc58f872b0e5a0bdc17c8111033619048b7853e81b70bd483c40a18e5217d42f9805b01410096004873b11b22e1c57888df16a22c7c0b189ed213a24cc130831d116e31cc480890501b617cc6c582b1004a0a4c069428380121cb4395873b11b22e1c58f8897004e04441418a6484bf00241078a03123228142d6873b0ba200d435b88d911be235c5a088a716221dac2e783c90b960e4412f89f6852f0d6c053428f80121b5c60a41118012225c58f8b411266211435b8225022102ee2d280bb050909be004826e8517236449980090d6e1a8c35a8081047e3c3c17c819b0f661a42142c2850e6d065e3488299032d05d62ef8174850b0eec46c42839c8e0a0a0dbc1ed036e02b20aec15d0026055400a420d8a4635120fbc5a10d5e0efa050c0d30642182405041e58bde190439d88df114e236444b86b112660a14091820d026e07dc24c414b8f1204743e0873b11b22c7c0a5864103ca020454091b51b1d08a636e8228836330e48da81b0850f06e41d98402850b17bc320873b11b2173c4998f0f04a204c205bc5cf0ba202da0cac19503d6311a06cc8e116f623645c38b1f01b207cc1974283855a1aa458f85f1126608fc42282f90336150c18b903684ff149c29288df114e236444b808104d2213411f8adb032902de04380b7102600fa061c0ad021a030a12dc25b042220148d24135a2320c0409a873280531fcc72340278056009c0148d5f123109f611d85ea84f72d5c49442298452246a09ec6510d5e2c7c48785d10b9e24cc098820d04a2391a08dc19d02360afc09e427585ea0ebc7508bf482230be40cd81110c2d09ce3208a3e84e319a401842638c7a34dc010415b8bfa19bc110815b0911084e26d84dd18a107360e68212829b29f446c8b87023a053424982631e9109be44b8b1f108a044456d40a39fb22e840d480a284d71d7c21a8b67121e197429085df2246127a0d6c1ad184d04de17b813684cf00340584265844226f2131c3c306f5097e09c89fa827b0aec09e418d99aa18040c642598d8e02020c6ccd5031a17fc1f683ef02260962115c603080904fe0ec813f030708ac0aa86e080a30dcc0284179830605e40e4c5551d0604fa0c3c11f030e00820cbc1c9032d000646c88d711c2238c4128b1116f61e7c00084010806097c0dd89d684bf06440dd81b90302270a12ccfd70ad5095e2e08f9e84ab10642aa424581e209120efc3010ada25e40ef425392f2106419b424d86d2275c2e589c88497091c124c3672195091e1b389ee848b10fc22d415d83ba0572121c7310c0a180c2f6423583b21a72115c2291ac6055a114c1db05b5039e35580e6843f17f4378821e84471a5c76181d900f9087e0ee86968437006c50b40eb895a1404680400381d6000c8c1404980923d0a108c131108e1d6c2f88acd1802002c2088ba516e61914249417d9fb22e843348221012e045409d862b02fa044a0d9c5af062904d62ff8219022604d2070c5c5037902de0dc81b3016d022e067819a80eb01d403cd033017e0c1a03ac053041e0c04382800d006a006c0588a651282285c52e86410d521a9c03c8535050e01d46e286eb1d6e27543be8a2906d20f6c449873f08b2237c47088e3076606c44538b7b0f3e041c40784070f8e038402482e50d9e0abc77c4079815628e4006801b0e0a168403c407587d200543be811500e9014e04582d1011608443ba83e900a6031a10cc6010bfe0c041b791991f6a017a108c08b0fc506be0d789d48117083c04585fd061a0c041d3888c841f2f540068e14840f168404c42058bee3d1c81140338cce0c041028351069a050c2ff803311a508163008227091107e6006803483e7195c12641f18cd2088416141ed815a0b3c28e41e986da12120cac645032901663ab8058836b00240da408d8e5a0232048cd630121050e1a1814283cf16242de40138b2e004a0abc1570025078e2dc801283c316ec009414f829e004a0aac15500250776263801283b7132400941d98982004a0eac0091a81072e004876a838f00245ef41c3804e0d7a012c02503e106560058194836b2224060408d8e4e0232044c589011106be46680c0817702ec07741438692050a069c02701a506961b7849c833f00ac1b1419b80560cc20cbc02903f101ee03d829e8327421c0de418f861e067a0c5c60305bd061e337862082fb17fc7f341778cea09ca0a2c373028901fe140807e82d7071c0de41658e2e03020b1cc850181057e6b581bc829723940774145821a052a028c0510cde05120aec593002504fe2cc801281a30d740c98369138235e41ab810d1c5227cc0a580d10c9604fc105815f0d76058c4538623089205720afc13f13e6057c0b2877d140905966bc8369138227cc1ab810d0296034409f815f02c6229c7c0820b0c96309c0ae89fd136a32b20b1c8df0331057e6bc820b06ae0da44e0810d02960344325834702ba11240cc88df114e2e4a0aec10d0ad504fe1ab8d7906d2270408689f3027e0d4c0ae856b07b6)))) (q (q (ReplayFast.packedGroup 6 0x2bc04281c5001202c202ec0b10272008e36e85fd00461a5c02e8aad04e10216060808507c220e473280fc8013171404881830026051c0f081db03ba01f418881171d9100060048000820700240e1410180123b3a07dc009042d031600480c481eb002462c40e580122d1206fc009121d037600485fa81b700245a340d9801230ea06ac0091c4902e60048e44813b0024169409b80123a5a03cc0091f1901ce0048ca480cb00244aa406380120a32025c0091dfd01160048b66805300243f3401780122de2008c0090ee5001e35b81be800b00140038073000e01e4003800d0e0a17bc320820f0156001439c88d911be238c44b8b87114e1e7c3ee803514ca012c354872d002e0f0c0dc8205063a10240fa81ef00220b9200bc0ab0c821ce42f7800d0096236453286a9170e086c5fa81ef002d001e00280071bfa001400380210e72236444b87dd11c61e7c46b8b1111be229c70a907d003217bc358828f0ba2047409187f1005240b453580e506f626340a683c31b8a07346dc88c880532d0435b81d50721001e002800713f62cbc52e8b41010a071c507859f0b4602e401a4007800a0064320873911b2225c5a087dd000e29cc5028085038e413450c859f0b4602e2003c0090c821ce446b8b1111be229c0038a030d6e174420d822e800f1c140148045000e2632022c6410e72235c58888df114e0a3c2f786b10ba20474406813110c6048c471879f11b22e1c44b806300ca0f0c0dc821503ea1a2418e86b9026e10345d240078c821ce446b8b1111be229c14785ef0d62174409887c311c61e7c46c8b870a6a001c781809b05f2377436340078c821ce446b8b1111be229c14785ef0d62174409887c311b22e1c29a809d236a011400380df046501164ea86410e72235c58888df114e0a3c2f786b102621f0c09188e111b214d4022872d1b3e0984734810e808b002404e884505f204dc0cf8bc709a6112420a40298e0a011400486410e7223645c383cb168e00fc0fa8028808b190439c86b711ae2c4446f88a716e208bc1f2804481a707740a340b982ba060c32a40a18012297435881230fe201844328a65214e17140d6409183c604fa039ca5d135a07e452e4055845a00fe00486410e72235c58888df114e0a3c35a86b711c61e7c02a819107ca3894082803e80ab002432085ef0d620a3c11780870792204c0b68b46804f00241dc8081079212ba008c2951021001601386ab004e29f446f8b510e0a001402a80108097012c5324055a0660c342fe86ef058a099402a8e9080231c1410789ed213a1a8453285fd0dde03d411e820b137a18d4039846507e60042013c005004e0244050812d015600d437782630ad102860fc80048123009c002820f0e7223640428035001a17f43778a130d32024400883951589009e002820f14d6003407480268097235c475821a804f29ac00680270c26040410d402794d6003410d873911ae29ac0068a65015623ac2948055148d00160028fe9000a1aac013403983f61a5a013c009000a009c53e88d911ae2e1c4128b1119361a0c2e7890f0ba2021c4058c650012285c8808274800b012c0028a6d014229ca002c0090032012c013800514d60f1401c812d168e167c06e8a13006a008c0ae4039989a410a017c21f07090016002802f000a012c01380cd131a08b401c8669044202e431481f10e360ba400a40b98612055408a83ef034206aa033cc4d131900e60048941142e440417a83af02d232fc5b380b9096e0cfc20182b307322034172806300ce0a4457b8180800b009c002811f14d624e44f4873903ea236446f88d70d6e1ad45a08b511622381c1854005819a0014018c0350bfa1b7434c86970266199c5568c1700610016025898d02c61ce4471879f11be2d440028a170032009c01c8c4d01aa299418480d281ab17f436e8023044607840ae40d38e72235c58885d11b8a0024514909d13da250407d89d5035e048406a820b0346242a050c2290069012e02585c514e600bc536404b804e171453989ef1cda23645a085a3038d00e64f6816305121aa43c48685041229941ed820b02ce17f436e878d1a72040a014c17102e60c92013ca030d5627fc501802f1c36280c632803480330064084802714720064688402781a200a400c8e15004e1cec32888d91a522d040e3402981a2002400c81650076235c58888d914d6250470a8029015604f483e4029801224cc29181f680330064012c01d0161006601489f51472009450d8de111b22d040ea86b716e224947fd800d14761ad404e85d100320112014c0d1004a00e439d88d9168200a42d681c68053002439d88df10b623645c38b1f128228a42a58657005224cc02581f31b1609bc39585f3030a034a013c73b11b22c7c5c386b70142225c013819a81431cac05040398012083c5018919140a27cc2d6873b0cae10d404c88d911be235c2e880350d6e1ad45a387290a4e149458f88a71622311c2a285cf02de0e4413489fb0c5a2762012c0d1004a28e44fa89250e763fec46c8b71001a2d0451d86b70d6a00e402240258012097c39d88d9004a02ac0068523006a03a4422801b01b5009639d88d9170e2d0458f825f004a05ac35b8111006a2bc405080d882d7002439d88d7162223645c38b1f128229cc52e8c590ba200a40f2402580121cec46c8b871682) (q (ReplayFast.packedGroup 6 0x4e00980d88047008c06940138176004c08c8001018e042c06885a30172034c51d40d1800a042c19683ad0b46039205cc523017102ee002801301da046400080c71c52205405d85c501a1004e00980d9800a03645148de111be229c32b8001018e04364c680c314b90366714898c818f00141bc86691aaa2e8410c814280e300140c180c68027001403880010026042c39b88d911be2c7c45380d90e5e1a54061817e81b3036401a410b800a0de400083030c7a02a46aa82210432320a06cc62d01520062031c00503fa063a00cc0010306195400c806281a702a47c8873680270014078832d08ee31bc0f18555002610f40ab40c7850217e4302823518dd01c633a8177019a01c401a40938c8245ba038c0050002060c0388b6307de022600a86e1029101c6002800118de00040c181d9028d018e002800103062d8c1f7804f81a6005200cc0050e6e23645a08001075a31bc07284bd0b3e04fa000c00100c60064055804f025a0222027c0050002018c00c80ab030e0222000c04f00020da44ea404f809e01c408f8001003e00640558089997a0362038c00100e2013e00c80ab009e031c085809311b22c7c5a080d90111042e002804f060221b41968037206a3de40858e3d02a5031e027801901560034063810d01521cdc46c8b1f006a0222086c2410009031e0028019001a0c0401b80c6809f001400c80ab009e061c39b88d91682036409e404f8032013c08940e38c8228c205cccc500560a12038c019001a01c2051c523040d018e0fc801980020064031801f06ce0582031c00100c6006404bc3691191018e0028019017208640a2805104423f645d0812d07b6025c09d863b2152038c39b88d911ae2c7c58880630146285c51c8a29148e29cc1358a6a8147028c01a40e3800a21b41968f79200102e600c8021209641f439b83e111be235c4538b110172001400c80c31bf90066071800106ae00641258005060219a408a82211fb22e8404b8c830352267410c8ed481c70014180801900020d5c033919f1b7a025c0868b4901c5019e0be8004808b0d9c4ef401f86ce27b200cc0010032091c00f82490001007e0028001233e069428e801f012e261200cc019131a001400c800106d2275452e8e2903da02b428e8a2904160fec325819919d6237c22488a7175100660338111000a00640008045015203b4041c3690c822732022c0050e6e236446f88d71682229c58880451fba0cb2033c0190266000404180a91c52019a041c73711b2237c46b88971682229c58887dd010604947f64133800a00641808001006e019e1b482d48033019c00c811182220344320904682231cdc46c8b410e163fb439b88d916822c7c03181368033019c000811106d227344e189c7076a190400c404580020da4099804513ad04460028e2903da147408683fb0ad6069c4da814680cf0004088824d000a03b4196886d206a3de4100817900f900de01b800480a727bc1b589d6808b17445a08bbd139a24442e782c6800301140298000808b056c50b8a7300ce28a432b873911ae2c44471879f22020004539804512821744143814b14ca1aa4353816680cf0014033815b000204d44c6406782b6019c00041698da600420b3c08103ae059a0adc15b0069059e152801082b7052c000415399660012051c0a3000900c6066803081c7001428e80ad044e264407190e2829b00141b6815a829707440024053815e014a08ac00504420db40194001822a000405588c100eb02bc03a413d8156013c46040d98b46036208ac115000202ac010904b0e7223645a0886e822b00040578075022502260448a2882270034063404f809e0012082c285138d01962e28a7280c709ec4924001800226340318a190002297c320873911b22d041da8a49128a2ef4003806507ba054a031c1051262283c8a483b50e763c8c46b88e3022a001c588879f00c61002082c6410e72235c58888df114e236444b86b70fba0414089411587c20352089c6410e72235c58888df114e236444b86b70fba000450585df045e0f242d980da800302bc000811314ba285c5398a390c821cdc46b88e316221e7c1f385d10b9e4404143814a8227000408a8f8f02b2236444b8b410fba1c2c08988d9168204de35a86b711ae2c4446f88a718060c2a08ac001045a1cec46c8b410e1619045a086ab0e16225c3ee803f022728642288c7c81a3190452f40018002250452e8a1714e617bc320873911be235c47188a716221e7c358828f0ba204c4068811703622752068ca730e72174446f88a711b222bc116810f0141000608881591f1e236446f88d7114e2c4409983b5022a00140888f8f02b2236446f88a711ae2c4408b813318fa137401a859f076a0c04068803d00020f6c1f08e5d12f241f4089825509ca3d32099c8970fba2d045078a19024b0a3c090c6b50d6e0c2a08bc005036e21b208ac5a301b5044601a810f800a0db418089790e66397420c8243022607a42c280c881a300141da856d01b6167c2a886870876106401a40af86260012042c0bf010900662d680e4800b0014068806a800b034405780050032371414b40d181a20012082cb41177a174411740ff87de03fa07ec1e100f9039e0f081e300f900260a880c8800b0014060800901cd021665483f3024900260028267000a042400c8005037a) (ReplayFast.packedGroup 6 0x2e0008013003d001e03b8cd5023219e42ff8157005d000e0018075005a07e4001c035000a000c005873711b2235c47088e3112e2d0458888910f3e1f748cf8005119241f40dd86c7024e03d406f8a5880071a0c00180270032001c00a85d51459001e002800b147627bc4a28a5f13ae014c52485a521221e7473685ef086e10bc06b80cf11be09a45a888a7094e175c2e98007026100660058005233e056446c88970fba237c4538b5116822c7c0018027003228ec4f78a5f13ae2924228903f0f3a01cc2f785c90b9a46d403c842f016a0972013c0030d06002c002919f02b2236446f88d7112e229c58887dd0052009c06d829b002a00cc51d4027804e1922014c00b000a467c0ac88d9112e1f744708891168215640018705003228ec4f78a5f13ae114435b85ef037646d4039827f0bd60264277812e80330064001c0010006002c12b801f80ee02440c180bb222201b408840038016033400080771cba08dc4bc80030192054408986e1007a050438c400f80ee02440c180bb01ee44440ae827901f9002e01a800b01561a0c00780158a46169400083830e6e039466288d907920f1c0158b1f10863cfc26d8069020e21943f0809b081e04a2007c01f00160034688400b806a007c002801500163e6404b8d170b5a345c39b88d916822c7c08088970fba235c58888df114e039411c82130536177c2ee800f02ea01ec3648d568017007c00a873711b2225c3ee8683045a1c140148045000a1cdc46c88970fba237c453884316822c7c0008383041a169479f8f410086041403983c70a7e033c26d810300d2041c00580dd009621943f084f3009d0116116801f000a005439b88d9112e1f74382802911c2224446f88a7163e00642a38a5f13ae292402b8451207e2cc42db86b700b6026404585f515d6025200ac005008a025c39c88d9112e1f7446b8b1111be229c5a08b1f1192007c68b800100ee013407f8cd9002a13b402885a50a463d046d885b7053608e426d85db010201ec06f811c80a3013466c807701fe0054031803f02ba053c0ab8d2f031500a60028029138d01160228705003e08b4002800100ee013439b88d9112e2c7c5a087dd020a00a479f8f4101960eb40524029947600a4518404f896a0232022c001030600fe03b804d01fe1954027401f8d5600d400f80ab001a01d42b44037801a0212014c369007d007e00f8035000a00a401183690b822722014c01f006e00a4021ca3f0baa297a014c01f0e72237c45388d7006e236444b87dd168200d400086830a6a08b41c18055149214a435b86b50bde01642e985d7005222fc08d806f01aa001c05e80af0262212c21c8453057900de01a8023800201dc026806319aa08dc301810d069e03cc10e401f806a08b4002801314b208e404b8939007d004e000800500ee034c0488183017601f41d280b903c20622002c013000a059401b801f000a0004009804314e628e401188b480770f6c0634023802638a405186f2803f008c002801f0e72237c45380ab0089008e00280ab14e6004c01b8a3914d625041168023148e43bc01d88df11ae229c58885dd0bbe037c091811d0fe20dec891854b0c160144014855f14ba073477c40238156008c0028013000201dc0c68dbd14ba0f6c0da40378002001400980ed01e201c405f804314e600dc76d80ad116900de002800100ee00dc4c640bf800203c405d80050156078c085898c8087006c1f880d90dea010a03dc2c714b100be03d80e7039100160028013000202fc5fd8120800b00040028125002600bc819412587de0362002c013017e00045fd801320fa00142e58f988243171483e40058026008439b88df114e00144d640138002004c061c00d003500160618004815f02bc0cb41198a0a0012089c1df000904461298004821b090c002410b9e5e0012079c419000903c61968004811f023c00240ed90da001206cc277000901ee03d800481a746f400240d1a2820012063cfd9000902b60568004817731bc00240b981e60012052c333000901de181800480e30f3c002405f87a20012026c36d0009008e1b780048027004c01189ed02c6007c73688df114e01160008045031a2632022c10d000900ce51885db0149009e7c785a50b4e24944ef804514621adc06280268047004c08c8001019a00cc173804d00be168c05c8035004628ea02fc0130066001407882e700020c0c1b7886d065a24dc03683ad01ca167c01a85551d06115a026c705002600cc173805f0e6e236444b8b1f1682237c5a888e1112201c408c89ef048e0132038c2e701a1017e009800501e20004181836f126e01c401a403380261c1408c80010066057c4f78193048e236446f88e1112e2c7c5a08b511122013405d807704ad013635a894508a228ec35b80db00e6001c04087a510d2013430a81eb047e3312019c0130066017a052c3c9045d01de00280f1089e404421f803518de079c555807702f617e41014033800a000401980c70cce086405240c78b4604647c780b9018d00ce002836f00020c0c078886d065a24dc1d68c6f03a60914019859f1f1e039202fc013000a00041b780d30c7a3e3c02f80a5814a0fbc13b40d3800202ec068c0190069031e39b88d9112e1f745a089df1462031409040bb800a03c42bd8c890aa607840f1843b00fa2aac0ff815700f5))) (q (ReplayFast.packedGroup 5 0xc0e28007037a0f841da809f003a002407c86b7018a002c053823103760d9441c80fb16821374185400b8002045c03540098002043c0354007800202c2002c00101dd000e0608001800600140b28001000a000c0b18657022a28a2002c0050006047c0fc8035000a000c0af82e7023e000409c86592195001601a8005000604b40a68000800b00d431680018006008400481f9000a002439d88d9163e000c00380e3012600d400082730c223142000c0031f1e02a401080cd000618f40008077009a03fc66c80888013000c3208a5c800f000c01081f9000e00d2002c003000a020a003c0030042002c7c780a9004609cc294800101a618f403b804d00c6033400380d1014a02e4047807d087608ac25f851909d61c842a4824f01d5001e001863d000a000403b80bb00be10fc28c81c10e321b841f78047000e023c0208008800f000405d83ad097e108c275869d0892167c1ce88810395000e0039033000600dc00040078002030c001c003001a2684382800314e6001c51c800513aa31a446b8b11001a299400b86a711c61e7c470889116f60da44a08893002617442e786a9002200544f6401787c605a200ac11d0262219c040823b009238ca008c00513aa0da45398941045a00ec00886d3016d004e001800d14ca03a400289d5000e28e463488d90d5229cc2e788d7162217442e288df114e22bc000838314ba429c14785cb010e018405082111016214c0ca826c801b000c5398007147200144ea8c6911ae2c440068a6b01be0004471879f11c2224446f88a711b22c7c1b4894100ee224c2e285d10b9e04740308853002617f400a83db007627b46dc83ad074a0e8c0aa807f0071005606f85cf0ba204c4008840705c21c1c13e401394d629cc4a08a5d11ce0dec2d781b31972156a006c70500021a0c001800513aa31a4471879f11ae2c441b48a73112617142e88183001a297400983db156602ec0ec9112802700445c8809c801b000c5398007147200144ea8c6911ae2c4444985cf0ba21714471879f11be229c46c8b1f06d2250400085ef051e263408e806102621564429803f13da065412881b31b160962003c0072066004c0018007001a000401b80072065003652e8a6b000a27541b48a7d11be229c0008a73002e2d941ed820b1342263403b823706a9001e000800d0036000c03280150006001c055898c802b003400080150036000c03240158006297400680e914ca00144ea8001070602ac53990a706d21ce472788d911be235c45788a716220a3c0e786b10256067412d400d8016000c00680648007000c01a400780023134003401398ca0002001c14b0005) (q (ReplayFast.packedGroup 1 0x99c000806b0002000c066805d0009000e0018005006200040de80050b96019c05940058002099c00080e1000200940008005001e02c2002c001000a) (ReplayFast.packedGroup 0 0x6000408440038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h91 h105 h114 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3515,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z4060,Z882,Z882⟩,(R (R u32 Z1609 32) u64 64),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z286 7),Z3719,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1048,(R Z1820 u44 44),(R Z2699 u114 114)⟩,⟨⟨(R Z495 u27 27),Z3895,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z2003 71),Z2857⟩,⟨⟨(R u70 Z674 70),(R Z3976 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1427 u96 96),(R Z2271 u112 112),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3570,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z933 91),Z4107,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1685 65),(R Z2618 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3784,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1091 70),Z1839,(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R Z551 u44 44),Z3915,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1293 u58 58),(R u57 Z2067 57),(R Z2911 u118 118)⟩,⟨⟨(R u71 Z717 71),Z3996,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R u48 Z2330 48),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3619,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4127,Z976,Z976⟩,Z1741,(R u50 Z2649 50)⟩,⟨⟨(R u65 Z399 65),Z3825,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),Z1886,Z2811⟩,⟨⟨Z599,(R Z3935 u126 126),Z599,Z599⟩,(R u91 Z1353 91),(R (R Z2140 u44 44) u58 58),Z3095⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4016,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1492 32),(R u48 (R u47 Z2383 47) 48),Z3412⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3661,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1002,Z4158,Z1002,Z1002⟩,Z1775,Z2666⟩,⟨⟨Z446,Z3863,Z446,Z446⟩,(R u32 Z1178 32),(R u70 Z1938 70),Z2835⟩,⟨⟨(R u6 Z635 6),Z3956,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,Z2205,(R u57 Z3122 57)⟩,⟨⟨(R u65 Z835 65),Z4038,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1538 32),(R u47 Z2408 47),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z897 u114 114),Z4079,(R Z897 u114 114),(R Z897 u114 114)⟩,(R (R u32 Z1613 32) u64 64),(R u50 Z2545 50)⟩,⟨⟨(R u71 Z301 71),Z3756,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1057,(R Z1825 u44 44),(R u54 Z2710 54)⟩,⟨⟨(R u91 Z506 91),Z3899,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u48 Z2019 48),(R Z2884 u64 64)⟩,⟨⟨Z682,Z3980,Z682,Z682⟩,Z1438,Z2276,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3595,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z942 91),(R Z4111 u126 126),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u50 Z1696 50),Z2624⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3791,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1105 u118 118),Z1848,(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨Z557,Z3919,Z557,Z557⟩,Z1303,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z729 71),Z4004,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),Z2339,Z3372⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z981,Z4131,Z981,Z981⟩,Z1746,Z2653⟩,⟨⟨(R Z417 u105 105),Z3833,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1148 71),Z1895,Z2815⟩,⟨⟨Z610,Z3940,Z610,Z610⟩,(R u91 Z1360 91),Z2156,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z800 1),Z4022,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1497 32),(R u48 (R u47 Z2387 47) 48),Z3424⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3690,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4162,Z1019,Z1019⟩,Z1783,Z2680⟩,⟨⟨Z454,Z3873,Z454,Z454⟩,Z1196,(R u70 Z1949 70),Z2839⟩,⟨⟨(R u6 Z644 6),Z3960,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1394 32),(R (R Z2221 u111 111) u123 123),(R u54 Z3178 54)⟩,⟨⟨Z847,Z4044,Z847,Z847⟩,Z1550,(R u48 Z2450 48),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4085,Z911,Z911⟩,(R u1 Z1653 1),(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨(R u71 Z309 71),Z3762,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1069 6),Z1830,Z2739⟩,⟨⟨Z513,Z3903,Z513,Z513⟩,(R u121 Z1261 121),(R u48 Z2028 48),Z2893⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3984,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1453,Z2311,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3610,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z953,Z4117,Z953,Z953⟩,Z1704,Z2639⟩,⟨⟨(R u1 Z370 1),Z3810,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),Z1852,(R u54 Z2767 54)⟩,⟨⟨Z574,Z3927,Z574,Z574⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u121 Z2943 121)⟩,⟨⟨(R u48 Z746 48),Z4008,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1483 32),(R u48 Z2343 48),Z3378⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨Z990,Z4137,Z990,Z990⟩,Z1752,(R u50 Z2658 50)⟩,⟨⟨Z428,Z3840,Z428,Z428⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2820⟩,⟨⟨Z618,Z3944,Z618,Z618⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2166 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨⟨Z814,Z4028,Z814,Z814⟩,Z1513,(R u48 (R u47 Z2392 47) 48),Z3433⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3707,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1028 u5 5),Z4166,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1794,Z2690⟩,⟨⟨Z463,Z3878,Z463,Z463⟩,(R Z1214 u96 96),(R u47 (R u7 Z1973 7) 47),Z2844⟩,⟨⟨(R u6 Z651 6),Z3968,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1405 91),Z2253,(R u47 Z3231 47)⟩,⟨⟨Z856,Z4049,Z856,Z856⟩,(R u91 Z1573 91),(R u57 (R u50 Z2493 50) 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z926 91),Z4089,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1673 65),Z2594⟩,⟨⟨(R u71 Z313 71),Z3778,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u54 (R u6 Z1076 6) 54),Z1835,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,Z1283,Z2049,(R Z2906 u118 118)⟩,⟨⟨(R u7 Z703 7),Z3992,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1459,(R (R Z2326 u111 111) u125 125),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z4121 u126 126),Z970,Z970⟩,Z1715,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3818,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),Z1880,(R u54 Z2777 54)⟩,⟨⟨Z578,Z3931,Z578,Z578⟩,(R Z1321 u122 122),Z2124,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4012 u126 126),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1487,Z2360,Z3385⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3654,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4154,Z998,Z998⟩,Z1768,(R u50 Z2662 50)⟩,⟨⟨Z437,Z3859,Z437,Z437⟩,(R u32 Z1168 32),(R u6 Z1923 6),Z2829⟩,⟨⟨(R Z627 u69 69),Z3948,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1386 32),Z2170,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z828 65),Z4032,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1533 u96 96) u126 126),(R u47 Z2396 47),Z3439⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1039,Z1798,(R Z2694 u114 114)⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2849⟩,⟨⟨(R u70 Z667 70),Z3972,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2263,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z866,Z4054,Z866,Z866⟩,(R u91 Z1579 91),(R u57 Z2502 57),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z894 u114 114),(R Z4061 u126 126),(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R u32 Z1610 32) u64 64),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z287 7),Z3721,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),(R Z1821 u44 44),Z2700⟩,⟨⟨(R Z500 u27 27),Z3896,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 Z1249 121),(R Z2005 u111 111),Z2858⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R Z2272 u112 112),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R u91 Z935 91),Z4108,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1687 u105 105),(R Z2619 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3786,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),Z1841,(R u54 Z2755 54)⟩,⟨⟨(R Z552 u44 44),Z3916,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1294 u58 58),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z720 71),Z3997,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R u48 Z2332 48),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z4128,Z977,Z977⟩,(R Z1742 u114 114),(R u50 Z2650 50)⟩,⟨⟨(R u65 Z405 65),Z3828,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),Z1889,Z2812⟩,⟨⟨(R Z601 u5 5),(R Z3936 u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1354 91),(R (R Z2141 u44 44) u58 58),Z3096⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,(R u32 Z1493 32),(R u48 (R u47 Z2384 47) 48),Z3413⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4159,Z1003,Z1003⟩,Z1777,Z2667⟩,⟨⟨Z450,Z3864,Z450,Z450⟩,(R u32 Z1181 32),(R u70 Z1940 70),Z2836⟩,⟨⟨(R u6 Z638 6),Z3957,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R (R (R Z2217 u105 105) u111 111) u123 123),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z837 65),Z4039,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1543 32),(R u48 (R u47 Z2437 47) 48),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4080,Z898,Z898⟩,Z1640,(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u71 Z302 71),Z3757,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1060 6),Z1826,Z2713⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,(R u121 (R u91 Z1257 91) 121),(R u48 Z2022 48),Z2890⟩,⟨⟨Z686,Z3981,Z686,Z686⟩,Z1450,(R u47 Z2277 47),Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3596,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4112,Z947,Z947⟩,Z1698,Z2632⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3792,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,Z1849,(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨Z560,Z3920,Z560,Z560⟩,Z1307,(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨(R Z735 u111 111),Z4005,(R Z735 u111 111),(R Z735 u111 111)⟩,(R Z1480 u125 125),(R u48 Z2340 48),Z3373⟩⟩,⟨⟨⟨Z162,Z3635,Z162,Z162⟩,⟨Z985,Z4134,Z985,Z985⟩,Z1748,Z2655⟩,⟨⟨Z421,Z3835,Z421,Z421⟩,(R u71 Z1150 71),(R Z1900 u69 69),Z2817⟩,⟨⟨Z612,Z3941,Z612,Z612⟩,(R u91 Z1365 91),Z2161,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4023,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R u48 (R u47 Z2388 47) 48),Z3425⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3696,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,(R Z4163 u126 126),Z1022,Z1022⟩,Z1784,Z2681⟩,⟨⟨Z457,Z3874,Z457,Z457⟩,Z1202,(R Z1952 u118 118),Z2840⟩,⟨⟨(R u6 Z647 6),Z3961,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u50 Z849 50),Z4045,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1560 u27 27),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z919 u27 27),Z4086,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1655 1),(R u54 (R u50 Z2554 50) 54)⟩,⟨⟨(R u71 Z310 71),Z3763,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1071 6),Z1831,Z2742⟩,⟨⟨(R u91 Z516 91),Z3904,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1269,Z2034,Z2894⟩,⟨⟨(R u7 Z697 7),Z3987,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1454,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3611,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z957,Z4118,Z957,Z957⟩,(R u50 Z1705 50),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3811,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R u54 Z2768 54)⟩,⟨⟨Z575,Z3928,Z575,Z575⟩,(R Z1318 u122 122),Z2086,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4009,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1484 32),(R u48 Z2345 48),Z3380⟩⟩,⟨⟨⟨Z188,Z3651,Z188,Z188⟩,⟨Z992,(R Z4138 u126 126),Z992,Z992⟩,Z1754,(R u50 Z2659 50)⟩,⟨⟨Z431,Z3841,Z431,Z431⟩,(R u71 Z1156 71),(R u54 (R u6 Z1915 6) 54),Z2821⟩,⟨⟨Z619,Z3945,Z619,Z619⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2167 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z821 65),Z4029,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1529 u96 96) u126 126),(R u47 Z2393 47),Z3434⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3708,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,(R Z4167 u126 126),Z1034,Z1034⟩,Z1795,Z2691⟩,⟨⟨Z466,Z3879,Z466,Z466⟩,Z1216,(R u47 (R u7 Z1976 7) 47),Z2845⟩,⟨⟨(R u6 Z653 6),Z3969,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1409 91),Z2257,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u50 Z858 50),Z4051,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1575,(R u57 (R u50 Z2496 50) 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z4102,Z928,Z928⟩,(R u65 Z1676 65),(R Z2615 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3780,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u54 (R u6 Z1077 6) 54),Z1836,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z533,Z3908,Z533,Z533⟩,Z1286,(R Z2059 u112 112),(R Z2907 u118 118)⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3993,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1460,(R (R Z2327 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z4122,Z972,Z972⟩,Z1721,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z385 1),Z3821,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1127 7),Z1881,Z2806⟩,⟨⟨Z579,Z3932,Z579,Z579⟩,(R u91 Z1349 91),Z2126,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4013,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1488,Z2362,Z3386⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3656,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z4155,Z999,Z999⟩,Z1769,(R u50 Z2663 50)⟩,⟨⟨Z440,Z3860,Z440,Z440⟩,Z1170,(R u54 (R u6 Z1924 6) 54),Z2830⟩,⟨⟨(R Z628 u69 69),Z3951,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1387 32),(R u47 Z2181 47),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,(R u47 Z2398 47),Z3441⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,Z1799,(R Z2695 u114 114)⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2850⟩,⟨⟨(R u70 Z668 70),Z3973,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2264,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z872,Z4057,Z872,Z872⟩,(R Z1584 u96 96),(R u57 Z2503 57),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3519,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z895 u114 114),Z4062,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R u32 Z1611 32) u64 64),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z295 7),Z3735,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1053 u69 69),(R Z1823 u44 44),(R u54 Z2703 54)⟩,⟨⟨(R u91 Z503 91),Z3897,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 Z1251 121),Z2011,Z2859⟩,⟨⟨(R u70 Z677 70),Z3978,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,(R Z2274 u112 112),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3591,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z4109,Z937,Z937⟩,Z1693,(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3787,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),Z1846,(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨(R Z553 u44 44),Z3917,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1295 u58 58),(R u57 Z2072 57),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z723 71),Z3998,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2335,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3621,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4129,Z978,Z978⟩,(R Z1744 u114 114),(R u50 Z2651 50)⟩,⟨⟨(R u65 Z408 65),Z3829,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),Z1890,Z2813⟩,⟨⟨(R Z602 u5 5),Z3937,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1356 91),(R (R Z2143 u44 44) u58 58),Z3097⟩,⟨⟨(R u1 Z795 1),Z4020,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1494 32),(R u48 (R u47 Z2385 47) 48),Z3415⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3670,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,(R Z4160 u126 126),Z1004,Z1004⟩,Z1778,Z2678⟩,⟨⟨Z451,Z3866,Z451,Z451⟩,Z1186,(R u70 Z1944 70),Z2837⟩,⟨⟨(R u6 Z641 6),Z3958,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1392 32),(R (R (R Z2219 u105 105) u111 111) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z840,Z4042,Z840,Z840⟩,(R u32 Z1544 32),(R u48 (R u47 Z2439 47) 48),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z4081,Z902,Z902⟩,(R u1 Z1644 1),(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u71 Z303 71),Z3759,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1063 6),Z1828,Z2726⟩,⟨⟨(R u91 Z510 91),Z3901,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 (R u91 Z1258 91) 121),Z2023,Z2891⟩,⟨⟨(R u7 Z688 7),Z3982,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1451,Z2283,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3598,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4113,Z951,Z951⟩,(R u50 Z1699 50),Z2633⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3801,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1113 7),Z1850,(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨Z563,Z3921,Z563,Z563⟩,Z1312,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z739,Z4006,Z739,Z739⟩,Z1481,(R u48 Z2341 48),Z3375⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,⟨Z986,Z4135,Z986,Z986⟩,Z1749,Z2656⟩,⟨⟨Z424,Z3837,Z424,Z424⟩,(R u71 Z1152 71),(R Z1901 u69 69),Z2818⟩,⟨⟨Z613,Z3942,Z613,Z613⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2164 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z4026,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1506,(R u48 (R u47 Z2389 47) 48),Z3427⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3699,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4164,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1786,Z2682⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,(R Z1210 u96 96),Z1958,Z2841⟩,⟨⟨(R u6 Z648 6),Z3962,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1403 91),Z2251,Z3211⟩,⟨⟨(R u50 Z852 50),(R Z4046 u126 126),(R u50 Z852 50),(R u50 Z852 50)⟩,(R u91 Z1571 91),Z2488,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z923 u27 27),Z4087,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1661,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u71 Z311 71),Z3775,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u54 (R u6 Z1073 6) 54),Z1832,Z2745⟩,⟨⟨(R u91 Z519 91),Z3905,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1275,Z2040,Z2902⟩,⟨⟨(R u7 Z700 7),Z3988,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R (R Z2324 u105 105) u111 111),Z3328⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z962,Z4119,Z962,Z962⟩,(R u50 Z1707 50),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3813,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨Z576,Z3929,Z576,Z576⟩,(R Z1319 u122 122),Z2117,Z3052⟩,⟨⟨(R u32 Z751 32),Z4010,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1485 32),Z2346,Z3382⟩⟩,⟨⟨⟨Z189,Z3652,Z189,Z189⟩,⟨Z993,Z4139,Z993,Z993⟩,Z1760,(R u50 Z2660 50)⟩,⟨⟨Z433,Z3854,Z433,Z433⟩,Z1158,(R u6 Z1920 6),Z2823⟩,⟨⟨Z622,Z3946,Z622,Z622⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2168 u105 105) u122 122),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z824 65),(R Z4030 u126 126),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1530 u96 96) u126 126),(R u47 Z2394 47),Z3436⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3710,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1035,Z1796,Z2692⟩,⟨⟨Z468,Z3880,Z468,Z468⟩,(R u57 Z1223 57),(R u7 Z1977 7),Z2846⟩,⟨⟨Z656,Z3970,Z656,Z656⟩,(R u91 Z1410 91),Z2258,Z3246⟩,⟨⟨(R u50 Z860 50),Z4052,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1576,(R u57 (R u50 Z2497 50) 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z929 91),Z4103,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1679 65),(R Z2616 u59 59)⟩,⟨⟨Z315,Z3782,Z315,Z315⟩,(R u70 Z1086 70),Z1837,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z548,Z3911,Z548,Z548⟩,(R Z1291 u58 58),(R Z2061 u112 112),(R Z2908 u118 118)⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3994,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1462,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3617,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4123,Z973,Z973⟩,Z1724,Z2647⟩,⟨⟨(R u1 Z386 1),Z3823,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),Z1883,Z2807⟩,⟨⟨Z580,Z3933,Z580,Z580⟩,(R u91 Z1350 91),Z2135,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4014,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1490,(R (R Z2379 u112 112) u126 126),Z3388⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3658,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,(R Z4156 u126 126),Z1000,Z1000⟩,Z1773,Z2664⟩,⟨⟨Z442,Z3861,Z442,Z442⟩,(R u32 Z1172 32),(R u54 (R u6 Z1925 6) 54),Z2833⟩,⟨⟨(R Z630 u69 69),Z3952,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1388 32),(R u47 Z2188 47),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z832 65),Z4036,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1536 32),(R u47 Z2399 47),Z3443⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3716,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1043,Z1805,(R Z2696 u114 114)⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,(R u57 Z1235 57),(R u71 Z1997 71),Z2855⟩,⟨⟨(R u70 Z670 70),Z3974,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2265,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z873,Z4058,Z873,Z873⟩,(R u32 Z1599 32),(R u121 Z2525 121),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u114 114),Z4078,(R Z896 u114 114),(R Z896 u114 114)⟩,(R (R u32 Z1612 32) u64 64),(R Z2537 u114 114)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3754,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1056 u69 69),(R Z1824 u44 44),(R u54 Z2707 54)⟩,⟨⟨Z504,Z3898,Z504,Z504⟩,(R u121 Z1252 121),(R u48 Z2016 48),Z2869⟩,⟨⟨(R u70 Z679 70),Z3979,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1433,(R Z2275 u112 112),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3593,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z939 91),Z4110,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1695,Z2623⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3789,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),Z1847,(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨Z556,Z3918,Z556,Z556⟩,Z1301,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z726 71),Z4003,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2337,Z3353⟩⟩,⟨⟨⟨Z141,Z3629,Z141,Z141⟩,⟨Z980,(R Z4130 u126 126),Z980,Z980⟩,(R Z1745 u114 114),Z2652⟩,⟨⟨(R u65 Z411 65),Z3830,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),Z1892,Z2814⟩,⟨⟨Z609,Z3938,Z609,Z609⟩,(R u91 Z1359 91),Z2154,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4021,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1496 32),(R u48 (R u47 Z2386 47) 48),Z3417⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3689,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1006,Z4161,Z1006,Z1006⟩,Z1780,Z2679⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,Z1193,(R u70 Z1946 70),Z2838⟩,⟨⟨(R u6 Z642 6),Z3959,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1393 32),(R (R Z2220 u105 105) u123 123),(R u54 Z3166 54)⟩,⟨⟨Z845,Z4043,Z845,Z845⟩,Z1549,(R u48 (R u47 Z2444 47) 48),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4084,Z905,Z905⟩,(R u1 Z1647 1),(R u50 Z2551 50)⟩,⟨⟨(R u71 Z308 71),Z3760,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u54 (R u6 Z1067 6) 54),Z1829,Z2738⟩,⟨⟨(R u91 Z512 91),Z3902,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1260 121),(R u48 Z2025 48),Z2892⟩,⟨⟨(R u7 Z694 7),Z3983,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1452,Z2301,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3609,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4114,Z952,Z952⟩,(R u50 Z1701 50),Z2636⟩,⟨⟨Z368,Z3803,Z368,Z368⟩,(R u7 Z1116 7),Z1851,(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨Z569,Z3922,Z569,Z569⟩,Z1316,(R u57 Z2081 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u32 Z745 32),Z4007,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1482 32),(R u48 Z2342 48),Z3376⟩⟩,⟨⟨⟨Z164,Z3644,Z164,Z164⟩,⟨Z989,Z4136,Z989,Z989⟩,Z1751,Z2657⟩,⟨⟨Z425,Z3839,Z425,Z425⟩,(R u71 Z1153 71),Z1905,Z2819⟩,⟨⟨Z616,Z3943,Z616,Z616⟩,(R (R u91 Z1371 91) u123 123),(R Z2165 u105 105),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z811 1),Z4027,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,(R u48 (R u47 Z2390 47) 48),Z3432⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3701,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),(R Z4165 u126 126),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1789,Z2683⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,(R Z1213 u96 96),(R u47 (R u7 Z1967 7) 47),Z2843⟩,⟨⟨(R u6 Z650 6),Z3967,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1404 91),Z2252,(R u47 Z3225 47)⟩,⟨⟨(R u50 Z854 50),Z4047,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u91 Z1572 91),(R u57 (R u50 Z2490 50) 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,(R Z4088 u126 126),Z925,Z925⟩,(R u65 Z1670 65),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3776,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1074 6),Z1833,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z522,Z3906,Z522,Z522⟩,Z1277,Z2043,Z2903⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3991,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1457,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4120,Z964,Z964⟩,(R u50 Z1710 50),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z377 1),Z3817,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),(R Z1876 u5 5),(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨Z577,Z3930,Z577,Z577⟩,(R Z1320 u122 122),Z2122,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),(R Z4011 u126 126),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,Z2348,Z3384⟩⟩,⟨⟨⟨Z190,Z3653,Z190,Z190⟩,⟨Z995,Z4153,Z995,Z995⟩,Z1763,(R u50 Z2661 50)⟩,⟨⟨Z434,Z3858,Z434,Z434⟩,Z1163,(R u54 (R u6 Z1921 6) 54),Z2824⟩,⟨⟨Z625,Z3947,Z625,Z625⟩,Z1375,(R Z2169 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z826 65),Z4031,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1531 u96 96) u126 126),(R u47 Z2395 47),Z3437⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1037,Z1797,Z2693⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,(R u57 Z1225 57),(R u47 (R u7 Z1978 7) 47),Z2847⟩,⟨⟨(R u70 Z664 70),Z3971,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1411 91),Z2259,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u50 Z863 50),Z4053,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u91 Z1578 91),(R u57 Z2499 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z4104,Z931,Z931⟩,(R u65 Z1682 65),Z2617⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3783,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1089 70),Z1838,(R Z2752 u125 125)⟩,⟨⟨(R Z550 u44 44),Z3912,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1292 u58 58),(R Z2063 u112 112),(R Z2909 u118 118)⟩,⟨⟨(R u71 Z714 71),Z3995,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,Z2329,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3618,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z4126,Z975,Z975⟩,Z1730,(R u50 Z2648 50)⟩,⟨⟨(R u65 Z396 65),Z3824,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1884,Z2808⟩,⟨⟨Z590,Z3934,Z590,Z590⟩,(R u91 Z1351 91),(R (R Z2138 u44 44) u58 58),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4015,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1491,(R (R Z2381 u112 112) u126 126),Z3390⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3660,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1001,Z4157,Z1001,Z1001⟩,Z1774,Z2665⟩,⟨⟨Z443,Z3862,Z443,Z443⟩,(R u32 Z1174 32),(R u70 Z1935 70),Z2834⟩,⟨⟨Z633,Z3955,Z633,Z633⟩,Z1389,(R (R Z2194 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z834 65),Z4037,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1537 32),(R u47 Z2401 47),Z3445⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3718,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1045,Z1806,(R Z2697 u114 114)⟩,⟨⟨Z481,Z3886,Z481,Z481⟩,(R Z1237 u27 27),(R u71 Z2000 71),Z2856⟩,⟨⟨(R u70 Z673 70),(R Z3975 u126 126),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2269,Z3295⟩,⟨⟨Z876,Z4059,Z876,Z876⟩,(R u32 Z1601 32),(R u121 Z2528 121),Z3514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
