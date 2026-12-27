import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2472455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1941613) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 3375445) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 136901614280873) (lf 128658296356966) (lf 136901614280873) (lf 136901614280873)) (lf 101553901350691461298487312)) (node (node (lf 253969) (lf 2023655) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 3424633) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557138605) (lf 52232909905947)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 12886007872) (lf 15906250925) (lf 15906250925)) (lf 5570601027) (lf 1826911)) (node (node (lf 120407060603027) (lf 3162411) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286643) (lf 116559507521576) (lf 33538930286643) (lf 33538930286643)) (lf 129206375243971) (lf 15504007331))) (node (node (node (lf 1597587) (lf 16980484269) (lf 1597587) (lf 1597587)) (node (lf 6644080675) (lf 3539291) (lf 6644080675) (lf 6644080675)) (lf 32439015923739) (lf 14295916691)) (node (node (lf 1433759) (lf 141303956054201) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 1105925) (lf 128104984289447) (lf 128104984289447)) (lf 4362592315) (lf 999920078253867210)) (node (node (lf 2080563219) (lf 3326221) (lf 2080563219) (lf 2080563219)) (node (lf 11879702699) (lf 16644104312) (lf 11879702699) (lf 11879702699)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 6241394717) (lf 3211577) (lf 6241394717) (lf 6241394717)) (node (lf 101716973625493) (lf 12080513076) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 129757942939812))) (node (node (node (lf 581639) (lf 7449927727) (lf 581639) (lf 581639)) (node (lf 29140078370853) (lf 3359079) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844221098) (lf 121510330785941)) (node (node (lf 3422724115) (lf 141304224522429) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 12885991488) (lf 102816082665643) (lf 102816082665643)) (lf 35738356260913) (lf 68725987057749)) (node (node (lf 10330428896601853558792) (lf 3227927) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 62125695672361) (lf 14228267092) (lf 62125695672361) (lf 62125695672361)) (lf 6912811079) (lf 141302345490653)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 855785096216887446) (lf 123158187999296) (lf 855785096216887446) (lf 855785096216887446)) (lf 5436465223) (lf 128108608413863))) (node (node (node (lf 368645) (lf 13577312605488510795824) (lf 368645) (lf 368645)) (node (lf 25841275035683) (lf 3375473) (lf 25841275035683) (lf 25841275035683)) (lf 68723839311925) (lf 188021991850006)) (node (node (lf 14161240211) (lf 141304224555201) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 16644087928) (lf 3020251173) (lf 3020251173)) (lf 106115557171361) (lf 121510733455517)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 98966247473176) (lf 3959857203) (lf 3959857203)) (lf 1477224663142154248) (lf 9445746397716005126304)) (node (node (lf 14966579355) (lf 3375433) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 126458065109076) (lf 66524279021593) (lf 66524279021593)) (lf 16040714443) (lf 59930565173291)))) (node (node (node (node (lf 286727) (lf 68726792478797) (lf 286727) (lf 286727)) (node (lf 123708011454623) (lf 3490133) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184537) (lf 15704391786) (lf 136902151184537) (lf 136902151184537)) (lf 1728595)) (node (node (lf 385031) (lf 25233924152) (lf 385031) (lf 385031)) (node (lf 31339370061863) (lf 3539321) (lf 31339370061863) (lf 31339370061863)) (lf 139101174472861) (lf 12765561280206010400794)) (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 14228185172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 6510338127)) (node (node (lf 120409073901723) (lf 3309867) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 128654135607336) (lf 33538661720085) (lf 33538661720085)) (lf 129207314800843) (lf 15638225093))) (node (node (node (lf 73733) (lf 7584211051) (lf 73733) (lf 73733)) (node (lf 6644129827) (lf 3342685) (lf 6644129827) (lf 6644129827)) (lf 11584825526706189451290) (lf 1744981)) (node (node (lf 1187857) (lf 1153058410315055288) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 1187845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228341791) (lf 999919527894007962)) (node (node (lf 10671546515) (lf 3260687) (lf 10671546515) (lf 10671546515)) (node (lf 11745452199) (lf 10201735192) (lf 11745452199) (lf 11745452199)) (lf 11953868503918561476612) (lf 1008928926708908190)) (node (node (lf 85837127663781805736280084) (lf 3359035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 828761849185206420) (lf 12482838586) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 61029808136231))) (node (node (node (lf 1630343) (lf 131407344877774) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 3506535) (lf 95119098552483) (lf 95119098552483)) (lf 855786745484361882) (lf 119311307415701)) (node (node (lf 5570224147) (lf 140754468700348) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 14228168788) (lf 129205167038635) (lf 129205167038635)) (lf 35738356162593) (lf 68725718556749)) (node (node (lf 84122774184073) (lf 3424537) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 15033573472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486173379) (lf 141302345490641)) (node (node (lf 2080595991) (lf 3473729) (lf 2080595991) (lf 2080595991)) (node (lf 1107989974287171734) (lf 136352327729216) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 6375989323) (lf 9076843046387410583718))) (node (node (node (lf 630829) (lf 811059) (lf 630829) (lf 630829)) (node (lf 10847144904496058220550) (lf 3482023) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 68723570810909) (lf 123709622493337)) (node (node (lf 46730922074131) (lf 141304157438144) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 1187847) (lf 4094042157) (lf 4094042157)) (lf 106115288670369) (lf 139103322218709)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 116558433779736) (lf 3959840787) (lf 3959840787)) (lf 58829040083011) (lf 7181492323)) (node (node (lf 8191210140627843104918) (lf 3490121) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416622745) (lf 138552693194836) (lf 12416622745) (lf 12416622745)) (lf 8781650092566125297862) (lf 13355938164705535475754)))) (node (node (node (node (lf 9518817198302440767492) (lf 13429734148749316948012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454617) (lf 3424599) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638710399027) (lf 16912449648) (lf 34638710399027) (lf 34638710399027)) (lf 5704933395)) (node (node (lf 647215) (lf 141303956300009) (lf 647215) (lf 647215)) (node (lf 10920724719606218145828) (lf 3391869) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9298023808194401697964) (lf 122610379350171)) (node (node (lf 117110136348821) (lf 3227913) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 15033491552) (lf 4228259887) (lf 4228259887)) (lf 14161584323) (lf 6510338079)) (node (node (lf 981886983818403986) (lf 3309873) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363446580124630417428) (lf 102266661453876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679437) (lf 15906709701))) (node (node (node (lf 1122437) (lf 7584211023) (lf 1122437) (lf 1122437)) (node (lf 15235063971) (lf 3440993) (lf 15235063971) (lf 15235063971)) (lf 105016045559963) (lf 1531274456545771588)) (node (node (lf 663569) (lf 68726792364093) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 10201636888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405471) (lf 68725987057755)) (node (node (lf 13745439023113) (lf 3490067) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 12080783412) (lf 16040452263) (lf 16040452263)) (lf 14295867589) (lf 53332690051105)) (node (node (lf 14832345243) (lf 3522875) (lf 14832345243) (lf 14832345243)) (node (lf 16577454265) (lf 126456320278586) (lf 16577454265) (lf 16577454265)) (lf 14832771277) (lf 1612349146650951718))) (node (node (node (lf 79791760533807327459983364) (lf 131407076245678) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 3441003) (lf 11611185315) (lf 11611185315)) (lf 68723839311931) (lf 972894631594852500)) (node (node (lf 10134659219) (lf 901214) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 15033475168) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779502624) (lf 105181121531399715726917660)) (node (node (lf 119307817394327) (lf 3162395) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783085) (lf 15704662122) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 123709890896033)) (node (node (lf 6375596055) (lf 3391811) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542169) (lf 15033172040) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 15638257833))) (node (node (node (lf 1679505) (lf 2023635) (lf 1679505) (lf 1679505)) (node (lf 127004935774371) (lf 3391859) (lf 127004935774371) (lf 127004935774371)) (lf 106115557187757) (lf 123159866671256)) (node (node (lf 29139004497941) (lf 3195139) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 10201653272) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545776) (lf 139103053717709)) (node (node (lf 50031738724379) (lf 3227943) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 128653061865496) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 53330676293663) (lf 3244363) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711688377) (lf 14630649946) (lf 16711688377) (lf 16711688377)) (lf 62127843434569) (lf 131407546245291)))) (node (node (node (node (lf 1204359) (lf 15906726061) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 3359067) (lf 1335331) (lf 1335331)) (lf 33539064422427) (lf 6107586627)) (node (node (lf 1695889) (lf 136905775456441) (lf 1695889) (lf 1695889)) (node (lf 10920724719606218129416) (lf 3506557) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9298023808193998979228) (lf 122610245066955)) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 15704580202) (lf 7449468971) (lf 7449468971)) (lf 14161633475) (lf 6376087631)) (node (node (lf 4093878299) (lf 3424565) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 119858847760436) (lf 101716973740197) (lf 101716973740197)) (lf 7315497035) (lf 129757943185604))) (node (node (node (lf 1105927) (lf 61030076833839) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 3539297) (lf 12013887651) (lf 12013887651)) (lf 105015911276715) (lf 1531274456545656852)) (node (node (lf 1712273) (lf 1711436585126035516) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 12080685108) (lf 58827831861283) (lf 58827831861283)) (lf 12819325087) (lf 51133398294557)) (node (node (lf 18143619751945) (lf 3227925) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416622121) (lf 12886089792) (lf 35737416622121) (lf 35737416622121)) (lf 4899528771) (lf 12986944728738600452128)) (node (node (lf 12684861589) (lf 3211583) (lf 12684861589) (lf 12684861589)) (node (lf 12819259559) (lf 138550948364346) (lf 12819259559) (lf 12819259559)) (lf 15906611405) (lf 131407277777095))) (node (node (node (lf 237585) (lf 62129722499121) (lf 237585) (lf 237585)) (node (lf 12148088997) (lf 3342701) (lf 12148088997) (lf 12148088997)) (lf 68723570860077) (lf 5570617367)) (node (node (lf 10403111059) (lf 7382745150) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 15704563818) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 119307817394325) (lf 3391773) (lf 119307817394325) (lf 119307817394325)) (node (lf 864788446912544912) (lf 16644186232) (lf 864788446912544912) (lf 864788446912544912)) (lf 1477224663142154308) (lf 141302345441441)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119897) (lf 16643981384) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 1925227))) (node (node (node (lf 1417373) (lf 1728691) (lf 1417373) (lf 1417373)) (node (lf 11745419427) (lf 3539315) (lf 11745419427) (lf 11745419427)) (lf 103916399665309) (lf 52233044189259)) (node (node (lf 83417800140907063963435012) (lf 3260675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 12080701492) (lf 12684992683) (lf 12684992683)) (lf 9445602263833815416992) (lf 9298167940976811344028)) (node (node (lf 10404368998033204142098) (lf 3424553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466515) (lf 98967321215016) (lf 1466515) (lf 1466515)) (lf 113813212455107) (lf 1859779)) (node (node (lf 53330676293657) (lf 3457359) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703145) (lf 128657893703776) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192781) (lf 1071986469458690218))))) (node (node (node (node (node (lf 286725) (lf 68727060930667) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 3391829) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614280857) (lf 15435956326) (lf 136901614280857) (lf 136901614280857)) (lf 123709085573325)) (node (node (lf 385041) (lf 2039929) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 3449251) (lf 1384489) (lf 1384489)) (lf 106115557138589) (lf 12765570287955625001034)) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 589831) (lf 12684992677) (lf 12684992677)) (lf 6644342851) (lf 6510338139)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 119858042454056) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 15772442819))) (node (node (node (lf 1597603) (lf 1135037413930401964) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 3178845) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051498) (lf 14698569923)) (node (node (lf 1695903) (lf 136904835801273) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 1089543) (lf 128105521160359) (lf 128105521160359)) (lf 4362592303) (lf 999920078253867162)) (node (node (lf 10256524826167014998022) (lf 3162383) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702695) (lf 16912449543) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 4093878293) (lf 3227961) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 1892455))) (node (node (node (lf 1122439) (lf 110620845065368920025317422) (lf 1122439) (lf 1122439)) (node (lf 10773096719422698307588) (lf 3408231) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 855787295844221082) (lf 117112149942421)) (node (node (lf 5570207763) (lf 139104127525053) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 589829) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260897) (lf 53332555767837)) (node (node (lf 10330428900450345598984) (lf 3277079) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62126769446957) (lf 14630469649) (lf 62126769446957) (lf 62126769446957)) (lf 6912794691) (lf 123710025212065)) (node (node (lf 2214846487) (lf 3375425) (lf 2214846487) (lf 2214846487)) (node (lf 1107989974287270054) (lf 126456722931776) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6376005711) (lf 9076870068535266394310))) (node (node (node (lf 630789) (lf 1657386792661942320) (lf 630789) (lf 630789)) (node (lf 56627600613411) (lf 3408241) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311917) (lf 188022797156374)) (node (node (lf 7748434236364146507923) (lf 141303956119745) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009387) (lf 16912449541) (lf 4094009387) (lf 4094009387)) (lf 141300197728441) (lf 139103053766861)) (node (node (lf 7969714099905612644488) (lf 3326241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 102264782405656) (lf 3557187619) (lf 3557187619)) (lf 1477224663142137864) (lf 9445746397715736690848)) (node (node (lf 12819095703) (lf 3408201) (lf 12819095703) (lf 12819095703)) (node (lf 11511308769138242289688) (lf 128657088397396) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 14966972615) (lf 61030076801099)))) (node (node (node (node (lf 286739) (lf 68726792478765) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 3539285) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614182553) (lf 136355146301546) (lf 136901614182553) (lf 136901614182553)) (lf 696403)) (node (node (lf 647175) (lf 25233924152) (lf 647175) (lf 647175)) (node (lf 31339370061861) (lf 3187075) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971885) (lf 12765570287405265141786)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 14630469639) (lf 1433647) (lf 1433647)) (lf 97322144410151951708749891) (lf 794719)) (node (node (lf 120409073868947) (lf 3522861) (lf 120409073868947) (lf 120409073868947)) (node (lf 93089501971846011145191444) (lf 11275206696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129207314768067) (lf 15638225061))) (node (node (node (lf 172037) (lf 7584211047) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 3318163) (lf 11208532131) (lf 11208532131)) (lf 11584834533905444192282) (lf 51132995625029)) (node (node (lf 139273) (lf 1121531562716496056) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 1089553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11732417495893935505438) (lf 1810525)) (node (node (lf 711652314142883974) (lf 3293455) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226795) (lf 11274616849) (lf 12819226795) (lf 12819226795)) (lf 117111747289283) (lf 123160269275294)) (node (node (lf 10805813403) (lf 3391803) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 116560715481146) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 1612349146651181126))) (node (node (node (lf 1122313) (lf 131407344877742) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 3539303) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 121510330671253)) (node (node (lf 3422773267) (lf 139104060407996) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 14630469637) (lf 102816082649251) (lf 102816082649251)) (lf 35738221944865) (lf 68725718556701)) (node (node (lf 101715094462613) (lf 3473689) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645491191824) (lf 15435874321) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113263053914246) (lf 141302345490593)) (node (node (lf 4228112411) (lf 3522881) (lf 4228112411) (lf 4228112411)) (node (lf 1107989973884518550) (lf 138551351017536) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 7449731147) (lf 9076870068535266164902))) (node (node (node (lf 9887797121271134814212) (lf 679987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10847144907794593103878) (lf 3506545) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 95507501207548606221221916) (lf 136903762026649)) (node (node (lf 29139004465171) (lf 141303889002688) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 1105937) (lf 7315267629) (lf 7315267629)) (lf 141300197695665) (lf 123709890928797)) (node (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11289668610479358230546) (lf 119856968712216) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 58829979623499) (lf 6913024067)) (node (node (lf 1318945) (lf 3539273) (lf 1318945) (lf 1318945)) (node (lf 16711622837) (lf 123159932829786) (lf 16711622837) (lf 16711622837)) (lf 1712209) (lf 13355938164705535279146)))) (node (node (node (node (lf 1204357) (lf 13429788191944845393964) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 3473751) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638710399019) (lf 138555109113976) (lf 34638710399019) (lf 34638710399019)) (lf 745555)) (node (node (lf 9961593105864873607174) (lf 141303956299993) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920688686960707141640) (lf 3416479) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9298023808194401697948) (lf 121510733439179)) (node (node (lf 6641530511650192507012) (lf 3293449) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 15435874311) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 6376087631)) (node (node (lf 1286173) (lf 3195187) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 105565196386356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448843) (lf 15906709669))) (node (node (node (lf 1220741) (lf 7584210991) (lf 1220741) (lf 1220741)) (node (lf 11476983971) (lf 3473761) (lf 11476983971) (lf 11476983971)) (lf 103916399648939) (lf 1531274456545771540)) (node (node (lf 1187977) (lf 208915598770268) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (lf 12953575599) (lf 53332555816989)) (node (node (lf 31337759301653) (lf 3522835) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040583343) (lf 12482723857) (lf 16040583343) (lf 16040583343)) (lf 954875284410613892) (lf 53332555735073)) (node (node (lf 10805813397) (lf 3178813) (lf 10805813397) (lf 10805813397)) (node (lf 12416508055) (lf 128655343566906) (lf 12416508055) (lf 12416508055)) (lf 15906513101) (lf 13208364209366475784230))) (node (node (node (lf 79791760605864921497911300) (lf 62129856946257) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148056227) (lf 3457387) (lf 12148056227) (lf 12148056227)) (lf 33539064504365) (lf 990909030104334484)) (node (node (lf 10403094675) (lf 901182) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 15435874309) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238511067168) (lf 105181121517887267174711324)) (node (node (lf 119307280507017) (lf 3195163) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783081) (lf 917521) (lf 106114751783081) (lf 106114751783081)) (lf 40136939708425) (lf 141302345474209)) (node (node (lf 6375858207) (lf 3178821) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023605) (lf 15435874376) (lf 66524816023605) (lf 66524816023605)) (lf 100949364644900102929465414) (lf 136904835915945))) (node (node (node (lf 1286277) (lf 2023603) (lf 1286277) (lf 1286277)) (node (lf 11745435815) (lf 3424627) (lf 11745435815) (lf 11745435815)) (lf 106115557187741) (lf 136354006204568)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 11274616839) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602264933595545760) (lf 139103053717661)) (node (node (lf 50031738740763) (lf 3309863) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 10201464856) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 13060772241828601151522)) (node (node (lf 35736342732825) (lf 3260747) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416524441) (lf 136354072559706) (lf 12416524441) (lf 12416524441)) (lf 62128917192783) (lf 130307900137643)))) (node (node (node (node (lf 1335431) (lf 139104127639757) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 3391835) (lf 2617548835) (lf 2617548835)) (lf 34638576115755) (lf 6107586579)) (node (node (lf 1302663) (lf 136905775325369) (lf 1302663) (lf 1302663)) (node (lf 101716168335525) (lf 3539325) (lf 101716168335525) (lf 101716168335525)) (lf 1564735) (lf 122610245066907)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 917511) (lf 4228243495) (lf 4228243495)) (lf 8338874188302428700867) (lf 6376087583)) (node (node (lf 6241361947) (lf 3473717) (lf 6241361947) (lf 6241361947)) (node (lf 103915996995733) (lf 123157382692916) (lf 103915996995733) (lf 103915996995733)) (lf 5436448837) (lf 129757943185572))) (node (node (node (lf 73735) (lf 7449960527) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 3195235) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 121510599237843)) (node (node (lf 1204243) (lf 1711436585126035516) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 12482723845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 864796144299262110) (lf 68725718605901)) (node (node (lf 31338296188949) (lf 3277077) (lf 31338296188949) (lf 31338296188949)) (node (lf 62125695688745) (lf 589841) (lf 62125695688745) (lf 62125695688745)) (lf 56629748359235) (lf 1585320401457250336)) (node (node (lf 14832345237) (lf 3244351) (lf 14832345237) (lf 14832345237)) (node (lf 12819259543) (lf 12885491776) (lf 12819259543) (lf 12819259543)) (lf 8707854109071898132676) (lf 131407277777063))) (node (node (node (lf 368657) (lf 1657386792662171728) (lf 368657) (lf 368657)) (node (lf 12148121765) (lf 3285391) (lf 12148121765) (lf 12148121765)) (lf 68723570860061) (lf 6375923735)) (node (node (lf 12013723795) (lf 7382745150) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 917509) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744825) (lf 123709890977949)) (node (node (lf 119307280490633) (lf 3490077) (lf 119307280490633) (lf 119307280490633)) (node (lf 864788446912512144) (lf 16912449553) (lf 864788446912512144) (lf 864788446912512144)) (lf 12101424440460528091144) (lf 9445746397716005191888)) (node (node (lf 14966595743) (lf 3162439) (lf 14966595743) (lf 14966595743)) (node (lf 35737953443865) (lf 16912449608) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 61030211084363))) (node (node (node (lf 1679517) (lf 135255098540210) (lf 1679517) (lf 1679517)) (node (lf 127005338427555) (lf 3252619) (lf 127005338427555) (lf 127005338427555)) (lf 139100906021045) (lf 52233044189211)) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 12482723847) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 9298167940976811278492)) (node (node (lf 102815008792731) (lf 3457321) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824099) (lf 102265856147496) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 1859747)) (node (node (lf 87045020344130017658339344) (lf 3178833) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703129) (lf 15033303136) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192777) (lf 1071986469458493610))))) (node (node (node (node (node (lf 548869) (lf 62129722712141) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 3424597) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288604825) (lf 136354877866086) (lf 106115288604825) (lf 106115288604825)) (lf 114912791199888)) (node (node (lf 647185) (lf 3080313) (lf 647185) (lf 647185)) (node (lf 31338833174565) (lf 3473785) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472885) (lf 12765570287955625000986)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 1105992) (lf 15906218149) (lf 15906218149)) (lf 5033746499) (lf 53332690034767)) (node (node (lf 102815008776339) (lf 3244331) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834773) (lf 123156577386536) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 15772442787))) (node (node (node (lf 873787397950718084) (lf 1957999) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3422871587) (lf 3195229) (lf 3422871587) (lf 3422871587)) (lf 11584834534455804051482) (lf 14698569875)) (node (node (lf 1695919) (lf 1153058410315186392) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 1106053) (lf 128104984289445) (lf 128104984289445)) (lf 4362592287) (lf 999920078253801626)) (node (node (lf 10268893331) (lf 3211535) (lf 10268893331) (lf 10268893331)) (node (lf 12819243183) (lf 16912539772) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 123160269373646)) (node (node (lf 6241361941) (lf 3277113) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571364) (lf 138550545711156) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315628109) (lf 61029808365639))) (node (node (node (lf 1237127) (lf 131407411994831) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 3424615) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 855787295844155546) (lf 121510599237829)) (node (node (lf 1812127763) (lf 140754468831452) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 1089608) (lf 102815948431523) (lf 102815948431523)) (lf 35738356228145) (lf 68725987057741)) (node (node (lf 10330428900450345582600) (lf 3375385) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62126769446953) (lf 14630920282) (lf 62126769446953) (lf 62126769446953)) (lf 6912860231) (lf 141302345490649)) (node (node (lf 4228128799) (lf 3408193) (lf 4228128799) (lf 4228128799)) (node (lf 1107989974287270038) (lf 128655746220096) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 7449747535) (lf 9076870068535266394278))) (node (node (node (lf 368669) (lf 1657386792527724592) (lf 368669) (lf 368669)) (node (lf 56628003282983) (lf 3441009) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311901) (lf 1540282755110715414)) (node (node (lf 1220629) (lf 141304157634784) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 16912523388) (lf 7315234859) (lf 7315234859)) (lf 141300197728433) (lf 139103053766813)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 105563317338136) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 14966579351) (lf 3424585) (lf 14966579351) (lf 14966579351)) (node (lf 12953526453) (lf 14227996756) (lf 12953526453) (lf 12953526453)) (lf 16040714439) (lf 61030076801067)))) (node (node (node (node (lf 548883) (lf 68727060930637) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 3359063) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150449853405299277976) (lf 138554169589866) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6107603027)) (node (node (lf 385055) (lf 25233924152) (lf 385055) (lf 385055)) (node (lf 31338833158153) (lf 3219847) (lf 31338833158153) (lf 31338833158153)) (lf 139100905971869) (lf 122610379350227)) (node (node (lf 117108525703317) (lf 3178761) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 14630838362) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 6510338079)) (node (node (lf 837756402579759250) (lf 3178801) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 136350717116456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 15906660549))) (node (node (node (lf 303109) (lf 62129856897103) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 3375457) (lf 11476967587) (lf 11476967587)) (lf 105016045559987) (lf 51132995624981)) (node (node (lf 270353) (lf 1153058409375531192) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 1187973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953575611) (lf 53332555817045)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 11275477032) (lf 16040452267) (lf 16040452267)) (lf 13758931139) (lf 122610177917086)) (node (node (lf 10537361557) (lf 3440955) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 119859250413626) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 1612349146651181094))) (node (node (node (lf 40134926082057) (lf 1076488969238724782) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342749859) (lf 3359083) (lf 11342749859) (lf 11342749859)) (lf 35738222026805) (lf 990910679573217476)) (node (node (lf 5570256915) (lf 1153060608667254972) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 14630821978) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779568176) (lf 105181121531399715726983244)) (node (node (lf 119307280507029) (lf 3490073) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494649641645356941328) (lf 15436226662) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 126457193447558) (lf 141302345474265)) (node (node (lf 6375596059) (lf 3547567) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 14227767368) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 9076870067985174806694))) (node (node (node (lf 1286289) (lf 203416228479026) (lf 1286289) (lf 1286289)) (node (lf 96218610196643) (lf 3539313) (lf 96218610196643) (lf 96218610196643)) (lf 95509714816837451367415836) (lf 136904298930329)) (node (node (lf 46731190509587) (lf 3162371) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 1187975) (lf 4094009381) (lf 4094009381)) (lf 141300197695649) (lf 139103322218701)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 123155503644696) (lf 1482931) (lf 1482931)) (lf 50033081278531) (lf 6913024035)) (node (node (lf 35736342749209) (lf 3162443) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 126458467762266) (lf 12953526441) (lf 12953526441)) (lf 62127843434573) (lf 13355938164155175485482)))) (node (node (node (node (lf 1335429) (lf 16980484331) (lf 1335429) (lf 1335429)) (node (lf 8264866511433774596240) (lf 3490135) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399003) (lf 680003)) (node (node (lf 1302673) (lf 141303956299961) (lf 1302673) (lf 1302673)) (node (lf 10920724715757726105608) (lf 3441021) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9298023808194401632412) (lf 121510733439131)) (node (node (lf 7822122132367603810436) (lf 3326217) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 15436144742) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 778331)) (node (node (lf 2214830107) (lf 3375413) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 12080185396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 15637979301))) (node (node (node (lf 1351813) (lf 7449960551) (lf 1351813) (lf 1351813)) (node (lf 12013854883) (lf 3490145) (lf 12013854883) (lf 12013854883)) (lf 103916399648923) (lf 1531270608053633044)) (node (node (lf 1319057) (lf 208915598770236) (lf 1319057) (lf 1319057)) (node (lf 32438613270563) (lf 11275378728) (lf 32438613270563) (lf 32438613270563)) (lf 12953575583) (lf 51133398294605)) (node (node (lf 18143619768329) (lf 3178773) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 12483436602) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (node (lf 16577405095) (lf 12483166266) (lf 16577405095) (lf 16577405095)) (lf 14832738501) (lf 128108608643239))) (node (node (node (lf 684626317392527492) (lf 62129856946225) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 99517413531813) (lf 3195245) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504349) (lf 990910679573102740)) (node (node (lf 12013707411) (lf 770110) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 15436128358) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208974138999439392) (lf 123709890978005)) (node (node (lf 119309428007063) (lf 3244315) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751766697) (lf 1187952) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453641) (lf 141302345441489)) (node (node (lf 10805829787) (lf 3195205) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 15704342600) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 16712016041))) (node (node (node (lf 1417349) (lf 1859795) (lf 1417349) (lf 1417349)) (node (lf 127005338443943) (lf 3473779) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472891) (lf 136354476007576)) (node (node (lf 46732801155093) (lf 3227907) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 11275395112) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595480224) (lf 9298167940976811344076)) (node (node (lf 50031738707987) (lf 3375401) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532083) (lf 136349643374616) (lf 1532083) (lf 1532083)) (lf 12175328519692063703115) (lf 1892579)) (node (node (lf 53328528777241) (lf 3342667) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622825) (lf 138553095848026) (lf 16711622825) (lf 16711622825)) (lf 53331750395977) (lf 129207851638955)))) (node (node (node (node (lf 1597575) (lf 139104127639725) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 3440987) (lf 2885984291) (lf 2885984291)) (lf 34638576115739) (lf 14698586323)) (node (node (lf 1433735) (lf 141303956185305) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 3383707) (lf 92919941079177) (lf 92919941079177)) (lf 35738356244527) (lf 122610245001371)) (node (node (lf 1677910035) (lf 3260685) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 1106032) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 778319)) (node (node (lf 2214830101) (lf 3506485) (lf 2214830101) (lf 2214830101)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (lf 6241787981) (lf 127558517031076))) (node (node (node (lf 188423) (lf 7449960495) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 3228003) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 119311307530437)) (node (node (lf 1543675923) (lf 141304224653533) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 12483338298) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 68725718605853)) (node (node (lf 10330320810210796666888) (lf 3162391) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62126769446959) (lf 1187912) (lf 62126769446959) (lf 62126769446959)) (lf 5302198343) (lf 1585320401323032608)) (node (node (lf 14832607389) (lf 3277119) (lf 14832607389) (lf 14832607389)) (node (lf 12013854871) (lf 116561118134336) (lf 12013854871) (lf 12013854871)) (lf 1695823) (lf 135805324288199))) (node (node (node (lf 630801) (lf 1657386792662171696) (lf 630801) (lf 630801)) (node (lf 6641602578041397330052) (lf 3309935) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221977645) (lf 188022797254726)) (node (node (lf 14161207443) (lf 141304224751841) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 1089648) (lf 1417261) (lf 1417261)) (lf 141300197744817) (lf 121510733455565)) (node (node (lf 119309428007061) (lf 3178785) (lf 119309428007061) (lf 119309428007061)) (node (lf 864788446778294416) (lf 16912621692) (lf 864788446778294416) (lf 864788446778294416)) (lf 12101424440460528091144) (lf 8302034753247350751392)) (node (node (lf 10671579287) (lf 3227975) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023593) (lf 119860995244116) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 61030211084331))) (node (node (node (lf 1679533) (lf 16712130791) (lf 1679533) (lf 1679533)) (node (lf 15503515811) (lf 3375481) (lf 15503515811) (lf 15503515811)) (lf 139100906021037) (lf 51133398278171)) (node (node (lf 83418980840616371454885892) (lf 3326211) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 12483354682) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 120407194837147) (lf 3506473) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824083) (lf 105564391079976) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 15772475619)) (node (node (lf 87046200935750735069642768) (lf 3211601) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184565) (lf 136354475212896) (lf 136902151184565) (lf 136902151184565)) (lf 101553310987325458780586000) (lf 1062978719843958954))))) (node (node (node (node (node (lf 155655) (lf 62129722712109) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 3473749) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184553) (lf 138553901154406) (lf 136902151184553) (lf 136902151184553)) (lf 123159329734800)) (node (node (lf 253959) (lf 25233924152) (lf 253959) (lf 253959)) (node (lf 22542605918217) (lf 3506553) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472877) (lf 12765570287955624935450)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 14227767303) (lf 15906349229) (lf 15906349229)) (lf 6644359235) (lf 6510338139)) (node (node (lf 120407194820755) (lf 3260715) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 126455112319016) (lf 29140480991253) (lf 29140480991253)) (lf 129206509461699) (lf 15906709731))) (node (node (node (lf 1089541) (lf 62129856929895) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 3277149) (lf 6644097059) (lf 6644097059)) (lf 11584834534455803985946) (lf 981901281160872082)) (node (node (lf 927837191354318982) (lf 1153058410315186360) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 139269) (lf 128105521160357) (lf 128105521160357)) (lf 4228341807) (lf 990912328639266970)) (node (node (lf 10671562903) (lf 3244303) (lf 10671562903) (lf 10671562903)) (node (lf 16040468655) (lf 10200743953) (lf 16040468655) (lf 16040468655)) (lf 11953832472922519257092) (lf 123160269373598)) (node (node (lf 6241624093) (lf 3309881) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571348) (lf 105565599039546) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 61029808365607))) (node (node (node (lf 1368199) (lf 131407411994799) (lf 1368199) (lf 1368199)) (node (lf 10773132750418941878276) (lf 3457383) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 846779546229620890) (lf 121510599237781)) (node (node (lf 3422740499) (lf 140754468831420) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 14227767301) (lf 129204227498147) (lf 129204227498147)) (lf 35738356228129) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 3408153) (lf 88520954929301) (lf 88520954929301)) (node (lf 91880723694654925561987088) (lf 15033171985) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217785703672605851654) (lf 123710025179297)) (node (node (lf 6375612447) (lf 3440961) (lf 6375612447) (lf 6375612447)) (node (lf 1107986675349635222) (lf 12885819456) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 5302214727) (lf 8781695141208057757862))) (node (node (node (lf 630813) (lf 811091) (lf 630813) (lf 630813)) (node (lf 10846892702916925472774) (lf 3457393) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 68723570810925) (lf 136904298930389)) (node (node (lf 29138736029715) (lf 141304157634752) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 139271) (lf 3288703013) (lf 3288703013)) (lf 141300197728417) (lf 123709890928845)) (node (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 10201137176) (lf 3959840803) (lf 3959840803)) (lf 50032947060803) (lf 1859683)) (node (node (lf 14966841503) (lf 3457353) (lf 14966841503) (lf 14966841503)) (node (lf 12416622761) (lf 136353669906516) (lf 12416622761) (lf 12416622761)) (lf 16040845519) (lf 13355938164705535475786)))) (node (node (node (node (lf 548899) (lf 68727060930605) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 3408215) (lf 123708011454621) (lf 123708011454621)) (node (lf 1531963) (lf 16643981424) (lf 1531963) (lf 1531963)) (lf 5704933443)) (node (node (lf 647199) (lf 25233924152) (lf 647199) (lf 647199)) (node (lf 89462576903014139050622984) (lf 3375485) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7084401006900703232156) (lf 122610379350219)) (node (node (lf 117110136316053) (lf 3211529) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 15033171975) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 6510338127)) (node (node (lf 981871590655615122) (lf 3211569) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 138549740404776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 15235326117))) (node (node (node (lf 565253) (lf 62129856897071) (lf 565253) (lf 565253)) (node (lf 12013838499) (lf 3408225) (lf 12013838499) (lf 12013838499)) (lf 105016045559979) (lf 51132995510293)) (node (node (lf 401425) (lf 2072701) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 10200743941) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405487) (lf 53332555817037)) (node (node (lf 18143619768341) (lf 3391763) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 12080021521) (lf 12819226791) (lf 12819226791)) (lf 14295802051) (lf 1843297)) (node (node (lf 12684861595) (lf 3506491) (lf 12684861595) (lf 12684861595)) (node (lf 12416606375) (lf 123157785346106) (lf 12416606375) (lf 12416606375)) (lf 14027432133) (lf 1612345298024710182))) (node (node (node (lf 79790579942186610048679940) (lf 131407344681134) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 3391851) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026797) (lf 990910679573217428)) (node (node (lf 82814444134824463330082835) (lf 7449862207) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 15033171973) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238779568160) (lf 105180088500219139439820828)) (node (node (lf 101715631349911) (lf 3522841) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318524526761) (lf 15704342545) (lf 97318524526761) (lf 97318524526761)) (lf 126457663250566) (lf 141302345474257)) (node (node (lf 4228112407) (lf 3359043) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 14630469704) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 16712016103))) (node (node (node (lf 1417361) (lf 2023651) (lf 1417361) (lf 1417361)) (node (lf 11342766243) (lf 3359091) (lf 11342766243) (lf 11342766243)) (lf 106115557187765) (lf 136354476007636)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 10200743943) (lf 7315234853) (lf 7315234853)) (lf 7121298999747529801888) (lf 139103322218653)) (node (node (lf 32437539397651) (lf 3211559) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550840499) (lf 126454038577176) (lf 12550840499) (lf 12550840499)) (lf 58829979607107) (lf 7181459523)) (node (node (lf 53328528793625) (lf 3195211) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526425) (lf 128657491050586) (lf 12953526425) (lf 12953526425)) (lf 53331750412361) (lf 131407546245323)))) (node (node (node (node (lf 1597573) (lf 15906726093) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 3539287) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064487963) (lf 679955)) (node (node (lf 1433745) (lf 136905775456473) (lf 1433745) (lf 1433745)) (node (lf 10920724719606218145800) (lf 3473789) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9298010295745849426076) (lf 121510733373595)) (node (node (lf 7822230218758660702340) (lf 3178765) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 15704342535) (lf 4228243499) (lf 4228243499)) (lf 14161600707) (lf 6376087583)) (node (node (lf 1946378261) (lf 3391797) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447603) (lf 116560312827956) (lf 103916265447603) (lf 103916265447603)) (lf 6241755211) (lf 15906414757))) (node (node (node (lf 1613957) (lf 61030076833871) (lf 1613957) (lf 1613957)) (node (lf 15235080355) (lf 3514795) (lf 15235080355) (lf 15235080355)) (lf 103916399583387) (lf 12544200348022960848916)) (node (node (lf 1450129) (lf 208915598639164) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 12080021509) (lf 58827831877675) (lf 58827831877675)) (lf 12819325103) (lf 68725718605909)) (node (node (lf 31338296188951) (lf 3195157) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 12885426193) (lf 1450033) (lf 1450033)) (lf 43435608825923) (lf 1585320401457348640)) (node (node (lf 14832378013) (lf 3162431) (lf 14832378013) (lf 14832378013)) (node (lf 16577405079) (lf 136351925076026) (lf 16577405079) (lf 16577405079)) (lf 15906480325) (lf 135805726957799))) (node (node (node (lf 756683911430455428) (lf 62129856716849) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611218085) (lf 3309933) (lf 11611218085) (lf 11611218085)) (lf 68723570860085) (lf 6376022039)) (node (node (lf 14161191059) (lf 7382745150) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 15704342533) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 101715631349909) (lf 3277083) (lf 101715631349909) (lf 101715631349909)) (node (lf 797232803100295312) (lf 16643981329) (lf 797232803100295312) (lf 797232803100295312)) (lf 44535120437257) (lf 123709622460577)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119913) (lf 917576) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 136355080093864))) (node (node (node (lf 1679493) (lf 1859763) (lf 1679493) (lf 1679493)) (node (lf 15503532199) (lf 3506547) (lf 15503532199) (lf 15503532199)) (lf 103916399665325) (lf 1794139)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 12080021511) (lf 11611234469) (lf 11611234469)) (lf 9445602264933327044768) (lf 8265136760400524181660)) (node (node (lf 10404224882845128286226) (lf 3408169) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (lf 12175328519691929477186) (lf 1925347)) (node (node (lf 53330676293661) (lf 3359055) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622809) (lf 126458870415456) (lf 16711622809) (lf 16711622809)) (lf 62127843418185) (lf 1071986469458690250)))) (node (node (node (node (lf 1335443) (lf 16980484301) (lf 1335443) (lf 1335443)) (node (lf 3422855203) (lf 3490139) (lf 3422855203) (lf 3422855203)) (lf 34638576050203) (lf 14295916739)) (node (node (lf 1695879) (lf 141303956185273) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 57349) (lf 128104447402149) (lf 128104447402149)) (lf 35738356244511) (lf 120410684874907)) (node (node (lf 2080579607) (lf 3293453) (lf 2080579607) (lf 2080579607)) (node (lf 7449600047) (lf 16643981319) (lf 7449600047) (lf 7449600047)) (lf 42336097181763) (lf 778271)) (node (node (lf 4093911069) (lf 3522869) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 128654940913716) (lf 103916265447589) (lf 103916265447589)) (lf 7315529805) (lf 129757540286628))) (node (node (node (lf 319495) (lf 7449927759) (lf 319495) (lf 319495)) (node (lf 29139809902627) (lf 3309923) (lf 29139809902627) (lf 29139809902627)) (lf 102816351084699) (lf 121510330785989)) (node (node (lf 1812111379) (lf 141304224653501) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318601250) (lf 12885426181) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 35738356260921) (lf 53332555767885)) (node (node (lf 10330428900450345598996) (lf 3211543) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737416605737) (lf 14227767313) (lf 35737416605737) (lf 35737416605737)) (lf 56630151028807) (lf 123710025212121)) (node (node (lf 8117414157133615939732) (lf 3309887) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16577454247) (lf 119859653066816) (lf 16577454247) (lf 16577454247)) (lf 5436465227) (lf 135805324288167))) (node (node (node (lf 237573) (lf 13577312605488510795824) (lf 237573) (lf 237573)) (node (lf 1368103) (lf 3342703) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 188022797254678)) (node (node (lf 12013756563) (lf 141304224751809) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 16643981317) (lf 3288703019) (lf 3288703019)) (lf 141300197744801) (lf 139103053766869)) (node (node (lf 119309428072601) (lf 3211553) (lf 119309428072601) (lf 119309428072601)) (node (lf 1466419) (lf 92369177608216) (lf 1466419) (lf 1466419)) (lf 1477220814650114056) (lf 9445746397716005191840)) (node (node (lf 12819095707) (lf 3342663) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023577) (lf 123159530176596) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 59930565173323))) (node (node (node (lf 918828892453732484) (lf 2040055) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15503581351) (lf 3408249) (lf 15503581351) (lf 15503581351)) (lf 139100906021021) (lf 52232909905995)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 12885426183) (lf 12685025453) (lf 12685025453)) (lf 5033730115) (lf 9298167940976408625308)) (node (node (lf 102814874558611) (lf 3522857) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 11274879016) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 87046201075363972919820304) (lf 3342673) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 101716973658265) (lf 138553498501216) (lf 101716973658265) (lf 101716973658265)) (lf 101553901283135817486237712) (lf 1071985919098699946))))))
set_option maxRecDepth 524288 in
private def p2472455 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xf12680cab319ff00b40148ca5994a0a5265dccbb12f533de5538a9f11aa234c2e88cf699f309641d24cf58e022352654c8250f89328640f807e84d3187467c40618236072409b80611566097c0f5812d005a00ac1348adf07ea21fc64d83c707922adc1af837509362aec67a8395132e24044f18ca919422b4a67ec58b0d5132a601780290fa630bc29a8ca899eb2aa4013844b08ae11345718abf11be22a446388c909f216e41aa807f0dde1bcc3384ca180be2a9c016802b0006000454f8395132a242c4d48a0d08460c54133896f12e223cc47b8953124e05e464e809284d309a4559825f00be000c0008a9f09360c6c133896f11e6254c0bb841d082a328455b836d07ce0f02134cab304be017c0018001153e33d466a826915a625bc44088f319d2254c55b836102ed33ee0fc8acf11aa1c0438a8acb19f31b543514cf79082024a67ac02d00563354569888119d233d24cfc909133d33ce6798a0299eb33ac55b4cf3920233c653f888899df121c03f4ced805a00ac675c88b14fe2a4c4cb839099d30db41f383c699cf241c5044ce591be22a2671c39119c3282466fca37133933765498a0299b710044554cd98ed2335e41a87aa99ab2b6c669c82b11a533463d58ccf991e29f2666ca8115062992665c6b1116d32fe4f38cbb94d22a1263bc8c9088e231c37785b918ed32ce25084cc99472a840138c9586f20ddc01248fb954e000c54f809304d6249c41bca7b12e1106646f838b87e2229a030c41904be04dc0e4811b00be2a9c016802900022a7c0308adf10fe0e2c14c89771202265c47d8abb02ee0dd441b8953079616f4479849b124a024c18e88d291f7326c6628ab68aef0d841c8438b84be23ec1878c9b156e017c5538001153e15dc049892511e6254c0bb8361197a0e2c60cc42313ef242c4d448fb90fe32fa41bc3750e260f2a2bbc5bd0aee2afc2648cb28aef21fc5548aa107e20f2425a84b3014d018609b802d005232ec09b81eb039205b408d8aa91542017c553800300022a7c1878577157605dc1ba895311e624944b7888f012609ac53e85bd121628345208061193a20dc0fc8acb15ae2b3c3898449059e029c39181e88e272aa455084b9096e029a2bbc30f083204dc0e4806300be2a9c01780290006000454f85770126248c492892711de23cc47b895d13f6254c4b8888f02f209ac53e8a851216241450689e70e2607e41a286010ac62b0a389c61300be2a9c0ff87030cba1ea4468457783921c4c2bb84c90996223c53e890b13522834520842310d221ac64a45779946018618781c900c6018402f8aa7000a00044fb8a0d148232740bc895112a6255c47788f311f625744c6896f13e607fc1a58837105a15dc60c4713861e017c0018001153e09ac4b788f312a6223c0bc8a7d0c261c4c664c90b141a331e32e85cf11a133161b08cc3805a00ac1c84cc187e222a265fc49b09920f241f88abe997b0cdc0f5844b0996115c55f8ae307e2237c27c4cbb85323296652897a9973157c65bccaf12f932d63e788a499672b6c658c83111a532be48389e8995720544634c958a8a19742e887aa93bb209446d4987904a234a210c927083f29ec4ee441983920c5464a84190842107c12f81370236018402f8aa70006000454f898702f2184c655838b121628345378c9d012624944798983057a1da44364cad958615042af4c9d8c261c4c2a2865c871700b4015899514fa0e2c64e8ab699570c545538003153e09ac4b888f7124e024c38988d49953157c5614ca78c1a18d2652c905150a222a651c90b14fa222a650c02d00560e2c64fc88b18df31bc4cb4c97805e00a464b4c99890a13e24c3c31504be04dc08d8061154e000c54f895312ae23cc47d892512de261c04982bd19322adc41b8a41121629f464ecc9b111e2b7a64dc36d10fe0fac1e34c99826e00bc016802b00520e2c4cb890113c62b0c64bc55f0b82158a41bc003153e09ac2a28769106e1eaa64ac06100be000c00081770576255c52d898699270d8422b838c99232654647ca9d148132362da807e99172034407806a991314c432483ab0906321e240807e98eb16ac63a4c8589fe16542b88527190727b454589d299031e743cd85b70a6531e62f28c7898ff0b443ff4c7d84e21f4c3e44c7b90fa21ea526ca8f153a293263cc333014d31de17d807e98eb16b44624c7390f210d43514c718ef621ea637ca9314fd31b65348a46985330a40084c6b989e1aa2634c0e50c65319e1c68c65847a1e7a631c44303ce1a8a630c18b0d45317e32f863318a7314c5064c5d8a822f4262dca7f01de24044cb838e98b31df443d4c5791e603bc478801098ab2404501863298a7242c5004c518f3e1e643ea825c989f18943118024989b1b8c03f4c4b88fe30ca624c37b06fa0092623c7f90ffe0c1c2d6807e988b2a344af4c43924a310603588f3123130fe41387ac987b23bc0778c3b91da004261cc7830b161ff261bc01100d623b461aca8b122d30ce40e881b00fd30c61b7846f088530be43b8873183930b623088b49857161428d4c29812623c45468924984f24940494c259166308e4818a94984329bc54e8a7c983f144c28787f6983b09dc3e4439d84a60dcc1ce80250a5e194260dc10f0ca130662a287090be6174a60bc18d002601fa60ac03301a606b40c6809500fd) (ReplayFast.packedGroup 6 0x36a643b87f89b4f21fc6d2ccc91a05368e4ba82949b1f00a401581451292240c5188adb0e16363a6d0c87f005a00a46938c9b06da0fac24d825f1156133c2258295074a0a7c5594d9f8936349a6ceca03152628ba6cdcd6f13c93286554802f0056009c31c86ab0d822b8c46488c50912121c6504d97932e280c1c88d7b90d618d26b0cac31a9717ec2b14c6b87d622aa4bfc485119125e6484897e882f20fc46841c9950625e2030c061039205b408d841715be31ac24d8d7b07c20f641ef8ab3156e2afc1b68d0310de30c455d841519470f344428a7f1202280c5488aa9004e34e45638259074a1204241807f090a14c4571879f100222d2635c16d19462afc6bd83e107b22acc55b8c6b11022b4c02f8aa700022a7c46988d5108220fc38a841098d72aa45508d0319d212cc25a826f04ee029c5698aa1004e234c46a88350e021c5456b8acb0b1231aa651c02b00520f7c6b0441780c205b408d887f082e126c6938ab71b2e2afc1f88d89078a2aec1af88791946352c20a88a71aea0f546ccc7d51565352e016802b11c6237c5678ae308ae352c1c94c23984626626cbc49b02da0f446ba844b082a2aec6c6c375088535fe6118a04882f046c0e48061082e0f3443f8d8d1afe365655b83d51566364e3ea88a69aff21fc08d8c9b04be229c3ea8ab315860724017802d005223546bf865b19720a4a6c8c7cf15a532b601780291a3a32b45694d8d9b1a36126c7c73b0bf62b0a6c6c41707a20f6c55b8ab31a7a326a6c5c6671b0334e45634417805200ac0a2894b120a25ec4f38d33156e35d44a38901132e21fc0168d81157e0fc46c48abb082e0e426c4c4ad1939361e13b87c49a6700bc01680291936097c14a8d3315853606014802b028a252448189c71b0134d664d825f1a69361655f88e31b0735345674d8189a635fe02f8aa700022a7c46a88d30e3a1c5418984109afb21044694d7b805600a46b045778aee2ada6bcc7071aef20ac4684d75805a00ac0148145072a35ce6af89469ae30cbc0534d6f920628c26b6c3eb115135ae6af89c49ad31c3c6b3c73b1acb17144684d6387fa22a26b0c145129a241c54388889abf2a4c4cb4d5d8bf62b6a6adca871ab328dc4a64d57910e35564818a8092a32a2c4a84d5395022a0c4e34d4791aa17444694411812605e44928063951a254a030c1c9023604dc030806308211c4e1ba8d46882307ac3898acf0822354624d8d4c9a9f00bc0168029052a2b0c559855f0a8234745694d4d8e1623526a4c7790c3e14bc2bc851a88232b3c55f816d005a00ac2088adf10fe0fc469383c507922adc1af887906ea328c55d8d4915c6115c1c88d4b9332240c54a88b5116e2b6c35586b110062b2c56b858b0d4d352655488df09e613dc453848706460a841ab4411957e10445674d4788ea110a208c05f154e00b40158001153e222456d8a7f0e1624044cb88d511a20c7c415883115a6024c44089251a0623cc55b895307220e5420881768e2707ac02f8aa700021cbc0ff895d11de248c4a8817702f21c4c694c7151993126c46a4713957e00b4015871315be0fc44718d2709e62adc2258d2907291c4e3098aa7153e1c4c38a84a7012622246648a7c9a5f20c446847138e262afa675c48507ca13ca389c713110233dc5694713805a00ac6818ab706c233aa031c1f900c204dc0e4811b0e26132426180629a5b0a3c5594cfb88f6110a031c49b005a00ac014806311122b7c43f8d27156e0e544cb890112ee0a3c2508ab315760fd464ec3750789018e24d816d00c6017c553802d005600a40008a9f14fa29fc542890b12022414506899714062a444bd83951a720a3c55b8ab306da0f9c1e2888115a612842518abb02ee110c4a8895308f623bc4798ae31446249445b8093193a1b3a389cd2f03f22b3c0308137039205b408d8cfb15be34b45718adb1a6e1c4c55b4d458e2a235269bc02d005611841ca89971a6e2662389cadb00be2a9c0008a9f193635042288abb02ee1c4c4a985bd11e624940498d439066234a6a0cadb005a00a469e8ab3052a0d1469fc97b099a24144e44d3d84ee34ee66a8ad29a7300bc0158d2a9a6f240448189c5152a234c2668855116934b608d802d005623746968d37156e0e441ca835f06c2112c55d8c779552009c63b4d3791ba34d643f802f005a00ac0148c9b07d622a43338ac71586182c31a8a03120225dc4f182951a67157c559854104ee2b4a698c53100fd34be08d816d026e01840fc8acf0392018c02f8aa7005e00b40158a9f19f62b7c6938ab71a5e2b8c2308395132e26644ce89011206241c4e28a951412234c46a84cd116e195c38e8715062618d404986cf12462a2c5114d2f8236349c55b802d005634b41ca8391089611341af8443157534b646e8d2990fe00bc015899d120e28246948ab307ea22a43338ac71a57182c31a4d29932e24044bb802d00520a52693c87f06da0fac1e24cfb826e05b4017802b111229fc4808a0311aa195c38a863515962b1c30e8cfa9a4b114445b4d23920a25ea690c8c9118a122c2468ca08a5714ac3264d1f904201fa68ec7d31a37101c4534d198d8218e268bc83f1a2b1c3c4684d138e022342688c8b71a1f29fc686ca931521342e4808a91116d342647188a4994f00bc0158ca69a0f0ff44534d058e0e2352681c36d07ca)) (q (ReplayFast.packedGroup 6 0x128455d887f19391ece6508061156e046c3d98abf11be2b8c56d870b18ee00bc0168029158617ec2b18d8913c62aec48089971925241e54a88b28f67018455b8001155e00b401587b30cd62b1c5618d3919aa28244808907145e267456d83950bf6264c38584c30e751ece43f8ca111562b6c3d983751576325e2508d4c8f6721fc08d802d00520f141e3849b04be1ecc64b4cf7952625da66ac02f005a00ac6cb4ca180020fdc557490595062842030c061157e3354482887f1ac524160008aaf023619ac3368ac7159e24146504c5398a61972674ca9d141933560308abf0236238c567870b1b4d31de43e8d7715a526a63358ac7158634e436085fb140a35bc39a4905940e24144d440619946046c01680291b3e018456d8ab3068a31dc14c4ca380022abc201811b1b3e264c455887d1a75264e3368d82929b0d1414c47b38fa6334c56940618fa634ea000c11b00c22b7c00083e107b20f7c5598ab7157e1ecc1b683cd10de328c446c44b19f11ece6748d0304ee126c69d400180c22b7c4c98ab7023e0004446888115a6017c553802d005600a44448a7d14fe2a1c4858901120e29044cb894d072233140a2886919aa07fc4ae88ef124626dc67b84ab06360c7c3d9865b11a133565538a9f0e1635344688417108226f604984ab1252296c4de499380c200044468abf07ca2204569887315be222453e890b14822b6c08d882b19a6234424d865b0782240e12f87b0911b22045698adf005a00ac014888d156e222453f8a871202241c4cb894d072a264c0a2488d95be22045698aa9005600a4013888914fe2a1c48089071406253469c8145158e07e4567888d12062b8c3748d20920722244c981eb1502240c5328a7f12022a4445b86ab15b620ac66988d109921c0443185eb0ec1223656f888115a621cc66a8ae3111a2b6c5598cd307ce096425083a508f62aea66ac4bd115e239a4c9c4c319a900060308adf023e046c0008992988b31145124993957e00b40158029111229fc5438901120e265c4a68145132633fc55b499391122a14482897b157e017c553802d00522a7c1b68d0307ca126c1e388d511a6353412f871d03fe257447789231a7a024c569831304ee34b2479c769000715043d5400180c22b7c016802b0052222453f8a871202241c4cb8a03129a34e40a28ac700020e441ca835f09862354469871515962b6c30e882b105221ec569877d15ad00060308adf111229fc4808a031a722b1c08d8ab706da000456980030936235438a8acb06d718743ba887a8003018456f888914fe24045018d39158e2adc1b68a7d121629bc08f811b1a7a249447989930002000c24d88d50cae1c544368acb0ece187443d400386da3402000cab706da000c000836b094223544698715106a2b2c56b861d1a971ddc43d4cff998a0e4455d835f1b1212b41f683cb1566097c67f488d87be00b4014888d150a24144bd8d8f053135062e18d649a7b0db467b849b1a030f2c1e2825f07ce3402699c35309dd346601780291a953306017802b1a3124b61b7846f074923fe04988ff125926a64bd89e71a65018643f811b00c20f3409b89a91b2a046c03083cd026e26a465e8d35159e2b0c3338ac71a4e126c01780291a72280c48089e3198134d66a88d26997b21fc4544cad88ae10924d4c3cd10fe00b401589a9156e0f4455f88e311be36245678ae315b62aec385836108ae0e4c4cb8901158628bc4f4c5fb0e7526a66938c9b0936361424d83db1a7a2aca47dc70b1aed15de5208a9d13c10186014802b0236018408f8d4111f627a455f83f110fe362455d8577028a34d455b83f110fe362455d8361005a00ac0148391132a265c4858901135225dc4f18d4f195a097c55983c90532126c65e84249a6b046c030811f1a8223ec4f48abf07e221fc014802d1a06326c24d825f1b26325e559829518ef362c5614577805a00ac4a3894b120224144cb897b13ce34cc2bb49e9805a00ac4f481f9159e199c5638d35156e34e45048907133a0e541c8844b08c211341af8ae315762aa40138c77118e23240d885b91a3d27a6017802b005205144a289471296242c48089051432280c4bd89e71a662adc6ba8dad08962b8c46486ab0c722b1c33386df159e2b2c30987030d0923ee43f88fb192e07e456781eb10fe35b455b802f005a00ac01488a907ea2b0c5598d8f053225dc4be8901120e265c50189e9072a158c23085eb15c61d9435586e90c722b1a6c7c34515b5362e017802912fa241c4f48cc191aa196c2af48fb90fe23ec64bccc1157d23ee014802b028a252c48289e712f621fc017802d11520fd45618ab3192e157c14a82990672150447d4d41805a00a46c78acf11c6237455f8ae315b6362c6d08ab71a4e326c1b683eb1b22126c12f8667158e350469c844b0996280c1d2890112ee0a3c12c8ab29b4321fc016802b005211841ca8d37132e126c25084c912022aec4bb8375078a0f2c1fa825f1a59364643f8d2707d622ac24d8cd51b21362e46e8ae311c62afc0158029028a251c4a4894b1202240c4828a03138e25ec6d68ab71b1636826d6c4611ae936ae6a88d029b1f21fc6c781f9157e237c1f88ae315b636243858abb1b56369c55b4dab805a0d8422b8c93132a2664485890313522a54212842911a222d424d82b3104a20a440083c515ae) (ReplayFast.packedGroup 6 0x20044018b510f9e1ddc753c8510fed3a96087816a9d4702dc05a8ea1999213da74fc88916b1309661288869d3b115c6e44e9b895a2cd262cce2110562d4462c8b4c9d33118474bc737116e3a566868a2e9d270fdc0b44e91904e1da43d54e8f86ea1102746c10907553a2e12c87d68987130c39b4e899992110a743c36d16613a1669e87f69d07110c59a4e819aee2d3273fc09700de008c3c187ff10f60dd41694e7d86ee0b4a210c421012539ee73a8d6f110939e60fc87369cef03d41c84e758bf61cd2739cd7716a939c65418a449cdf03d4732cdb91115397e50c8a6f0d0621b446885650ece1f8c41287f716a1317e4158829169a2d443be87f69217128446a490186da02d46758b3911aa128467d8b348e7f1c043558099012a1cac396873f0db21a4462f890b1cbe2d745ac8b391cca222453f8901152223546d988b709361284598844b166a39b61b684429cd70fdc3384e6980de2ab4117825c9ccf283c5498a709ccb02d405983cd07be398e0b48b289cbf397c5a0890b16b2317c3558e631652221405b80b514fe24045018a911c6a03d459883e509f2112c24288b716b9398e05a80b302d2058c1e680e519e638d272fc099012a397a730c3df03f2222439b8d6f9ade2a02485c099012a242c72fc7410e55242e4858cbc9cbb112c45b490b96821c043558dfd0e82242c72dc3f71651395e30587cf167a2d342a08c5398a638d2485cd6d1662182c07a8e351402242c506887f114a197472a87cf169939562a08b3c9ca70d1414b4dfd813202543954c5f81320254395811b1682182c38086ab016a02cc3a08e551662317c5ac865f1ca6283407280f512162ca453e8dfd02d5317e5a086ab0e021d0472a8b310236182c72b8b2901ea317a72bc0b5016601b4556812507ee04640b54e559caa395c6b68b589caf046c305865f141a242c53e8e5706e604945948dfd075209645968e5987c2222a72bc0b501660254576812b07d205aa72ac11b01ca394a6b6c87f1ad9394e3058c5e9ca333a453e4e4f81ca03d41d38b309c9b025403680e1031d392e04a8aed01ba04aa723c1691216046c7234e499216391e506865e9c8b0d1442e4e438c1618c2720c3f51b5938fe1fa8e3e886b10d40c64e3f816e02cc6d64e3d87ea0f1a71dc3950896232a71cc401114d38de38587349c6b182c3194e33816e02cc718c3cd1b5930864368c21111538be4428b589c5b09f43e64e2b84fa1f22714c6d91191389e4148e258942234a711cb551c4320a44684e1f8b1e1aa270ec4a11a09386e64f839493970f7c44549099212272a70ccb551c2f20a47094e15904a384e38588d09c2320a46e84df987d637e2707c5fb10b538362fd88649c170f9427c4e098d56194a703c7010d4138165a48e038d8222ca700c51d0ca537fe40088ca9bfb0f344454dfb8c1e184461b4df986da0e926fbc37106e600926facae9155202a407480f3186d37ce22583a49be323446f7c8250f8537b624d83ca91e32a344784deb8bf637a6414885a9887310c0494c358e16197a4b6c06b186a25b24b8c5770ab123de049892711ee25c41334de78fda1fa42cc85709bcb10041584de381e20e3a6f0c0f51a55377e520890b1bbb29f44424ddb906a1eb26ecc8350005375e12f87ac9bab0f4c1b0844d0719374e38086a2922f245c0354dd18936234a61dc7010e0e30ea6e7c0b7016a0f346e6c4ad09dd372e23083d31b9336dc45b4c25984a2a026e3c60b1b8b03d43194dc387b2222261dc6a1168923be4778c3a9b83126c22584f49b7f150432e4dbd984a28126ddc4f9167136e65438ce70c6536de6ab8a949b6b22cc69bcd37152136ce23088b69b6303d41c7456f8126210c4958a2b14b915ae15b82b90d0a1a0c0b881750ade15ac61b49ed8942235a249ca8b13d912462498079092136be30e86a29b5b09dc1574cef891233ba6d3c5b30b5e1e626d0c3ed078536666cc8d9f8dda207c4624d999a3e231446386ef19dd365e63a858c9b2b16d42994d8f9b0a207c4108d8e9b231dd43ce4d8f989a01fc6c5c4891191361646288c7090e31326c1c3d51aeb01340a24c4d8dca31326b2c405042205a267bc485074d265e67b89969ac31c0469e4d5d86da0f126a7c7cd1a7b20944684d3b87a6222269bc9011a5b29fc4424d219aaa22124f3ca6913cd34061b683a899ff20043cc4cd599e634e2651ccdd14fd3286181807e993b100c45449a98806229a3d9c77d0f85018656f80610f6621fc0008aaf13520f344544c7784be0f1a4d4c02f005231da4c9c90b141a19723d9c06115be327443f83cd023600bc016802b00521ecc4c98abf11c6237c5678ae315b6362455d836108ae0e4c4cb890113c635824c9c3cf1b311ece1e68001155e1ecc55f88e311be2b3c5718adb0e1626a445547b3879a000455788ab0cda1ecc5618acf140624045178adb0bf6264c38584c70e75327655b8061079a2b7c0008aaf02362aa455080271946227464e8abf1a4e1f5426f805702d132761e68ca3113a0004557811b15522a840168029004e326c12f8adb0faa2acc1a2829312ee2404501805702ce043c6c0406195be018443f8001155e0fdc0178029115231de33687b315862b3c501890113c635742b147b38cd63602030cadf00c22adc08d8ca10f662b3c47188dd157e2b8c56d8d370936))) (q (q (ReplayFast.packedGroup 6 0x22cc6d98d250a3a2d444008b31166a1ddc3cc8ea906de2244349887a9cb7283452086610f62234c08d825f0936128459a887f1c330dd41e54df7914a39ac4534c4f955a2bb46fb43999c321f3c1cc8b490efa107443e809700de2ab45768e5b16ba20543cd8e150efa1f146278e7c9cb738645aa839916921df420e887d012e01bc0368aad15da01c435588af0dfe187459e8a058e1639d45178a93152222cc4688801104a39f21ccc73f1c32107436c8b5d0daa2d0430587cf0efa21f404b806f15da02643558f0d104a3c4c3a688e311562ce41cc8a95150628147808e5a87332ab457688b31b66200459883990f353c4e05c80b7016a2ab457687630cda2ca44538f01140a2a0c54a88d3116622dc24d880108961e6c27a8399167236cc5984f01955a2bb4319863101ea14747808b309e2335fc3184f0f95062812786c77d10fa1f0c2a580230c46162c3ff86a905a610fc43d4f0b9b7a18c2784c85b1d06298a783c70b1ce93c1632d8560989f08ac6274e198eea3862781c2af165938663e7807100de3864411887d012e026442787c315da02642a5850d0f31386620e86d9169238645a84f018f3a0e661cc8253189e21ea4a4ca8312913bfe1a284d29dfb118407a83d11b662a545418a0513320e3c43586329df72a5477cca8313c93bde0cf87369deb1ddc3cc4e7d90f61fdc3fc858b1cf93bce5568aed004a32546384e1f8042036470f47f58fea1122778c09500da3ba2777c8270f553bb640a8ebc992b2ab45768c949dd7025403683751dd30de40c64ee7909e1f32772c7751dc70db443d4ee1955a2bb46fb887a9d072a4c7414edf83f21cf276ec5411d9719743d58d1198da284a62fc82518bd31660b18b28950336cc59c484d809a0a5237ec44b1a211bee24d83c28c771f3c3e2441d968a1cfc05c863b016a01b4038884d0df61d8c37e86ab083a112c38a8b5d00de01b445b8a9515062a0446a88d1093622145ac88e316aa125424c83751d7621fc6938e4b18b1393644087c2883b1cfc05c863b016a01b4038884d0df61d8c5ae8b450d56393459c88e316b2221453f841d15262004741ca91116539365a287150e7e02e431d80b500da01c442686fb0ec612f404b809500de01b446a849b09422cd41ba84410886063c726801f05aa1ddc43d887f11cd21364268b3c883b1c543098a7f14fa2a4c54e8a1b0839397e728888e909b21345ac8edd117a23045a286ab1d962d243748b410c1a221453f8a7d15262a7450d8715083b397c34288d506be05b424d841d1d053b2e5ac872f0e0e3b2c4754edd909a2d6431d8b450e7e02e405a86ab0ec62d245aa8b3d1db71c1c73d4ed98a6a197276bc86314cf29a45334ed591ba1d8a4bdc7071c412136426897b16a22d545a28ed18e2a388272bc51d167a31262a085fb0ab125ee04b806f155a026403888150eee1fe43fb858d0046143c28c82d30f3231441b7847b10f62244463484d8c76025c037806d155a2bb404c8071109a25ec5ac8e571da2214443e87cf0f321e6c4528e8b11ba1bdc297863f0b1a21ec3fe8c4905a53b4604b8099109d395e04b80991cad25ee4268097013225ec72bc815109d213604b80990eee1dd4426497b96aa209431d8b450e7e02e405a806d00e21aac7688b4d1cae2d0437b860d0ec6238459c897b0a3a3b4e4428ca30c6125ee3cc879f0fa208f459e8b2d07ba0d144428a7f150a2a4c5348a0314ce25ec31888630aae0a6272bc6e91cad3b4604b80990f462142745c09900e2008c116858d0ff9395e5a48cdf8e0e234264cc77504b21f443ce4a099412337c1c749019d161e7a31dc90116b201c4036863b0cce1bf459e866d16522d045a286130e9a1aac38a8ed1166232645948097012a1aac43f83eb06da229c72b80e51c9e0ea423d878b10f612ec7258d269da303d471a8e5714022a74506865d0a6a150443f8b4d0eea37c264cc0b7016a0ff464c4627803e008c3134901968a1c544804ecf8fa21e62493c927012533462a086609917334444249539a6e3b0a480c63b168a184c57480a915521aac480888914fe29f45498a9d14062a4450d8a71141a1a0c34288d111aa197432f831f0b9e073c28280c5012624945468953123227bc7678b410dd22d7445988b716aa06646454ecf9c6a18c40cb859502ee15cc20e87e310d9240631d874d168a1aac76883cd0c2602dc05a8ecf1506287434288d502da126c27b8b3907a624045984ed1879a18ec3a6806d00e21bf43348ea316520f7c59c4ecd8236058231dcb4500da01c431d86f69d8f3b1c73a4e7f812624a452d8943024518ee5a4863b0d563b345ac8b3d0e06184c04b806f155a2bb45aa85fb0e6a28c45178a831526284450d865d0d06234471085410aca20945a8887f169a1df473f887b0ffe39f66248e7c9d9b2d2459e87071a423b32767ca8111093b363558a311cea2d52765c0b7016a2d5473a8a3115062a0444788d5079a126c2774ec9906a2342763cd6f111d38ce1f08e3316593b1639e8a35946e28d2761c80311653b06010818b1c3d293652687e89d7f343c45d4ebd90f2162c61c843f0d513aee05a80b3080619ac7524eb98a6a3ade08d86629d6b3abc39b4eb390021e6a758c457116d3abe6748a2c8e7f1cfc04c80950e561b543964ead991e2a3a755ca9d14c13aa65aa8099012e) (ReplayFast.packedGroup 6 0x7f605681fc81f700ac07d40fd805603f21a3c0af068d09160168244848f00b41234243805a090a091c03d0245099e01f826684d700fc13545478082151a293c02f0a4d32160178c848a5300bc29445fd816217f263ec78118f901460148050809f00a40274601816218022ffc0b10bfd014e014805281f300ac07c4f5791be3d5a7d7c3fd12593eae05b8faa9d570fe47554d95806e365271fc7d31c7d152e024854a8a9b01242a6454f8092153a02bc04300ad181e05c86068c0b02e430241138066044a08bc033022d04560198114823300cc08c4357816e0d5a1adc0b706b50d7605b835c842702d410940558086015210ac0b5042931e60248c78825701140954533806e14ca1acc0b706b1085e05a82168503011c140425d806a0972523c0b5148d39ce2d48e729f5b1f5445548ed8ed61db4008824311da2a2c4b24fab85ea0d627d4c3751e4d3e9e0fc83d1099d3e960de86ff1f4701f424c4fa19052234a7cfc5890d413e7673a8bcc941b12b45064f9b8b121df442287f69f3314343e44a5394d2294a7c4cf8911113e5e380875c9f2b097c29a87c89f27095c1584f918fe21e6a7c7c7f30d4d266654189989f1b1c545ee4f7584ae1e6a527ca93149d34760d584f2924b21f468e49199ef220ec0498925151a24647ba880b101201aa7c5c8170fee16a43cc4f89952229fa7c3c1e108853e1661988c69f070b242204f81834a22da491c92301253dfe2be87f69efb0bec16a4f7b8ac2158c27e85289ef31b1c7bbc469116d3dd645a88b308d2119c362806a9ee71c4446a4f7181e211a41c74f6f834a0e3a7b6c22d0881247e0358a2b123d3dae38a86130cb93da66908a649ecf21e42214f6590021e7a7b1c80311693d863588bdc9ebf279c2b04f5d9a1a283a4f2ca8313ca158279acf3510b53d6e36288b291e323c40084da99b5211024ebca7b13ad3d66167844093ab2a344ea4f5788ea231a508ca831422197a7aac5350cc53d4e11a823308813d4616a84409e9f14d43e14f4d8d6222ca7a5c44b15232a4c54888b49e930bdc2204f479c262f7a7a2c7071d913d0e16884409d5709644964a4783aa06ac10a4a0d87da28341e0825f1d5621fc5f3888117c22f342a08885150a29a452387b11e7720ac5f24c8b8a82322a506cbe51d56046c43f8be711022f844158885150a29f45348a9d148e283479c854117993ce679c87aa9d570dd41f68f3b17ce3aac6c94f29889622d2755c3ed1e5129067558a409e8335dc5f24f3f8b0e146a79ec61317b93cee1f68375078609dc5f0825f1b12046c4428a8514fa29a454e8a47141a2f342a087af1e73219c3304f3790ba3cd645a8f339a1a298a798c25f02360f02623c449088206bc6234f2f88de13ba796c80110c93cae40a87f893b72a2c4ed4f2990fe238c5f28bdf1c263534415849b17c23c9e13b83c29e4b09f41e54f238c3a1b7c4648daf07931a8418381af18ea01fa1e0c3c910e60f026c3c8811b0d3c862a08f1d9e3a221278fc8891e3b39443314ef7952a28c43638ef7116d3c6e38f88d49c571e044408e2a99672e145fd8baf068a32ca78cc4b918f13c5e37986f100fd3c5637686ef00fd39863838e608e131c2439d8f138b821972786c4e309b20f0a783c07b00fa123a781c5fb104e3c06401885a9deb0ea41d281b902293aa625a812707893a8e5d984511789320664080370f3929c6538886c9ae3011c6b84e93806600dc3284e7d8d461a9428c858e92472a2c4914e738a1e163a733c86d1cce197272dc033006e194a1cec36107190e661cc8b4d073a107436c8b490e1639ca72bc12f1c690e761ce8b549beb20d47094dbb900222ca522c70b140b0fc4751439d87322d34415839c94070d14432439d9406107436a8b490d562cf45228399169a2cf42a086ab16ba280c20e86d51692281430e8aad15da1eac3b38e5715262a446dd88b31bea39f444888010faa21ec3cf839d1cd1395e50780b501661eac4338b3d0bf6396c3308b2902363a4a6ddc6ab07322d345ae8a03083a1b545a48a051b7637d672b8b3d13ca2a0c5188f069b7737d430e8ec311662d4440087770faa1e7c43f8d6d1cd221ea522ca41153a28b47834a0596ba107450186d516920e645a680b7016a1aac322866b16522cf42fd8541140a219c522882b0f56290c5208a93153a2a4451688b71bea1cf422588a303f236ea522c0b70166228444e8df5152a2a0c4f28a450ac21ebc026825f1e0537d64598ec310023bd45a84a0587322d345018b3d0a82107436a8b490bf619ac594864516ba18743558e5b15262a446fa8a049cfb1d9c735ccff116528162a0882b140a1eaa6faca41148e2a745348a2d13c2284c6fa4a05812e01bc5568aed0ece1da45a888b310021e6444b8a049cb7278c5078a2f1beb158433081350e79280e5ae8399169a107439f80b9016a01b403886ab16821bfc72d87630cda2ca459e854116aa39ac41587b10f561d9c3b5876d10fe097c415860b017202d43b1866d16522cf42a08f131146280c5498a0f0cc2234c08d849b0791280e5018a910c6218cc4598525101e37d2735c60b012e2bb45218a47152629a45018a130c66198407280f502362cc443f8c9b06da0fac45383a90faa094c1404e5b91c62ce459e8399169a2d54415860b083a1aac2a08e5b153a280454786311d86)) (q (ReplayFast.packedGroup 6 0x18a48088b0f168e2b445a48bc120162fe43b787710fc620ec345892702ea23d2808c3d7198a235425084a709522344433888914fa2a1c6748a350cba197c80680410a0e1e942e79013124e08fc8088932a07b0d8481e8b8d1706184c81fca191a5940f61b090391432184c5668b4511aa128481dd029177d40e653f88d5094240b481550378eea1e62815cbc9205640d67108c0ea0670cec431501191ea1f8c80850318952129c621502f90ee0f12816c3d7111140ae5708b592016302a814d00b204f2fbc7108bf0a04321fc810502590fe22a41f883f716c9408e43f866b20430fdc454501f82360f1280ecc971725406e64b8b7ca03323c449f81229ffb19ac7fe5013839e403402084a711a2173c48e89231276258480c86850e6e05c4809501986c21acc357891708a60e4c1ce80bd07aa03ea80bc33703d613da80ac5fb0ac1404e20a81fb07aa0e72808c0c50d15403e02084a711a210840498e7514ba210a210c041094e23442e784210a8d403605880ad0e75402e7fc86f30de240266198cef118d401e24d8ffea00b2d1400e8019003628da801c527002227627fbc5070b8218cc31880ef0aa2166c7fb500186c228627ffcfdb11a93ff620488a89fc73f8c0bb4ffb87ee229a7fcc8c5119212246194ff78a4e274c4ed88ef0eda151a7fac65d0cbe171c46a8ff3894e39fa7f8c25f052d3fbe33888a89fdb0ddc1404feb83f623f44b04fe983f615cc4f989609fcf25740fd4fe58c1a1ab439a87371a8224744b081fb032a067434286331e1e28727f1c063184d3f86309865e9fbf1cdc6b486bf18853f767ee83dd07a62de27eecb7d07ae2e4a7edc70b0e2a2faa7eccbfd0d622fca7ebc2d1188d3f5656f8bfd163e2d5c6078b750e6e1cd40fa81ef1fa717e42f98c429fa3044424183a69f9f0f8402682989f9b14c43cf4fcb865a0cc411d4fc984f61f327e3c6750c9d3f1605285df1f871ffc57582d29bb71da46ed4fc197f21ac45f74fbf904e1f9a7dec1e103192be600b877715f22c727ddc5e710a23ee6050872a9f6f00d401983a88e4f0dc443d47258e4e028c3924fab813e026c3954f258c3e1e0c43d4ef383ca04aa6ccc77f0f85015e059805698fb015c0b54b2590f6193472d83790a5e3bcc03f4b2195c22d6403f4b1d8c3a1ddc297858b0ca61fdc57586a7102e3052588c7830f0a0092549ca93162222ca58cc0370a5e2c2258ac3730c4221ea57cc73f0dba2be2588c8b508ae2e6c3588b98961b308c45a4b09808a011c1e04b05806a00cc1d64b018092011c3e64aa1845a2a8257ec7770ff21e6c11c8aa095f31a3c3708aeb00fd2bd673889050a821974331886702361ebc12f83c095272a4c4594af18eee18742978aed8b16146a575c7f705f61ffa552c1f907b61352550c2f704b92a7660f87770a6216343fb4a93975e1ac45d64a8d91c23662012cadd004929e65648a7894ef2b0453b4a7595ca29d2539cad114e529c65708a7094df2b645374a69958a29a252dcab914b529565588a54947f2b5451f4a3d956a28f251dcabd147528de5668a36951722047924713895a1c4a541c87d18f9029e55680a694572ab45154a2595562892021c031008500e655180389383009c4e04a7b86423eaa02bc03100ad0156018805480a302ac028404f8156013a029c0ab00a5014601d8050809f00ec02740538076014a053caa5014d007600e80a68037006c05340198032029a012cb1d004929e6584802494ef2c040124a75964a0092539cb11004929c6590802494df2c640124a69960a009252dcaf9004929565788024947f2c540124a3d95ea009251dcafd004928de586802494572bb40124a2595d6009204ec09d0049026e04d8024809301240124047808e0092021c043004900e601c802493832a84012409f813e0092022c045004901ae4e0806a8023270400849639382258a48ac9c11229024e5158092922728ac489491d94b6247247eca5b11f923e652d88f893e7296c4f9493394f624ca47aca7b11e9268e53d89a292d329ec4b4494194f6250249cca7b1271244653d89108ee72a343b94a1f951a295250dca8d144927be54689ee93072a344c14967951a259a49bca8d126d26de54589b693032a2c4c0493d951624f24c5ca83131528665498a708a172a4c28541a9952606a2067ca93019d28565498a1a93572a4c4d5495b953a256a497ca9d125d273654e8a1885e727341794929939a24a24d8c9cd1361253e4e6894e925728dc4954921946e24824fcca37143d274651b8a148ba729a42e9486d94f221b24e7ca7710d9262e539886c92b729bc436495994ea21b23b9ca3b0ee524ce51e8772926328fc3b945d393f2174a285c9d10a1524be4e7850a85e7262c17941a992b206a2495c95b0351033e49780ce925324cc06749219262033a049c92b01252476494809280d72484035491b923601aa47ec91d00d5004647e801091f323e400848f591ea00427dac5b900fd31fe3c28c7e991300dc6444fb391122ff270fc6251c3d3e2e1ec8e6e9d83189476048ed805a23b2745c7771f1508c61188e8a9f63209c4794f1980923c6268dc7d51a353c961bb8f249f5322047d44f2791023c9a754c3ef1d5133ee1b78cfa9dcb2204772434b815e0d2a1a4c0af06910d36057834c840302b410041fb815a07ea0ffc0ad03fd) (q (ReplayFast.packedGroup 6 0x299c4d5867721822d6c591836121aa1b4c1c6838f047e435c86290d921a2309a86cc06313060af421480bf02f1435e46a84a709522d6c59181a5032e067486284290e720af46a08983184d1b4e46a84a70952112c22a86d2a1ab209430e8b5d15ca08f41c880e5218a30343bb8aa10ffe1fe42c188190f2e01fc37086528da7235424d88d10da643464188c108da72f2c5718b5b164619dc6138923188225748628c0d0eee43443cf88010da630440f585f909ea0cdc43250d38eee20643cf50d18a3a1b4c5ed81fb0bea433e0268562a18b388460850c187ae2d6c59184a111a623542e88711110e29fc5448d5f135624248624f239e464302866c1fb0e7143161b084a1089a4312791c6df11922314183861d1cb6103c86787011e4636bc3508071013230548668652a19f1b7c462861d1cb6103c46a84a1219e363c711c8151c462d42867c6df11922314183861d1cb62ce424783c9035e06e435386530bbe433640a8e72a17712246778c750b6e1a9c85d8652948b3d7c52290cb8e16409e46890270f9e4326608882b180d1b4e5718b5b0e6e1cec2ce806b14521b4a522ca4521831c2c86050c786321042862c38f084a13347d384cf017e065419c80fb1272249a1e4c8c9118a0f2435150c392162ef2860cac91682242c5de8be51c422f8c804cff90dc61b948044a45948a42fe36f88c9118a0c1c30e8e5b1e46205440f807f035e06e43538653217b177c7394a458dbe23244628307081e01b4522848ea177034c7de50b98606097285bc71b0e32422485ac77111e242d46134ded9bda234a85ac4a7216720f44695069a0d22344858c7cf215f2fdc856c82b17f542ae28e8634a1531b0c35f8c40a14f0f5c839c36120e542963578c40a147140c2934a4b8282253c5254dfb847e09046fd50a193ce252a84fcce10c71282e356860d06c20f5407a8dc51402282c4e6899f0d0a10541c74ce387aa03d46718dc4a13b1aac73a509b8f9e364284cc60f0c2223ba84bc6bf20fd42563e78bc29f3b3e745f2509392162e4a30dc61b11e942464858b7ca11f12a446a508d96962c4c621508b8aa21cd2844c76f0c322862843c1fb0e79421613282631851420e7648bf6a1031abc83fc5f50e6941f628e907b8f3a1e6483cc30504b941de5c69049181d41d61a284cca0e7114c838c241071941be14c8297043609aa832c7350d5e3dea4edc9db13a540461a28aa49b2f20546cb8f17118905ce30d861902e630a27facc090bf62f526cbc8210eee231c18182f90f3e1fe43fe852f0bc2365a7afcfdb1ebe40445f48bf517fe2e945918b5b171e182c35688d50952129c2508bcb1fea304c1eb888914fe2a1c66e8a350c6603d47f24ff59fea0e2a813c8d509420e2c5e550119fb6404481350538e6a36743184993932629f2820ca350e69409e8138b9b1732410466f8b9f104a414a813d02720ca2344412905320db2fe47108bfaa04f23444129053204d419630988d511a212a425384a1104a414c83586ad20ca20a483650658d5a303c5a98b1b20ca2212836cc0b17aa39ec604506b97c638845f25065950e3e2c51a8fe4a0a71ddc40a87f7118a231c63a90648ad726b450e856b084540467ed905320222354250838b172540468338fdb204e4044834c8d509420e2c5e0505d8a3a08f46c85011a0ce3f6c82e8ec920222f52833c777102a231446387990b6a41960de86f6a023184c2a090110cb941767ed905d20c721f46fb505d91aa12841c58bc2a0a741745cb8b9b1732414c5d08b950c161ab432e8eaf9d5e39d282ec7cf20ba41865f8905f9aee2fb282ec7cf1fea41665fd8d7717ed3fd63098ff52022416432e5011941e337446a88d1094220ac8088be520b703d43568632a0b315046bb8bd6a02333a451688d511a2403425484a710562f9458d8fe49feb184c3e78be12036300c5a58b130d5a39d45188a2f1e1e241450a86330d0a1a0c07a80ef02e63fd27afcfdb20223d7c5ff90550716415e64b8bcaa0ab1f3c828cc111aee301a7afcfdb1ebe2e6c5cc861320a24072829c7cf173a15045ca505196622ae48058b9f07161f3c5d08b9d172a413e414904d8ed23b727afcfdb1ebe41344858bc0a09b2d24568900b17f23b248218bf6a0930d141e784cca0371f3c5e948ad881222b27afcfdb1ebd0e2e43f838a9ebf3d7c80d8c97177d40a649c8954a0372d1456690289ebf3d7c80d8ab5165a402c5c48ec9170e410e3e7887d07153d7e64b8f5f20861f3c43e9049114d38ae1158e2b0f8a412e2f2854aa09338841f88bc6a08f34f48095043a0861da47108c029ebf411c3098f5ea08b2f545628b3d20153d7e468882510fe20ac82287cf2026229c29a83f107ee19745dd8b65142617ec0268f5ea087184c1b08e670a6a2344412901320864114415904798122f1c5aa8add2015411656a8b4d1786402c60050439c4220d460150138eea1f3c43e87c2a02318a47ed901317ea2ffc5d28c13171e184c1b083d7111229fc6af8a1520222862809d01317362e6480e8b311572402c5cf904199be40f64148ba0a0770cec62150139fb6404c55a8b2d11aa12845be900b171238845c550139fb6404c81e5039821a1952815c61f0a5e146a809d039142a357c46a84a12056404c5668b4520753d3e4408f4ea0270f5c66288d50942129c25488d110ce) (ReplayFast.packedGroup 6 0xf2636f88c51192187485d83c8a2572e945cd912b1a9944ce7e98734a26321f43e6512f974220ac5ce503da07a2e7a896c0f30289439e46490e7118d44ae5988ab909422e4c804912997422e7c41488d1224f1c2c5cd51259246309c8549125223e3992892c0f301d2148e48b852311e1405e17284289daf1c2c86f46d39ebe1b4c5ff8b491dae42fc5ef4ed7970a2d1c5678b0f06c219dc76b8bc1094211341e7901720aa0e3c07a8b6d11a642c47fd51238eea1ddc868cbf7106a2fe27fdc87f1ff541561e7844d09420d844ca899d1abe27dc67389c5084a108c46988d5099e13340e683190ba2065419f8923184e257448b806303fa05e407a86171c6a168431a5017970a3b5c5e083cf089a103c7d98a89121232ca76bcb4915a2363a502cbfb10522fe2369c3611ebe1b4c5028b8f20aa2ddc1ea8ed7179612846b54ed7a1a2304c07a83d515c62d6c59183611dae0e3c4ca899d13ee339c80b823f0482409c388870f2242309c25384230632234a890d0a91b8a447e307861111e1405e07a836107aa19dc8688c131dae0e3c4ce8d59132a27dc4cd8d2316b62c8c80b84250846235446981cd06321c3c6138063223e360c5ed511f839a07d439881790c22338a80bc49b07e20f545ed804d1b06405c14c4ed781ea112c76b8d4ca21714743ce51078eee1e6a874cc1119a6301a76bc49b07e20e2c27884f30f9e0cdc0f58bdb1822301c6c185fb10563b5c4a550d181ea0f545718b5b16460d8433b8dc314fe357c7919073072208fc88791070952129c86890e8a19708cc1694ff389523fca82acb8f21960f5c60983cf20aa2f2a865c677171e442c8658c12a0ab1c2c82a838aa2172d6c591888914fe357c8858bcb094244668878dd4a217222453f8d5f025a2b8c5ad8b23097a43ec1ce8ae316b6222453f8d5f20e612f4591812d21f6446c25384a9150e28d47918fdf0e1e309c8548923122e243487483ef09362a146918cdd06c2112c3058a1909e2089c19b828f0c62149402850fb911229fc6af90731e462a1c51a823f221e441c25484a7119e3f7a502c6d3140a3d7a6b5c44d1ad5435e5048e34850f28644f18a430ac20a1c3d74a05940a435c87d8b8d22163f7287dd0d7140a0f5c1e78bc90e1623445ac8ae11b1636146078c331052302a86bca0506c219dc86b84bd22164464886888914fe2a1c6af8a3519863c8c839839101ea444c88a911b0952129c3858fdfa1f607ec7ef511b86c2222453f8d5f072203d407790731e46330c5438a35150a348c4d588d311aa1c44387911b21d2248c613890d12ba263448b8063215207ec0bc873d085617d42fc822300a20d2c147511d815602bc14c511b86260c741485119897a0d8433b802d047e0904886888914fe2a1c66e8d5f146a3c8c8899115220e443c46784a9094e3f7c87d81fb01ea43a46a0841710761cd435f8dfb123e445e50c86350a0624c2874c88914fe3374874511595462ba46c7510f91122354387871111a629fc6af8f231356337411f802d06c2443c4d58cdd048208fc01683610d7e42a46fd891f184e286441e8841063224c42818423071218d2889caab0152363a887d105221e183c31891118a062862887c8f911ea255c4938179221144365708b591b1d442e5968ab51b1d442618c842aa20f222453f8d5f1e46337446888d30e221c3c25390e99246249c61389172152148c88288f4a1af281486b870b21d1441630880ef1cc9148e30785230c6143fe6aa89aca1e714743cf50e986c2235425484a709422f2459c8b3715fe2afc4448a7f150e357c51a8f2320e63f7c87d81fb01ea43cc1c790e90896232287dc95d12be248c85490f99a821cd2879cabf15fe2cdc07a8391047e43ca878d0e50579435e1b0867716562bcc5c68b7d0942113444488d311aa29fc388870f1abe26ac791838f084a108c07790c6940b435c87c83cd079e43ec3858a051c2643c446388c5090e313487f838aa20728bc73a50fb90fe229c38590f511a143e686b8e1321f643e438590d721e2231c462844b0d560e744cd8995133a348c6748a3511aa126c1f8873703d613dc19b829104be0f0408d90dea1f3384c38590f8a2031df43fc50f9a1ae43ec88088d5094243e2880c40f118e231422586ab0dca0e74247899d05ba28d446a887f0952129c250910116ca0fdc87a88a6a2032afc57f8b370e6e1cd40fa8fd3178d43ee11e90fb21e2231c46284870732313401b87a121ff1f3c56e882b15a943ee120823f005a1c2c87d50fd90562f0a87dc36111aa21fc2508b3715fe43d445383f716ca43cc87cc81521ef2f147108bc6a1e7231c462844b0d5643ca87ad09510562f1a879c0f5071e26746738a351b8a18e439b8735213207d42cd8916a1e343bc6c7881516aa20a45a850ef902a2b644148adca1db2f144148bc6a1d7097c6ed4d8b8dca362a874cac121cf208462650e58c1e438e3b7898aa1af1c2c86b4d6b81ea3e9c6b5838ea1c31e1416387f8a1af23448488ab5165a2e2c41490d6a1bf182c32f50dd9cea2dfa86dc60b1315435e8048b889e470d8422a8a4581ee0e3a369cf5f148a3c8c36950d5803a006402346d38e161b4a862c04d052d43063f485990fd91b4e3698c12a0f31e743cc822b20f11b4e5f48b8f07ae221c46a84a70952234453f8d5f214e2a1c51a8a8513ce))))) (q (q (q (ReplayFast.packedGroup 6 0xa5a003c4a1093619dc8b289490392001c09c803d007600fc57f814307e207ac27b8337052d04e622b836113320e3c0738f71073a08fc8398cc30392129c2549171152e2a3c54c8a5313ee28d42b488d10272455c48b8429130245f4491413991a2128425384a906c2115c3628f5f0e6e1cd40498c2702723f4c4b9899122f243622b4c4a709520d8422b870f119e249c61388f5188243642b488090ede1f9a8b8c45706c226647b890731986129c2548eb1116a1b148adc917123e248c52b870f11a2244648c915a800f266422b8361071e128433b8007153228d48c0917b000e2a6451a8a8f13ee266483983611986128425384a91222359e3878f5f1a821b147f5873a9223115c4cc839d047e0d841c790731986072448e8093124e309c49d896112e626444888c4121b203ec0fd86c501861cf44c58fd30bea1da41a5805122e1001e22b8999073a08fc1b0838f20e6330c25084a709523ac47bc88b50d8a455c48b8c4111fa26044af893b03f603ec00380c31246262c38787e1085226bc51a8d668fc31f8415e51658cee26b45188a951d6233b44cd8995133a348c6748d5922ca462c020803d0076050c3988662a3174634385918aa31b00ac01480010281462e4688ce908ae22d475886c51ef2129c254867712321e9c6a085cf10621cec8c3824105d6198c8c4c1350531461e48f918594ae20423d3c4a70952247461389570f4d460e4188be4a2cb12848b2918195fe2c1c8bf8aeea2cb19dc676899b1a46265454a8eb10d8a115c45a8f79135a128425384a922a61c2c8a888d122ca1e9c5578abf22ff21fc7fe47a79d621b1422b88b51ef2129c25483611882246412082e505d610a40bc80cd001600344ad87730f4e0a428b2c677158e4592676ca951d621b1422b88b51ef226b425384a906c2330c1ce907322ae08fc48b842913020af43ee8e128a6f33b454a8d550a6e22245ab453799da2a544cc8a99146a2a3c4fb8d55120a3be40e48536a2fb20ec15e453788ae0d841c7853722f71b1c0ce870b0e6d14de4448457073a08fc1b0838f20e619dc8bd86ab0d8a14da8bdcb1f0942129c254836108ae3d7c48e8093184e25844b9899121b21c2c39b88d11c4207ec09c9179906a0d2c8b8c26b052d33b67588f790d561b148b88ced13323be44828d550a6d45de5f3861d0c9d14de8b88361198641cc47e893b08ae0e3c0728c41094e12a44448be7163e1874613870f0ca614745ec85ef22ea039c02691690a6e156a8bac0fb22e7030c05e865ea2e30d8422b8b57167e18748b7c0ab0162222453f8a851abe279c1c780e50ca614748aec563167533b61b08ced22ba00ac0148001198645b64ce8d590281457667689ad1d621b1422b88b51ef2129c254867706c2457401e800900762c7c4448a7f150e357c6ac907322ae050c48f84290e62262446887dd057945766768457116a3ac43628f79094e12a433b916b1336267c6918a8911121c2c709891922ba09041758299009a2f628aec8d1094e12a48ae516b935a3ac43628f79094e12a41b08457073a41cc8ab823f1882247c2148c2713121c3c15e891911a1458625084a709524582676c3610e163c7c8b58ced15bd3c7e020803d1e3e2c7a8b5ceb10d8a115c45a8f790cee45928b4c39d20e6459e11f8c36a2cb1c2c4d684a1094e12a41b0915322a2310483982e5132a10a4674817922c7185c062865ea2c3222453f8d5f20e63104613870f22a1457e297864ca2bb310448f8c2714ae456e4188810a2b309ac148515786c241cc1c788fd017e255c0bc51519462257c8a88c26a2ab327c85351539462255c4a8891d12ba1c3c8a8cd4103f61cea89ac1c50e6d3ece36991351a9a3c6c7d988d3229f20cc5fd4eb3873a22d411e8eb29f673ecc5c28677161e2b3c5a3914d079e2f0446990b107151f961b08a95151e26644c589f7084a108c11487e5057a0194120817901de0e4a8a6cd4722470d8422b891d1246255c8918eb1116a1b243658917183341cc1728c191329448e1b08a95151e26644fb914908493ece5c2836108ae2ff41eb8fb314fe34344d588b50846234c40087dd0566209489187f917f1452e07b8392a2930d84791838f228f03bc0bc514581ee44f61c98633047e447a89dc61101de18ca89ac6d30952129c2509135227644f24accc6d12b1450e38e865ea27b2f0489e8b84998f1c7466351418b9e197289ecb47159e2c3c22b838b17a242c43e78bfb17ee150489e86c90d9644fc4918917101e0d0479b513f8e3a105a89ec60b06c23ac454a8f0f120a39c44c58e350c6219743d8850301de1c74842513b8d823ac454a8f0f19822a3c54c8a35152a241478783610e16182c32f87350cba256c01e8ff6a26b44d45c28b8d0d8234dc7585135894e12a433b9135161e2b3c5a38bfd07ae222489cc3d706c2115c53f8a7d1a1a357c4d58eb1116a429c1ce8f23071e169411f80ef0c5a245c48d88f512b625444c0876f02f244de15e8428a26b128425384a9093622bc20786c11d622a6451a90f9079a0f5c1ea8b1f16ae2f24385912b8e6e234439a81eb0b8a13cc27b892305fe257424b819303f543e63608eb1153228d454a8d5513323c3c25384a906c2115c1ce8f2320e6330c1c7823f01de222458f8b572177148c7afc70f21f1148e4918523184d1b4e7af86d32255) (ReplayFast.packedGroup 6 0x262c34186850b961f8c28481710c621cdc39a859b1fd13d865858b43177e3f6c89541398d823d82008c00706c21b4c22b8011170a2cac5598af317061ac43838d051d6212a42538a95151e2a644cc89051aaa273451a839d071e23444448b8d02722e048118b5f0e6e04bc7f041398c1a03bc4c5868304424652008c0070da600447ff81391d3b3f6c834413997fa327c5fe8db708ae0e7411f8361071e41cc5fe8beb094e12a45a38acf161e103c5498eb10b4a1af4620891f184e262452b871919e2030c8b490891a5e2042061c9ab0185004600386d31a9a004420784a9094e3a7409c899b133e279c54d8a931d623de42d286b115962c2c5a1902316d62f3c02689971882464a09cc0111d3a128425384a906c2115c661839d20e60e3c11f81390d621c1c7588a95151e2a6448289cd146a43e452e80e70e0e403439b9197025e46660208662a1f33ac454c8a350c5246047f3d00d1ebe1cdc491819d1fcd04e65858b4319da408c09c8b6a9d3b128425384a909360d8422b88af081e3a743588eb1152a2a3c54c89991aaa273451a8cc3073a41cc1c7823f11122c7c5ab90f914ba039c8cbc7071ebe1cd46138c4111e2164c30c8682a1f32f245ab8b1f0e0e2dd41f7912a9d3b2fcc6db8b4316162b2c64f8d5722d500461b08457002234145658b0b16862f743608eb1151e27dc21188d311aa351c18c8711224500462508e9d00222f745de870711a20e2c3e78f3b9e762f82008c36108ae1b047588a95151e2a644cc89cd146a330c1ce8f2320e60e3c11f80ef21f21c1c30688d10d06262c2e587e30a12465c2b989f500d62b9c00851978b261cd287cc0ef0d823ac454c8a35152a3c3c25384a916162d0c85d4e9da1f22f745f386b11d3946562e585091851464e613917f8bde14f42b0517d839e07140a1514f8bde14f42ad4fb38396455a061c0bf018610a450c83170fc1001e7d986770da6001c5c28bdf22fa10441eb83cf07aa2ff48bf8bc088232d1c5678b0f06c2115c8c78a95151e26644fb838f084a234c46a8d47032e02fc8a781cd082146460318178a31f0d8422b8eb1116a169449a8a2703360694212838f133226b28becbdf09422f048be83d707aa2ff48bfd17f16d945f62508bc1094e12a45ef8b47159e2c3c1b0917d17fa21fc1c58ffd16da2f44026918b152a266477c90731ee241a43e7871d17ee2fec6138541188217dc2b0518b86c2115c75888b50b4a265c51381a1034a3dc46b98144944f1b3c47e8a26932f090483982eb132e0a628becdb708ae2d1c56783611d6222d48ad917b834a45e664f838ea2b716943678a2922aa01aa003c0071a99454e00d8a3c9833006c5384a5d9ef2308c7b8493586c23062003cfb30cee1b4c25484a70942001c5c08b7d126a2e3443f8ffd16be2dfc385917b14ba1b1c7bc81f5153228d439b4a5d95e62cac8bc809314ba24744ab8c270e162acc1b0845722b62a5454b8a8f153226644828a6713ee28d4468907f1882454c8be839305ce38345c5517d86c204cc09d80e70cc61cec0bc85410bf610a415b8842a0ff1b1483f517b8e162bcc595836122f224740498c2712ae25ac8bd8f7113323bda8bdc36108ae456c54a8a8f133227dc1ce838f01ce05e4214821d05c2090a8adcab31656115c75888b50d8a456a8bcc70b11a220c45c54935926a0f6425084a7095234dc38584571d6222d436288d11ef21c2c5798ab3165645448adcc4122a7203c5c55151927e454461389050b9e0326331865d0192048a49acaf315662cac25384a908ae222453f8d0d1abe3ac47bc88b5073a1b14177915a8a6f0ddc1bc8b08800f3ecc36980070a6e24d41ea83cd122312848c084a70952126c1b08457115e103c812866b164e2d945578b670e16244454a8a991332241451a912b0d8a1b1c6b39165048224dc8ba839292231c2c5578b27094e12a422b8eb11ef222d4362915311a2247c52b8c411222309a8a9c80f16e524d600383d5079a1c2c2508bbd167e2b1c8c084a70952126c1b08457115e103c8a98a95153226644828a3511a244ac36286c71ace09041c9917301f624d449e89230246173c3314d679882359c61351538e16128459f8ac72302129c25484571d623de445a86c522a63104613918311a1454e4078be48a6f1b4c2078fb3000e0f5c5f383d50e1612845e48b57163e2b7c1e684a70952126c1b08457115e14dc4cc890522a62a6451a912b0d8a1b1c8bc5153879a0f5c1ea8be70a6e24144cc870b0942129c254836108ae3ac47bc86c522f628bc4d5915311a145ee1ea83d716ae2c7c56f917997b2459449b8c4122ea45c61208392a2cb257c61381fb0bde1cea8a9c40f08ae22d44008eb10d562f9c5ba84a117922d5c58f8adf094e12a41b088251232302c65e87770ff21fdc02b82b315421624214879f02da19246d7872b03ca08140b04cbd97ce18745ac8ae122ee1ddc58e810d020619343fc8a710a620b1c03f453796ea1c2c30e8b57163e2d6456f84a1094e12a424d867706c2115c20789ad152a3bdc8a88eb1116a23448a986ab0d8a200441289191882302c172842902da05e43bb8b1d1b5e1a9c05d87f90bbe29c411982cd0782049c00d4007800e14da2b4c3f11979001e250849b000e02b405580af166e2cfc1f8887f1ffa2c9c385900d146225240e481431e62)) (q (ReplayFast.packedGroup 6 0x129c25082b516562bcc5c18b8d170218343568b8b1c4220c409b89ef1f163f9215ac8d5094e12a44688fdf07aa0ad45638b3f160e2f9c5ee8dc3206629fc5438be51abe28d44188de3026e31047e986af0e690ad646a8a0b056a2fcc36186bf222d3f7e46a88d11fbe2b1c59f8b0717ce2f741eb8be51062221c09b8a7f1abe429c89286b3214944968cd8be6a1f7235425384a911a220c448e896109420d848d28fe708aa0e3a7efc8d51fbe1ab436186bf15962c2c5a18bf307ae40b46aa91609fbf235425084a7095223441b08fdf17e62c7c5ab8c0f1c4220c409b89ef1fcb18347f28a31145e3c3c4c58a150c621a0c28185950ae53f7e8169151150e28d480640898e0e1c443878acb16162d0c5c18bdd17e60224819902d20d243ec54384a7094204dc51a891d215225840fd8bf11fa61cf2671c3610cee338c38588d511a212a42538fdf16562acc5798b8d17021b0c5c58831184e018c854919307b2370c6379124a327234459588d5094e12a45798831123a258425081fb0c1622148a4c8d1105623542548a7f14fa2a1c50c8ce923254496229836111120e748a48a7f05c226ac2144fdf91aa128425384a911a21aac7ef83d5224a2fa45a08ac9158e2cfc5838be7177a370c8198a7f17ca41ac6af88311bc6309c6208591234733bc8acc815119544961ea88d5094e12a4468867706c21b0c35f911718262b7c58f8b57181e3884418882b1816309c4938c0500c642a441b877d08a609041a090731336265469189f7224a10a40bc800b22b1449641291a2a22f03d41ea88d5094e12a446883611b8640cc53f8a8719ba357c51a8cc50722403411f9125123e022c20b883b1bf6445a7efc8d50942129c25488d106c23f7c5638b3f160e2f9c1eb8be51062221c48e8a7f150e25846af8a35214e46947b7c4551edd46960fd8fd30e753f7e468882511aa128425384a90cee0d843618fdf18262b7c58f8b57181e3884418882b1816309c48e8c050efa018c854896108a609040fd860b233e0e4c07781791fe6197c50789ab0852468e1598f2aa33f234441588d5095226544ce8ce912b6464e51a865d0e76141c2fd84209fbf235425084a709520f5c819902d14fe2a1c6af8a35198a403478f8fdea267233c09b885b22431694620511b93060af288cc5350ac22cea044c70f0e2244942538088a1f70f5c8168a7f1abe331488c90fa99c719dc1b0911b0e16235425484a719c62cac5598af3171a2e041ec8dc301ea29fc5438b8b1abe28d4791838f0e6a114c7e94ce391aa129c25483d5056a2b1c59f8b0717ce370c8198a7f150e2f946af8a351bc644ca15ac3d511aa129c25488d106c203d48c9919f15be2c7c6078831026e018c8908453048241cc67189950c22447c4fb82b5085201940bc5121963e2b7c1ea80f5232604b47ea8a311e1e266489091a1847e0e428cfc3d501ea464c6e19125150e28d47af510f902a1e7a6f1c36108aa378a6b5c3611ad5022607a83d50e1e1c441b08dc3224a29fc0448d5f221e0e428c9c0b1015a02ac39e8145129228c285dc36119ba357c89d9073072208fc85d512581ea0f541b08dc3206629fc5438cdd1abe35646628391047e449401e803b0281446e88d8b8f16562cb455a8af317021c2c46a88d10952129c250882517163884418882b1712248c8c98b86a33b013c2b0511b8e16446c5f38be5233739ec5e6511ba3362d5c88d900ca337234441288d50942129c254915118262b845ac8b1f181e3884418882b1816248c602919392ba1df48c98f0f120a44ec8cacff321bd464e1b089ad14621cdc0fd819308aa0654619915588520acc3fc515191aa128425384a907ae40cc834902d14fe2a1c6af8a35198a3f7c39b873503f6257c58d85f91881446e6b7902ca1f70f5c87d911aa0d30f5c4448c6f1e4540ce1eb91549fd3116445a82e508453d864199032826f12a42538c26800f001c7b081369fc335042e785609ec32e6c38588d511a212847f48b928da712847f04137800e2e8c3698b2f15ee2adc5cd8b79026e0f844448a7f150a2a1c6aa8d0d1a4628d438588d51dee12a425390f90d8a3d84834512b820e06fa87cc8d5094e12a445b88b30e6a3d7c22c859f1885421e211842706d205e2834cc271882116445a82eb05de3f3c5ca4137974634dc5978af7156e2e6c09b86c50d8e1c2c46a88d10952129c25091511882116445a880f174104de5d18b2f15ee2adc5cd88b71166349422c845b0e16235425484a71a4228c409b4fe987161f3c8974fe188a207e42674fd99662006400e801b14b52bf657e887a9ec323444188ba09223173c7f941379ebe248c6b3895d0b3e421a008c5670d05001e003840f0da622bc0088911170a2cac5798b830d621c1c6828eb1093612a425384a1152a2a645be8f0f120a28d47b08b811fb22e348118b5f0e6e04dc7f04fd996fa2e145c1870715e62cac1e683d922553d8638383cd0c1a37148954911800e24447ff4e9d9a1a3ac2488c01107ae001c4888e9d17f9244600883d5079e0f3400386d31ec23f6431489109fb300441e683cf07ae0f5436980070e16129c254849b081e22bc7ec8b1f16ae2f247588a99146a44aa7b0c4a70952126c20788af02723ac454a8a8f1532273451a8f610e0e23447f48b3f160e44ac5de4fe98e0e3c3c25483610c1a) (ReplayFast.packedGroup 6 0x1b34620845503520e3407280eb047e194c478851d0c2a1dbc29c892ea33f17dc402885aa02b1b7c30e86a10e4a160c3f7901495f31c0457c8fdaa3130ddc8a4c78510f52be6096861d0dbe1a8c8848fc688430ddc638441f97fa2e141eb8ad1168e2c3c1b0840f11aa234425484a7104a2fec71088311056221c5fc8137124e2fdc53f8a8514fa107c6918ce908422be45f58613214b213450c4fd582e21a12426c4a9094e249c4a081370192197c2fac507214a3fca210cb8517ee2b441b0840f0bea1c945f58bfd07ae2b3c58786130cba197c50c850722a2151c11f8227109904d60448629081e1c2c4688825026a2e346098adf15c22d6458f8b57181e38844158c0b180a1df42108af917e628863098a211e3f235425484a711a220c448e8961094207ec309813713de24dc71083611e3e467c034845304820e4c07d800d02ea45cc2b98a0f142a1a2a510c36103261acc22a817118661a143fc8a21056626c42144f1f8c2612a4253891d12c204dc25091a5188228c451786af120a2854342865f02ea3fca57cc8810efa187436f872510f60de41bb91a71601108620788d1181e20ac6028e2118162b845c688250bea1c945f983d5181e2d5c1b0861315f21084120834120e6266c4ca919f1a4633a48c4865e95f30d840fa919f1bc51086309812d11aa2c7c5ab88d1181e20c409b882b15be129c2548fd318821abc7ea8a31145e3be4482898b142a1974341850708421654867472591021df430e86df10f61a841bc83770b162c022fac72511021df430e887b06f20ddc57c8b00826b04d44728006882b01342af41358e16234441288d5094e12a40448361081e10545958af317163884418882b171224745c3896111021df409a85f51e3e2e0c442861311aa12842548a7f229228540fd81950d661a128d3cfc52347162c863c72b201f07843534135971638845c488d110562e1c3be888115e62acc59588250c520d842078dc314fe29f467485f51e3e2e0c80786091432431c09a500f9c422e24468882b170e1df44408af315662cac43d837906ee28f427d8135950e28d453e8ce9150a279c46a88d1106204dc4ea882b1c4212a430991490cba197c8078421026a1ccc8324f1f8c3a1b7c3508daf10f6162c06f8377147917d6392877d1102187436f887b06f20ddc58e8a3c882b02243858007082a3c7c2fa51619fa643322fac00701121c2c20a85f4a1f707ec566c91d12c117d646a84a116360f5c25384a9205a29fc53e8a871aaa357c6748a35198a43ec80691610bea24744b081fb0d0f1cec2ce87368beb23442e78d6903f6257449e80c8882b0f5c46a84a71b8640cc53f8a85150e357c50a89e7146a33146f1900d159a2c6c2fa8bf1234604dc62086af0e6a164c3418687082a05cc11f839ca34723445eb919b809a3f828c9c37906ee162c53b512584fe1f322fac6df1b862a1c51a8a7d19d229fc6af83d711aa23441b085f50b9e20ec6b48663025e0e3c2259159181117d636f861d1b862a1c51a900d07ae29fc6af8de3198a2a144f39033025a04dc6208bd70cea17d4326851d219d2b361eb8dc314fe357c6f18cc5150e28d454289e72066234446a8e21106223ac5668fdf0c3a1b7c72d900d1abe378c25384a9026e3f4c62087350b2216848679124a2a3047447886151432431e283865c9e3f0f5c78f888714fe2a1c6af8a35198a429c80690c6a26709e41e14acd9fbe403425384a91fa604dc39a8c410d561abc2c88acd168a468c5f75125967a468c5ea5117825a19d2884c1ad01a6044a863c8d11062235425084a70952431a87dc8d50942129c254836108aa282c7f3838ea18f43ec48e8a0b12c2469285bc361089a3e9c21289ab1389405e1b08453068241cc4cd899514ce27dc80b885ca02b33bc4654fdf808200ec80a8b029edf187436f8e5b0c9a193c6d786a101ca06b4069818d0a1e16a41c780a3012a112c2c78c331195282e1b08f6e81130d840448b0f17fe2b3c5a38ad116922e145fe8bdf07ae282c46a88d10952129c2508bc117f63884443883110562fe453f8a7d026e357c67490a71e4631042c88cef216e03d41c88fdf0d56456285bc361168e2c3c49389410c16197432f8a190a0e048c852c00b0ee5282e5c283d717be0d8450580f520d240cc8168a7f150a357c533838f0722112c5fd8fdf0d562d1c5678b0f22b2232c5fc88011052234c42d85c319c53f7e8168a7f19ba0f5c5a38acf161e399431c8dfb0a4a2f42505cbdf170a2d1c5678b0f06c2282c5f587190e3641a4819902d1fbe29fc35a867b1356310409b8c272212234a7efc60d170a0f5c5a38acf161e0d84816910514fe33746af8a15143218c43b390b70a3a2fe440a879f047a2a841ce87fd0ff215944128689082a234a505cb8507ae2f7c5a38b0f0cee41a4819902d141629fc54286ab1abe26ac5338fdf11a6351c7f2844b17f620a48ac8bf89fcb0d841c78425084603bc0e690c69fbf2d1c5678b0f17f61c74671c137226616746204a0b8cee2e141eb8bdf168e2b3c587836120d240cc816910514fe29f46748bfb1416234c6a388330e3e26ac66e8523184e018c0bc842b0c1608a450c4a0b968e2b3c587871d056b129c2548cdd026e3fcc29189271882003c20f860b0cc22864318876d0a4a151a044c36119c6022446a88d10952))) (q (q (ReplayFast.packedGroup 6 0x22d436286c1158e2cfc5838be5101e3ece6979030964b324c7d98b2483f706a4457800703f623a28d8c61d1fb546be30a865c83f71c2c0fd51ad8516218a549c341101e21723d3c02b005a0e4a392c87f115514de057886283f706a429b81fb008200f458586b11d62184c54a89050cc907ee3d388d11062235425384a91c4206a429b8725097a115c5498a95151e2a644cc89f7146a07ec57a813713061cdc8a790fa95eb02c4056873883f72a4c54c8a35094e12a43588b43123a2f3c4b081fa9527103c7588f7915261b14358880f15962d0c81847a7811206a429b872516e62fc433584090d623414758849b152a21fc45587a717ad1c9639288d511a238844188af516162c0c3588ced9cea3a547584af5894e12a41b083d514ba2bd44a48999231a41cc7e98ced0d6246967588e950e6933b65a18cec95eb2a5457a86b11d611c961b083d514ba115c58d8adb16a62fc43588d051d6212a42538a95151e2a644cc89cd146a0e3c649907301ce08fc8cb45378112001c0d487250a6d4406159882510660af44c4891f169e44045a54fd381623f4a29bd04110fe14da8a7c06506c206740ca8393164b10a411f82bc8a6f12f41f88b2511aa388446888311056453c4828825094e12a429b866b113a2c9c5b88b6f123a1df44a187c322d714d40644537915614dc3e78b4a8a6f129c254849b123a250c06485351156187474987cf18022bc43bb853710f5453e468883111aa129c254845714622a547bc88b510a6415e80690fb0e752c9643f8b730cd622ac46a84a70952126c5eb87a716e62d4c56d861d14622a5477b916520fe3ac462086ab05ba193c326810d0a621e2459247258cee02240d483f10e4a4106020803d163635ae3318a1313ce3f7a392c3d511aa234441287251c4220c44158af51292266477c918d19da02c40558b4b1ffe2cea676c3d5192608fc839845706c20e3c25384a914ba04dc7e991a721b21b1482089ae95eb129c254836107aa297422b8a31152a403475888b5124633b4362880f133a245c6ac918c8e4b0f541b088d511a2209424d845715b62d4c5eb804d1ad61c944cc8ef9120a2bd4649838f180608f411f80e72026364429a851d0cba453c30a91a48e4b2d4c56d87249ad72d4c56d88d50936234439287a795ea1f3c6014725935a2a548b5899b132a348c4f38fe10f4d17d61e88d6a83531c2c0d4800701122e3c46f90908353022400381a90e4a2fa42fa9056a353182c32e4f1f8bf6265e415885a8beb1c2c60884bd15c62d6c591836111aa234471084a9094e20c44158c27123a25845ed89970c1607ec51889051316437c2fa865c8e4b237c3928f1ea2c3309c48e90a912c2458278fcf1f0e160d8446a88d11c4212a425384a1106220ac5de8b3715fe2eec491892712ba250430581fb146224144c590df0192048c283800b126507ee2fd873b026a07ea78fcc97178d1c961ea87251e3e353285dc37906ee29da824c7f7117a1a8278fc4a9094e12845de8abf166e2bfc5dd85fb132e1c3c4678137209217ec07a83d514622994431834121521cf40fa90bb1882278c78f49978bf601341ea88d1106204dc4cb904993323be48d38f1f8a4a433a4cbc5fb1462299473a90a90682265c432472597ca2f1c2508d6a883f242c5e541a981121c940d48bf5209230443838ae316b62c8c314861317b63c7c20f8135139a28b2824cc110e0e2b8c5ad8b230c52235446884a9094e2094418882b11fe04dc60389d917b601342fd9049234e266c4f38f7aa34f0f546f1907318814126026908114623be47ffc5610a6a404a510c4a1089a41220d4c1a909423ffa0d4c0070112237c8d381a90c522efc55f8ac116722cdc57f870711a23884412882b178a2f0c3be8a20a34f2fc485bce1d178d06a600381a9011141960f78c4283530f5446f906506c223544698d470e0e1c445858b43177e2fc422681a9216e20cc4e3891d1332255c6f1838f01ce05e2832c87f11be18a425484a709422efc55f8b3715fe2f1c3838e2111a22f14418882b026e2f0c4ea877d177601348d385fb133626744f38a3520c9469e026882b178620943838aff166e2afc1ea8de320e631047e9908114623be42b0853521ea1f0a392cd4d01121c94003517186c2114c8b847258942103c385861d11a2209439286dd07321b8436f8ae500fe21fc6088e2110563034603877d10f62bac1bc83770b1629d2392c8d1104a187472d91a9179621fc5e38e2110562f145e1877d0e4a21ec1bc8377234e29da8d5c1e10e5546a6412861d11be3044710882b10fe3034603877d10f60de41bb8b1d14e9403e80786a08113022400388af11c946964788136a02b343c7584fd58f3e3cc655087fc95f339d45ec492f95421e6a366c0f71c69174e312837910f515b640090f2883f1acc7ea42019882245c61388ef106215b42e941a9894211347d341358bf639d40d0873a8113022409a8bff17fa107c57c8fdb170a2db48168bd114fa33a45428c6d03522fdc2a0820119a62fea100c49b0942233c5e08f390f620fbc79841a98e022ffc5689033205a29fc5428a7d14ce2f440d488d3104a1c9450241a99abe1c7438f861d0e022ffc36f86a302da1a842b2867707ae2d245688b47159e2c3c3148361094e12844678137123a2f0450d896104022fec80a8bf9233e) (ReplayFast.packedGroup 6 0x1972369c3db0da53e760448b9b0e163e728e0d1bb2266245c8dfc6c5101a22ca899c6c7212f116c45b507f86ee44ca7cecf9d11a941962fd8e7520fe1cec36390649f3b23440448b791736001c84b8ba1172a20c42fd8b2f15ee2adc7ce8a971532299c51a813520fe40c4407834110c93e7625384a915ee2cbc41889271282248c4158b9d104a2adc8dd91bd1df224147ce882b173a20942fd804d1ffd46f65188ef720fe245a8ddc4592373203c45a4e57920a3c3c72b90dea36f3a5445951b586260c7414b434b9246249c4c68837069641ba8cac2ef11690d2e1a582eb08b222d28c1c4a7095223fc8188a5f08b2210c80ec80b1169001e0448b9b000e2e9484b88df203945d6091865ea12f02245cd9175232a40745d18b9b172e2de45978af7156e12f45d0870b0bf622145438a35150a348c53390971cea235446886c3230620c481883411f9e0bbc43242638eda098c3d6519581122e528bac08917462e6c5bc917507ba0f845d08b950bf646cc0448885150e28d457b8b9b232a460a8bac08917462e6c8ba8b95174246ce3858e7aa3371a8c8cbd1090ca545d60448ba315ee2e6c5bc9175172a22245438a35232a242c5d085fb230546560449126a3072354468873b0952129c41881a120ad45d63558629165e2bdc5cd8889150a2a1c4f38d59172a01345d085fb0ac2433c27e851d0b4214a44ea91750ca603940a2873111aa23448cd8136a2eb2cbc57b8b9b236223548bf8136a2c315042ac511b8bf2168c42d50f3847a43ca858c60d0c61405e29c91ae996703943294acd8eea1f5a497c311052d104630e86df0c9d03ae56681fc811306a4003808919662ffc22b8b85168e2c3c1b08bfb01d610445ef88d51a8e234c4978a8f13ee10940e690170fc924be4148bf910562fdc3be882508ae22d440087f9216224ba3f0c2290fc1104620883cd07aa2db4335887f115642c4469441191aa18a420890178cee3f6a142c999071d03ae0038089035232cc5fd8bff170a03ac5ef8285119e405c54a8a9714ce1c744cc8b0f159e2d1c5ef90a31e1e115c5498bdf0c162d1c5878137159e0d845e8913d0c62437607b85252061428e36486cb152640c280bc457168e2b3c5878eb1116a1b24365880f1fcf1c74818428583522f7c04484a70952001c6598bff08ae2e145a38acf161e0d842f68285152a234441288311056249c5fb8941120a2f7c57a8f9da2d6404a75bc36108ae2bd436486cb206245c40779194850b115c5ef8b0f159e2d1c1424b25923e262422b8361164917b622b899f15360a164688eb1116a20c436486cb101e40c2075c007011206a465988e907e221fc2538bfb17fe115c5c28b47161e3adc46785ed1d622a5454b8a8f133239c453389f71f3a2db433588ab1fb62a4c33b871d026e03ac4c18acf161e0d843e78bd117ee15043d587b10ed61db43b4828511e20af41c980bf085103ae54984a908ae2d1c5678b0f06c20e3c649823f0f9e2f445fb8ed90a821eac3d880eb0ed642127cec8cf168e2b3c587836107aa3dc48398bd10e3a40c42fb880d10b53b6625384a9026e40c48cf90d88bdb46c4467887f0936115c1b086ab0bda2db4335864f1fb6039476c88b51e6e2a544cc838f05160e4a76cc80316322fe22f6c8cf168e2b3c58783d517a217b438c867b0d7a1aec09b9017188117b602683d5119e18a45a38acf161e0d848c58a95152e26645338f7120e6289c67185ed0b4a216a75bc089000e06a465988e907e23adc5fd4b198eee1874327864d10f6040c1bb8b189d6f21fc24d88d11d6e2db433590b111553ade5c2887f11a220ac5fb8bd11c422fe43be8825009a42c480987c50a6a09f483d851d0a1a157c53989e106f233a475b83c499672e145a38b0f06c2103c46f8bc117f6128422683cf1966271c4e28999135641cc1ce842508462354146cd4711a608fc0e6831903f7309c414911a835306a40fd828d17021b047588a99146a2e2c38590dc963b182c76c428d9a9a07ec04481a90e162e2c2508b7d07e221fc1468eb1153228d486e428d8936103c35586b1170618745c58ab511a23884412882b17122e1c3be887b06f20ddc58e8b0883f706a40fd828d1a991f961b08a8f13ee108c18c8425152a26643d38093123a309c4c489570fca184488f8179047e452a611c5330f3d2bd61ea8db0851b1c2c1464a5d8a0618c239ccc23071d0a3652e8739232e2a6451a91b5232e2a6451a8af511a22a5448289990942129c254828d00ca45c47f386c117ca20c409b893722e90a368cb8a99146a2bd4468836108ae2a544cc87a71df23c3c8c18f9d22c2019c07b8393051a08fc8db90a3236604da851cf0f13aa447c4c590a30c6d46de7f08633223e04da8b0c8d106c2115c4cc87a70942129c25491b7236645845eb51b7a0fe359a8c1c6c723051ce68cb8a99146a2bd454a899920e61ce48dacb0716361b0473a8b0295eb2cfc3608af48e73115c1b08999071e46d436380f7033a2f945e685fb0e7146d6468836108ae26643d384a1094e12a48c18fe6a36720c45eb51838d8a1b048c19030a32f115c7588f792365297625384a908ae0d841ea8a5d236a2a545478a99133227dc4e68a350f4e324c1c7907311a208fc07a80e7167e2c1c5f28e21106204dc81890d90d76465a8dac36107aa297422b8eb12367)) (q (ReplayFast.packedGroup 6 0x182c07a87690a8240c41c885f7050d32d643e8cb4a14b238c852441f906a234a15ac0c5056a107c8e4890b238d4756026860b01ea0f541b08f0f129226644c5863502820e446f190730a4a140c08e9166a38f2344710882510562f145e18777102a404c3fb910d8a2a17742a550698dde2322813c75f0eca176430242b5818a3e7415a9069204d43fe4718568a04f238c81350b5a1ca241430590df131604743b888f4a0d3238c8349043163941a647190b5102a0e644624b1d91a238844158c00856b30444718add16aa41dc6048ec92086300a062c361018a2e3c5c68b8b056a2df47ee84a1089a234c412882910562e245c3877d102a1fe41598659884643fc44342b5818a2e3c7ce88e1056a1962572c453071d19662078b8d1716238455a8b2d110a29f467488d11c4220944158b89170e402c8ea8b1d170110ae4fd85fc856b2ad45968b8f0e2a363c5c140c59f3a03148e791c7239e0d8415a428d851a472a062c05715ca3e7425e80c50cb210ac60946599f3a1964834910ca3c3104c46951df984e04dc6a1510d8e2a44345f951dd94ce216a8edc0f51b0514de0588536a22b129c6a14d1f903e347a853c21107de13ca834c7010e2a2d141eb8361110e29fc6af8cc3150e356454289e714ce12f4397911323b220a483486d9222a363c4628ac51002216c78285eb156208443b0506987ae221c38a8701168a476441488d322261c7453f8d5f214e0d846618a871ab22a144f38a67097a1cbc5e78b0b233e40c4782906916d62f7410886690dd21d7a5a2c0b501722d1436c8760a3b342d45f78ad91b1d475e0e181fea3a306cc3b246599f3a19645ac8ae120ee3884605516b8a4a156285ad0770fc71ddc40a8035006e1e7a32cc3d7110e29f446888311056209446a84a7095238845438d5919d22a144f38d2314fe12f43f183d706c2357c661872f081e02a45748b3d16a22d346138923124e47544ae89410a6a196406447e391a220ac71087e3006a00dc56c8ad521de1df43cf484d909a45aa79fc033006e2b243748654909b02d405c873f0ec91f8e1eb888714fa2344418882b11aa129c2548e2106c229fc6af8cc3150e35646748a8513ce348c25e872f20ee363c5ea8bef162e2d3c3098c27124628644ae86591099031660890a5181e0f5c4438a7d19d229fc1b088d1104a23542548a1517ae2b745aa8b5315b62c6c2078f3f0cbe197450c85350a7215042e78c0323aa30243f190b5018a363c3458bf0a38f30445e591c70942354c8e551cd8c1a0d840778175124145ae05a80b90ec5452e020803d0cc1444e8898b42a14b2b745aa87151b1e2fc2844c36108aa452a83bccab09122a327b7c44b09e53cfe56e8b550c16184c5f283c917e12b961b08f9d15ca239c8e782b5a2d6422479f82b5163e2d5c5e484a123990ad64438a7f150a29f45448d5f1356299c674890920e60ad48e58d4711a62d944148bc515fe2cdc1b08701081e1c545df86d91ede2ef47918fe50896456215ac4a116ca2bfc59b83611abe330c380840f0e2a0ad45df8bbd1edf19a47b74f3fa112473c1b08f3f163e2d5c5e48bd9094211341a2804d20ee271c4e281c9133226ac14c829720e610942118d4711a608fc18e81cd03f53cfe1b0872f110e29fc5428a871512357c53389e71ab224248398cc31bc63cfc8e58b3715fe3c145dd4f3f89422cdc57f8bbb009a429479f5089a39e0d846078b1b15b62d4c5e384a1089a221c53f8d5f135641cc6ea838f084a108c6a388d3047e073405f81970632024c48e8c2711e226244ab82bd211205e28b5d1cf0e5e103c8e4890b17922cdc57f888723a229f467488d511a2388425484a7104a20ac4188bc5178624744a1916b23ab22043be87cd04fe09f440a87f915420b4c3cf807d05f2307c8ac86e90a654746443890b14fe2a1453e8a87157e2cdc57f8bbb1a46279c6748d5911aa234425484a7106204dc48e89610cb147264858bc695cb015c25e88e118263044215d1c717b629fc5428a7d150e357c53389e719d2356457291d116ee084438083d71abe41cc4d58cdd18222f6c5718b5b16460d8438f871d0e2a2fd48e488d319a620a44198c0d123a309c4ab91d317d2182c7918a19188217dc29285590c6a14e4077877302f208a421551d38cd2187436a86a10eba16242c18604a3931c545fa8b7704221c046af8ae316b62c8c1b0849b119e0ad45f483ef0cd21b540b5875d01ca17ac8e4838ea3a30f5c5718b5b16461cbc782515192c207fa852cd410b9a1582782cde3009a41cc38f871d1e7e234c419891d184e25848d381ff0bee3c140a14f3f919e40c42fb885b0b46433a572d1c7150e356453e8ce9150a279c6918a7f17b630446098ae316b62c8c25e83610e5e23544688e210952129c412882b1062247461389610cb22ddc10883ef16ee301c4408b5b094e2c8c254891d128630343be8057019214d43e6827f04fa2b945f4860b21492b965ae8ae50cd205ac0b48103024e29d486a861f0a5e3cfa32ccd5f07ae0d840268de3234e07fc2fb81430ac2454432c823f1432089c14a51cf87ae0f3c5e451cda0ee1134146c9c7138a26644d59073073a10941468422a397113483a51c990c6112c19b84ee856b1c746af8cdd06c23c8c671913b056941de5e4844d20ed471e8168c12a38b15048e1c7ab10ce) (q (ReplayFast.packedGroup 6 0x115c75888b5141620347f347dd88ae0d841eb888714fe2a146868d5f1356299c75888b523761e9c1c69115141620044068803047e1f7421188d3105644023eeca0b06c2115c3d388cf0a6e245c59289810cf644da100c45706c21cbc6078b1b15b62d4c1eb902d206629fc6868d5f13563ac445a8a0b0b4a247c52b881104020ad621187dd11a5080653f8d0d1d62115c45a85a51abe0f5c50584a9094e40c438c913922b5030e1438f9d18fa0ad465e88d504022d5c58f8adf01860f545ba866912222f9a4d7c65d0a7a45c2488c5ed0c162344710882b106240548b880ef152a3fcc50840c38402115c1b0891119260e3c11f80c31a5e159e25384a916ae2c7c09b851f924e2d5c58f8adf08ae19a45ec8b7501ce469c47a880d0bee147c45a8efb219d080622b836107ae221c819891114fe1e9c6498d0d047a3ac445a88d511a2388488a86ab1416200440684a9105620c42b3908d169e26bc3be82010f3e18f48b74cbd88ae303c58d8adb16a60f5c816903314fe34346af8eb1116a23544688a0b0b4a40c448f883b230931f68e791c9121624445e48b3711aa23442b3c831105641cc1b08cc3094e115c4438a7f150a34346918eb1116a282c4068855123640c4284c837007641ba15acf9d050e0ad42b383d707aa2dd410888d50ace0f5c1ea8b7516ae2c7c56f8457081e14244cf85ed153623447108eb1116a46ec412883118161aac4008eb7197a2fca284c56707ae0f545ba8b57163e2d6456f83cd0a1231f45f351758c1603bc8ba4c7d8c162344710882b106231f480a51719d6246ec3325015826e115c1b09171072608fc3328eb1152a3c3c4c586370a061dca332c6cb0d9240c2284c56707ae0f545ba8b57163e2d6456f83cd081e19945f9861311a2388441588310a1231f60728c7c8a1304dc22b836122e20e4c11f8eb71d622a54547898b139a1dcc28486829d6f1aec35e90308ccb18a41eb83d516ea428430e86d5021a19342988b2111a238844128c0b103232f22b3c9110cca2354061d1831d6e184c061820196ae2cfc44386b72029030e4688831192608fc839836108ae0e3c66181370186221c5f38f2301de1adc81888f11d62159c54789cd0d05030e4688831026e260c4158e21094e12a41b08457071e330c53f8a851a1a286475888b50ee6141c50586bb10a6030c1004eb7894e12a48c188d11c423adc41589aea307010458f8b0722ab221c4c9c60b132526be649823f20e62d5c8f1888704d629fc4d7896e9d6f23444188e21094e12a4649823f20e60d8422b838f198604dc4d78a0f14fe221c5f38f231d6e436475889b1153526be1b08457071e34344d58eb114164362488c45706c226544cf89f715362a2446a88d11c423ac445a91bb110e20944188c0b1002203456f8b1f16ae1ddc818819b22a9199622b8361071e039485088d5094e324c11f907306c2115c1c7862911a2388441588312306244430989af12de09ac8f18137008200f458f8e5f0cc9478e05580af16ae27e64438cbb052d26be49b8983057a478c21489ad135e262c4fc87730a121a2a8f1c17502e203ea488cc93047e41cc1b08457071e2fcc4888887141640528c1c8d11062388425384a9192608fc839836108ae0e3c6618f7101ce24443099183152a2a3c6aa89cd110e2c7c5ab8927206223d435d8010a3070d847b888311056209425384a908ae0e3c072907319863ac445a86ab0d76200442a88530c9e1954846887510e2188430f80371602147483984a709520d84661908d025a126c8c191a7206225bc020803b160641bc65bccb70ab9460e5a78a9d1516028c0954911894e12a45f98b0b1686221c09b8a7f1356436215acc0f07ae2d4c58d845706c20ad45f2860b205a29fc53e8d5f19d20e3c57a90df22e6197446a891111a10ad68c182b511a9460e1eb8c9e856b0f5c22b8b5315b62c6c1b0838f01ca42845f88bd70c260f5c4438a7f14fa34346748eb10cba23440d286bb0a8214f48c142879f3a103c0628287171e2cb455a88dd056a1c0438a8b831b1e478a848cce7139d4156108875e856b2e2c15a90909b630f446d84b4591ba1ba432a87650ebe17642d78604856b237455a8b2d20ee38845c4428d8c162e02143c0c506c23e7415a8287168a2c8c5ad8c111796128422683cf05192d16380840f11ba2d1482a91e38db223144648f07060e123c0d781b50d4a1d848e5c5d50c09471e25091caa2272f84852c4a119a541561b0871f0e3a1c545df8b0b1686128422683cf2396271c4e2899913560e741c79073084a4454469823f032e309c41490d8968b0d843978b1b15b62d4c5e3844d168a19b43338b7317ca2bd438a9054968b2374380840f168a1c545f84b458db21d7c46288c9036a0c1c2474287897a0a1c6088b4521fd428630e86d50c9d2d165718b5b16461cbc336866716ee2fa45ed80f50e3e1c7488a8c27123a25845a2899d19ce35646e38d83034207fa5a2c0f507aa3c8c8d381ff0bee14946c190a1219d0a1e85290ff0cda238c5a283d5050d2d165948ab10e2a363c5b54287a1fe199c33688e30e021c7438a8b4523b220a41c587cf2226290c6af828711a5444e8898d8f15aa23cc5625113979e23cc5f64287a22647641b082870db2363c4648ab11592112c57a428786c2330c8398b6b179e2f745858bed1bc6) (ReplayFast.packedGroup 6 0x4dc787860b13162c942cd80690c6e43943b880ef11e92c961b084570f4e428c549901480d301a47f94681919e1284253845706c240cc3ee91010cae2a5454b8a8f1332299c4fb8f2319260e3c839823f01de1a0482a885b101a200c81887191649415678784a709523504291468186c2115c4cc838f01de41cc79186b70d922c9487291688caf128488087dd206635ca284c87b23261a820b9c4a103f6004432b83d502e62cdc5938681167d05ce25083d502e60f34467870108ae0d8449a850920aa2a5454b899914ce1c5486e90a10daa03941c9828b1e6e218c40185eb21c6238c3ad505589421424819870108ae1cbc75888b523761aac406880304021af486e90e311c64152871c4a109362f1443f8b188caf004425081fb08ae0d842848657152a26641c780e521421c5486ed0ff177d195e250850922021f7481984a708ae0d843978eb1116a46ec355880d1006080450581a50342066c4ca899d13ee3564214871d026e260c15e82190452256c30486570c9e193409f887f126a040c812852f14ed40964718ffc926b2d94488c8e32049142687f8bbc8403289c38c903083f7004458d8adb16a608040fd866d0cce2dcc5f283d5122107ee5a98adb163614240fd891188ae0d844888a95151e26644fb8c93071e41cc211842511a6351c11f80ef039a0c64493809311ea2624878491188ae3ac445a86c90d9624d448f8a5710220d8415a899921ca0e3c0779168856b26b415a450997ca14241e783d5178e2dcc340c8e3204514265f28b5315b62c6c22b83610e5e142454a8a8f133227dc649838f20e6108c21288d31a8e08fc07280bf039a0c64493809311ea42844c48bf1057a1a04871450996a62b6c1a5c715231d08065a98adb1636004422b83610e5e12a425384a1040219b43338b7317ca2f5c57a80f50e3a47544ce8923152a35644ae8eb11b061b2c0ff4011802219b4333834b11aa0d8422b851f0a120f545778aaf12222da2284c36108ae147c48588830e5e01842848a951332234441590d915ea2bbc48850d9977a2f8463ec8e32085147e0568b27167e31f459d450988ae22d4401880d23763ac428490d90a3d0186015802900c2330c8b68aaea1b33ac422b88b5100646ec284880d0952242c47e856712c200f401d8aef03fe437c0a18fb3929e285a28fcb07158e3eca1a5c45706c22c6c56d8b5316e62f945eb83d515ea182c8ea804d133626544ad8a951a4633a446a88d10cba12a425384a10f4a173c1a5401191aa004428f417395fe238c8c040118022242c6bb887f07aa0f3481288ab11c64252008c4a70952242c22b83610fba40cc88090dd152a2a3c4cc89f7139a324c1c7907311a2388411f8831184e260c15e8429032e02fc62090d911e21aec0b98010a20343fc59b50dd88ae22d4401880d1d6246ec48590330fba14247d95033a1fe2afa3eed0ff15fd159e75891bb1a5e1992284c4a709520d84505819b1336265469189f708522344415883110aa159c15e8989130a14240494567847e088c148451f840223520fdc3cf03f5080625081fba1fe2f1a061c28708ae3e7406182010fba2b7c58f8b5703f6159c38a851f07aa2dd43348be70e3e1c74780ced90fca234a76cceb123761b2c36491008a3f1f742b38b57163e2b7c22b83611db22a54547899913ee2c84649838f084a44546a38be7047e073428f8c269db31f74780856796ae2c7c56f88cf0e2a159c1ea8b750cd22f645f3871d22e22a5454b8f0f14ce2a4c8518e4321ba38d2508c0f72061159e4678b57163e2b7c22b836114222a5454b8a8f1332299c4fb8c93071e41cc11f856717ce3c8c5ec871d1db1159e38e856694232d5c58f8adf142235ce38e917098fb03d457a8d731b0528465ab8adf0e5e2f9c3348bd916ea01348c541fb942207ec38a82010fba2d5c58f870108ae0d845f9871f0e3a31f454789f7084a234c0b687e504d22f9a63ecbf3239e2d5c58f8adf08ae3ac445a91bb0d5620344018c0b18fa1b2c88041fb942208043ee8b57163e2b7c22b836120661c6438d9123152a2a3c4cc89f7192641cc211911511a608fc0fd51238e361c6475891bb0d761af4880cc4123bd40ce10087dd16ae2c7c56f845706c22fcc8198a95151e2664590838f17ce0394850503384021f74780cb57163e2b7c397918f1df71c7c65ed11522992c8622b836113ee109488a8d47039a448a508c2010fba284465e8a9513321c5410087dd07aa2dd465e8a8f13ee2a5c5338a9509422f2410888cf16ae2c7c56f870108ae0d845f9871d1e023bec305895b1642216c406880f18af40c48d690889643182c58f8b57026e2fcc78784a709522b7c1b085eb0eba1b6c36b8b2105ba40542cd8ff30c6e43943b88c56a02b04dc1b0914520613fce031836100ce166c31b80ef21b205e411484289df72f9c36a8efa9e0312845e48b57163e2b7c35590a31df71d742f58c7d1e02302a65ecb57163e2b7c22b8cbc942308043ee8b57163e2b7c22b8a11133e2a6c65eceb1116a46ec4018cbd17e61c6475b4cbd98161aac2508bc916ae2c7c56f870118fa1c743324c7d97ce45dc6d791090422474a508c7dd08ae324c11f8a11151e1c544fb8361071e039483984a709522d5c58f8adf17e642845f38f2301de1c74305813712b643643b788f0942341cc5ab8b1f15be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c462848b091a3232650c8c7118a1e6c0de8ca09f8711f423f8f1700fe16dc4624f7d8936110a782c60d20b53b661818ed89e03060c3534efb8c1603d450486349db306bc24c4eb388860be42244d7390b633344434d31862a088c15d4ce19cda111c1958f7c998709643cd4cbd868a218a643c46503e613525a2c8690719138637488c511920c1c5a2807f0b661d6c3b284e118df076c1094b45836a06e45a24c5784b2206440b83a5075206e403f4c3f9692006c00c8a72964b0fac1e14b21808231044e14b199482217257ec4570d6e0e3c670863294bb0fec4964a118efe1e0453749c38b9a26be0e98c26926b185429c8660926309dc1fa82ac9257039c1b2838e9223193c32881bd1a611f967e88c868fbb1da461f47a78f261e542dd477390ee3f0a340c01b003a0112332c719082d195e33385688bdb157c5814567816202ac8ae451f8e3223421a5c6e90dda1b6420e8ac919de2ef2170d031026e168488f8634851729fc81642878c1a1a1211fc0d1022508a638a8bf480c31ba436a8bf480230d847ce828708ae00245958ab315e62e2c0088061047e08a44428b8d0cda235488a88d31a8e2d7c38f882901ea024c76c8989152a2a3c4cc89f707260804211422988ae0d8453f8d551a1a3ac48dd88d50d921b2c6208228847f2bcc5598b2b0e5e2e04334866716be2e346e18a7f047e2352030c06115e62cac22b836111aa0a2c54a8a8f133227dc2118425222a234c6a381cd1052309c031898304020e4c84480ef0e2a05e2145caf315662cac1454229935a109488a8d47039a309a061c0f51b8631bc1c7406195e62cac22b8361170201845c688d5222a234c6a38825105220ac5c48b8710fa030c54a8a8f133227dc2118425039a2474049893b131208046498393079a02fc0cb80fb11520f444718b7c8403087417082bc818721f43be8af315662cac22b88b5224620045c1861d0f9e2bf2030caf315662cac39788d5047e34b2008cb8b15e62acc595845706c212845be801121fe19b43338b5f17022dfc07a8061119e1c748b88a951e1e26646e383930cca203c1738f3680c3182c07a84a70952115c1b085ed072634bc493809322e22a547878905216a262c31a865d0442140c2a0893080232e34030870109422df45c58af315662cac22b801107b22d7c38e87151706030c5c08d3722e107ee1c991470851030e10880c302e734dc45a40c39716200c8e98b88802300446db8af315662cac6b940119b6e2bcc5598b2b08ae1cbc75888b523762034008820080c32e345c58af315662cac061806117022dfc4428a7f14fa182c6868ce9135d0186334806107b22d7a061cb8d1716030c69b8af316562acc2b341718442090a061cb8d1a6e2e045c68b8b00c20f645af83cd08ae3ac445a91bb10062e2446886ab09362bcc5598b2b105620c45c38eb711022c645c1408b8c1601a672f865e80c336dc5798ab31656115c75888b5237623444068831206200464438c6f1415002614383611f3a1cbc0618883002207ec034808b0cda199c0048aaf07aa0182004c36108ae147c00483d515de2da438e871f0e2a3c02004c36108ae147c0b8871d00122a54547899913ee2bd421288d315de073438a87e48013115c1b08eb100121adc4ca8af515de3bea0b8c36108ae147c5838171047e0d2a045c08b079e40cc880808b079a0f3c1ea817308ae0d843ee8657152a2a3c78789f70846109488a88d31a8e0734414882b0fca309c33d860d131608a452e87728caf022c1e787dd079a0f540b9828b9d6246ec36486cb18821c7c38e91de82e7234c415893502e6436211fc45706c234344d58eb1116a46ec8918425101a066c513417390fe409487a88aa81170a2c11f865708ae0d840458173047e195c00489c3132a471c34040099d621b2c8dd86c9123e262422b88b510061adc1b089f71642108c88a800905791a0611f8eb10d96195c3648457116a200435b836115ea324c1c7823d0c5a1a048ab8cbd084a010401e89ad120a1982340c1cd084a26b44c5876711a6244487a879a8117023c04580910e32453211fc657051608fa32bc3611986357c819834b938a471a145c45719a62d2c65a87cf11c62cdc8e389c7138a1dd44cc8d0d1d6508fe22b83610e5e351c1a58173952a2a3c54d899913ee242464990730846109488a88d3238e08fc0e68829057a26243ee809280d307ec008845706c21cbc46780690cda199c28f817307aa2da45778aaf0e3a45c409b8a95152e2a3c787899914ce27dc8518a93051644f44068a1082e70d8422b851f0942220c03081710e3a05cc4ce899f1ab22a6c8b8803d00762bbc07a814082e7129c254845706c22bd47918c93071e41cc577823f01de19948b88d7f0a4505c61b084570a3e2da45838bcd0e2a01348c58a95152e25244cc8ef914ce3c12034c01103f605cc1b084570cae2a544cc87a7151e27dc54b8a6715321a0425084a70fba4404145880d101e200c59280690e3204dc818898301ee453c0b8892a80d31a0432b8a95152e299c54789f709421f74880828b101e20341b0845713321e9c467871d00d2315a592c4a122021f74467871d21450a2e1b0845713321e9c78788cf10b6350409b90a300d218345928f3715260a2c8448c40964b166c31840698952129c493836108ae26643d388cf2146) (ReplayFast.packedGroup 6 0x46c1dd90df09ee1c0417040a78026005c00a8319229a2b2406786d9146e1834355852314fe33743188d5f1aaa448c558835f006600c450c915b0236029c53b83ef04220582053c5030026005c00a8375157a0db452d80cf014e0e5c538835f15562a8c03a8073004e12f42268dd5091e0884478893f1956048c56c81cf03a215aa18cd14d15920dd455e80150026005c1b68a5b019e238418c515b8a4629f4674915a86330c64560515b8026005c00a80cf0db228dc8a68ac90e2a437a891d14d1592005c00a8013072e29c41b68a5b019e0f6407a888f1946448a8a6c0cf10f200dc01986e90ca5448e00b801500261aac36c8a3721df18343194f2389a6067c2664e5b819e005c00a8013004a21dc01b80350f3e1f4440a8a3f104e2b626e9c59b0b3a390a68acc5b099e06840ce8e3498b7069c0d18e34986b43bc3cf4c178c1a3e2a582c8311a292b9621982d2819f004c00b801514ea033c8a64ab58e3a34ba556c14123ae0512170c761066e17ac43240cf802e0054009839714e2033c6db918b22e222d2067d18b079a148c53f8d0d116a112c22b8b04814f005c00a8013072e29c41b6837514b62af405380cf15a2223c53f8d0d05c229d472d8eb085c3005c00a8013072e29c40678ad1014e00944478a87146a29fc6af836d14b60dd455e835f10f200dc01982e1158211341c780ef14f2194c36f86ab158a28dc4cfc7031ce90b860098017002a0e5c53880cf15a2029c012888f14fe357c66e836d14b60dd455e800b06be2aac55180270352267c51f8cd310562344387915b159203bc89d8f2315ca0b824cfc3ed006200d413b87d10559033e0538017002a004c1cb8a7119e2267c5648017002600540678a5506da296c07380a706ea2af41af8cdd1abe44ec1c786ab0896115c2268a7514ee2384464499f802e004c00a80a7072e29c41b68a5b06ea2af443c80370066194c3748a752316081622b8f88819f029c00b801500260db452d8375157a0d7c43c80370066033c560844d040a194456480ef071e267c8b64205802a004c00b836d14b60dd455e80cf158211341cb8a71014e0d7c334888f18b62b22067c0a7002e0054009839714e20db452d8375157a21e4556807500e600cc018807707de0844102816b02c2305c334811b0c2e222c5648a7f14fa2a1c07791cd19ba33a471a8a371ba6197a053c013002e00540678aad00e601d403b8375079a448c53b839714e20db452d83d91562081460b8abd10f200cc0188885014e29fc53e8a8715a2337467482110cd20584564811b227647348c790de814f004c00b8015079a0e5c538836d14b60f6455880330062221453e8ce9014e058408d8c34814f2a1c51a8a7f19ba033c1e68015002e004c8918a77072e29c41b68a5b07b22ac410283d7156a009443c8037006607ac0a89193014e469c53c86530d562b142fd873ca34f2ab4039807500ee004c00b801506ea0f348918a77072e29c41b68a5b07b22ac41028c1710f244ec35586ad146e42d4351519384e612cc1e040cf955a01cc03a80770026005c00a8375079a448c53b839714e20db452d83d91562081460b8abd06be21e401b8033006219440b38ac902361844077888514fe29f45438cdd019e33a48e68e3522c6463e51b8dd38d56374a61ac617186945b6544916ca31721dc8c2c037006a3d92582cb051571460e73a8a688633113418c518189424532891c017002a004c1cb8a7107a6448a8b8c457224545be16787f89cb721e400b801500261aac3608e5b14f145b600b801500260e5c4448a70a2bb22d453a4fe587760582291c017002a004c1cb888514e10c662508017002a004c1cb8a7107a60d7c5558aa3004e222453f8a8919ba357c4d58909071e0e347918423084a234c46a8d47099a03bc10e82e7063207347f2867b0a45456e43c80370066005c00a80130ca61b7c3748a370e0e2b426b1c8e31ac5455e0268a68a29f0fdc455514580ea00c401a90f5855a0ac419183589d2720ac79b4397802a004c00b836d14b643d47498ac9228a29541cb8a7506be21dc01b80350f3a1f3c3ea8ac5147e28f44cd8af508ae45361ba8a3a9f673ecc0a0499b8a82013407a860b133626544ce89e719d2339c6ac85611b7e18cc6c185eb0e021aac0f591478ec222743ae4b0d961a0e3a8a2c3f721ea19b400a8013002e0db452d887311560dd455e87d500213a4e43c86671d250e5e87a887306be21e400b8015002623748a28e5b118a2324564844b072e229c454866d14aa2b141b68a5b228e0f546c98ab4a28f03d400b801500260e3c4cd8c6d0f9e205451f80251f622b621cbd0f511ba4514464839700ea01cc1ba83f1091d451687a86e90026005c00a86d9146e2b243058877006e005c00a8077002600d4611879d0f9e20545628a3f004a2b642a08769104e1c54765485990b20a6289ec16b02ce075c10b4eaf8c163abc6df513983f2371c89bcd9d0e6d448e1b68ab8a23f152c3e651018f5e047c84250f590ee00dc01a836d06ea2af43ce87d51f3943c636088b6a1cb256c54750e383d61cda86cc7691d9542d62ef86a6840b00cc0188205024e05827dac873074e0e9446388c902160c147da50a39032205c03f50738806416e08783a6a0ab1984819cd110f5d40962bb8560a02b150c2a28c289fe7122c246807e991b)) (q (ReplayFast.packedGroup 6 0xc455e80271106029c01988af0fc62b6406283a9002e00540098025018a20a41f28aac83230f2c29a811b0cc100c6018896d15aa1dd444080a700ea005c00a844903220b540528329223d064600b801500261f8c039ca75154600dc01a896d15aa1dd43cf8801002e00540098027147a0e5c7c44031954600dc01a896d15aa1dd43cf88011102005c00a8013004e28f41cb80a710f600c44438a7f150a3434533807303221f8c8ae41919002005c00a8013004a01d403b8ad9104620a423a885d068a2b02039c801002e00540098025110601d40398077157a06440c6869f01420b4c3ff88b515b2208c0628829090a2ab67128ac0806300540098017014e00cc01a83ab14b62a8c01b896d15aa1dd43cf8801004a009c51e839700ea00244438a3b14fe2a142208d0d14ce22d453a87e3186a0b5442e885b06160d140184aa392da2b5401a8037158a005c00a80130eea1e7c4408027147a0e5c44180a700ea00cc22583ab14b62ae453787e314ea118422b8a77147612b42208443059e0d5c6f188e5110e32ec00b80150026009c51e839712da2b5401a8037004a2b14053803308960eac52d87750f3e2ae453787e314ea118453b8457147612b4221844100ea0b3c1ab84690e5e221c5438d5915462aae1f7821109dd2a8e00a8017002629dc51d84ad1102029c5558aa314aa01347db83cb04be0a5c14a833b0712360c0a08aad038625744db89230956351a7dbc0131d9b07740954de3889601cc27a84f103aa0fbc10a8887150a2a1c6918d591bc52ae600a8013002e029c019803508960eac52d8801004a22041cb807500ee1f64411888f150a2a1c5338d231ab22ae453b882910ba216c19b85fb15a223846e88de38896029c00b80150026429c27a8a5503d601340a281430712046c14a825f07952ae61a2882910b925b60138883006e00d43d1896d10021f5c3d0496d802e00540098027147a0e5c4438a8514ce25b45608025068a0c524b6cadd002e00540098027147a0e5c4028a5b110e2a146368a67097a2aac5518037006a20ac0048cd311a2074c4b68031095635cc4df880101261e7c2e687670f5525b600b80150026009c51e8037006a0c6c19d87ad10ba1d9c7b24805814e00cc01a83e507510e5e05383cd07ae0e5a018caab1546234c6a088d103a626f2013c037002e005400980351f6e28fc0138a77004a22145428a6718da2b142a08fb114de1ddc3cf88010061171e35588b280630fb401880350b8e0aa412f882b0f6119fe76686608b8f0cdc18ac82b10b9009e00a8013002e0c5452d83d3004d0d9e6868c2c862b029c019803507ce0ea2013c017002600547db8a3f014e00cc01a888914fe2a1453e8a4f18da0c5422583ab14b6118422e845f089a29d43f18ad90ed2009441387ad002e004c00a8a3f15b21da455580270f56164c1b3800f044a088c86087ed12b6245c2e38493004a15c433f8b1c86cf0a0c1b3896f04cd164e18d88d286cf2aac0138983188234c4860431591122a244848a8518da29fc6af8017002600547db8a3f05062a8c01b8027006a164c400879f0ece21bc3bb802515b22b148c28805100e209c53a87ab0f5a14ec29f83151476480c52d836706d2099c4b7896711e2090c1b2838c86d30c6c55c4367844a086c1c643159512242453f89ab05062aac013831506ce378c1b4896d04cd378e24e8ab9861e13321b3c25f1356357c05383670436108c6ea849b15720f9c1e1436995562a8c013826712de0da44b9431595562a8c01382b9062a099c4b7897318820da6478809302de0da424f84248b2722245428c6d14ce29fc5278d5f002e004c00a8fb7147e0a0c5558031004e00d40128f8914ea1f8c56c88270ed235cc42e87e70fd21eb419b833d0686088c12f8267055220dc2c983f307ce261448d8a5514b6378c6984fb7806e00d47db510f8eee443a902c5c10c012ac655883aaa30b005c00a80132309480e0538033006a480623d83aaa30b200c8c2877714dd47fe35b88b6a3fb183435b8632a3f70d148fcc5fb10c541c622e9070a3ef03bc49451f58d823ac28f9c6c11b6547c61678448a3df25a412151ed938a47ae6868db2a3d30ca43fc4c35806e00d461a51e788c213328f2c2d5088d459e1209166948b117c5224d539112354c267453d8e3a14f432e51e38fa622aa8efc4610185475623080f50d824752504c0f51412371a8eac38f13322a546d951d3804a35dc51f51cd8d5622da8e4c83b1245471e6a085fc959b1e84566879ea35b02fc0bb51a788ce46e28c7c5f71885462e4448e519ca219828b8c7770f3d45b63d088230eee1e728adcead1bb5453636f91358c3a194a891c70711aa1a1424d816d088526d647e89b4818b005c00a8013018a296a7dbc7d11b213cfe00b8015002629e43338f3e9ee71b244594e5b8e1a44d2235c8fd136a11aa558c44b1f1115ae24283aa872f3edc55c431988de1102067c32706ad029e06780a71c262b42067c013002e00541ba8abd004a0e5c1b68a5b019e22bc0628877104a20ac56a8e5b1b0d0b862548f72814f005c00a8013072e29c41b68a5b019e0d7c8a68ac9014e0c64464844b05c22954291c3d901850b860098017002a033c1ba836d00ea01cc05383191192123c46288010a4629f46748a8514ce45345648025006600c41f7821102c2) (ReplayFast.packedGroup 6 0x247d5409b8012026a022c00900892c260048b08813f002404f40478012011a024c00900912c060048b009e2b002478b4ef580123c52623c009188d3bbe0048ef49b1f00246c74a8d80122a32677c00919dd31360048c4c98a30024628407f801201fa619c0091865312e0048c4a8e7f21e4353873f0d513b9e0de81b10889377e6ef8fb08e534774542439b80123b9c1cd887310f221dc0238049013e28ac40a8d1f103e0094537858f14d21814394864f0c9a460c0d987910d421d743e48a3714e628fc3098703209d1ca60048ee710f21ca45388a690736205453780251456347c410887310ee011c024809d0086199c53985fb2302194c28e87910f9228fc4b8c7690a8225c4777518190ee192408881b91192237c450889d06b20abc83d4729a3021ca48c1c009013e0e6c40a881f0b1e28ac68f8ee710f2026c32781ad0d4e1cb2394c00914d23b9c1cd8025102a29bc439887910ee011c0248885150a31b439486530f221f247d88a3e8e530024773839b103e460404f88150b1e28ac68f8879013606b40dc86a711921d14394518180123b9c1cd8025102a29bc5158d1f10e621e443b8047009229a44428a8518da3ec451f87c90f22194c43988791dce21dc0d686a3146e382c90c4ee794d20e6c01286e914e61b7c51b86ab1002184c38180090bf621cc43b804700921cd45188a33120a299c6df921d10b50e6e7738a71004a0e6c3748a73110a2a1c51a86df146e1aac38191829dcf29a4004839b0dbe28dc3748a730e06184c355802510e621dc02380491cea28c44828dbf147e235e3e787c8873700944398877118a232c9118a77244228dc1cd88dd14e6382c8c0870711ad0e6e004809d11962b9491088c5244629dc012887310f221dc0238049013e29c41cd8653110a2a1463692270ffa29bc5348fb11dce28fa913c5a90b192b9617c8ae4a44b0bfc1ac439b8736489452d8d5f14fe34ea910c009118a232c9118a77004a21cc43b809b24421c04705918111b14896225835f01ca0e6c52d83d3071d488e00484d909c62c22910c8790d4631cc90fc1af0319487651f9211904a1f32906c2db061125fe0048047008a25fc470920d14e53ed617b82d29c170024908497f87ca00247058485013a28ac4bf88c7060216e41ab807f037609641d64e0b890a23240048e0b090a026c023804514560f9427c836d078e0e9c7da82150dd20452705c4851c16486e24281b71191486638a88d0a42f06c40c749af8b8626ba90ac3cd0781484e3be88810f994846412882b160228fa907c009008a011c64d520d87ca482e6a883c0a0ef002483b52098e3e129446c520788c222ea902c11f0e3e197a901c8410f5947a608f865f038e04fa83bc8e120ed46161f684ad1f5145be1f683c0a2db328c31a465791c6195a8aec77d108e45ba8abc7010cc5451638a890aa14f013486792050abd3ede23188b49e9729f479fcce912613b562a08e098c261c0c32e4de38c261c546df4c778e36235261ac46901e20e52570cfdb11a12b6656c828095bb0c8c27b4ad9866247a256ac8e509e52b4670488b69263184c4984ac98936107a562c11b1dad2b0608d8c76957b07e409f4ab99a821802556c90d009d2a8e6748ed69483046c24d83c492db129462149318e2a197a3f1cd57138d029e30987030cbd01de3608e4280eb237c45340738fa624c201ac60b0cc100ce35080278bce1fda00bc1c5038e235200ac32506b1004e050812a80132b7400a8013002e009c57080350066126c00487e315b228fc41388d2806f0cbc1404035806e00d484d403380e62b0400487e315b2009c5708037002e00540098035147e209c03a87a1100200cc03b83f5228901de12f80170026005451f8827147a0d1442e8a651ce2376a019c0150026005c0198a5b10fe029c1e183cb079a0fdc1fa811b14aa28f41a2885d14ca252400b80150026455c0a0814301ea07e479f8ad080eb00243f18ad9002e004c00a8a3f0ed201cc0138ae110fe029c03b87d5147a2b1403a828107860f2c45183f714aa01344b680a303ca075c3028ed515a215042fd90251ddd25b6009812a80eb2b040098ac510fe029c050807507860f2c1fb812a80eb028400a8013002e00cc52d83cf068a1da412f896d00ea0fdc52a804d052e25d46478dda80eb21fc0538075078925b641388dd15a217ec6ed8a4110c501d608d80130256150481190550c162b22039c009004e2b8443f80a7002a004c1f888df07860f146c988a9114e1f3c14080a1064613dc0a8812a801300540098017004e2b840198a5b10fe029c03a803700ee00d453a802500e646143ea87cf147a28fc4158009072e28ec53b83f1095a0f0c12f8281014a0cc4194896d0f3e208c6a587ff08921a7c2c6496d8ece1eb42208f4b148520161988280872f0d142308f368067029c019803506970fac1d4407380ea00dc03b803522d9009e00b80150026009c03940c5916a00c668689c4804f005c00a80130fc62b64013849b1f420092013c037006a25b456a87750f3e20046c88ac5002e005400980251102009c51e80a700ea00c441287bb019e0f0c1e5807302360e5c00b80150026223c5428a8714ce356442e885b068a17ac2fd8a7715a220141f788e114b629540268143028207ac07a84f506963bcc3b04031802e00540098073006a))) (q (q (ReplayFast.packedGroup 6 0x348c57480a9124e098471949339c92046c05980b501ca058c59482951caa2d343e88b2d1c76223c53f8d0d19ba2d5459e8097012a026444187150e16499c8028b490d5649ac42686d916822d744738dc7116e2cc4225836d07ca393a090c2951c92046c72a8b4d0fa22cb471d888f14fa29fc66e8b55167a37bc14a8e49023639545a687d1165a38ec4478a851a4629fc6af8b55167a2ba404b80951552026471081211cc63f6472688f51266185c063895a9cc720dc5a6888102362ba45548e631652047402688f504c241bc1a28da51671048659e8e55169a0a545aa8d2f1c92046c3e88b2d1c76223c5428d2314fe357c57480a9024238cc7268b311cc62ca408f804d124e098619d8261052d398e05a80b307d205a2726c3632341048608d8ae9016a02cc054811d02422ca4493816910660fbc46c84a3167138ce724811b1caa2d3414a87d1165a38ec5748aa911e224fc7194e3b816a02cc7314e33967a39545a6829516aa34bc3e88b2d1c922ba4054888f150a2a2469189091c66047c026892710660cec46c831b052d38ce08d80b501662ca40918169039e070c1f78eff167137be933865b8d5649ac71a8b40852b39545a687751caa2d34724811b1c66222453e8ce9052a499c46888250cb62d043058f4f0cb9196e32d8c598c3e457a32dc0990a96393214ac29516ba2cf472a8b4d1c92046c719888914fe343466e8ae901522aa435588b3116e0bc432d88d511a2073c18f8b55106249ac4068c271682316c620465b852a2d7472a8b4d1c92046c719888914fa29fc68686ab1166200420e8ce90e16196c5a486d51682498c28e8798852b025c04a8099052a20545a88b551c421c543859267200a1b645a442959caa2d34724811b1c6622245428d2314fe357c66e8097012a02643cc879b0a3a08f414a8fd918b22d04297854b1bde03943258e3a9bdf025c04a80990822401420e87150c9e23444388dee98b302d4059860b0c6a039407a8c58852b1e6c11e87990a3a046c7198b3d016a02cc0388cc304a62cb484e8b410a66182c31a850d01ca058c594804d052a220412f87c8a13b14bc51586210212193c208841c9c6702d40598e329c9342745a08e491caa22143058b4d012e025404c8a7f14fa33746868ce90cbe24c476b9267200a2d2435586d90c621dd45ae8e6b8a3a39aa84ecb3d213a49ac5aa509d9c9239545a6926724da198c29a88d1104a22043ba87c28f9721bc3e54e49967a2d54724909d168249ac32692670c1249ba84ece55169a2d543e88b2d167a2ba40548097012a2aa404c860b110a29fc5428a7d19ba34345338ce90cbe24c433091431dae1c7c933900516921aac36c8ed316ba14942a888b711660bc462d8c411ec2309a724c51d213a49c45a08ed3110a1aac53e92671c9149c684e8b55167a49ac933926f8cbe49b64e88a87110949ae355841d0daa46cc5a4509d812e025404c860b0c262d04802909d0e16499c36a8b48a13b39545a68885150e28d46ac860b168214bc04a80970132184c80286090f222d543e88775167a2344710882516a21fe493590a10c9e42745a4526b965a03949358b2907c201340a0526b812e025404c810f02063f640088a2b05a22cd2934c88110f5398e1e683e11cc5499e05c80b50e021c2c932c75d1691498e3058e55169a02e405a80b30cba1984380870b02362d243ae86ab0c62337453f88891c670f340b48e331651395672a9261910a29f459e925f8a82470c4158b549cab221453e8c8f0e162d2404a809701321c5480280b50e0202e43ae86d51682182c36c8b5d0d561c7438f8ae901522aa44428ed314fe33746868e550c6622cc45b81a30b460bc46208c271082164e2c987b0a4bb01bc03888cb1b5e305423d9108a4b71a848025259821e193a155c2710555495e4b982669e5f02dc05a8f2ea4ab205c29687f70bca146a929c4ad24a206b4618525187ca0e9a927c3f5114d493623d836f088100de1e380370789492e0dd8d952493008408a524785a21ff291fc3a9074a06e491f524586de0e94921c47708f201fa920c3710ef60ea41d2879b0f3a06e42db923f860e01fa6a1c3111a8548f63e98cdaa47722cc45b880d08b6245a91cc873088611240de82f900fd44066478ce923861974331883f10ce185430b9100a387323c67491c2986f14843178395071e0bbc10f8365186d48de3bd879e8c3716e40de807e8c33186430d523586de416a7f1c47d118d1a2e34586830396066c7f152339866123446452318ca61e5c1d5522f84ea1f124dbc45708ce12ac4db8916a07735cc549885d233e17c481d522d9b6e22dc3988d52a457234c6a380170626309a85ac61d216a36ba4f9c57313e6255a779c0dd1de548a6594801b003a006452a52238bf21afc71b522183ee1b0c39b521d90f221c41e183c703c604aa8eec0d7022d46be0dc8112a307209c5cf51818752035c77750e78686310a86ac4fd235d323604b80950132182430e865d0e064012004c00919193f0e0048fc28fcb00243f24ff380123fca340c0090d01347e0048d1ea14700248514f8580123e12805c0092015315e0048c5699430024650491180122442270c00909c1413e00490e6a01300248044d85801236127fcc00921a90f2600483c89faf00247fc4d978012365a7d5c0091fad0276004809c9e2f) (ReplayFast.packedGroup 6 0x10bc72583c4a4cb2cb45aa8295012e025404c8fd900220e5c59a880110060dd45a8887b0ff21894311926499232ca40618b5d016e02cc04b809501320fd43ea82b1055e08f412c825f167a3f642a080f508c21ec46488394a51f02dc05983cd07b60f445968b3104b21f54158528d88c6203c7c4528b81ea0e52943c8830c524a1a944c80f116a0ba442e528387da3c9a8a0c5d12281331e6748cc698c31894630526795d202a425184a5184d3a0612983aa90b321645aa4d7d894635f242ccb3d10b2025404b8099250640143058b2901862d743148295110a2d641cc88e316723a0462f88b3152a3c3c0e486311b8e1474598879d04b208f4596894d809a0f6c4a64c5f852a01c4400880316a21e6429986230b161a8462f8d129d030e6444e87cf24ce3a0242cc60b1652030c5ae8629052a29fc5428a7d19ba343469189e719d218cc3188dc71166147459888010f3e1e6411e8259165a2cf442c8541169a1f3c5ac92878ce6048242cc04d0cc215840998858a50719dc20e8629017202d404a80990e5a1d7494188e30ce54a0e0618b5d16522ce49418b31016a19dc20e80b901320254396875d0e2a18a4339829501322d546bb8b4d11a220941b6901318f6145c2a552858a3a33fa941c6b701ea36cc940cd7f23f949fe14a88d11c4220945a887f90b164992724ce4914fd3bc606f8ef124fb0dec515527b88a222d293cc115075549c623184cc884f170c2e8885a8187109c46e8b5924e2025c04a80990e2a030c802526f852a01b41b683a710f6189408a4e238b161a82213c427017202d493787610e02388a93bc833184d49d616987fe983b1f4460e525d868a1352760c51110f530561ea8efa8993242c59a4427a4de2312075c761012a026439640c3816a49bc05c92710e021d744708b3916aa0a540618b410cd236bc30e8b2902da1a844e58a7f135603ac40a91590b16112c2648825119e1fe41598437084e2cd2264c295012e025404c8e25166a10c40c58437025628ac3fc8a8b10a103ae30e86a11b5e025c037806d013201c45a88e730b1e20a432980210046234c089925d182a0b5424d836f117e1102061d2710e02238459c8b55012e0264061884f16a220a414a809900e222145428c6d1c4a2cd41ba8ec1167a3ec45a6888110f6188c515854b1c59030e9379159102a02d405c87010eba2ce404b809500de01b40618b35091e12ec25088d306da0a5404b809500de209441587f9169a0b4c8658881003e2a2c1e181550255030e9379159089620543ec88af0e5e0a5457480a9012e025404c847b1fb20f4c4438a7f150a2a2466e8d5f14ce31b448480c316522cf438f871d24ea03ac24d84a3184e248c4938a1f12ba20dc26484d5068a2cb41f98fa9169a15043d587b10eda099a264c4c903fa21740328067102503ae57480a9099a133c68a833d01d549d638e871f15d202a44678833099e3454075527392ba07f2938c8e116722d5414a809900e223542508b3506ea38845a8881511a220944158c5f0ff22d34168888110f614642c686251455030e07a80c321e60e52937c6d9083938ce1ba8295110221ec7198e4b151549961688a2a9af70ea40688eee81870f6406180f51af507be0f78736a4c7036435151a185d6133284ec3cb05460f126ecc6df08390a5614a8b590eea2d343bb8b510ece22145428c6d1bb22cf27c0c18b088d3d3e66e8d2c999f333c4444f0b816a02cc1e68eff824a0582731c6bb116539566af8d0d08d23e041ca4e4f8e8a1caa6f9c87710de0fb41e24c3b82422d6214ac295167924ce4018f0a852b2d5414a8b490eea2d343bb8b51104e01c404c87790b1e0e6461d42958eea2d343bb8b5116aa209c03880990ef2163c499839910ea1d9c04b80950cce2d043058df30a823b2c3a286a1052939266868e3b8d6e22ca6f9c399017202d43b087010c163b7261dcc3b11a124ce5aa8875073224cc5a0864d0a26193c3b380b9016a025c04a809900e21dd43bb877b169a2d442c78a2b167a209c06986a7200a184c76e87010e06499261dc875187524ce5aa877716a20e6405c80b512662d243ae8def8e02388266bc18b0d4d24ce3bb8b5112662d743ba8b4d0cb62cf2499c86f126637bc45588df11ba2ce45a483f5165a2cf42fd8775169a1ddc5a888270ef61de451580bb0ece2ba40548aa9068a218c5328e7119ae1eb4710853b0a7e1c448424def8eea2d343bb8b51104e1f5459e8b2d1bde2d7446f88dd16722d241a285fb10c629947388fb09bdf1f545968b3d0f16227c3ba8b4d0eee2d4441388771006196c5a488e316720d141cb8f371be62cc2499c39910ea21bc452884d16921dd43bb87870f122d345a88b55118a2cf43268b5d1682196e78186c114c6343476142958e2a4012130c0b7016609dc1f982ae824339545a68b3d1c92046c14a87d1165a2d5471d888f14fe2a1c66e89d10242405c93389330cb5048614a8e49023639545a687d1165a38ec4478a8513ce348c5aa8b3d15d202d405980a9012e025455480990242039405e81631652047c02689331a5e37bc41b8e6311ea3f6413080f101ea248c8378b41068249ac32a89170a3a17dc8674e3386ea3c9443d8621145537be59e8e55169a0a545aa8e4902361f445968e3b111e04844998d2f016602d407281631652013408f80bd150a)) (q (ReplayFast.packedGroup 6 0x1b420e801f05a2063220ec09700de28ac0c582d2869719bc09040c39066218a05cc0b901862d62075c1a1099d02e60758b351876128405a841d01720d2c5a086671fd93bc63348ea481d702d420e80b906962d040618b590cce1d743808ef111a1030e07580c3187612f444188e6869335d41a450e7831636ba778cc3b097a2d54075841d06962d040618295017202d404a80991056239c5a6866710fa1d74396861d2142193443d80d50a5e49f2719c6bd0d763102671c04d22f930ee0758b3916aa238c5ac841d06962d0414a8097012a0264090874518761c54802861d19c6234c414882b16a22d343508daf0b163bc49344ce386962d0404a8097013203ac59c8c3b0e2a401430e871f0e3a238c5ac81210cd21d14442841d119e338c59a86a11b5e062c7194f2f8a823ce2719cb3509362a1453380c316ba2d541a58b41052a025c04c8f2f1a862174400880316a2162c5158e3305a234ba797cae9015226f2671c34b168218745428a6714fe34340618b5d16aa107414a8ae90152025c04a806f00da2aa404c840f094e46ec491923b19c6069c45a880110062d446d78eeb031a21ec00f88811b830b4c697c8510ff130ee1a58b4101d62ce44718b59024219a4594874516aa030c5ae888514fa33a453f8d0d15d202a404b80951552026446888d51a5e20cc61d90050c2648144918093137e12ac8dd8eb7247530ee5aa88d110562d347108b51083a0d2c5a0861d0d461a842c58ef109a1213600f818c89a30a5493440eb96aa02e405a841d0ec20d2c5a0884d0cd21c0446888d51c4220ac24d8b51169a03ac59c84a11c662cd2075c0c316ba02e405a841d0ec203ac1a58b41109a199c5ac87010cd22ca444288d509362a1c6ac8a7f1a1a19dc59e872f016e02a45548dc109ee13d41e6844b116a20344078a27034a06840a2804d07da2cb2075c0b9016a03ac20ec34b16821b5420e434b8c160d2c61d866d16b2221453f8cdd251e0d2c61d866d16b2030c5ae84d116722cf44428a7d198e33a45428d2314ce29fc68690e70c522ba40548097012a2aa404c91750d962d541f79265122e24f49338b35095a3cbc7ec89231066350c469886306364a4433085410aaa2d347d48b2d07ae0a5a948c12d016a02cc036811b0246058405d8118a51f0d2c61d866d16b2221453e8ce9250f1c7c46a926f839e197a933caa9015231045749031222a235438f8c26a4cb469c8dd8b31166a3cbe2568f2ea2eb30ec8ba871d0e3e2d541a5866d16b2439c2688b3901862d7457480b701522aa44428a7f1a1a22cc45b82f10896316c48b8923222a2cd42568aaaa2eb030c5ae834b187619b45ac90e715d202a45548b55110a2ad453f8a7d1a1a33a445988b711a2235432f82f118b620cc0e78c429d073a0c5074dc1816e02d453f8d0d116e370446a4c3b89a22ce442688e31875439e0618b5d0d92439c4598a951e1e030c5ae860b1fe22cf2873c0c316ba20345aa4c378c163b4a268c0c316ba2cf43058c3714fe34347508cdd1fe21342750c46515731b2c45b44d1986e182c0618b5d14fa331c84d8ae901522aa42688ab91882248c93388d310662d5261bcea11c5d2ae62318a7f1a1a22d44078b5489a330dc1a58b3d1d422d6484d80c316ba04b439780a9155224344ae89fb122e07f423190e707a60f745988b2d009e0db455c8b4d110a3c9c6aa849b16aa0d0c4e384d0957315044428a7f150a34344f388b50ac2203c55c50e788c622247c48a8905d6242426a4ff18d9214943184c3781862d741a5909b1d422d6459e8c370e020f344448a7f1a1a12f405c80b5012e025404c83e91fb236cc35588e70ec130de30583cd111229f46638ce914fe357c6868cdd025a2ba40548097012a2aa404c88d509460fa44938fd9128211846d98c2d22ea1b2c3648c370c693a861a58629052a02e405a80b3012a02641cc866d0eba3a84201816b020221fc7f8849b09422cd41b683c30e5a21ec34d8623089208cc515509b894a3c6a7f8c0b5069619b41cc80b91fdb33d43ae4ea187ee02d4059806d02d605a4068811889a3030c5ae872f01522aa44ae891703fa118c2684e9b867a439a725c3c51fda0f0262fc6831166159440087f690b31f3c453434b86962d52264c49b130d0d2e42c884d0c5219cc0618b5d10b202e405b80b507321d843808d77169a0d2c59c84c907fa3a82264c099012e02547ec80b7016a38fc1f880111d3613da1a5cb290c161c046bb8b4d0132025439683990c52025c1a58fd907a203d484d87cf18bd0d2e38084c901320254396829500da0dbc63d86250c46392c08a8a2b069608ac64d4c918c4621ea42cd28716b2238c59c8095012e02640618b5d10b21adc80286ab165221fc9478c91169a38fc93280c316ba026404b80951fb2238c59c846116aa2cb41a28ff0a13711846168a951e1e266431a83950a3a08f484d5265a50e2d645aa88e3167232445a68e3f165a0d140618b5d16524a3c43f8095012e026442c86b7200a1aac31483eb24de3fc60618b5d0c520a543e78b3d009a317c79b88b5104a2a543e281c91fe132460618b5d16524a1c5ac88e316722d54947887f012a025c04c88590d6e401431487a3105621446488b2d068a49941f592911e6e49be225926ea5230db45ae829500de01b4400880316a21fe4937887b092a) (q (ReplayFast.packedGroup 6 0x1cdc2678339067e03cc2cd8997988226ba392c60918d22d0233fc3eb074902ce05c8b4909a209845a086c111662a546aa8e2f152a241478783cd167202e45a480b50166373459683db165238d4072872489a309845a080b916921b0405a80b3012e025404c8fd909a20f344cb8a8116720f3c90383d1165a2a545948e3f1e1e24143058e35169a2cf407285410cfd2a061308b4101722d2436088b3132e09845a08a95120a0f3405c8b4910fe2a047ce8b35158a3622540cb5501722d2471f92a8932f026404b80951fb22d6469b83d3167202e45a4826116821b0475888bb166a112c6e7490784c22d0405c8e0489a313441308b4101722d243608dbc89a309845a080b916921b0448384d116b2026404b80951fb209845a080b916921b044828dc71c6a2ca40728b4101722d2405a80b307ee1c9656281608a9f3d4c1e144d184c22d0405c8b49077b1b04612436789a2026404b809506ce2d641b68fd9077a2ca413088af00de01b42078497040a026404b80951fb202dc05a80b300da0f341e98b3906f213bc08c8fe4877b3a1c1308b4101722d2436083d918490eee22b8b0c86cf0de41b68367165a02e45a4826116821b0414a8097012a02647ec8e6907762ca407a83bd0e4a1e7428e909f06ce2cb41dd8b2904c22d0404c8097012a3f641af854f15e91c963e78b55167a265c5a643bd87aa03d405c8b4906be1b0457480a915523c3c4cc8dc50c721c947b88dfb0a4a2cf21ddc099012e02547ec8261168202e45a486c1115e0eec59c9207152a3c3c4cc83bc877701b408c80b7016a02cc037840902c20eec1ba849709dd0ef6130806d02320d9c5968b410132025c04a8fd901722d2436088af15d202dc05a80b3015201bc0368aa9192a0fdc1ba84fb02c22cd424b860b1c6a0eec59e8457227603dc2778ff122d20f3c59c436784c22d0405c8b490d8201b405b80b50166025c04a80990faa37347ec8119077a2ce420382b1055e08f44598a9513320d9c392c35f01ea0e4c2a7c45709a30dd459a43bd8132025c04a8dcd1fb21f541af8261168202e45a48461185a2a544cc83bd079a102c8ea8b28877b0d7c05b80b501660ac4157823d072603d41b3cb29077a0582130c0b91692153c5ac8b3d06ce026404b80951b9a3f643ea839904c22d3439285411502194c2978dfd0e160fd464a8c3b145621fc6f2811b0cc613445074a8181722d2404c8097012a37347ec87d524ca187c3108c8d1456283c61d8d0d080e2a02392c54f16b20d9c69a87d50e4934d604c8097012a0d9c2a78b591b9a3f6403681130042325469a4de581722d246a883c489a33434459904709a22cd26e6c7d5016e02cc6f24d358a9e2d6414a806d06fe044c3108af190fe21ea2e3c7011991153e2a78b290132025c04a8af11fb2370c53f8d0d06ce22d48238c2d08962cd46e68b388a9f153c1b385c7049a28ac0818f0b1a6a153c1b385c7049a28ac08180b501663bfa2e3c54f06ce02dc05985c7020628ac1f9826f055134d62028b391b6e026404b809515e234d22e3c261169a02e45a48b3d255622145aa854114fe2a142fd8d0d13ce15642e38e009b6b043c627c3ff07512bc61b382590a9e313c4428a7f1a1a22d42258a8387ce0e924f2c10f0ce9153e05c8b4904c22d3414a8097012a026459e854f205622142b28a7f150a28546368b551f622d4457890050d62184c381868285571f4405b80b3049a0aaa130c36701320984932861f0c4236d4515854b15062d62130c3670fa2025c04a80991c623bac7ec89e5166a411c71f8261152a2d6459490e79aaa370a775cc4f0a5e3262718c36713ca2cd47188eea9bcb09646f2504788ae22d2718c3670fa202dc0598e3106ce3e24102844b08a22cc459c825907f20e924f2c0b906ce1f444f2904716b204841308674a08f02641cc90470ca614bc515854b1505411e03690470cd6192464c8112a08f21f43e8806d1d76336c20581129dd738fc5ac49e5804202e45a4809501321cac2a5870b09a236d48238b588e4b19ac205872489a302e45a48097012a026435586b121ce40121b3c36716b213445a680b916921c2c93044d186ce2d64457829500de01c495589e509a232541bb8eeb06da14bc39f825d0b16208c3cf52aba4ca36d24f2c0b91692025c04a8099200a1ac46da4367965a27945a687cf10fa0a541b385350f862094933436786ce2d52654c25f195134d66168fd886cf2cb44f28b4d0f9e02e45a48b3d06ce2ca40268295012a02642fd85611df2299442d88252026152c01080230a5e04ac69a907a93cb02e45a48b3d06ce2ca4026854116aa17ec4f2899781722d242fd89969d771f3c43e88aa932f29944cb436796aa026404b80951d763f643358b3d01722d242fd83671672102443f88ab0f9e4aa647d8b4c86cf280c1b38a62a54f14543b952a588f6232a4dac9b508d94a8e0878652a5430b443fc529f84de0f0a932c0b91692025c04a80990d821ac49328b40a53b007c1158eee883b10746d7529b81721c2c5a44dcd816e02d41f68dcc8dfb1bf444252998042044a94bc12b006d3a0e385860b0d823a0c32e529585d60bc426a52938b4a167c39e529187d20e92947c71124fb129446a52678172384c5a452658c3a40128bac36d16493fb63128623145530ee05b80b3056208ac157441d812a) (ReplayFast.packedGroup 6 0x161c16a416f800e160c03f86db02fa1a8a076cc4111e203b40b789289c0b0284052854b1c0300840954b5183ba2d426fec1b3042537ee4018b9e9bd7079c0ef86a29bd3060c2234de585921fe264ac1e71929376623183430999373e3448683039a46b26e6c1e301c5032e06581769b7b126c27b4d7191c62e6a69ac303088132563908fd88adf273446a88d10d060c7c2e5856e991b16ac2c74c3b8e061cd25aec60b21ca22ca5acc6a90d4206c40c64b5580f21bfa5a8c0d903192d3600380190d012d265d0918317392d0609c8bdf0d6e2faa59ec1b10b6a1bfa59cc9591d212cd60fc91371b892cc613983c2957b03d41e88abc965b06e424c4b2987ea1124119828095fb001c00d801d003229d2574c9091f4d2b960f18c78958b0cc404ac00701292a064338ff6936f11844db484b86fe0042424c60d150102261bf80888af31e0c2bc47cb800e06b403f47c78f961f1a37cc849014a212a37ac6f500f61be24dbc469136d00461418010953b010480a4a8186c22bf2516c37f002128ae01f90848af315e492a4a1187be477a4e1c0ad21f526be569908c91770f3c83847e18bce3f1239fc0b1135d134602089c288731e047e444358f0a491a20ec3ed23250e6617287e086cf1de4815434b8652432a14ac22d1f6908c63be8a108353001c00d8019003a28fa090c0070036006400e8a768173036476640b7800e006400e801b160102d65c68277180902ce0038d70812b006c7fc407184ba1e7a037c4751191001e0038b3c80db007c1298eee800f0484038852f016a001c05c829500de01b404a8dd91196231447580b310fa1f3c3cd81a910f63b84117848f06fa28aa059cb55169a20ac09080b9169217ec28e80998e1615042ac91c313c1025e1bd887a812b2d545ae80b3101e203405c812100e214bc5a485fb24ce20944158b4d253602545ac88851aaa0d9a04ac0990a96404a038c12100e214cc2878511004202e45a48b41016a001c5aa85fb0a3a0a5404b8095013208c4802841d16a202dc5ae8399086a21ec1a58b4d16aa02e45a485fb024214744b84435812a01b421a873e873302e446588c7073223aa20ec095012e026405c8b49024214745aa85fb168202d403885330a1e08c4802851100460a540378c1f0ffa2144169834b10f610fc39f434b817221f41a58b5884631c1c30686ad20a5001e00380b589a208c2003c00707322d5405a8b51016e0aac5ae40b7900602ca05ac121000e02d403885330132025c05b8851073202e414a80990ff22a746fe841c816f048403880b50a66001c14a87cf10fa1e6c05b8621192a21ea155c8df118902de43e87cf117628aa05ac00702420a5405b80b5012e01bc04c80230a1e28b41558a8111be2d545ae80b310062d4460f87fd10a20b4c57287cf06de10e43cd825d080e13ba516c1210a1a1444003839901722d2404b8099100213445aa8b51109e17ec8098a2d16992a060908511000e0a5404b80990556237c5aa8b5d0166200c5a88c1f18f62142155c023000e048414a809700de02641188c1f10a21f3c43e88a70f360ff4492825c846308c45aa4007800e2d52054c7070d621cd2003cb5901722d240038b310bf622145438d55146a02a41558b5d01662034407870b06cd0aae2429159046102a605c8b490d5638da003cb5906fe02a45aa8b5d150202e40908295012e01bc038823124ce209441587f9183e2d342998dd9119611d459a82d30556001a118c0b904622d22540c0b9169220042688b5516a217ec5404aa999ba390a054c0b916922d640598ae901522aa44428a7f150a35546868a671ef22d542fd880d101e2c141b389170e22248c061cd4301852a064428a8514ce37a2516c76916aa209c05c8b49012e025404c885b14c6293c3f38e210aca1c04383925a920f01341ed829891770a5404c80230456152c3e4412181722d2414a81210f322d5426882319c2e2d420d4c2950132188430f854b145608ac3e4412182422d643ea87cf16aa2cb45a6854101722d242fd8ae901522aa4385882b238628b453089e1026a1cec431885b0ac2156419d83450682168c0268c4122ca071446c412181722d2414a8097012a01bc04c888311761f445aa89070f262a045a8870b024219bc33a926b158a3f6412e81a9003e2cd4923927f04612b16129810f0ca6188430f8a2a950302e470b8b48920f2d5414a879f100213445a88f69017237ac5a444d19002205426848bb81722d245a6888514fa1c2c92f472586da3bbc6bd801f006d13460598b5c86cf02e45a48b0514622ba40548aa91dee1cec4688c41002e49da130c021031902ce05c80b316b209841a540b396aa2cf405c8b4904c22d0436085fb016628c471b40b381722d242fd84d11b9a2cb405983fd04c22d0430583670d822ba40548aa91e1e24143198ff101ca0e9c22588bb152e2a645338a351c1a216c73a873d06820c4c8a0870d033a310a059c0b3120e2a546aa8e9f120e2a6c4848a99146a2a3c4e68a951e1e02cc05c8b49167213441bf836704c22d0436088af052a025c04a806f00da026443f872504a60fac305863301ca0e9c24a840f10f63fb4802870324421cdc14381f903e202fc07c902902ed1c966e68b2d16722d0405c8b49052a2ba40548aa90cfe112c43d86090e4a0ea42018b2903f22a9431986310e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc03d818d19ea1a929b8c8cb09b2231299ac37b266a42d430e843d0ef61e541df536f8b8e1a829b6c54119b14dae1fd905aa6d3302c20f8c04a66b171c99a53679fba223a99ac49b130e4cd29b2c88518093fb625f8feca6af4d5c608536388020e929b0c70b17fd4d7e3858bf6a6bb1c2c5fd535b8f0231ea9accddb0f6215045ea535797fe23ec60350d9980630249a8883521b14d5660193539d9230229a8cc030a822f5a1dfc23b077e21ea9a6d34d181d4d3e70b8bfea69b302c5f3933d17f94d2e3608ed2a69310d437c85e8a68f15ec29953458e162ff29a1c8cb118a11d4475534184de08ea99fc3a507560ffc08a533d8d8224ca99dc6a50862232a99ccb9d17462e845cf8ddf17294cde5cd8ba517462e845cf8b970d82254a99ac7950ef60dec01185330b5216bc35285e9087a1534999c7c104754cc661688b3177a4cbe3608bc0a65b11fc03f4e0b8b5e14ca118ce0b105620a41188a3ea6570f341e3532985d2289a993c8b310b64c962ce8a26a647027c04e82d514de01f4414858f2643344c350531f8b721fda98ed0151bd14c6e0f181dd08914c6660386b717d94c5e03d807d092d4c560b58fad00ad4c4e1be84489c47188c7115069949e290a546c8e120d22a32988c26510721eb259cc76916714c3e1a984b309ed48061b79200a61b187485a8e730d4d4abe03f92ab255d4c2e43b83a8a6131dd43e8824d19014c1e3ba87cca60b1dd43e887c4a0eb0f7483a5303824a1032980c37925ff0ddc1cd52fd90060e5a97dc04707954be61bb809aa5ef0fbc1e052f588ae3d8a979c7450e821932978c1270781212607a8ba710922f2a977c461099d4bb61f9805702c54bae56287c8983b1dd460e52e9809a3dea973c4ad08854b962b28682a5c71e0413e836d0f9a179c9708a8b03ca2d341298fcaa5c3179c0f38333003544b60f9912ca5bf0d5416b52dd896a02cc1b683e509662d341e352db908e21145a652d992d2246a96bc58b1dd54b561b683e71e4d4b4e1a28f36a5a30db41f384c2a59f200488352cd855e0ab417e8358a59701fc298864ca59301ec0d986050eb9356e1f0804d111e356c0a052c787c2013465252c585fa0d5a961c5d70a954b063348eff0c9d4afe12983a8a57b343c69252bb84b6460c3cf416f8e4605ba8d5c8790d4e46ac35052b98c16399a95bc32306ad4ad62dc88df256a13d427881b7081201fc17d84450882291c0ea837d0db2063a95ac5b9060201fc773832106ad4ace20384f109e60d540db807ea39320f48e4516b9ba645aa958c3ef1b11413641a904c9ca3182c7288884a55f042c1d344c384ee22041e344bf8e161b0495788b7097e22245438a350986353225fc4bf1a994abe360870b152a2a646aa8a35111235342638736a55b1adc34452ab8906120403f529ba5361a8a954c61d1b5e4a6e350818324ff160c03f512188c2271c54a91e7099e30b46d982eb24560684890527790ea1ffc575834aa4d7188c3128a3e9f0711f47c1526787ce0db48c1526596e20f7c5e24c6f8eca31bc3ad5261a43a09bc023525f9a7a1fe292dc8df20153ade129879e9c6729fc68691151c663adc92ac8310a3d3ade25491bb1d6e248c91d4e33a22a29fc68691bb11aa351c38d8923184e38cc91d5247859a006a922c7691841490e0528fcb223d19662508658a47309f413787d69f9b48e4245848d1f9948e643c83ab2472190468f88caa483111c0ef818ea47f12dc00d523990f204441d5523388e611c403f521792c207f231fc8750f3e14c431f92079196478e23f91df88fa01fa8ecc8c9118a11fc68f4f2b90ea3caa7e6c87500fe347c7e651d58fb61a2a825c7c520961f228d6c4ad078546862a08715179d186e17891a0800f001c30d5193800e48e28c1c007247d45a60039244a2cb001c9205077800e41da004c00700113f0e0038fc28fcb001c3f24ff3800e3fca340c0070d01347e0038d1ea2a7001c8ec50a3800e428a7c2c0071f09402e003900a98af001c62b4ca1800e3282488c0071221138600384e0a09f001c82750bf800e42fa6c2c0071b090f2600383c89faf001c7eb4d97800e365a7d5c0071f55006e003801a8033001c00c401d800e007278ac0071e293c660038f189deb001c77a4c47800e311a6c7c0071b1d2a360038a8c99df001c6774c4d800e3132644c00719110156003805498f3001c63c407f800e01fa619c0071865312e0038c4aa26f0bc423550fb888e11040ef9216a197182c610509f9a8a2fd2846c007012a006400e801b00921f1a842c0070dc21b7403f5071821e06d40db905b10f2193a829c00700aa0aa2815c7790ef629c260cc007003a3062814c8f118820d8c45d4763800e0964661879d0b6e48fa2d8c75f0ec616c43025015800e490a804c3031ff306f424a4ff7860e0c141d64fed910a2a1c51a8a7f1a1a1c2c30586c11c263de439b8f8b1ebe235400b831f13853f963bf878114793f260038c330ff13f16003862300fe31342bf86a09f6b001c00e915295cb001c44083c70f922b943e24f8783622d42785c1e71f0d3bfe00386e70dd601fa775c7fd0fee0cb41694ee1800e006c00c801d14753b3619582d29d3f001c37186e51fe63e12743c00724662312734c00711be402271fc2f1188138c643e91e29a2334443314e2f8bba14542c649298046) (ReplayFast.packedGroup 6 0x11f482754159006209c1cb4f33856a1e247999397282a008c1df87e103ce0072a0ac2b5282a18746ca5415856a4fe436a9414a83b179c39554178d1e1fdc2f38850a82b1e243ca82b51b2a192c24d9415282e506e3e89398a833384c5d7541789363e746a68baea82b3b8c1d88d00a8272edc7588ba2877f188c010858b077d504646f8d8ea81f2f345ef8e7517c9503636d807e9e67171c799540b8c162fa2799c2b51e660084311850f077d50263058932a7df4fbc5f1540797423b0c5cf540580224fd45168c37172d500e1d583a507d204529fecc3717d14fbe20f8be0a7af06ec0de83aa9e670ad42da86ab27f21b5432286df27ae1e549f787d50f9e3e745d98bb9175e2ec45da8ba91e663b0a9f7c7e527c54f5e36f86d50c961e54355849b27ae1f5ca0093ef27f950061f38d00a7af1f4436a849b27ae4ffe30e8ee4a7fb302c6098bfd17b2301460792f51e673ccc7815373a6e62e829fdcc0d17b6301c7d88c10a7f3365415a53f780223e749facbab26f23b4a9bec36d26f94fce11d809ca7e32eac5168b96a7df43a44428a7f11a634345a48eb1279933ce6798e42a7db2e346078ba325fa2f229f5c3e91a014fa62f3801ca7cf115c2288b92a7cb038c04d53e391d235b29f0c2770f994dc61bb8379013d0efe1df86a89f3f2fa461b8c12877f06c40ef818c856b126c1df82b51f3e1e249b8852f19ea18749cb8c61255236bc04f82c908761fe46a587b710a14f768ac847d08fe10bc03f85a90ff94dc62e382b51f3e4f3c9b8539fa02a0eaa9b8c6a10d4a21d421e87fc9f3f4dc41df939f056a1e242e39397093636bc7cf818d00f23b349e3c9870ff14eee491880d122d4dc615a8789272e0efc9b881e70fc200742b45371856a1e241df8e230ad13e7e3128f9f00314cee0ef809b0c4a1a8a2b4d3cf0a6601f477542b5877e1e549dd82b5278e15a4465843108fa11fc986807f0b5214b499d870126e115a61df82b5093615a430e93dc8ad30efc3ca82b5278e4eec24d85690f9e4f3c66b93df0c4600749ed872127314f7e537841f147d2c661a2882710062c622b4c3bf056a12b42b453dd99ea4f6e63093b50d414f1e052832b064a4e447398cd70d4e027421881830a5a4f1a2b4c7950b8e15a29ecc0190bbe335a9b8c789279e335c04f937111024f4a9e1c3750c4614b443d83b122d1335e3128cd6a6e329e45378a69192a28fa2b4d3bb0936147463093b50d421a94304887110f2188c9c893a5086229dc53a804714e229e44e08a250072011444283c722da35541e680e522420eac7ec42b5a7864dc49e187950ad214c415a87cf0fca195c9c952f5976e302c6098c0f25ea2e8a15ad3c30ad20efc24d8cf50f2a14c43f2849b27b24da4874888514fe35544698d0d16920ad4600882b18114f6630e87891102037a9ebcf9d17663e845da53d5a5563a361b98e8c8fcb0db41f287e507490ad620f8bb106c2115c15a9046a7a322dc3608be31ec62f9232dcbe71816196c6094c958c1641322b4c49b0ad221c467a93cf0d4115a69e184b327761e541df93d10f9e1f5414093cf0ad24f5464a9392a7ab0fc464d836d074a1c9468084d9029a40822b4c7cf0faa0a041f887950f121a9499a8d012726238c2b4866d27620f1c43c80de992b1c8464a8a2d1dc14f4e42780b6a7a3171c9e193bb0f2a0efc9e888790c4618949e58a3b14e229e453a8047008a296c22b8361078e148c1f78a54a7a31e241df80dea79f16a42878532a79b2ec44158bb4a7974df41f285a91a024cd435253c9a5560eaa9e3c30900fd4f165dc8a2d1749196e5ec8bfd180a196c60753c38b8e4eec25d80a51ce60efc9c886a0955f463455753c19766200c5da533d8c12188c3128a7514de29e4539933d00494efe5dd8bc31f622f1a9dec6090c4618949a5ca7514f229cc9a58a70a777028c7399394a7730d842268424998b331455d53b7978a107c5e140df90f61a8c35080df276b39cc287809ea76714342a553b181b204aa9d7c3ff074d4eb600c8024a757011401b53a9912221ea9d3c36d19ed4e963118625013d0ef61de8baea73b487c465533581a64cd29a6cbe71826182c9a653918c46189404e536f80f601f424a43bf877e4e449cf801b273a4dba9d1c24f06114dbe1df93910c3a39cc9b753a197b630346038ddf18214e7e0f381df1b5d4e763c29396a7230efc01193910ef61e549ce801b0312079c3528e730b0614ca9cec37b065e4e6e165823aa7230efc9c8539991aa234c9ae882b26bd4e5e199832b0ff100465c68bb700222e8a9c8c0230a661dec3ca807b0b524e449cac1e703be1a929c8c01f003602cc0c6832b0d4e21e411d534786ee4df4088824f00fd4cd60d6818c877f028c99a80a506ee4d1c30e801f0ef61e549c885df0bce1fdc1df53938faa4e3a9c8c61d1f3e187405180a50ef60ddc00f83bfa16a063403c82d7077d4e3e7ce938d97622ebc47d8bb4a7172e745cd88fb17414b7e1bb87d724720fb411d92df05514e261bb9268995b0d8465649718bf625c29b9cb9d173e3ec45ca534780464d1c9b9538790063cda8b6d16d11094e163b487aca707182c5f2538197c61da45f0537f99de232a9bed2ab26f70f941d253798c162eaa9bac377004614cc91c9374a6ef334c6085375847601f416b537381464cd4011801f0936)) (q (ReplayFast.packedGroup 6 0x2e2c8678b729a7b1f5c440851d26ea34f4a59836d07ca340c9e58d010e56178c9719482a9674fc49e294051f3a1b045d74d3d8a6616bc03d93cf0fae2204a598b510d4a1c0439093b327a609fc69e9306a96701f444094c3298a340c9e98357262e52cc3908aab078a19cc276875ca6eb147447394c7269a221453f937519ba30445f2807717f5531e29985af00f64f3c3eb8881298a2d44352872127664f4c13f9307292a1a9aa62c88129864f4c39093710eb61d841e2815f0ce5530e545888104fe02741bc83caa9833e745d754bf9f3a52365d98baf1bea2ec2a3cc871201d51ce5dc8baf0d822eaaa33cbb109422f0a97cc1db014639cc97c861d201d516e0f281dd0d494dd6a27882920a537063918dc10d494be60518e7301421e543c493750136189480750e1904a414ea2c8e25283137060ea87609aaf239ca3386690eb500ce2c4803295fb0b0c2b4c3510611076ea3c87950f120ad42b487d728fa076c1f6861d0a622bf44728ad509e20d4c1aa807f1a3a080c85a8dc095fb1f5ca5894b720a652741bb9239248e08ea2b4c789056a1f4444081e10c3a3b94a4f41e191023e6c9e78569291a1ff41bb8a8b28b6079435241db95fa51e43ca8789056a1f5ca3e861d0a62355c324947303b61cac013c589004d076e05180a125f2076c0f281e110a2038c0df90e0a8e751f430e8daf0d421624a39867507e6517c6e080792879517e13983c101b201141bb8fcb28bd52f63858bae9aaf187432794570b12355c6d7870111a24e6487e84a1279943f687e8bc69aaf51cc99a4afd91ce1e2415a8afd0fa23e6c4408d570c3a14c4772887b0c0a4be41bb83791612055c334840c9aaf3e6c2998569291a16bc545872303ae1d8257ec8e728f21e543c482b50fae51f430e8531296252dc3028a8302ae192433494670e8e52f4090801b15fa00647708fd9094227045128a7100720f4c6ab9120a97b51ec34e81bf00fe0b0c1a78308a97704844858ee0a8cf239c6d787610356519a0abc64f0eca37f40ab8103028e0f0491c804695070db454154b985fe125aa5aca0b144d51f69e785330ad21fdc3fe947b00f6007ca3e80a310a1524e0d78ee8a8f31e2415a947929261f4444094b525560db41f285a907861eec3fb54b5a62e14cc30e949fa96621eaa49d4790f2a1e2415a94b90fae0fb4a5a93170a661874a5d949f292616243fb8fbb0d41524e8299492a977028c050947310a236bc3fc81e505f20d2c1e054b9a8f21e543c482b50fae52d498b85330c3a52c4a5b90532926527e1bb949ea0a70fb400c8273083a0d4c0929052a96f52c439194730d4552d6955848106da50042d494570ffa3bac43882331b4152ce1bb8379147628b452d54b18b121c843505493a7e6491c17c9492a7e71fe456293f310a151e69b7849128f23b9430e8532a8f312441b6936f0f2a1e2429987d70c3a5004a2b81b90212162424a82f928f234baa57cbbd179601dc5e0516198022f547fa9160a95b108c0e58178a9572fdc0018bd0a95321e443883cb012a526402354a790c60bac42d54a597be2e6c6f08b6ca4bb2f0c92e8b86857b10a421283170579528e2a087b0a94311845d3549f86f252761f68b089a3b06bc68e549b854213baa4cc87910e209e41e5549797f21f745fb549590f23f2c9c85493813a0b4aa48c0f522d9523e8068b46a91b4f3c2b4947b0035522e27884f5080a291aa44d16d034a3b4aa43c3e7289902de05b843916015216462937f11d5520e0688044a897512c3a288c4a9031c8ca36547f8d822fdaa3ec18d248e179c352547b8fee0cb43fe5479858651dc04e4dc180363702a3bc26d047551d65f48ba51bc22ddaa39c0a110a2061aa38c0a110a151be5da8eb117414be61bc92f8a8db1a943ae81d503191a06340946b84e60f0c1e583f3276151a612a83a4a8cf239c3b081d5042551961d382a70755518e2f08e72a8c3115c214545f8f0a491c3fc545d8f0a0b1c3fe418782fa061c870d0e100fd516e0ee8187079608cc04d530387960f0c9818044a8b3384c5e054578d42512435350e1a1c2026aa2ad3350755514e43c887107960f0c1f48ef2a8a3242c5e1544f97f250fc6a6544d878a0f0c02282791699512e98684112893078499a468180321a0404a83caa88f2d4484e5445977212845e55443906a3892a20cbb7179212849b4543f976612845e2543d80320632a1dc8d31e673ccc415882918014ede6018bd711e63022799cc03106a302215acf33276e0ad431194358a264fa2a04c3fd074d4fe639085e8856b0ad42da93b709361e243ca87cf18461b549cc53e986ea2bc29dbcf33056a126c9fc86230a1e1e549db8c4d0db211f482788eb09ba0c2421e9434a76f4fe43ca8f3327d24edc15a53c397ce302c607940918254ede28986230d56126c256942d27864ce49b48d3721d236cc9db5439978a50de4018bc6a86b33d435451e5896e0dd48f253e98a26143c31187fd272e307c21e86a903ce4fa2a19c6230a2650b2a18cb8917aa433c5b8542d86ea49a2a0dc2c90ff94fe615a849b27f21b54a0d942ca85f1c2c5fc542da7f23ccc30e83750f1221ec44087d6a857107c9af53e590ee1e149f2542998162f646028c0f18263b0ca13cead1f614e7e1b7939ea84b4e5c16494238ff21ff42c48850a84330dc53c541f989a) (q (ReplayFast.packedGroup 6 0x4f2e75493cb0e022c7486c545f80f639749b7945f28c72bc472e87cf0df221c431293930a9a4fe4a31946d29023bcaa31c89d11463704a264ef390e25134a5483f71de5517e72e8ee907561894a2b543da7aa2f829ffcc110d822fea9ead47f180d3ba61d583a50806045272ec8790d4e403c77440df81be397436f8d94a3671c040ed4e5d81be16d43ca8e5d0fa2365432586d528be397406f8d950daa192c3e885b50d561e549ff93d51f3a2ea45d791b317694f569ea93c906e229cc53491b300494ffe3e886ab27fe50f2a2fcbb717fa3e74a2f8c971791517e9ea93c906e229c2a25cbb91796325c5ff4e5d81be147472e8c05181e20ac6ca8bd90daa2ff42fd8bfd01322f6272ec0df0d561e5415a851d1b2a1f5c84286d51cb9511e69b88b6a8872ee46038c11214a2f2a72ec8e5110a510c53f8a8506aa34344f38c491cba0fb42785443910a29fc5428d0d13ce312472e8a83278d50f67ee888714fe34349e393c4a57b4af44425431986e2ef2a15c37901394f1e45b93e7172236cc5d34c49980e30445ff8c4917b54ca69f394a1172134f60938b4c858722dc4598ea310062ed46928bc683c322147698a7f1a162fa206fc0df118a232c0f082c30fa234f447584851f3a46ac980c1571c2e2eba69ec2c303c2037c46288cb115e1e2415a88e126021e543c4851d279e14cc03d85910b5e3c1c69e932917662eac5da937922da20a407288d11dca4fac38086250ce651b2994cee50cee1cbc3049329178a2f1c59b8aff177a388461b8ab50e3e4454491948914461b42994c62510e2389448588250e022c043528b5115154be6837804d03f90b0e0f080df118a0b0c97c932917f94e267128bc8a653302c28e8c05106a2f6460785fb01314be647094408587078406f88c511960ad416192f90a6233bc47552f9a79e14cc03d92f8a09b221453e8ce9289e41349bc93890c162ef2826d329209a4e245d48bb10e1636fa826cbc3209a2eea9c4c4a12856242a97ccf330fae234438086a10d4a21c443c94468587078406f88c511961e543c482b50a3a23843eb82c30c3a4c34a2586a10aca39cc05194931e66221453f8a85149e279c636856711a62344a1f92f928cd0b0e37c8795279e14cc2d78f070a9a4fe41b6940107ce515c4388625290e4274093926083c30b0c06f8789056a0784980c61d24af2204980887a8587037c46587950f120ad43eb947d0a6233bc1618bb7180a303c8528bc88587187446288cb19de23aca5b80331fe60a0c1618ee195f62ccc5d48bb1176a2e445d38ee1105634ec2a0830b150a29f48e18c6d0e3a1c7c00187b10cb3024c3b692568587187446288cb19de23aca5b8ff308960b0c5ce8bc328ce0d841e9865911db0acc9e342c38c3a22146778ff300660a0c2258a7f150a357c63693710e021a8c90f81af287a517c05d807f05860f3416e8fc9104a389457f8bbb1726000c476839ca6e3242c87e88d0a6cf28b49b2ce2517254ca65fb8baf28862f02826c70b2099052e1e1814b07954c9e5d484a117754be666c8ddb106a1da420f825f0fda074c18d82b3044608ec04f80bb0a822b0c54e52e38cd2496296fc1a109a9458635291610319325696f9365110a302c5ec8c9517cd4b7e53f8cdd11a2472c41a8c0717c201dc5fb51cb981a2fe403b8be29f8f234446a8fc7287d458631286a0a2b702545a683c09f8f20d4a334dfd910a32fc8674d579006217269ecbb71816303c7138bc8854337f43af41db9e66234206fd2f903b61e543c482b501be1f4469e861d0a62355c1f682a11f8e193c8ad88e50cea05440928153261e4b7ca4e515b8cd24ec49864fc7a66a4c32150c2b50f2a076c97c80df0fa234f42988d570fca1874799851d0cee10748b7930d04be0a8491c8047266a0b6c0c0864f00fe0b74184844b22b6221454289e718da23447e3935f26ba376c8b094969f8f18a439786691f8d456e6058c0522b64bd27e3c88514fe2a145438d0d1abe279c6368d590ace4fec9b988b7116a16947e391cb07b2490e5b9880316e1472e55794b49f8f2ecc6ed8bb09aaf3ccc30e905311a21c046ab91cb0d4134f69e785330b5e01ec799854d0df2234438086a50bd22d4499086252951037e97c81db0f2a1e2415a8d3d0a62037c3f28157235620a47e38f9d28313f1e0ed82b50f121e5497c8d3d0a62037c3f2801102ae46ac9e286290a3a19dc397888514fe2a146868a6713ce159c7e38abb1566212c55b51ab976a28b45d04fc790063d8c761882910ba216c0d3859d2651055e5d98a2d173d037e15a87890f2a076c97c8d3d0c3a1f5c06f815723564e2404f9483024a3f1a8d5c8811ce61cac9e991ab0d4a09fc92183b381b201120abc61d1102530c9e9937110f5037e47382b50f121e540ed92f91a7a14c430e86290fae220428e86770e5e037c0ab87212712027ca4180d9024a1a94a3185dd0baa1f343b083b3042634040c993c500223f749b38a7f150a2a1c9718d0d14ce35640588aaf28622ecc5da8b91234e20a44019326a8633f749f38a2d1f1237ee6fd8ba082af239c69e861d0fae220473993b327a6181413f8157260e19a441293b11a261a9206fc2b50f121e540ed92f91a7a18743eb88811516530c9e9872101bd4dd66578a6aa5c72a1453389e728624b8c41488d310b6200ca2252e397ae) (ReplayFast.packedGroup 6 0x335c51f8ec914dd48560228047242947ae1be887aa0771df4a164f4986fa0094779c23111a131262f185e70f9924ce1bd8781273609ec00d4359858a08ea0acc0df013205463c4942c823321cc1bd81e0813318740a887cf0c4a21d406f93cf294221d40a8861d0f2a308c03d87cf279e189443c88710c12037c0ac82b50a3a0d647ab88c5113a227c46e811917aa30045fc8ff51e66026208cc1191266062435287011c424362499c217262a04ac1e2435990ea054430e8795184616bc3e7854d279e037c15a851d06ba1be430e88790c1231249ab8f33267e382c49983590312110c352844908961c041598a4d21b1382e60488fb17f10d66705844b0c1218749ab8f3310f221d449983590e021a6c86c844905662932705c87910ea110c7a9869b26924e6a624c87910ea3d1c9fc9278949b200c5268f628aef31242bb93fa92674e043b48c031266301a1aec62510f221c47a441e1813a027c04d93d282a3189443c8871056a3d241ae8ef30fa2037c30e81e1279e19bc7a3853300fa19cc70587950c4a0ad421a9495014a1c841ab926b1556187433787210ce6239c3b081511515153e4148c1089db335456341e18c4a21e443882b51e9205641ae8ef30c3a14cc2d7807d279e1f443ca862510f221c406f82b50a3a10d40f08f47293e5254390875d0eb649ac276854e83c3187443c8609269a4cdc4428a7f150a33744f391cb0ace47ac47281e108961104165835709e20f3481d882917ca4c0c769503b91a24d7438f888514fa33a45428a6714fe34348a5870b17fe2b3c5e88bdf170a3b0c40186cb207507864428a7f1a1a07849818f63269d4c0e9ff8be4a4d749ac43c88750d4a17a421b9332a4d721e443a87bb0bce08ec21b86a4a3d718749a6888514fe33748e58d0d295e49ac7108c1117ca4ffc8f5526ba6ba28f49b04ef382b218943e8887910e2037c15a88cb08ea3bcc02393029de7037c465861d0a6616bc9e787950c4a21e443a843526863d1ca4a87210d4a10dc11d87c10f764fe21aec7950c4a21e443882b506ba3bcc7a4c047008a0f2a779c61d279e037c7a385330b5e15343eb826d0e424d2252eca4f0fd128f62308f6286bb0d74312861d0c1214749a5861d06ba4f3c30480df0a3a10d432d888514fe2a1466e89e72396312451e8be117ca377c5e64a3d910a29fc66e8ed300ee4ffc9ea8ddf17a10d7630e85330b5e15349e787950c4a21d406f835d1e8e1f5ca5086f927f209b453887b794d251f4935426d90f221d4136435da686037a1acc6a52692062493c415f85a211220acc0df056a0dbc0ac815f0b6a192c84290151e924e7a0afc0df02b2057c32487950a624e7a0afc1590c3a193c06f82b50212044430e836f0a62405403f844105920b14991802482b3365415a80df27960dbc9528cd71de6382c29987890f2a01ec03e8a5d06b21f3c3e8866f0ce60d747a39453089652d44738159147a009453a8a7714de0d14414938682b30dbc0ac87610e421eda0acc15902be4afaa5ac7fd086e1a943808e8486b3037c1b782b51de61e541ac866f0ce2228c1d4814d1a4d0d66779879501be0ad49e58cd706de0d64451866d1ddd0d6615a80df27963bcc299807b0f2a01f43c48e0b06b1514e1d5815d07490d66339854d19ae29741b787d707fe313c0ad835928a629c4a59ca69147e51f60128ddf14dd514e7a386f927f209b600d826d27350d6621a947b008e0d6415453e38d822f8a3dbc36f0f02006c13d82cb066a11243db869b10f53d1e0c487230d493bce06f82b527964a943c487951e8e1f3c6118faf0b5e3bcc9f1533f98062f846008933a7aa24ca779ccd729424fa42a686f927f2335c1b7933f0e463bca9ded39105a94cfe438854d0df24fe466b836f0d4a1d6c0c4889f28994cf67568f629e8f1e543c480df056a4f2c66b92a506de147499f853300f616bc52e949f277a14749e587891e8e50b41b7933d0d36112411994529e8f335c3ca853300f616bc3c4836f0a3a1a843528609267a06249a6888514fe33748e59495296617a43e0823b086e0eac072947d22da20a47a354b386de1eec11d8437280552563ca8789276652529dec7f7086a1edc9de8d4aa93f1e54473878901be335c3ad8dc10e021c849d98e85292a50b29cdd39b0035525643880b7292a4f4a93cc01b059609e411d4a5d86de11bc52e9278a67f037c95287950f120ad49e58cd706de14743eb85331d5601ec2d7933f0896527ca50865b26ae3254442935d14fe33746868f632395528621a809f290d527e473875b29271c0439081db290f1fdca3d8850a8fb303c8b68be4a7970dbc2d490150f2a1104736939f03161f2c16482c527693ee60528fb8a5ff09fc1e142aba90600da06fc0df0f124f2c155861d0dbe42fc9d4889d0c9e035497f42aba796037c3e787950f120ad46118d95279e01ec03e82ab28fa232c2478d2716a246cc352547f8c3a515c9868e7328c7028c99a53cb81be1e243ea93cb0c3a518ca3f548196f62ec45da8b91174e50545d9547f90fe527aa31d3cb01be1e24a314ea7a8f600cc75354638c3a21fc771545ba8b604aa9e5c0df0f9e1e543c482b518463654a3e93caa8bf266c22b8af4a79716bc03d93cf1b2a1e543c48e5d28be518c9e78e5d0f9e1e541fe83a928ae1824438862527960452a36c66d1ac5)))) (q (q (ReplayFast.packedGroup 6 0xf022d8c8351d9515de03e8b54886739b4223832b05a90d461818498856b0c0c22241518ef21dec022409985821f3c04c40df8c4600740c486a8813302641a886df0db20b040a880df0c461aac28e87d10e85054615a809906a231343a7815105810d461a88099056a1e24219861d210a14bc06f85770d2e3f1c1648f168aef026421982c10a5e037c30e8789210a1e541a886ab0d52506c0c5811926461efc1ac8a750aee29c2219c2c10fa21e2404c85b50d561474299862326923b94a02435b979211845d142c1813216c436c84330582037c1a886230e821b9428786a916a216d434687d500420634050835b0046028c62687950f120ad428e948705b60c242258ff3271621fc9918e4b06be0f341fb8f9d27e23bec5b145b1813216d41a884330f2a0b0406f86230a1e1d043ea802300421e2415a86a903622d440c6807f0dfe028c05081d5290e0a0416d8f9f11c616c445184f305fe13da7cfc35b0612326c24847418582037c01080991f3e1b94287862306a21aa40c680a101461b6462680230f2a1e2421985b50d56147490694870e8241349a2520d99de1f5ca43835524193ef66038c0d288a107a7cfc2c101be143c31183510d52008404c81b1031a028405185b500fe10cc01187950f121aac28e87d7290e0b6ca148f9f1e664fd4712943106aa1bf41844751a7122eda3a7c8790d2a3aca303cbdf0bf62f32160c7950f1210cc04c85b50582308c31193e885831e543c4843306a202642da874f189a1b9436c847d209e23ac16093cf0a66181ca0d86230a1a1be435485e9031200723a7c43306a202642da86ab056a14743a7807f030606f4773844310f20dec1be86a9276a162c2c482cf0136306400d94208e9f10cc04c85b500f21bfc3c483510d560ad428e93cf0a661f5ca0d80210c461be47e392bd03121d3c9e18f9f267250c498a83d31b6d1d3e28680790b6a48cc7de8355003a17a43a7875109e94c5645b88b3280e497c2309436a57b1e5480a836f2805497e5cf8db3178910ce219861d0f1214bc9f480dea3971be42a685e9003606a461f88fb0049254e9cf836f05ee4f2a2bbc02512a629ba219c0990daa1b7c842861d06a21aac15a851d0f121e5429780df05464c547e3818b004a29bca1489530aed0a8ea0d82c90d2e16241518eb3086611127e3c6a905463acc1be93b49e2f1b5484287fd0d2e0a8c759844506fa497c3858a729b0b0be43fe4d11a46611124b8c8f30a823442348cba9175e2eac7578bb08d1b237c6c2435186a2026434685b5056a25c47dc86910a6650d49ec469181321a4415a852f210a3c5c06f497186a21f3c3c480990d1e524a3a0c74117fa2f9c6028c0f1d5e2f623a0cc3717ca2f8c5e68bdf12e22f821a8c09906a21b64a2993f30e021aac15a851d0e82472c475800927ee1f447e351cba7e602641a886d91f72147415a85b527c6008ca29874105b61e54626868d0d5633bc18483550fae1d0e77293f68e83313434893fe8ad32ff460288fb181d0d46a2993f301321aac28e8351269a4ff42b4888514fe33746868ec323950d4628e80990d56514c7cf85b50db601fc3a1874127c64e749f98701056a4f0ca1993f503b61f44a0292bd28620d4495584f4a8674fcc9f187012866076aa29c52f27c54ffe1ba8eb2a7e74f8c6b08c1ea7c7026415a80df0b6a14cc34890850daa3c5e1518eb306fa3c5a151c37b058a112204cc0990c46143c15186a0a4d7238c68e88a30ebd0a8e04c850f0a2600cc93582a2a7b3008c3ea87cf05024e4c8bac87f22e94efe2f3884ea73b1c84391801ca43f0dbc43d51dfa77e2f12892d3e317f13ef63ca852d058348cc160807e932f350c1748996992b0fb4a4d8da0869f487ca2a42a38546026428786230d410a8e04c850f0c4600841a782a30d4e403c9ce42a38132143c1a7851300660ad415142d991024492151c0230042143c31186a71f7a01e416c81ab201e487c380851d0a5e0a8c3e88ee5235638840ab42a38e021be43eb8c95003a3f1c1a984ef05460cd21a7c34f0132143c31186a7030614b48ef88ca869f02642898623285a0d3a9e5d01508814e6e472948aa06b40d4605456997ca4c0c61b42c1858215a21a7c0990a1e144c01986f90c461a9c0c1900f056a1474297852d0fae325403f801d069e0b041398334a697182c6df53498c4650b2019c623201e00cca3d801ca67f382c60053238f1221ea935c7010f9e076a0accce92645026606f815901321e249f447f590ee1a743fa4f4390ee0f2a639c37b1e850566639926b02b2026406f82b50f121e54019934b269216a48e9d3490d3a057c01987010866112416482cf00fe06e48e9933f27b110ce1be8433269f0274697534ba6963d2638094870d3a110c4398f48a6970dec1688f530475497e219925ea6931a9c21b87fc82bf0dec0af533f83ca038a639d26b01be026494d82c902b20ad43c487951d1e1a842c486a303124a6c1648c6118e64fca99bcb87106a2e22999c26f07860a9c11d527986f649e264ac70119294c8e6df88670f5d49ae06f80990f1249ac1bd879502b24ccc9a188cb08fa4c8c390872324f14cce3c4837b0f2a147498a93230e0242f4353900f030601fc2989239273632563908c94a6471a8435185a9030601fa98ac37b24720d62935c1590132037c9ed8701217a) (ReplayFast.packedGroup 6 0x9b406c87d711ee29f46748a7f1abe34343bb849b0cb223449b8912f07da0d8422b90471d62319440086ab07b21a743cf823d049a0a7c1c98b0907820394092811b0ca6437c5b44659893629fc68682830eee1c044678dbb0cb2411c7588c6510021aac1e6879f0d421a8c12682570b064ccc5844659965e2bdc5ce8659172931966af8d0d208e324c4008c6491ef0a0c5d48885176a2ec44158b3315f62a1463688d311a2074c2a080030e3a1ec43b6831b11ed36ee711934d0d5636ea9b4cd771056196638e8658a667060403f435d91a644bc8648a7f1a1a355422b9047100223b206cc26d0df21f5c9739333079a221479982c114fe2a144698d0d135631b424d84a126e64fec0ed91df06c2115c75890470e021aac40080d910ea188c3cf824d06b9036616086a10d4605b421482b326d21e7c95e80d91be54da6126829f054a45bc19a81dd01b2456c2c28b08992b06ac64a53339e66221c469849b1c4a2a146368a7f1abe3434468870105824dcc9fd91df1d62411c64986ab100208f43cf8875257a498e9318df2a62b2b548429196a5cf2ea45d88bb51bbe2eca53bc09b14ee02741f2915a935b1874088939a8c0323fc4ff860091db26b447684228cb315045428c6d11a6000c3d884a70952196291fc11b1ca1474e1198ad8a397115c1b08422a31f0fbc5b0517187ae0f845b0492f84ca24ba300c55f0ac2166c30050358e3e236a3dbc1f318851a0630e86d525c517a622c845b08264304818443d97124db45bf42c18f220b02136c1b70f0e1e4c1368817214620640c18f4906ea1a040c988010f6e10f456f8b1f16ae30146078c1317b22e8c5e4835b105630b47498a9706860cf4533885b241244fc8c7443d8d02239c2f48c0717b62e945e58c11105634ec2a08a7d23861c0421e45e98306200421e87010bd23a2622581728bd3111c3f985e8887b060c352843d0fde1fcc2c481b5188e18143b08a7189364e623dbc375030606f4221849b1e2e4e62340c18306de40549eb8447087a1fcc38085e98d4e21e4744443da5361a9443c87f3088d09b60db87930f0e1a041b786f90fae499c2d685b90b66335c136903526d21a8421e849b10e2188c9998a7084db46cc66b86a50d420624311854d0bd209b43db504d88e20bec22046818d0206dc3c387d7095a413441185ad0b7216cc8d98375087a1a84438862326660d7281ac701206940ae52787e68d0306dc3eb904d104601ec2d685b90b66126481591b3087b335c1ba86f90d4a1a840c488710c4610f4a35854d0d024fe48e5504d85f60c1c815c37508823e0624d943a9e9348cc6f7c37525cd2b568428dae94b72f6c216cbcd0d822f42151c54117b506de04c81b7085a1ddc3cf869d054631348ac847f00fe160c66b94a085471ddc18194250546456251fd41f118910b60db8f33085a21dc51f8c0f181640ac0c58a5b268631346e88eb294b71b646f78c60947f10b479981b7147e4d0c626847d1ba221dc221818b257928fe21681b70db23ccc51f92bc8e9312e491f442d836e02643cf8f330fae093412b829f054e31344629343119611fc03f874914b610c42168d1318c21a8c0228871078d296e5848a3f9a2631823a4c623262a15fc3a487a69203126c46a935f083e50ba347c37d1f01196e952825b189906de04c865b0eee24040db868e8d3b188c9a6468f8d3a009c347939703ce3062480c77706f610d416893230b0616243fc825100fe21440c1939702bd1a7634e86230c4a29c234ed34d14b629c20dbc65b0eee0264480865b0eee06dc2e3868f804e521c2c5869d0d321a3c2c1815f23a63d220dbc8850cb61ddc04c9171147e4d3452d81b714ea52846038c1105a209442c1882b253601fc469849b1dcd28fe31186252942162434f8a3f05a2057c3fc939710a128fe31186252942162443c8871013a011451f802510a220ac3fc88d31542126c84e41b78132196c8b88a7f1a1a1ddc9a68a5b294206dc2c1858905a209443fc929b00fe21449cb8ee694b70df40c592f718c21aa4a1293970b06162403f904d003106de04c934d14b6027c04e94a1147e0094428858310561fe446982c91542126c94d807f1e2e0a9c35581bd036e36cc56a8a76a69b162c28d87f70bca521a991c43505a208ec2c487f90662214232dc65b273e46cc43a836f1e664c8c1b7934ca73f196c04c8900a7374214329465b8cb646cc43b88751e664e6c991d32320554e6e43b934d90ea3ccc95e93239ba24bda95ec77b0ef252ca32dcf33236637441ba87d701324af4991879f049a196c6308a712693188c98ac6a30d42060c2bf807e8cb7421478b865aa57b1f5c04c9323257a093498a84490882062c0c1844b06a201fca4e862326924e8298ac2d5272221ec97b93150d461aa42d59192a62b0b549c89314a69315fc35086ab288d4c560c1807f05aa10dc04e83210afe1a8428d86ab1e2e14d49cd888514fe2a146868c6d262a301c99ccc0d1d223042991c7d70132095c3cf52f78316318475984430d52421478b81bd0b561bfa95ec0990f3d0ad655082b504b948361fd92aea09b078c8264c1980323062826c1bb01c53f1e3058cd09f3f3b9c37f4f59a72e3d6278bc6d7281934d669a825c9c9712b497b4b558daa19324f2c4672039228e32689e50ca51efe42087aa8e8731b46ed47418652)) (q (ReplayFast.packedGroup 6 0x1e7c1ae8253008a326aa94c87f1a4e046ca8f54ff80f601f42c186d729fe4582a2fc36128bd549e4cd8af4a04319b481055258456011aa91c36d25ba51323f2d0230fca1b74352945b031a077c6935521a8662342a8fd0550cc2097c50783c306be2862a8ec83517c5532e40f94ca9f0f1a847c386a8aa37095c1844693989a1a4c40e945c96bb1b045ae5519904209443cf551784b61e7aa8acbb516f639145d355138bc2163aa87c8cb1a3e1e4ca8755119a3e232c3cf8303091d543e0d683aaaa1b2fe40fc8b70aa172ec45da8ba91f622ecaa00c2592801542605180210b0a06343545507860654160d7807eaa072ec45da8bb310063efaa7ed0a30fde1b6ca7e55019e2e1a8aa7fcf1702de1a82a7ec17d0d4953ee711857726d153e617b8c38a6d3162c711936925ad53de12b90d294b74c0c52d943d1f62538aa7ac3f918ad3efe3b48fbea9e72ccc23554f18b122baaa77c1d903c605a298fc583263d53b61aa84eea9d72ed493d8bc6a9d301ec2dc9160a9cf2fa46e38ba4a7c718949f154e59696508c59d54e3a24a3032a70cbb117524de46df40338f06162c01954df8ff221dc22449ad80f226b2a6ec873074d2bb63118aeca9b72f046928bae879301bc1e454d9a8ae44d2a6bcc330dca535662588c8922b24544ec54d3a2124c32a68cdc70e162db2a67cb9107b22d8a347c2c90d1d53360f2872aa9971b8c46254c986060bfc15454c7821a4282a62cc331195530e5e183d3173952de2f088509f1f060c7c7931ca96b1fcc11d53af91964ebc0858c329d3f3a7c74354b39fee4212514c06b14521b42a57c6230c4a4982a4fc2d10475526e5228c42a92b30445e590a51771524e0d981b5074d522e1f684ad07810d661bd8358a8fb0dec223546b8656110aa2ac36112b530fe00e8c3ea8a7260c4f794419a62379aa1bc2f9119550d65d78361173550ce3858bd0a86302c4056873ca53f0ddc94f5093a1262e42a14c1cf1e41508e05880ab0a821582a10d2332679507e30e864c88ef11dc12a836f074950365cf84571765501e6868e02a80b22cc8239472a5af008c3c192d6849309241638308a807101410884f8a7ff160c21a52f794f21b045394dcd86fa4bdc6e68018a7fb4c742c187fca63b0dbc98e807ea7ef21d4349941aa7eb3acc56a4fab8f0a0dec7d553f3886a31cc2c19232a7c70df497b53d9952a44849e5c4a312d9151641f85450f554f0e14083c0a76b12e425b8c18a553421495453a3858e4e8a9d0c36f202a4cf29cfc0ad015e134a7dac0191f694cb699e8f8326594e6e7f988caa713116c81850978d96425a99ec4430882060c93f4aed8f062bb295ec70f0e22309c62086c708ca22da93fc2c900fd03ae544890914fe343423280eb116d49c619f9270a4c7168c4594ab988d22ae24b6cea112d93f163658c5b116d3d9e0ea81ab04253ce608d8d029dc315fca2d4e1fa5ba0f126f9c3e116e1363e03e92ba992b499c9b78a8299270f741ef8b5e85b7042489a41b79926325206cc0d9058206dc16d8777102a1e7c6f98c05181e2edc4158d8f049a095c7758c4d0b064dfc9c44d8f976e1d4483b8d8f1f3937ce16080d905b620543bb879f047a1a740db87d7050609641268257054e3bac626858322b24dfc03f81af1dd616246f98825225e43f43fc83d305a6221c0508a7f1abe37547704df391a2234c380849b0d4618945844d8f890a325612d8c4d22b1324e18188150eee094c7f985831dd50b6e06c82db1926363c470934503b5324e16d81b7288126965d58e2517790b6e0db80d90fae26946c788e11e6650ec0ed849b0e020b6c4008d1f117a22fc64a8565110a29fc5428a4f14ce324c3f3876917a6300c7078bf6992b1a84352887110f23252649cc0917f23fd442d42db9b1e0b0416d88cb0912121c7e28c93053e48e43cf949d10ea498a649d16f16a21a8c43888791e190b6e6c786e3189a230412b83550f3e0c243bd8df3257a0b6c0528e1e99174d945c849a5836e50eca1f94670ed24c9c7998c8a85cf028c3918e7c836f03640db8d1f08fe1b940c188152876076c380849b1ece1a8a136c70b178104ce36586c9122d0366160933d0fae03641b683e718ad036606c87d717b230141608c1304da2edc607882b267a2e8c2a0828316ae2c7c56f88d31c4a445489f84a9026e247404989a5132249fc22b8361105622d47498a95068e26644828e7105ce324c1c98f3902660f8a93fc7771002203c406879f1882093412b819324fe3baa9b4c6a90362428a99ec0d9180a303c609826d18161f5c5ec936904b20db41f383a508964cf47d8536997b2302c6028c0f284e4bd2969c11d153917a66868a4f0bd23d8a47bc45125a5036647b80d906da0b043eb83e718ae4da44424c5784b21ddc62b879ea6d32a146368a7f1a1a0964541844b28020b04799943b1c4a126c9fd91df116a20043cf87790ef6520c6f9534d824a0112155c36d0f3e0ea443787790ef60aaa47bc26d11ee1f5a999c793102e460a8e9c10b075936ee3b587aa9837187460d4659884e17345328e7119b10d7656c91d304f2508a06cc88504da03643eb88f705061ddc1608a7f1a1a0d7424d84a11b76196443888790c46189484e8045049a48e43cf8da11002411c5c94dbb96462d6c6038bdb26d230421aec8d306ba0d8489746598582) (q (ReplayFast.packedGroup 6 0x2dc22facbe117be23ec5f24509a88617d4076850910fe0fac1b694cb229e3bbc455921d0e9a1a8a284c5f501da19dc8a7850916c62aec5998bb117562bec9bc8ba717222ed41e8846114aa1ddc6428a95224236cc8d3913f09461b244b64c8581ea3c3c4cc8de122160e52586c461071e2c344ca8999101a203c66393d894ab2ed45d88bb31ec62a5454b8a8f1e1e39c45298cc71bc23ec464295028a1303b42fa914f10fe29545e18bc7177a2e4c87e860b06c228b41fa94af1156229c3a68bbb0a822ce44ac8bc50ece142252ad3e701da17d49278a5528562e7252ac87f0eee174c8a78361145a0fd4a5788ab114e21ec3a683771c4629e477d8a54a29f21fc336914ea85742945d0524f9e663892854d3cf1e611c26250942a8beb493ca25449f9e1e40648858e42893b11341b0860b03f203d41e885f51b62435c24f849d132a26746af8ce9146a271438484d5184e0d0c854524f81da493c9d5c8e92995493e07693ab1f3a23a492753ab975e51cc9e3870b152a2414a705285a7562f7a80cc5410c162664482898b07264d2c330876b0eda03bc0e890189df703d41e88efb250a0eeaa9bc97914d954d61298c80aa674f3ca97d47b052a1ff2927c87f249d52069f38acf161e2d1c5e094811735549e5b68c9716c9442e11e910a9e233c449e355078ef21e62a74c8e3071522b6471866d1159532e43f83eb114d50ae228836128555206250942aa8db4d84a2fd3ad11a150ae1e880f5050b0a14890521da7620e9c1d4936f2a0d3bbe1b686250c464874a928eeea763034c0d68114a7572eac64b8bbc81db036407682ab0c3a42fc36f889d0c9e36bc32681ad013230cca3f4a0994122db2155c0d901da0aac46e86d91c52532c46288151a3e29860d781b51cfa1a942ea8760855703b406c94110faa01b48d5939510563e745bd8ba9175e2e9c2a0870b0bf60d148e18a6110c501b63ea82c110fe0fac1b6835d0c4a188c9d5836d04a601b495f82ab0216347a8b0c7610b1218126e0ce290db2362c6778c750b6637048b053959f3a2ec2848d0910c614e4e46e86d91c5223147f985ad0b663704a7450eb91f62eba592c8fb1781266e9ca916091233e845fc435d8faa0fac3c38ee281db03641ae80ed17620b043ea9025112202245ce489181b203b41ae82c1204a2fdca97869d9e66384a1aec0ed06ba2e740768bb126ce03621aec0ed180e2ec460180d92a5e3004799880306ba0b043ea8891170e23dc5e18ab520361f545c3946d16de01345f0860b07fa0b04401836d0f0e363c0368f17006e43ac592811b2762034435283a708964aac7b18f370b22169c54a83410676451c4a4890503d6481409e80f3135d0d76603880317ee50f478485fb17a503b606c82c101da0d74812939286bb03643ea80ed278a03b406c87d52a620b041ae87d527e246ac305869d13364d9c55d8b3329022bec5bd8ba9174e20ac3bb8ab5079e11844ac83971002203c406879f27b208f44cc8b44a6cf1f54516499b90d20d8455d8b3315f62dec5d48ba710562ad41e783970006203c4068e7127b11a769b38b9086bb036434e87d511c64084a1583f110fe0b049f8860b28be28b45bd8ba916c6150407a899b07aa549c59c839108962ecc11e835d21a6428c107951f89e613e42598356a8bf0d845d4882b0a82407aa15cbb517ca2e2c5eb945f16e51a7606c88e320420fc443f87d505822e848978b79172e2e545b085410c16013480f8b3902ae0d74400881921463c5c10791470bd6216c9ba856086bb1ddc3cf869d06ba2a843fe87f90b122144259907f28560f0a4acc9590005407e1af886911a6126c80f951eaa633e748d58baf28e654a63858690a8e33e1c1e0541989424e629b3c82b26cd4eb64158c10a713028ca38533f97722fa45ff8b7717962e947fbd4450be93b86a738b768e4f1dec39347e584b64c2c7fb879e81db03b430e80d910fe0fac1b682c10faa26b43c38d8f210a01fc16d864d113a19ac3f28495074a094c01b8ee100891f9630e836d07d6363c842864d0cd60b6c4d6807f21d6094c3cf85ad0fc943ae1b683eb10fe00dc592812a8f0f1e2c3c382aa964b0db443f80a1096a0a0459250258c3a1b54333864c9593006c9d64899a04a1eaa076d52f01b203b45f48bdb181a4fec305854114922744330811b14b503b6a9780d90faa0b04076489190de21c443988991122225c6c78f170d421d6c561c5d50b4e1812076c36d10fe3ccc99f80ed15862c0c59d8ba917aa1da44698a17a27e126c2f48b25148643aa076c971267e3ccc1f5887f01da0fac2a08a1717664de45644a178a82389450b811b271247863b48fb1148634345278f6323c21fa29c4cad7162e2d3c5f1860b156a19845078a1319ba34344f3916b237622d49c488d2942f0db41f5887f006e296c036946d178903b6799836d1002203c401880d05562ecc56b8b17169e2e245f182530c16150455a8037023619845098a1718da098c00188d310d21dac0768136a67f3ccc1f58c0927064d44564c7691ba254a24b8cf332a624cfc52d811b2a423ccc4b8941894b72b2469349719e6625c47618a95120a39c479749718ed23ccc52d8e1312e2290c5678b0f168e1c742f4841eaa634e0c9ae90d8aa5f54ac06c552d86e201b2a95c7770faa0b0443f83eb06da3b8c99986250c46) (ReplayFast.packedGroup 6 0x10c38089cfa25e23424d8c7d5198523b6476856892e31b0466e8d0d1cd601da476c18705ca010c38088ed17ee2e74a088c07136254ac0ed48ed92e25044021870128be50440218701093a23b44d8c87f07fa285c8858e1292e3010c3808d77174123b6a95897126ad0b96021870105ca51445d842e580861c0447682e50085268e4828ed692b73a5473a42aba4f64cbc4594187830e1c040fd8c051aee303a0fdc1870e0207ec15588ed1761154636c88dd102a2312155c2e511c60aac516449f91c64fc4155c7d5071507ee0c3870103f60aac5d8849f2822514224fc2ab17c22fdc5d888670e024f5460391a51d622a545e98f0f120a01dc2a8865c85571c04155941111da0aac3b4837f1f3a256c7dd8fb90ece1c044d1812d0faa517c24e86c1161220ac24f49a386fe3e7420389a317f221fc2e994af10f60ddc3b9858b14e5268ea2f86c11afe2c244158b7285571c04476837f1f3a1da415587d527ce382a155c37f1f3a4a1438088e905561f547fd449d9aee2fea155c86906fe1274a93948110ce0dfc36093c71e22469454a802f1e1e2414540865c83f7061c38081fb16262fdc5f08ad31762182c1b082ab2002262c4e78a2f152a339c36189a327aa43e460349a39cd221b66008e1718050aae5d8870128a107ee0c3886d0e0207ec1558e69291907ee4ad81fb1cd246ca0fdc70103f5256e3808f4083f70d840fd82a3257121b60c3870110da23b66bb8bb490db0b940c346918032007400d8a68893b2ffc5e58ae316b63044591849d16ed0b96380937085572ed4a39869083f70d8430590e518ba399a0c3c043055630149ee94e103f6303c5db86770ed2454c609845718161db43b58767097a0d845f38b1f16ae2b7c1bf80111056212c0c3812d05ca20048238a95133244fc88a88d3095204dc49388f1134603bc1f1838e85cb115c0968b5715be0fb44158361163e2f6455a82e5152a23b445a8ab9234e203481842e58a823be473890190f6208f412f87a1055a1474025855e830f0dfc00883ed176e2dd4a578d7f29fe1aac71194b10d4602e420e88511832061c0be90a283f753849ee8a8d00862edc1b08be70c163014609845712b621b44c58a8f132a26c41728777116a20040fd42e586fe4bd20fdcbb708ae0d8458f8b5715be0dfc33b88b528262ae489f88ed0d9240c409b84a905de0b9403181faa9c3010c5e48043180a2edc8528c0ea7bb010c2b446c381ee1b0c3194919907a246291dd1bb24750d7643f835ca4d706c4935532b902a4f72988cb4d2655138646e84e08f0f1e243c3411986fa0462461c8c31ead4ab63c19310a437183495651f786ca47da716c8811c59367e23c921a9b2f42fc6cb4a8d91c22a346cf8ceea1f3403487c4f8f9f1e01fa6e6c18b1b9948ae057922a95030104540450987ca14221aecee506b949ae107926aa657025499544e18cce13823c3c7750f0d531e1f29522a5932aeca79411990ee0462219c36f08654ad60dd92c89187230c95a4ce186de3382a3fc72329f929de04f8a7692a701f44a953e58c9651fa99dc1e726754c4643a93e4a613008c98452ed8ed24c420b2d2ed02c90eee1b083baa3ef18448fb50679b2e419aa30c669298d4bfe44092fea61f0d84a3043bf877e388a716c7811c59494e1f6930e9c9b0f5c726521b86da494a26fc4df2435454e4709152a97f1deca8c541f8dbe507a9d3c3e5274d512e2f1854a983b220460e52bf86e24afa494c0a51251492e325924aa44f143c9134007860e001a872c3610d8243947585443a236149aa15c0ad015e1352883c815220d1c3638681f10e6d0da641783690f5945864168c26857b02fc15e4a61a2c21a92021c04314c203b49f3c777102a4e4e3cc92afaa661e6a592c777102a06dc3cd4a6194c2010c46f8f33164a2ec47128bc2964b010c53088dd11be3ccc9578b251c4a43aa97bc8790c4a188c95d9525049a01141e352bb90ea188c64052af98124d74764524f97be478670b8be29b832f045e2870b1d922f0a530c04301da298443f94cb114e0fd4a5f4a618db24e4c71488c5060e37047838a61091d459633888a48a13096454184e50561010e076850900860ff48b288e3115a341c437887110e6478495586d70d424f3c90ec5ad0f3147861d283a704b64ec4a805165a6ae03b4284804307fa0ee443f8a172216384c5fb89710eee33b42e9862314e5442e1b688251e661ddc6768e8b0c464abc29992ba942f0ff443f8eef19da3ccc52a8e1317f22ebc5fb8769168e2c3c567836d10fe285c9cc4efb84b22a0a676c7771dc50ee6129916480871424076838b11c64d5c28480ed0716238c9c5850901da0e2c471887f008654c409683b9175e51cca948bb487730ee4a1e8bf718064d7c6768bd2877317d407683b90eee174c24f882b16121aac7118c81049a4bda584c3610c163ac454a93991c2644fc787898b159e2c3c5a3813722761dac3b688f0893f115c1b08adb16364c0c5eb8eb1093e2a521dccf331c16295440191e12a41010e28480ed0716238c9c5850901da0e2c471938d0a1203b41c588e307e221fc7ce94af0bea3bec3bb94fb10f6174c1bb8b090772010c26e82ae9df7442c7998efb14a9442ea1e8d7f16dd3bee305845706c225b46bf91250ed243947b14d7f9d6235fc6e34a559c262fea4b6cb6d1bea))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f8c0af809a81bf028405180de947f096c1d5449988163eb2173c18901420dd425c8b2908923acc9f18443024e3c5c9a4945b01362b7411982e722ea01ec24c421391ba1b647148a3f00de11fc8f185b318ea1d843ad8f470cda084a584c0a31611406619887fea0232b5c58b8b4f188540362dc8822a007009411888d29187237c461806e812f1dec04b5001a8d6111a7a9c37b22913ab67568bc49e832ea48fd8b7a9e2302549664ec59aee2f826c9c3f51b2532363548c8d0d453ab65fc950d1fea1cea598c375096e2cc2735c8cb0b76478a6f4c3f51f5936ee3cc88cb0a5a478a697c6e5189a347c7ba4a73864e0aba436d4d7147d1ce60228047078d17d639c88b6893b4acc461405180a2220c476849d1f5e094c12d83fd06de11bc1d38a7310da1a742fa8bfa94e711bc1b78d2f267a01fc3e5849b096212bc0dd87a51a9a30fa3d2c589274a1a9a24ec49d0f4a21b64368bf68f4b127444188ed0d3a2fec1ba85f580a250445ff8bf9110623b443f84ad07e236241e1825f1d921c049f1815127d2188c5398f5308963d8c7569496893b17d4028888311da34bc91994110eee12745fb8c03180e50f49af8c912732384c24d933d10e60df41188bd31cd639d44009407145d127644188ed00a234bc9198a71267a0df443c8c730eee1e9424e4d2f9e8236ea3d2c051110623b49cc849b0f4a4fcc788815e8f4b01443bb8ec52732126c6f4888311da36ec919933d06be0df43d288011cd6400404f809d154234ba3d2c70b16ba3a0c3d288d0a0031ddc44188ed1cd6308a6f4c88311da37a41be837b10f23b143bb9001093b127453987010b1639ac3548f118306428a6f4c88311da01446f48ec50eee40047884de98eee0b441268f411bd24c8a788c0512822220c476849d0e0236ec919933d096212bc61f8589274a3c426ddc777102e160c6dd93a5290d40063ea860b12e21c2c5078e130cba20ac9a84f41902e4ffa6f4d0a3246637a2788c6a10d52060c37f4ec580a25044a364e6b8b163af47dd87f69c171ddc43f84ad06ea0fc462e85d31b120f0c0228f5327e611cc8514c5384b24d8a52dcec9181922464488bfa91b33ccc46c468f8c16314a32dc47b0cb61a3c907465b989a4a9440d8f8e86bb01ec03c882280db1ddc1b78253293d014632d888311da014403688e907d621fc6b694cb1b261e1c160835d0ba619c43118f331c260fac5fb8bf914e6296c0a692be8cb7220c476805100da196a6ebc403191d36ee3bb88170b0651eca438ea7282e15e4354818b2941339e3ea84010ec5323e1b7901522d20e9c12d810b00fd30f640b931c8cb70fac43f8ced1dde21fc474952b135101b655e847b06de0fac03683b9074a196c68f818319c12af63bb88150cb628263cf80990f3509ce9d293e880a317d40288b9d17ee2f0c305888311da09cc5048c07287a36cc5478cc71a9a0c7c4a14a09904a3ccc3bb88150fee1fe42c182c9189a481a139ce1317ed014602890ad00a243f42fa805104e620fc420912f12871c2c360860b1b6644e454a8a991e1e241451a913b22963b5c386900d1cfd09ce44188ed00a24eb44128f330eee20543fb87f9279e0b241688c5080a351640288a9514ca271c2fa8e1317362d1c5878acf110623b490488d111a644fc380849b0946309c43f837504e62ffc9f18db3185a3a8435585a51002310416e880b26922fe45398d4b086a1a7c0af4273a412220c476913f161e2d1c46984a3124627ec4ae8c271436126c4688acf0cee22bc5fd8273170a0f3c722834510c6167c8e385411286282422e845f1881282626a8abd141253444348a01191e52aa55ec87f0c1604b41fb81fd203e03dc86b49438da2117c96f427386ea21fc3ea83f5078a09cc09292f702a24fa2139c3f50bf209cc1ba887f078a4a7ca578e6b0172352c0a89313122b3acc16a46c388c240422fcc87f06ea0f0a028c5f5120a01445e0860b0e1636fc5dd4051920a17d43058dd70bea39c44828ef913323c3c3058051159e2c3c5a385f9170a0f3c5e885412696000c29e916b0f621c7c43482651176526a2fcce71120a220c4768bd10a823cbc70587b080a317d452a890519ce245455e860b120a452c7878d390d8639c44868ef903922dfc2fc94e5079e0d1413186bf1286014461e8634921b150c6dd4051921a245c02882410531250e73889991e22149c7a089d906ca22ec03545f99ce22dfc1318345079e182c482914b1e1e34e40e4863122763c447a085f911de23e402e81f1121a250c0288123052e450c5154abd8c1624148a58f0f1a7239c44a480f507a207e46e38abd1bc2051435f811d1e22245402982632005339e44188ed0bea339c20587d51ce2241443f837525ee352c76b8e0b26b12456385934a80a7014c48a852699cf39c44828ce71dad17e647789d32006510c2fc8ec514d53d06801826316fd3c462a185030f55375e5cd870b1b7e2e52673ce6b02361d9c6eb8ce69cd74fa41fa94ae9cd307d439b4e6783e21cea705c11b04be339e43f83751c790cf619e885c81bf162c06f49a3934628c2594c87f06ea0f1459483ca99232354468849b104a3eaa62ec78319212c2605081890d461aa42d58fa50aee1bfc22381bb1b9a2b742c7802305a92b762c582d1013529a61fe88e310fe43fc1b692dd07861d1c56e915a942f) (ReplayFast.packedGroup 6 0x27297bc25b21a54bae3bb8f46a33718748cd52bb9246470295cd1bb0062376294dc3e9078941a63b48827100641a47d852858ec219a47b34f9386aa3e4a92cc05702c109463bd82510f35493e68f807f11960c0c3cd4a3fa55628fa917cb9d08ae301a90ec7751f0239cc3cc835d05cd47ae3bf87810135464e6088b8f1c8a2f2a04cc79101311ca63948884a2d71dfc615801ca2b711848bc5147a46611028a1c5151b3144c61bb935aa1af09dc9665063879e2d7a806c61d26293e96738950a9f4719ac24c4f358d56193a788c8271e6929ce7888ac514e53e7e0818650983719ac30e9259021e100ca59866b0806306c04c88aa9edb421489a4ee7908e48ba73ec54b200524ce640907b04ba01f4299491584ee0fd45728f2691af2374452469b974e2ed45bd8bb317724bf45c844c99f021454801443f908e1ffa023c049008e027458087c70efa213a009c0430eea004a21cc5e30bce1f0a06fd3830cb9004e06f8013008621f49f488790c461a6c21f84390142079c224815f0466213c88f443990fa006c16584490666152c21c443f91ae4fa2139c9150891084e19383230f890786194832d0f89037e009804310fa31249f4827d2749004e021877500861f3c06f804322b6004a06fc2730027078401180430a96037c00989330142213c716401383c2008c021854b01be0dec00f822b226221b400941e181be010c43e81e121ad04665eb882917a9037e02187cf0086046410980df087e132443e802315bb152c3e1443f95ba451a06fc0430f9e0464109804310fa2c2421f80df016620648a140df808621f458480df23d6026a3a7c07b1f4504668c9874f008621f408c827d0f9e36ea6e6c5490a351d3e1398119a326010c3e78119008621f4011801f1a5d04663a7804310fa0464258843b01650786311862503c1046621d811891af189446b443b8f9e010a08cc43b0e9e010c43e80b31b9a452408c8b098c46189458041198312010c8b58b090d52145408c4dcd8312037c04d86251b9902ce80180b318f21f126e6c04322d621f435186a91f4a16ac2c586ff160206ec1be88c3a002373221dc0430eea1d3c0218749087521b6199884e887721f4461843b27d221e4311804503c2011c436889f078d230e31291ea887721f4580862310f6230c21d86e50d52418c28a91489603011c02487c891871a84351818920061454024474f80861d3c46193e3232639f45808ee6985715246154b01814a15dc43e87cf1b762c04806879b0f3208ac2da82d51f3d2c0643e88451f56404c2a48b009dcf39f4021874f118615dc9f18ee7201a3db2907c32d109d45ae1b78c7a9edb21f43e7879b0f32452428685b5023201249198f6c9dcf39f4021874f118621f43e79143102e428ca1081831dce21e43f986a89187230c492c8df124939f68c98e7d22d5471e5e88bd71c2e2f528d9c5e10bba38b273ec04310fa1f3c6dd8f811cf9464e3ba8042a2d7010c8b5862310fa31843e78d2e91af188c021887d11ad45ae630804310fa1a848b5919302324d6c0f0519390fa14543e79148a2d71d3c630804310fa388c94d847118e6235e023804911ad01be46f806ea2b721f48a9c27d1b75450e9f18add22ba007400d8049228545263e487c30662213a8a3cfab108e006a8a1d2eb016d442e9278be4a1cb2f944148be2802721f413e8e2d15160f0c42783f70025435ea168042a1530fd47d4506398663af2801c7c9158a1f0a3a7c74f11d2010c3e790629a5f1dd42a5900319011d3e02187cf0eea21f46978dbb1f021dd43a78e7c9f0317842ee87c29cfb318435086232a4a4aea6ddc7c50bca1f22697c0430f9e1dd443e8d2f1cfa36ec55e8f809cfb010c3ba874f989a1d3ca164dbb8eea318473e81831a3e1e6c3cc8dbb2766400ea9287c89cfb1a9473e85a924393e0640a910721521e62697c0430f9e1dd443e93091a5e31847c09349104236ea7c0c54b008e1f22594cb292841382e1fa8b30965301f436b929a94d31da43f44a1790e621bc1678c4685cb3c5c9a442c590e2464c35141fb804641ea021c05111060b140fd804305ca1c843918a69142d1be63bb82c921461ff2162c87f058a46cc3bb8051058a1c8c390837527d2174c62e869b20050b1643f82c485cf3d1c3cc85ad00fd0b167058f8100a22ca417384ad05ce382c37c82c4a0d341a43f342c598c20dd41f890d7058a17e46c48623013608cc98d4e0b9c160b9e43f82e6887f3c5c94d42e785ce126c21f943a85cf01441738b299e2e084c9f1874f21ad0b9e21f8f8121ca10fc37c82e70589153603e8c22858b188c2a6887918c2014459481830d3e407c88593f90c0601fc29982c504a211041839236a21721e4a2694a907ee02e280fc623274a407a594c87918c201443528eb308924ef4165822d0466006c59492bb0bf21754095814f228d4396630843f012e4fa486b877909364f7a86bc09706ea4fa43bc815125f510fe02882130eee10fc36d8f1721464fdca0d82c9284a025c2c486970b16537c9f1809d10a110fe3bb805118c2388c21f90d703061a7c85194a0a1af014421f8e2318c20b9c3528589200542b600b84cea00742b424d8749200542b60af901f808a52a221fce2318c21ddca5886a32536025c6a5843f10324d3a173c05104260b9a7a3c79d060a1e6256ec0df0312)) (q (ReplayFast.packedGroup 6 0x1b247c549bb937612aaa4ec0471832221453e801b003a00640c68a79277a33a45128039107e21044678927039e437a7eac4bd0036007400c8a2500723f5400e801b0032126c53b53bd803a006c00c8a2500723f5646988d51a8e210438f89268d23105c41f85cd0f6106360238c1902ea3ed44428a7d19d22a144f384bd0f46007400d8019169a02547ea886f031a12b47258a7724521a446f18541009a28dc2af80d920f9480e434836306ca23d45159203124d06367ea8873264212f400e801b0032550c1f28a77187e3f4424d818d11aa35143808269146d4c8600e8019003628ec0ba8fb5200b212c7ec4fd5803a006400d81751f6a2d3404a94c71fb238644258a3a9c3312b470c4f51902a1ddc7ea4e5f9cbe33426f6cd1f1042205423f8f50846308c4a794a239446169448b86cf05de4a2a689c6130e2a1a2c32e85050ae5225e1e9912082eb225c0908b4d003a006c04a8019004a05d424d84a1078228ec1f383751fb20f2c44081a910a220ac4688715146e344c1628a6e82eb006c00c801d004a012404a89871f4229bc9098174933b225c709899d119e35324cecb4d012a52ec46a837509360f2c440932092433d7c4e18736912f006c00e8019009230740d4801d00360064564882b11a6126ca4e4231989653f2023c0470242006c00c801d004a2d3404a887f0462389451d83751bd905d666981a881cf0d843098175023a039c49589211339011e0238ef321fe30fa023c01b003a00640248047112e4ef48024047803a006c00c900510fa011a802c01b003a00647798c3f0cce00940d480432a564012779c01b003200740128ef311f606a2779c01b00320074012887d0e163bcaa29c6e90c9d4c86aa281a89f9301e41648fc8a63f21bc6f2c8191bc9185630a876f1431344e00c801b003a289401c84a50946220443f81a918321da469d8a7f150a23445278a6718da1c7440387ad121a514c61342c590e621c4437849b188e0b24162807f0b064c7c99042c5893601ec0c18d130589551e709954590562b22aa1c01d003600646a88a76aa8323a4454553f8b5e16d43b0553d8cd2457aa9dc36d0ec554e643583d9071d48c64398871022248c2a78c87f18d553861b6920c9d7f3afc4424de990fe37a26c2c007037a1e0c3cf85b50a1e361403f521b8c3e14bc32987df800e1e7a060cd0d19ba18348ff88b30c620bc40d185a3122e23f4035893b13b2296406087df01f20e14a7094f114311f7e00685268183337430686310b462854290881129c203e406080bf14321f7c90d54e199ba18c42d1913b29c223baa98c00d017e486c14391f98b9215ca3d4c3450bf601340fc873d146228cc0e48ef914ce394c2b087a923f154ae38a8d76aa53026481255278cce4282a91c70717e947ae71787f695532aa45074adda28642347c08adca11b1e048f592fb013e4232a90c61d18f5546643a8623161209f48254b0190ea188c3128b0104e2412aa86c60b17bd542e38a91a89e7b182c79e55038e2a236aa80cbcb0d6e2ef2a7fc6711d75274e4e989d9124601ac2e794a6965b3acc5968442a8d351a403f4f9f8cd618847cf54fd9192207477a54fb8cce235a29fc25b00fd14ee29d853f185139a63598e6896832d045fa8bff0d5a2fa2a7cc6ad166953ce46388c508fa3bd2a78c76f102153861b188110ee22862142c4610509537e43e87d3114d53463be90198fa624523dbce3104ee130c3e981532599163e7c0858e8673133426783390f6d31e61a5901893bf23fc4ef860b21be197473f800d0a8d0d4e3ba8d87183a12d463c42af8c165344319427584ea0d4c15754d797e2029c5fd54d196821ab45fa54b387b20d940738390a95f0ff47e850718222100c335907102d552a624288df118d528646e88c7118a1bb47f9430586de0e9c8b48111060a01fa9f0c87310ee4f828f6c461068a47b4266549b846a21cc43c88771b761f1442387ef201e006aa4bc77721461e7c12d82531dd616ac03f548da9f24b5a1e4c8e10db20f22a40c301060e13d2a35c25b0f352b2600e8ac8a8bf374c6b985a30b4a33caa2cc7d1198551461598a6894df007400c801b14dd510e5be83e116c950f619d8922a84b109c789885a9ee720347b9531d84a6282271cc7d31c713ba69eb8ee8991b14542a54b59803232345ac8019263a163a991c58910de21c4a7887ff2646007c169523b82f208742144133a37604cc91d5421a70a303215bc8ef11ea245c4aa82b708a6505e0bc8428a827094c584540785ee0b529ffc25907fe0e92403c343100e21729fcc5371a72217442d8dd31d354a6e1b6929aa7ef09dc982529b824e4a6a01ac041007a00d29f9c807068221729f1c041007a39429efc1f916cd4f76072920098871494621511f8eea447a9dec7cf0eea400a9b1c03d1cfd17063be87d31dcd04be360860b14fe29f45438d5519ba33a451a8ef71c6a46a486f914b0e6a1cdc2e0812e892f13c427b923325560c1c0da8496825f070c09789c2a1172e9ca2a8b9281bf2f5c84580de8c0f181c5f2534f97ca2f347d88be0a67b2fdc5ef934b17a14cbe71a8bdea25706048955323814616245ac4205980e2e741028bb0a63b01ec2bf809b031948de1299236a62b30445d08457176948be9178bb0a6270cdc6ab459b8b42166c39a52fd9e0e232a97dc77f0f02) (ReplayFast.packedGroup 6 0x27ca6c9c87f1b254b9e5cc8bbf17d62cd45b54edf8bf63b7a959c0130dea11d47ab88df0b72401c959449da466237c24e46e18dc2010a826c443209a06c403f515f8cce4744327915f020e026a96ec47508814aee38892baa5a7388c630809a9f673ecc86f52cb83b619b41ba887f11aa2344648849b104a0f0c1e2812501361e0c62383291f5a0a0294bcbdf17ba181c054527587d60ee412c814d10fe0db494b5261a50238ea0a6c87f06da0fac01b80a103c60a048ba40d187720db4680924d006e053406894831af60544297879ca49b1dd46c8879b0b6e460a920d493042933f63118cfca46b0b44a3e52299082129c46951e9a5ce2eda8f2d2cd014229ca8e8ceff259546063cd879904b6448e298807ea1f720a45b850bba5b61fdc8ae857d00311d8e3e88762a12321e48c050358efa029442292749d1b1df42d68e2f1d1940163838bd0896312c42204fd9908a211c00c4fd5896200627dac07f0dee0d54a014f958f8a36ec4274ee98c4a3b06311809a8ec71dd43b14e9991be341a28dc829181d0fe61b6809f0b6e16e474c83f90a36008c12587811b6a49849344e9982121884329451b86da027c2db85ad01361dfc30f851b0a92027644092dd25a9026e04d809c813f0fe47e892ab28d1027604f809d00313a363f787c29c9f169c3fb4e1982fa1a9a68ed233096213d2672cbe70d6e2fca650c137206a309a637c59d1405314e27984f71a3a52e261fcbf117422dcc5fd8c110e0607e43588e9898330bd41ab4b59a3a231ba564c66928a529e64e68a8e8a2b37a443f8d930faa09dc60e93f70eea24546dd882510f20dd485d8ac90a1a14547a38a79169a22f478b88e8969b1a848078e4e96534214a6c4ac990e621dc85d83771b261f541af879b0f32095c28e850d0a5e143c7758c1d177a010c5e28bc3177e20d43b4860d11a24244383950111ba2f0253cd219177d29de468831f11a929d63e98a2c94df17ec3588f08947753cc68f86ef08fe23222d8c7150b6128de69189e71ca63e542af4a258eee205446287990b6a32824eec3f5171126ee42a84d4920f23243778f848cb70ff467242fb8b6e193208ac2db022a008400f809511ba0dbc23d865b120e0bec8ac88150eee27749d489ba93bb008406b83a7113e26ee6ca8798920f11ec1b7811501a619fa17dc36f08f6111c219807900fa0bec37b92a48cb7045404a836f08f618840848e8d074e096c4508f150c9d0b6e08a8021003e004c30e890718c2335c16d865b217922565ee8305aa562f9208ac895022a4a94410881508f60c1404a8739276210cc011877b2a5a094c44f8c80912b11ec1b7867f87d60e9a182c115254a025423d8d1f103e0444182920111421e5c32a4115812a1ce41b7847b117a241c87d81151e2a0bdc33f41159dd208b417b89bb022a06ec1d38779113e22544e0cec10f3104564dd811500fe0e9c2da889f2a0d241e36f80128e730dbc23d8403246a0e941d380130216040448382f700fe1ce446385b9119126ee04f809d0136011a39cc47b080648d400988dd1fb61ce2483c36f08f6241a39cc87f06de11ec20183a70202042c91a8013074a323c629825304b6347c39c92a50ef214b42d587990f9e00dc093818f1cda479424d89dd0fed241e920924c858b273489141a9945e063650a9122812b0dbc23d88c7119232ac68f882103624f5c12984328093412c28b87c88073347c3c991d2803b241c87990ce803300e40d4801b003a00645a68095009226ec0c64049807206a40248881007206a43ba93d282431b2440488b2809301240908b4d012a0b1470c49bf9ee63102162c2c511a21c04469849b0092048400e801b003221c44398e13243230fc5948a36809305d47da801d0036006451d80490936212c53b8fd88093007400c801b007206a402488d311aa20943808715146e26fc44080b6937f00e40d4801d003621d43be8b5893770b14537882915910b1641280390352006404a801b003a0124909418d9c4a234c51d849b06ea22041e5403982ea3ed40238c19003a006c00c8a2500722d3404a87a3031a04841ee888f150a299c63689bb0936128425284a314760dd41e59545243228dc4df870b0e3a23fc4ff802510a232f472282c50b3e29bc47985fc937f5514468459b8b3618c24bfc11d11e106364bf8019003a006c0c68a7520ee551c61f497f803a006400d89c11476011c60c81751f6a063453a897f1fb20f5c4458a8518da29bc41a92ed11a226fc20f49c182ea3ed400c801d0036063453a897f2009063625e801d003600640c6932114ee126c4dd418d831a26eeaa288d2831b006c00e8019031a29e40238c1902ea3ed44428a871ab229f46748a7f1abe12f451289c1169a025424d89bb11a2210453b8e4b1fb248a48b880f51c9a022c30591e925a646a24ddc8cf137626fe0e9840f097a007400d8019144a00e425589bf0e3a024a4ddc047183205d47da8885150a31b4131849b1376275c00d801d0032063453c8d2314fe337425e89c100722d3404a82650f5a219c3b58a771c9623d47ec922922e203bc882892f0c6a1b2402685269377006c00e8019031a29e40238c1902ea3ed44428a8518da348c53f8d0d097a28944e08b4d012a3f547ec83d715724c8420793bd293a23440e989bb04ca0c443d6829110ce392c12092291236))) (q (q (ReplayFast.packedGroup 6 0x10e45a6423590fa1a3411a48a19f42513a449c87d24791e361fa8e308d1b16b497e439b8736044c021887d0eea174a1cdd4110735163e46f838a8737044c021843b073621f400987cf0b1e347c72e924f11961e6c43d94131e0d163e08980430f9e10ec1cd887d0b1e454c1cd81130086163c01187cf10fa34ba2c7c7cf087621f458486a7201e1a840d78439209e2374395443b8efe1e0404d439b8226010c43e8411046a0e6c46580130d1a4b9c7834411822610ea1cdc113008621f42d687cf046b08d48a1908d0b1d08d62f0884f2a26028497d84c88227187436f8113217e237411a941f229a19ac44e889328ae0e6c4658d1f10420444083900d0e023ee49df8add03b50e6e11a941f0226453485f889d11be22fc3d0837d83720c0c1d1848e846b044c85f88df0dbe4f9498684110cd62274450889301720154298823506fa22fc7f981af091e493c18182ff04a221dc158803686fb1b7c986852f0c3a232c3c68d1f10f60604210839a846b1b7c30e852f0a621dd4825924f10f608d40c0839a85b72f1c5e28e171781044eab988dd05b61b7c30e95790cd6224c630914d233644247dc90b50e5637ac1be8113235e01e4222809705a90df636f801f06f9318636f8c60aaf31b7c30e864d18c34c340c185311a3e481a1bec61d03160df463090b51f721cac6f58272aae742fc009544d8816537a7f1d1d91e2a20847f1538791ba28ea90ac2d110f221d411d879327a5310ea3e8bfa86770cec62190cea0c720cca534a7994f21a1280ccb9d145a2ec262ac87910ea40624a3d12d0d7231544a3504d901e118c7494f319e622d948318b609e633cc41ea83d116f93cc65c983db16f13b6676c84489d2b3a548ff4849977a2d945c98849177d3b763bb88150f32441c9f393cf022a3cc2195c77d06560b64646843e89c3199c27088a896932d2476e50338a8240cc6df501f9a9a2faa094cbbf09422eb2022c12900893f9692c867099d70db41e28ceb03ae4902753c52f0f3d1f762dc800720990b961728b8516f23f741e68b8b2ae63e745bd870b0fba2e3c23a82f503d62dfc6b7c8851ade27a23eec2e5170a0f347ee8b7907b22d7c3ee95731f3a2dec1ba870b171635dc5c3888125fe3aa495883c30032049413e8fe5242a407c6158ea70d8214bc5c04ea79cf62dfa3eecb8517061c0c5bc95731a4228c43ee8b8f1f3a2dec23a8b830e062e2c17a81eb13d22dfa3eeca9514621ac439b88b71d6207ac22582f516f50b965bc83d916be3f741e68211171655cc5168b7b05ea11cc919847105ca21bc4388881170e1f74a958b828fbb2e2c5c38f170fba2e242c190a31d4d1f766ef8b7e85cb2de47ee83cd07b24e1c4708b8f171628b45bd957316be0dd410882f5089611c491984731d524ac41e1812504be55e40c7944d17123d8c54a8e711c421c04172809b04fa1f745c3544d9e2e0dd41e18883289a1c84a5892a925a6388c43a822b24723202a26c37518ba5132abcc44904660ca414082730efa42ecabbc80102e50bd61ba84ef2aea0bd4220557586ea0d5c1908440a70f2d7c1088b792ae613dc279833705fe0d5c06792b7089655cc5c58a2d16f60dd423a92ff07862e3c5c38a1710564e1c5c45573895a28b45bd42258eda286411287ae91232ebc2508890aae32ed48a28bf0aadf2e2c5bd8e27171155b65eb8bd5264e3e82934c77d24d155ae3cd87a10ef2365446554a1890a233647088cc9d0f3a1c48380072941206e40d8c22aad314d4ab2556790fa38e402a867111c643d2757c7031d5d43d63ba840104b25164158830104b243d2a9ac0230ef654d29efd3df17752706296807e82a304940a889c1013555964129012aac754bc7c09226a3a71dd412c94591a3e22fc8e955618c4e1c9aaafc8dd2942555c2468d1eaabb0dc41b9809aaab7181c6b95559902a307c887549782160fa41d34009812a20547438cab001206f4a4b5557918e23244108ef4aaab041404d5553904251aaaa8c627012d553e29a8c1caa9b100caa5c66d1d75552638381daaa8f14fc1d2554591c6341a69fc3db068a11442508d3f1299308e3bb8815195623140de807f06063614611481b90362314aa1cc750b6a3d42a92c37d0135541e2f181e500314bc61f992f0a9fb008c3c0904a806300c426a54d99d2a267aa63d2270bc21fe2a5dc7771ea6352c83d837d0a5e026a07ec143028a02f407e41fb9b761f2482593b303f552e6011801f2a4a1eec3cd549d82de403aa3ec8dd2041514e46e88c4a80707640eb83ca937f271c54a8dd91d4226fa223c36f088d4f4e43a87f90bc21ff2945c461251547c625b91f0a5cf0fac7778ee4a567028c05284ba803b0d145018801003930be61784c28f6f2f1c4858bb48deb280431941a980261bd46c988c1256604543558fdb1e7a1edc9e992e7177a2f7c5ee81a916d14b9e7ed92e728060dd482c921929a22812a01d2191a8a126ca0190a921f9500e59a8b7307ea3ea44158b6ea7a73cf45b08b9b17322e4c0d4c1f90e6e0dd40d4532189363ea23dbd32100264acc43f83751c161edc3ec93bd9fb6076a990c0131e7a1bd46c988c125661aac43f83751c161edc99080130dea364c45e8c090faa1ddc3cc8d4b0a2236523dbc40b0f6d4c867ed8d7717ee2fb45e981a9133d27ce41292188b7f1c3439a81770b7e) (ReplayFast.packedGroup 6 0x21c430e80430f9e236435287ef15b9236639187210d32230e02387a5a48e10fa0d8c87f0841009e40c90a30306009c0d880130c3a421446194612a4e457c08391af246906c60d887a50e461c84851818310323c5c00c8af90e02236257cc9f127221a9a3d2c1b10e0220043d288c31622303c5fe8be71c061b0454c8a3515f12c460d8870111aa428c0c1849b1622112c6c64b11aaee1e924f8c15f25c231fa46cc58b0fe60c946648448918706c485181831032230a3d2c8150362428c3bb8c1117fe1e9460948c38c3a421435390b50b161fcc192844903ce1caa3d2c7010306230c46c87a50d5639ec5ed48d983060dd48f880191e1612e40de84490fe6386466b8ec09187057c16892e10ffe0ec62ef87488363428c0c181b102be48d40de86a50b121d220d8d0a3030633f41928819102a4b4c0d8809b000e06ec31288c2804f428c0c18819102e40541d892350fe6009c3548cfd0c4a026a013c8192146060c40b9015246a0dbc8008f0b004e00621d8c777187a4ff2013c77706de4e940138d4b102e428c80a93a11f1e06ec1d894dc83634b4c9d285890d5206c40c5807f0af2026a41cc60b198d0c961bd9524858321bc43b83c7046e00da097c3252589049653b812e82272f5c03b8c0f0e5e04b45a98b1b0226300c9a882c082271c2c44083ef024a046c08941259b1236948d541138eea01dc607888514fa33a4385888107de1cbc468865f0cc6535c41286090a6a1f0c16c88d51c5a026424d81131b12340c8d54113824e049408947dd8236303c44288d114fa20946748f5527c117be6a892d48b7f0fe4a2c441797ae4d4403b8c0f18061cbc0968b5316360b069ae926d0e5e36fc3318617082e4e6453b81cf1cfd01de096807718062f5c1608be500862fc430687dd0cda2fec2a08e090e06283c2df8c4d11be17bc3ea906721b117be5c58c03097a2f945eb804317e21ab42a08e09141e337472185250a4224145188a1318da2854381868f0c1a2d4c58d8adb050e1a0c1128197017e23bc47a895d13e217bc41c857303961f6446c45ef811e17bc86645bf85822f945eb87dd0cda2fec03b804317e21ab460185411c12283c66e8e430a4a148438189051462285434785bf178d20e650a860d050e1a0c11280bf11ea28ac4f889270f6220e42b945bf8e061ab430682870d0648847649371017e16fa3eecde90fba0fdc03b82c100862fc4621870717ca1ab45eb8c0300ae15046f1868f120a039451890e302d51f7603b82c100862fc45eb8c030fba283c6f147dd99ba01dc160804317e22f9460886b70c1a04b45a98b1b15b60304319470d8a82184c2d8c7690b6110ee30f86f11e2a2074a2e82c727a61632160c66b05823e7c21d8ba1021e1edc328861f04a6009221dc37f05823e7c335887f07ee22ac81180770e1a238c9ae87d523560dd425693550876428c3ee90388e1b01dc1608f9f0cd6408c386902517e21c545e383f700ee4b2cab8470d978e2fec474935d283e2fc43098d4d21b212845888bb527d2324430f809a858319ac43f83f711561e543db8ba100ee0b045f886130f221f5438a8a2d176a0dd4386843b21b11ede08793ea8e73337c5f8443b86ea0fdc43f807720463c9421d470d803e049401b443b86ea21fc588809b27520b449e987f910a21d2483f40df81be11f46258f151189037e46486f31f0901de63080df0e1a01dc4748409211901de06f870d082219ac9ae8077140233a4630887d11be2f1c4858bb507ee0dd402b8d8b02360494a6b843b0c3a4fa2386c0df26ba2fec03b8cdd145e28044e68ce91e1e31840968b5316362f949c18ed70e722e843db8c1111be2f1c5eb890b0a7a2ed40098bf10d5a0a1c53b870d22c639fa3dbcce91dae2a5477b86c11a9a29dc6638db30f6d1ce606f8bfb00ee28046748be51dae4e0c9ae8cdd145e3c3c630812d16362f5c29e8739182223a49818ef71a9a29dc25e87b78e6e073c4e1473981be4d7439c40df80ee3c3c63088e311ba30446f5954d17ca2f1c54a8ba108c247fc8078bf080ef037c5d0954d01be31845fd935d209e2f943db8c1100ee23a23dbcba10e73318446f87390f6d450e08d8930a09f2e84201908c81bf413c20480df211b19ac75d40df98c2413c46f8c1111c62fec5f2807780ee318446f88e326062f949ae8bfb18221f3c3ba8971141e28bc06f504f86fe1f3c6f5900f229e2fc45f287750f9e2f1c1bf887d17f61ab4721851d2ae24fa462a955120f5403e3e78c6110fa004c8d5840b1f5a19b447493e7016d37ae33583f71d75362e1e2816902ce53bc08682169a5f177c63f4c618f9e3fea42cc87d10b131365f28bf118222fec3588b5316362b6c66e80c1055d2d3624184ee8167079c059499b821e44f2346c40711d113766d684dd25a91046335840b1c610e6e205866d1c610cbe5de8bab21ca389211ac6710f19044e8b5809a816f02dc3728c4d0226010c43e80130f9e1dd441087992a32365428691490872542205bc23502260e6c1fb804310fa004c43a88790c46189404d827d078e0f0c09380b723664acc62488df1b16266a05bc54b10da02da11ac39b0226010c43e801322620cbc43d836d04690cbe1fb887d10ee1dfc21d8125078a0f1c99d87b5065e01d425d42358226010c1cd83f710fa004c2e9841100ea229c45582350d42)) (q (ReplayFast.packedGroup 6 0x13cc19b844b1d25038e44188e510024eb49e28885150a299c42e949511a60cdc202849b092d026644188e5210a02640be93c5180e35dc87487010936038ca22417d82fa06068758bb082fb09ec5cd8b9d02df2bdc55b8b2f020f22146bb8a7f0e1e343488a92ba8133304418a8bb4804b006c01388190eee026460780510c3a236443f81b10ba6009204cc0990036009c4764099902a006c013881921461ddc84288d9013223945db8c05002220ac7128bc911a2234c380849b01c736bc1f681ab18a5026604c8bb1173a4d7c51688d50936519c203887f253e174c04d40999056187446887011b5e06040d8809a8037205401388192146200478b817d0036061c30e946111b252c413c80e306e6006418580991746304c58f8adf16ae2edc6028bd916ea411c4158541152a24147388ab5121a1ec40018f2f1942089c4bf409990323c5c0c3861d29620dcc00c817d102a038c851802700362364a3082791002026404d8181020e09a485087010e8a1d1c895849102de45c492982e482df35dc102409986ee428c40c8f17030e1874a58834f06e600643bb887b013205ba1b9cf1729390d3e3f98e19248d038e40c8027030e236430e817d0036036478b90a3102e1ddc4d681110f2e038c04d837107721c9c1d581af076a52d435340e3822218740c08373162a460c1db80e284f318744008c11181e2ed44428a7f1a1a49ec82388b5178e2e84225820f246244ac11cc7270135061e0be801b01b220540138819102e20043bb8239030e30446078bb504f20c565d0827b9a6e411a13cc3cd04f254ec5c5427987ba0f845e394e116e5061e0be801b01b2206478b80272146205c0c382390036205401390a3032609e45d88be1180e22145698b4b162629fc53e8d0d10720c5213cc67704f24f8c5834279879a1cbc0c98801105634dc13d8b5b17722fa4a058885227e35dc53f8a8514fa09e438f8cdd14ce33a450d885b10ba234ca4a91151ba60cdc24d820f11fe1b445a689ff1c6a539c5d285fd01de39fc668427b9056064c40088b504f62aec5998bab110a3dcc5428d7714ce216c42e899711a509ee40088b3105646ec13d859d0e5109ee415819310020cd413d8f690a6d0cd65638f4f1a7109ee620888504f32a14533885b222a234439f88d2847305f400d88150e5e009c33b90a30326200411c803f066a09ec5f38bab17d22b1c59f827917c109ee40088152146064c013817d003608e401f833501b2206478b872f102e0d3c0c3cbb7180a061c4158ba31c4a2f2495588d10e02388c1b683e504f50d3e4448a7f19ba34e453e8d0d0c1600fc663834f1762301c5a58315a22a3dcc8dd8314869f222453e860b198e29fc66e8d39150a31b4533803f1056334c6bb853728be216c42e81d30636248c49389fb122e20dc2fe83410a820894133433595b60cd211cc17d0036205401390a30326200411c8adb16360cd65a98c1117ca303c6018bb51b6e22d445984590d92245c4438a7d245220e48188f1b12450b360c0809a8473006c0be8239180a2f846db801b102a301c0138bb12146064c7b991bb15a62d2c5899115059a20c418ac9af20623c6a166cad316962c4c4688fe711a508e640a817d0e5e009c33b90a30326200411c8be717562fa45638b3f04f3221c4158a7f1ae6343445991bb264908e60be8815004e428c0c9880104722aec5998bb71772221c4158a7f150a23446868a6718da22d47b9885d0f62234c1748d43164108e641588d302fa006c4008815004e1cbc11c882b1c4a428c0c980d910323c5c40b8279179223443808e23030e2e8c1b683e5255609ee1dc9555074d09e6253882b110e29fc54288d11ae6343463680b11ee646ec3d88cd5164108e65918b5b18264eb44438d7314fe2a144688cdd14ce31b421387b111a6445425489231ba61504215416f859a05f400d881510323c5c01388010eee21c413c823b04a64f14008816f0fde1a848d5870102e635dc917416fa35608e42598335066e05cc917888502de2a1211ccfdd26523e220b7ca6706290266126947680371ddc46180990b121fcc3f7816f003609ec011911f10e608ec3c9854b0f8d05be04c87ef0b12230c011881902de21c413e911e81330264461801f102a05f440c8f17004e428c40b877713262b743ff8295069608e457680a30e421a9499187cb03560d3c3e693050a6a175c02b801127e21d843ae88e70ce6394408d83ef02c12bb6011801b28f2447a56ec8c3108a51fc00d4993859a10fa04cc8c310323c5c85187770c3a52c404c8e190f4b1e9400d409990323c5c30e94b12146518446180230eee05bc3f987ef003609ec04c89ad2336512c88f87c710e61e4c11d40998eee02643cb949b0475230e40c8f17004e428c3bb88c30c3a52c446c809b03021a9c134816f0fde512c16c801891b318742c5852f1651230e0be88191e2e009c3bb88c30136188c711858b273a1c0463c884711b214d4772888127ee00449f889931109236657680990f8d230e3bb88810ba505f640c8f1721461ddc0be801f004218940c086a32962457c391804310fa1f3c73e417d90323c5c3bb817d0136188c711858b273a457c021887d0f9e078421f417d91b2206478b80272146205c3bb87cb02fa549c021887d0f9e526c43d869f1186211493b8dba91b3206478b87770362) (q (ReplayFast.packedGroup 6 0x175630686b50a4a3b4a18ac81500360c548284239902a301c40a801b04710a7600d881510021ddc082803509220a7410187d5229e1f546c988e3076217541db8b6f2a562daa2eac5d517322efc2308c2d07a2321454a45d58e2a498407a89ce876322545f0431597ea1c0c5ff429d96820c541db83b1053a2fa218acfdb1682414445983150ba73b145f243159fb62a5472b83148ad30c946a54491806a124424bc6671bd1124600d88151002080c1d8c3b118062fc45eb8bfb1bc63d747a643b19fb60ec410686b11e9a2a6451a87350bf6114e6bb8bd284f31c0c2fd899f0e761ac413c43b197d60d3ea958bf6841b2fc447d8bec806b1ddc40b90a3003600d41a783b1041a0414205871508572e645168bac881723449b893cc8763199c375887f06ea4fa479286210136102c1d8875d0c0a17542ed8c7e87630b441ba83b1035e05ec220872d25c234ba1d8c15f076227c2205c1b5035648d21a7c87f006a006c0828777271e3f6c1ba93e91e4a1884648809a841b205c8518035020a206432b820d271d00d640a801b006a080a11ccbf5275a4862106c3f1095a3d2491981ab2aea13ba01ac8150036041440b8801006a2e845cc912f16f22e5c71d88d3152e126c5338e4510ba23445c983370e0e0fc46b88496806b006c08288192146205c400803517ca2f849f88bdd17022f34415839714de2ef45ef83f111c6083c919951e806b015c40a801b2146200401a8239069e38ec54a8905041a0ef6a9583b780ee2dca106cb6f07ee19b4106914302d10ed633690fe869f2fc45c18bed16d620ac336839721b908e640088152146006c01a887f020a205c3bb80f524c22fc45c18bed07aa20ac6bb8239072e1c049f49551177e0aac256926b1e9100d65a088b3152a2a5c7878a67006a03d48fe834f17e100d65a0803511650d3e5f6834f17d500d65a0819300690dce07291fc806b2a6451a8a95120a4e647ed933d006a234418f83151ebe250c72d89c2869f3c7c5e74315953228d439b9058861b2efc3068bbc855724cc288907a853b301c5fa8bff1d5e2f6a13dc1eb09a909e65ff8bcb03f22dda134cc3f178d08e65cc83bb1759089e375915e8417094c11d41b1962a3c9404d4105a146205c0d8836f202a375c1f58df926660412102c36d295d06c61b6887f102a006c40c90a3102e20043bb83eb2666460c0d892ab241a04161d3810524e906c60d882039822301ca958bf48363339c1f588a711d222ac336823d077249d401b810502360e9c22588b5152a2414498812f97e22e0c5b58bad177e34fc5e740dba6322f82013c4f9025e13ca00dc8192146009c00d80250362080c02886e10c3a26b408880db0f2e193c439889b0751080e0d880250eee21f43e7820307fa0ee45848ee4840720640138025036221f406d87cf102a006c4748c6122c906c601280272146205c3bb836d03623b9444086250c46026c129827d26fa4f5c8c1823b07d21fcc3f8945b223e4acc1e541b1803620549ab801b004a20540138819214620042b4888514fe343445a88b308961aac0d8816f2462036a0b7c16f28e506c6851801b004a15a4400881506da221453f8d0d116a112c47283e529264e6424d84f282df49ec1558bbc81b71ddc30e88d9162a08e2012c02710321ddc01280db0c3a2364071c8810ba6462404d40db902a006c01380e301b605bc6098bb717fa2e8c5f38b750d8235fa0b7c815004e05bc9e2877710022054013801b01b600943e7816f040651cc5d58b9116c622cc07a8a951e1e371431c86090361080e00d816f1f3906c6898907c82fb1b046e2416f902a006c01280db0ce238c43468cb481b7006c01380db2982036c07180270022036c01288150036009c3bb87cf00ee4f143858f9d27e251cc5d489712205036e0718025102a006c0138819100205f406d8bff182621f498485c1030e05bc77941878b1240d206dc801102a009c00d940510321f448518777030e2ff45ef887d081651349848b0111d221ec10581b10e024da4640904b01360a7407f80db02c106c654a89052a9e46a20c3c801102a009c00d9405153228d409690a30326061c5f38bab17ca2c1ca2688e90c0e0b8488a870b156a12f482b418790022054013801b280a2a6451a8a8f13ee2a5c5338a951e1e04b433b90a30326061c6078b1f16ae2edc5ec86c10bf639d489d873d0e221c3c0d88833094e218418691ca8363309c4e18063094205e49dc41878d82200440a80270036501454c8a35152a3c3c3e8877710fa2c04660887b06be3a0c71b8a8116b905f65d08ba517362e5c70186c10e16256c5ca40e3902a006c40080e3174a2e6c5cb8d371c05038e00d881511062394012802721461ddc0718bff17722fa49e283610fa2220460e8d871dce17944ce816f267e2ddc1a9820307da3dbc291416f84ee353424d92f081c7205400d8801004e34dca0240999b764792012c8150036009c40c90a3102e2004012809901c6304498a93031d7d038e0c9880101c605f40c38ba5173605bc5c84187910a2a1c6ac8a8514ce29fc686940516462ffc5dc8be9275a4454170885b16ee0d841ec918d0a46114c7e9417d96de2e741ec820481c720040718be1180e4f549178ebe81c7038c44188e51002061c669849b02fa0f342028f9d077a4fc20c3d32902e505f6400820b092e) (ReplayFast.packedGroup 6 0x2bec5b189d30cce2ebc45c88d9022e194c072809b03c609dc5bd8d511a4e046c70081c1009a1c2c73a8a3112922ad40a08d4d14ee0f6c4de41e387d60db40f148d987d60db443e88d8917306041f58ba9176a199c5d785fb06da061c32383a71a02112c0de8303210a3c545d68bb90e061cd45178d0d1172200c5d987cf0eea273a46cc27d11b1274e0c083eb1ada274c43e94f1049e1904328477f87b6394a0f1c3c31936078c700464186da21f4898887b0efe026a127c36d022e19043da83a71a023c34460824f1ff1274ea7883eb06da21f432681170f6a23661e18c9b0d37078c0954187830231e45d581870cce1a6c40ec7cf29e11a6e0c08c791756061c333878d16f61a6c66b818118f22eac0c3887d09c32374270469b98f22eac0c38657177206043338ba7176a1aac55d8b3315f60a0c3ba8c591502426c40e8bad0c3a038c5d988290d3520763ba86ab10fa1af435d9219104a20c431d8c2704fa310416e88d88fc328dc5d443898f9e453a0c3cbb5175e31e45d586ab030221f44e983890d8a1abc5dc8bad0c3a02dc3be87e1103a462492b81872346388a3f0cc791756060443e8baf13a60e243628bb90d5e2eb430e80b70efa21ec35587e093a731e45d586ab030221f40c986c70d662ee45d6861d016e1df4619887b0fc300cc084438987122e9c3f08bb911be2ebca0886ab1fae2ecc4148c3e8fc331e45d58baf0d622eb430e86ab030221f470b8bb30efa038c8c48e230b161f8486349b581c6388c2c58439218d0e261c48ba8929f08ac12e4389830231e45d58deb1a5e31e45d784bd030221f45b1805507121f4c1fa90d71c2e17045d943898bf62aec5998afb16f63d04501804d10660e2451c89eb19aa15844e98f7a87130f6c026834503f2253c4bc8909028a25345529295071222c44da4d2f975e17ec5358a3519ae2d8c0fc870b0e75335e63c8bab193b37ac0c04c79830218a463c872f0d5a51cc5d68c9d016d33563888e66993b1f3c9f34c818212534263ccbaf1902238c0c08c7907fa2162640c181175e31e43148c8111261f4c336956699032ea43149379174e06045d78c79176a21f45bd83450f9e1dd4aa68b63009a0f6c51b8a07193a18d40728cd5129a0a5c11e825f19023e643ce4cd5830221f45da8b7b0f9e55345b18a37152e27241ed804d068a2aec5998afb12fa07246578a65219e157c2f885f70a6a404c41283eb06da532c1d388dd089639145dc84cd1973203c9e54c9d830221f463c8baf176a2e9c5bd87cf2a9a2d8c51b894b07b601343ba8abb16662bec28e862f1b221e640a0823d1002046c08f894d0392532c6938a6511ba126ca8a8bb9196220cc4df8c26946f0f6c02687751a4628dc82e894c990b19b464e4c7983021f3c5d78c7929d22e9a63ccc790cda18a40c0887d190a2ee446e88a707ea32d65da88dd103615445d98ed1175932165b18b9107a2060443e8abb16662bec35b86cb0d922eb4a8c8c85152a4484616909b196a4f2c48f89170e3a2ad452b88d12392204265acc2d10020b744f28bb30eea4b5c0714c8596ba060263cc18110fa235c5dc86c918f2453c0c0887d11ae2e9c5dc8b9115762ccc57d8b6307a22d745da8a9522422ad48d393ca98f306044718cb496bb2e4478789991bc2417444a4b11847a25320c0cbb5176206040218c7883032c445da865703012c469c68bb5174e2ec45888b7b16ba1ddc2488ba90a82321465c8a0918f132e628e823d0f2a453c5b1804d19722532642d38d17622ed48128c79aa562eb25aecbb1271a2ed45ae882b11ba2ee45d38b1116f60d145d98d571f4a29925aed38d10fe199c4529529175a2d745d84b118faa2ec46f48667175e1c2c63c8877021214bc3cc829d162131e63338baf0e162ec443f8ec9176612443bb87990c7a21ea629d53b28020ee4626c7790135312e3818eb51da9310e1fa9540987f337c5d64c3d8cd622aa615c7d50f352d76a958bb48543181405185d905412d2636f94848ba317441898922965355741d54b158c1a3b4a588cec91765023e30686850d0654c40bb808f0ae52c267e68253022d2be636580f381e63992576c88914fe3434364926319e52b767508121122e4f2c8e488d2950320cc25188d294df1c4400b873683df1c440f749f78fa20d4c94140c199ba03048fe49f186ca03bc1c849cfa14646024ced0d50a4d09468e882510205265e334864f18b2040a3dac7b504fa264e08b887a92ff2ffc2fd8c1092b7253476f8b8486730f6c19c45e9905217a24a3cb49173905be457816e91db03cc4a342af8c520aba155c1170555236608b915e91871874594489b879e47b2113c117044d22561e8928a90e73ba49ed443b9dda0c92105c37104150de61bc843a8f8f0db4a4b449d893a01ba311c62318551ea630e8eee8d273af4192462186ea47c22a8c551016d0de63498ee8822f187c1bc410986ee045a04dc109013505fe0bf809a830b061404d40ff81fe026a081c10301350406080809a8317062c04d40d581aa026a070c0e10135035e06b809a86f3188404d40d381a6026a08bc3790135037606e809a817702ec04d40218042045a0c7c021031d007e00f818e8257007c095472798221c9c5c7472d87b61ea2394cc11171e2f2c393c94d17b51b86a808bbe8d1b4a048ff4625a1464f4a2ebc23927a5))))) (q (q (q (ReplayFast.packedGroup 6 0x46479988251ffd0076397858f1d7e12f4474801d299640f200ec8290fc22e242c78c0d1e661b0c4e389c90eea072477c8a6702323fd400e47e18b1e1cbc25e88e910523ccc43e8ebf05062774453458f9e6621f441293f71d7e02dc2c787e11e6621f4a7d8a05166a33ac3838829171243ec8768f33023222e47564b359e6621f475f87e107ee30f23f0c0b719d63ccc43e8ebf104a439459a87e1140a1ab408c899f1462241480985351ed52cd605b8ceb21ca18342c790ed105243ec76f88dd140a1c1c3568b35207a0454a274edfa1f602dc67590e50b1e43b44148f3310fa3afc4538edf17f23b9c14189dc9dcf0fac51d81569dbf1c54356913907d640f22c7cebf0b1d3b1608a8e1d01313b06485809899d72fc44148bee95d30db46758ae9096a490275fc7cf1e65391e35894d91165358e3338d6298bb2efc3588bca9337100c335907113351fd643f837518ba187443f93e923124b4c0c586210d4e42d400c933b0fe935963e790369aa303946a74c83990615ca6a7c44b0cfd318e1fa8c5529be09dc47482750eea26d47ca47dd8fba400435186a70bbe00623eec18918c51a0623391951689044e03b83ef02261a045fd8417110209dc6a883c10fba3682340c11317ae01dc6078b5316360fbc397866902d6046c6b2804b110a2a144f388d114ee23547f0849b039e0f04300827726a105ae5eb8c0f1e42300c60e85351e39044e6a78bf100ee303c1f78b8b00ae044c5fd8885042219a43408a7d02d205ac8d58ba119d2046c07284ad05ea0f5c32f844b10d645e26a7c077181e0fbc3098d4f00ae044c5fd8885042219a47238a7c9a9f01dc6078bd70c2636bc6018ebf1a422a547608bfb0cd2353a760c077181e2f5c3098daf18060fbc13b8ebf1aa21f741e04d4f86da46146a786ab0dd251bc6084d4f821221dc13b8881165a14346a74ebf97ae184c6d78c031a524a0a6d7d26d1b7d2cb643c864c95d3121401383a48e57128c859451f842e248c8e4851e8a273afc009861d27d22fec0098bc7076e01dc43b8513165a1caa289c3b717f607e428986ab1b662a6451a8bfb26ba1cda289c37f00ee442443b886f00261874329851303164d6c8c4869c8e5721dc009861d15d236bc85a86a70ca6533439592ad1ce52ba623086ab210a36cc7598a9b09362ba2596c46106fe22bc8848b2d093612e425b8fa70032271485a8d0d23993afe009861d06fe01dc81286d52a4e4424986877727d13af68848b2c9d6b02641fa8a2c922339fc12d89110ca20e9c297955c9cff0ea473f83ac857b03ec00582bc9d5f54840094e838a82470c6ee467f86da19fa73fc8772436557273ece7d0c973c54245864a9cfb2c2473e8d1f0222123432987970a5e2ca273ece7f1cfa31343cf83a311952b066ad8ac1258d31363bd8c4c9cff2c243298e7d8a624e6a325c6f31e2a347c12d864b075621dc753955c8c973c5412d86f31a3e192c3cf94bf189901c603e881f00e1399e5a088b69cb72fc41db8f051741189631288509c731af448d4b1996323ec270fc82f22c138660c783249b4f369c3024deb8d6e349240dc0091035375e9a78be29b4b2dac07a8bdc9b171f4c6c34d7f945a2e4a6b8d1090ca11c5e3098717023e197a060c6b7018134fe3638dc89a6f1aac3ae4d2f86c6090a687c4a5215934261f4905a99af50a446a4cd58d7a3dda65cc6ab1b9132d624d8f39126132760d081449937220413f8f4305b131e6026906e987f3e7404c45b18a8216c25aec4b3096a006257dc36d1c3d077654a8d55111223545f9870717f9007e57d81dd003d2bee1d981dd031d2b96437902e94732b941e14a07802e07fa4e9c7d101b125c64428d0f1571085e38d927c83c711848ff4187839e23520c0c971145d02665d48bb503c62eac0c3818101322ebc3858e75146224148d485351c2a404a04cc09920422d8c4e98bb903c6364caaf8cb48133060443e88e311ba2e9c5dc87cf0eea453c5b18055042e0fd413b80991b0d085e0f1937917562ea40c38181176a1f3c84d8ab510fa2aec5998afb16f628dc1ed8a07152e085c7f88cb91165274e0f18bab030e06043e7838b29962e9c5ae8a95278d235e00d80e3291a1e6a40eca2f0eea25c23f0c66d11ad19064b88a2f1c6d078e40e8b7b0c822e9c5da818110fa1f3c4e98baf29f632745b181e317222ee40c38db30fc22a5a4e9cbb5193a20745bd81810f9e19045d38b63030e21f45d4895b9dbe22e651b8a32903b06043ba87cf0c82327443e827727ee0fd402a80988c87199c3c640e38efa038a320c18110fa1f3c1278baf0c8238549fb4641976a060443e87cf049e2ebc3ba8c9d16c6078c0c38b7b175201342fd81fb1c6e09f4518907b1df214742b1424f8cce3422113c79b2302096c1298226842f0d1410b89771a4634344e488b31502351c30d8c872775085e026877510fa394c12f89870c75078e0c081e3042e190c320421783020fac0b3805516c6078c1b6818710fa0e9c6808303103a199c10b87d31c724b546d684dd0029085e5d48bb5175e17ec11e851d16f6433c29889eb13ce4aac4bc8a3312b62e9a0b3c3eb06da10443359023021e1edc839805702ce0c0c8388ea5024e01fc273821711ba4dba0f1c3eb030221f40f1866b2046043ca788655049e19420f1c18117522ed40c3887d1666) (ReplayFast.packedGroup 6 0x3b72361d07903f51ace08789108d5f47fc6a891fc8d1b039433f451390fe4fa41ba8f25022e0b442ac93d30a2518ee1ba8eae8b1f238c7ce45598ff21ff42f0858c8a271d3c1dd44df9f96214226ec825001e47ac3e14419a17e010a1ddc441097212dc00c43b391c6346a1b5c4011f590cfe08f811d18510bf646f83fd090a13c427c81d909be0852179c0151b5a0c9c86b41ed8a3a14d455491a880e721f43c68d8b04ee0054338887702a638f200ac87d00e6362c13b83f51b5a21dc1e182fd002904c63ba8cc281a3102461e400f801e007460880b719d63ccc43e8ebf01a253ec5028707199204c4007801d18220edc05b8ceb1d7e3ccc43e841921da0344a7d8a051c3a2ed438381f9104a1cdc5188a2f120a28541ba94d70c263dac08d86850a6a2a2c0b68c9b04e504c600783b7003a304405b8ceb1d7e3ccc43e841921da0344a7d8a0503da40f470e8bb507a21c1c604883b107a2d4c56d8b1b0f461acc357851f042e235448b8093093611744b990a917160cfc1208aa5138e07244cc8905072a24c4098906e83db003c00e8c11016e33ac799887d1d7e0344a7d8a0508323b1487640d19d7e3ccc43e800f003a304420c90ed016e33ac06881152996026446e90b71409034681e800f003a304405b8ceb21ca18341db8f331d7e1c5406894f91409034643e88dd114e0fd451d91aa803b003c0688f3310fa209417981ed07e20074872800f076e034481e80f51e6621f40098d8919d6046c8fe82699e7e28020f6c01d21ca003c1db80d1207a03d45a98adb163643b43848461176a004c3468cea81a33afca7883eb003a22bc00780771e6621f441290130eea4fdc068825b0a6a07b4134850d19fe1e641ae92490cfe112c24a88b500262a5467589051ed509a6007801d1d7e22bc1f581ed270653c4a6588e90e9a1d147998825202614d41dc887d243a43942a582691a4e520c6a7836a84d3007424d92b3002609a21b5c11b076619843528a0f19d634348ff41ed9e6621f475f94f1003a003c03b95450ce100760078f33003a01dc46c81171dca3cca00ec00f076e3afc799887d003a43b41278a0518122d4c56d8b1b207a07b45188a95123207bc17086b1176a2fc41ba836a83db003c75f8f3310fa0074876824f26ba0fc4412890503da14d4331811b1b120bce9fb91aa83db5594799401d803a40f475f81ed29e109a66a28cea83db007481e84bd115e3afc33393aa803b12f4457800f00ee3ccc43e8ebf06fe0074333826911d2144c75a88a6803b3ccc43e8ebf11560fd425e800f1d7e3ccc43e88ab1d6a144c675840f076e0f441bf8c09107620f45a98adb1636209480987750c7614d413e907b0a1a02ec30987151ed6283c4828d0d142a44848ea8c2c801f3ccc43e8ebf0b1e003c00e90e5187a19ac452840903da23a200ecf3310fa3afc00e88ab07ee003a0f6c00f1d7e453a00ec629001e20a42c78c0d1e663afc3368119140a538c2fd881d1c6d003e4148f331d7e003c0f6801d1712559c449401d9d7e3ccc43e8829003a2fe40f6954521da003c87290fb0b1e30345a78ad7162e20c441987a3068a0f6c08c804d2136024c17989730936233c8378d2712ea046c67490de85e70d140498c2712e626fc0e4906e83db003c8728829003a2fe487d858f181a20c44198f3310fa40f40f686b717de004c04c940d05e643b44718d1b02ad0bce1b080f507a236c41dd8d5f138a13720f6c00f21ca43ec81e80f51052163c6068f3310fa3afc41281ed05060f5417990ed24be118454a85f51e1e21ac3ba863b0c6e09f483e42f3905200745fc88e31d7e0e2a0f6c00f21ca43ec414801d17f2163c6068f3303da3bf487682bf91c621620f6c82913b9003e414801d17f23ccc43e8ebf0cce22ac4ee8831106620a458b8b4f0b1e303487d8ebf1e6621f400e8bf9049e43b433388ab079a0afc81e800f24be2a6c48481ed123a255c2308a95133224ac54789cd068a226c5108c87287e233c0bb877506ea3abc67586130d090afe75f8f3310fa20a400e8bf90cce31aa007cebf1e6621f4414801d17f2199c45583eb001d0a6e23191b8801f1aac75f8f3310fa20a400e8bf90cce22ac1e6824f21da43ec2c78c0d169e2b5c58b8831106640f4230829b152a2a6c4cc8909125613742ac8ceb0d7607b435e90111d36024c6138dd9131212844ee90290482003c15f82f283db12940f692ee8ab34094a69952689bb2154406880f1376321c0f69010853720a42c78c0d1e6621f475f8825185a200442990130eea359429a863b0f36046428e829b047a2e244a6804d196d007687d88290b1e3034799887d003a43b426e903d0d8628c45178ef91a1a156482388b50132112c1f888b99b1202e46f745599e66209440088531aca404c28e85350ab20462361c4dd21f61b0c81e882917120f542c78c0d169e2b5c58b883110663ccc43e882520261dd429a863b02323fd412f804d0ac2278c4f58d0d12f23de48d3829720ca215438888b30d8a4042361c72f1052163c6068f3310fa3afc02a8ff51c6e1aac6318fc089bb20a487d801d21da3ccc75f805510fa341c1fe86c309ba2e223f0c70b1c6e1cdc4298e57152a380a361d0fb1052163c6068b4f15ae2c5c41888330232013436189e71df229943f08a330e1641923f0c341101e3832361c8291fea)) (q (ReplayFast.packedGroup 6 0xa0c1eb8f9d14161cbc513421d82f20e646868457116e469c7b189ab043925463bb8a0882f3103c1bf88af1a1a00cc823880108ae22dc35580cd0c5216948d38f6304a226ac6af836115be2fcc97a80110eee274c3cd8899047a45dc1c981a511fa247c513893b13121cbc88b82bc819b34341288033130a2b7c5f381331302254455c89e308ae22dc82389ab1abe0d8442580cd02f20e4a4c2c9e31a1a469c22b8f63116e26ac1cc884b043b03340cd930f040208748f78984819b00b4686904708ae22dc2d291a71ec609444d5836111fa247c21c895712d6262450c82430402033410e94ac8733343422b88b7208e16948d38f6304a226ac6af8361073a0e4c1ec802b034a23f448f89571276262415e81798c5a03bc50c8179094e12a41cc941682f3472c65681790731278e6868457006622dc82385a5234e3d8c12889ab1abe0d8433b91ff0d7a33945638b0711fa247c48d893b1312212c37d839d07260f6415e46fb9a1a115c45b86bd208e169412889ab06c21bec4f1442597e247fc5f2420188ae0d84212930f062e08024f1c4391431255658f8adf18511bee33e8619043a4c3a21cc2ef25b205c2059c439016519ee297863d13c5108e15982330df6108a15fc4071f5900ce15f80330cce37a45164179811a05e2019cd0d115e411c4008457116e0afc33d840f00662f045e38c5d1ec62a945e240339a1a115c45b90470b4a200415f862904a2357c1b0895500662fdc5678bfb1ec6469c0448bf90faa1ddc3cd823d07260694a958a268067255415f8457081e343466588b70d56411c4008d5f06c20dfc0198bf1180646ac30e87d511324d74329852f13da4d4a019c4571a1a332c45b86ab208e200415f8f6311f62fb40198c0093db1ddc4f14955857e255422b88af081e3434665887d116e1aac15f837f0f9e034402a89ed17e2318c8d549ed857e115c6af87751a1a22bc82388010f9e1e6c11e839d079a3aec1b08393005622dc363840f199621f435585a50c5209444d58f63234e470447e898112760af41ea89ed1f82318c5c449ed90fa1f3c6b2852f0eea412c31e877504ee235c5c1495590fa343482388011abe115c5fd87cf0eea1e6c6b28f6301a208f42978bf916da0e741ea8c8117090afe6868457081e0afc021895513da47d43ba8bfb1ec6411c5fc880115cf3594a998a0893db255415f8bdf1a1a115c82388010086103c6b287cf0eea1e6ca9993d092ab255447182bf2086010a4aac2bf0cf6010c3d18d0d08ae103c84a8775178e411c7b18801178a4abc6b242bf8cf6343445782bf0dc23ac215fcd0d13da0fc415f867b1abe343422b836112aa2f745df89ed11c60ed45b58af51b262e0a4f6c8af16823ac24aac3b11a1a115c8ff467b9a1a36cc4d584a1195a066c61685a523960d847f482511abe115c4aa802b017e247c48d891712d6262449c89510cf60e741e880fb1bd618b40bc808d0732286233dc21d048636cc0cd837f081e0a0c8d58a3d0402023441981790cf627b24aac38f07260f3c016821d123e32da128cd5f1a1a115c1b08955167e09445ab8ae7166e30b4250880116a628f45a78c650eee03941c78393079e08f46158b2a988721fc3358c4298cb35346a28b472a4e2d0a573c955167e09445ab8d0d16a6115c32b8b471996411c45b8f63168620043558b4f006718743bb803313c509464418955167e357c686845706c2103c5738b430c3a411c45b88010d5609445a3808913a62264329851d1b621874329852f010a020c040805d015a0164058805b07a62cdc59d810913ee1c2c4d7873b1b36508a44cc0e5072608f450487a10eee4f92128cd0d08ae2b9c45b86ab208e20044aa8b3f16861874441889907ae0f645958b2713a619a4a9e946104a2428244ccb3b01560214041808100ba0164058805b18ca1d9c3ba8777135e40442a0883511312b9e3098ae69c7b32fca724ae786c228643b38955167e3a7435586b1168e31941e98ae7166d3196632851d1b63221c54289e70acd2b9e5a980850106020402e805900b60f5c1ec8b2b164e19a462c810913ee2a9ea9589ae92ab343475886291abe1b0435b8b47168625545ab804310fa2a9c07a8b270cda12645164aa78c52010c22b8361071e0f34553954b164d2a9e314804310fa115c1b083d51b622cac1d98b3692ab182c4258b2b06c2115c35b8d0d208e20044418b430d56357c66e895501de0e4c11e89d321561e824aac361143234348238b430106020402c89ab154e25544c2817907324c3a553c36114322cac4008ae7154e016c6af896902e2375459b8e3d11ea1dc43b68b4f169600cc08489f69c7b13ec3b5810913ee2d2a280c501222138de35e8dc893b7238480545478a4e276c2a34dad889637226c5c4511b9121ce8ae80188e0b3ba443990bd0d4d17ce2f987050e6936161b6937a9aa32214666cccd10c9353e3cc8f47104534f6584864b2545330e0888d1e996f25ac1214c7b902a32ac88788c51b0a3652633c87706be319a61ed4d511892cd644092ff1a7a0f120cfc19f03460512578c0230f0a1562554c6df11952a9630e8777141252344f1c10915e12776126825700fe0b3456a49bf97e21c1c5fd497597de1adc5f149198eee006c98e889a92231ddc883881515421e64a6387fc9137010c7748c7a907b0c9443d481d8f9e) (q (ReplayFast.packedGroup 6 0x20480883ab08963d8c5a9423384662cdc1ee888915122424a15844b07d20eb2119c3fb0751011e3f1942a8063220413f8031008e08cc5ab80ab016222145428a6713ce44643be87c30ac62d4a119c0af016221f4aa28b53036e28c45198ef914ce21944008d6503c314742b341b7968e1c2ca47404784fe1df459b804716ae0f745a980af01622264443823d150a1e6c5338f2c808f011c0db8b5b006209fc5a98b4710fa2cdc3be82831676015c0f08b3f139e266c03d8b2707b6256c37d942b273e1ac4228849b16864e8459941e184fe06dc5ad8031008e2cec5a98b4710fa2cdc360895b164e23a44d4404790fa2cdc13f8047079a0f6c455866d164d011e0188b5310fa2cdc13f81b716b61df437d942b273e112c228849b166631cc1b681b10cfe453c9d88e6c8063011c0db8b5b165e09fc3be80af015a10ec0f0844b05a62d5c147879b04660be440090a30f8a0d2c2398b37116a0f3c01842d396a62cbc13f877d05a510ee5a98047165e09fc3be80af016221f43cd8b5710020f5c666888683c32d4c597827f0efa07841478b5705a70f5c44382d3150a097c53385630f890a3e5a98047036e2d6c597827f0efa02bc058828f0f362094400801b168621845318d0d185a38ec7a68b37167e093c5a342d3815e02ac1eb89f8851f011c13f877d0f36006c74687fe83c32d4c59781b716b609fc3be80af015a08cc3e281e1166e11841e786fb09a908ce023827f0efa3e420f0c77d04fe07840238233051e0b246f782d3108a1fc456287a1030a05ec4e042d38efa1f0c16990a302fe05ec2a4801885a71e843fb850d0b52062c717428f84660b4c40c879a808f0a0c550823d036e2d6c597827f0efa02bc05580ad008e2cdc23083cf130213545ab89c7138a21f40e4899900660a3c1c68b3304be0d7c3e28dbb0f920eec78c8ed8808f2d4c5978283154210ec11e81b716b609fc3be80af016226045ab887d20f6359483c822f10021f146dd8825108e011c4308a631a1a00cc45a8b33089612c221dc23d0f2e26045ab887d0efa0a0c4c28c390ffa10ec30e93ce887720f421d49858efa1fe43fe8845244d10ee5168b32836f09fc3be9107102a289411e87990a3a10ec59b88df16ae06dc597898187ae22664438cbb223906de24281b722b22d0c355864b162a2cfa21dc77d04fe20543cc851d050612f43e08b5707ba10ec44c92a50d56192c6798b3e9133441caa988150f3254bc2d493cf1e2a4e6a0dbcabd036d10ee141827f0f8228943be88150f32441c597891115423e6c3fc87fd108e16a442588eb00322ccc36c872308764cac99647c18f8221f43be88150f32441c08a8b252ac51f0640a910712222a8461c87c104563ba44f647c190fa1df40fd46fb84fe1df405780ab138e27240e48a67052e32a429b4563904a14da212d1190f9909fe440842516a61f3c5ab877d015e02ac13f8b2f07ae222c5428a671a460a5c12f92110a6d09fe3e78b3b0ac61f3c5ab83e104fe2c9a2b1cb5316ae1df405780ab0162222c5428a671a46279c88e8563047a1474796879e84ff10943e78b57079a0f7459b836d26663aa43dc87bb04fa09fc37d801907520e9c12d846f25561ef6169857d0ff51ee63be87cd25b60f1a37dc77d0f7609f413f81010032161c3fb442596761f3c5ab877d0a6a1ef43e087b90df62cbc44c8535243e109428b83dd07c2037459b8e4b164d1ee63dc87bd0a6a2cec3e7877d0df62cbc44c836d0cf922665ab837111311bee29a8b570efa0f5c37d489991322cbc1eb8424913302ac05882530ac2279c542888b079a0f8495f9333164e043c50495608df72d4c5ab80af015602c44458a8514ce348c4f38865223a157440090f28cfb21ec28b854b0bba2bac81a4425815602c44458cbf0ac1108e46988d103a61c742118c2724322d0a211d219161510766a18346873b3dac5f8439990ba5094a1e43938eee51aa145c16b05150af61b6925084a305040e18144843b237445342018b160c920b5cd0d208e115c45b85a5043a05ac01680cd04a20d8458d884b04020af41c98629157210e49c18a18872703345fd8bf10066103c1bf91ab1a1a411c22b88011abe0d845f2866913a6226485042bd819a212c58d82010066103c1bf91ab1a1a411c0b5821d17e2200411e89d30f361dd420b421d82d600b4066803304a226ac6af8d0d08ae0d846078b1b16e6212c82388b704020f642918f7112560bbc2d288fd1236289c4ab896904860b8491d420182d6343482382ef08ae22dc2d2802d04a21bec71c4171808a00620b5c0cd08ae357c1ce8033181e0f645b98dd5178e0d841c98d0d116e1aac207837f235603941e689ab02e22f9431684571a1a00cc0668425081e0dfc8d5836114321d9c82388011412093477489d30f32303c5eb93cf040205ac6d7811b18061074440827711ae3e52100cd0d08ae22dc3558e0682e305c4327866902f34d74089417190ea21c443c8117049a108c9a040cd806609444d58d5f1a1a115c1b09047116e3d8c8d385a5019a18a40bc86bd02e20e741c9802b188223f448f893b13120af41ec8b1f156a04dc6a2417182f226ac68684571ec6469c45b90470b4a094435e802d123e2624100867d12d60d8450c884b02e105e606686291a1a115c45b90470b4a469c1288d5f06fe05e41cc802d043a) (ReplayFast.packedGroup 6 0x6dc0408b13007600f40208b1b015a2c3c4428a7f150a29f45438d0d1abe279c6748d590abe1584330851d0bee1824435861316161b540a3866915de00fc57b913501ca356c64c8af2807f005402e8b2300ea2c7c01f803b010e00f454f91a707b23dc40588142828f02b45878b55036d017658d805d015a2c3a02ec1b7007e2bfc4ed8b1707922c2c7688b1a807f01745798075163e0f7401f803b11162a146918e531635017603a8b1f160606dc0408b13007601044428a8514fa279c674855f1ed6017428e8b0b161e1b5410e8aef07e6051c3348b2d098508760208b0300ea2c7c4428a7d19d23dac58581b700ba2c3c36a803d0cc2182401d8a8513ce157c28e8a871ab20f7c6598140828f06dc03a8b1f007600f40208885150a29f44f38ce90abe158402e86631ed614742f58b0f0e022c2c33486d50eba051c32a41b7960e01d49f18b1e816323f48a840ad80ea02b458f407596062c6c01e804100ea2c3c3858d6a80eb0204589807507122bba03ac0750076010409680b10e021c543858b0b161e409436a861d2a4e14742af89eb12f206dc88486a281632c6c01e80410cc6284c69189e701622bdc0db8fdf161d06de58d807501022c4c43e803f0076358c3338aff11261dfc57940b1808200f43318a131a462c6c03a8081162600fc01d9041161e195c3338aff0f1a0f447298af280eb02c4577808116261f3c0db8aff081222b458d8b0f0bf601d20dbcb1b01022c4c0588aef0f9e06dc8a78b0e836f020458980b115de12f46308b070076010439785fb036e156c28e8d6511d2385c40a8b16836f00f455189e080eb020458987cf0eea2c1c43e807516461b04320418588061f3c43e89a92a9a474c47440b181022c4c096805501620f343e78ebb10b219c44718aff07b60f4457990f515ed02c60c28aff025a2c1c0408b1310fa1f3c0588af707fa5514a7f4185825a0154583860b01022c4c43e84bd0f9e02c457b90f516362bcc51b8a13229502c6305803b007a03d40a0894519d2452a056c885197e3f7a055c2590f6d0216297810881032c6c040952b161502060408b1f160600fc01e8041110a2a1453e8c6d19d21ebc4338cd081031e8c01f803b0082010c04090250a3a2c6c41587b1149232bc2f6408391ba1062040cb0f0e1635dc58d405d8e1600f48cc405ba56612ec199832a80b30b44164818502f6160403f4031802a3dac5078cdd1a1a47fc71d8f7318b638fa00ac0591686092c5ab80150086016c33380311bd22caa02dcb470e162d4c055948e80b32d4c040808300b6021402c805d154e00560188b2b002a2cbc05685ef168d02b61258b5700622cac00a8b2f10fa1f4c66d866d0cce559a00ac0311656092c5ab87d307ea1e3413b94df015a19b447180551c82005496640ad84962d5c0188b2b015a2d6c5a381b71a9a28bc24d803321522cca056c24b16ae12c40188b2b0fa621f403a80b1015a2cfa055c0ab146502c60188b2b04962d5c3e9841100aa0bca00ac327002902b60188b2b04962d5c25887d310fa08745a380ad01621c2c305873b1462241476b865d023614d461744b180622cac12583f516ad012643a80488877192c32985310a5e3fcc5944425989a194a1dac443075705fc03f42d390e219a4960810d23a1011e0f0804685270964062428f99ea1d8213fc81f294109564018f1084972d4c4428a850157299c4f38537104a00c459580ab016220a44158b4f169609dc440877d084908ce3be827711021f348c29283253e4a9c08441e19b6a092c08b4047821e36d412a92c08063011c5ab80311c7a2212068c375235903161b6848526f502be02b866b1336237c6b6404796a60204041805b010a016402e8031135e2cec02388fb168d011e040808300b6021402c805d135e150405580b1105614dc90c8a6516863be402190250a3a1572018cb5300622d5c062804710ee02bc058888711322a1411e8a6713ce21942b68566806303140238877006202bc0588b53001e1f3c068911d047a36443cd851d1002159c9ba885e818b011c0f0804704662d5c02d808500ba020c02c8081006240441e78b3704fe237c5ad8b531006031213fc04704662d5c1e6885884670f5c0f0c36d165d04f644286ad0c1a36e2023c047047a016c042805d010601640408031202202bc0558b53105214dc53281c9223a0a4c7d083cd04be126c44083c281a354dc29b4047808e2cbc0688b5707ae016c042805d010601640408031202202bc0588b530eea221c5428a6713ce159c28e879f100220a442f40d196a600c41198a651df21f3c0f08d90818b00c40628b3707aa2c9c06883b5168d034643e813d167e034475f8e12827b1b048db9430818b11841e780c52855011e018804716ae04f41d483ab079a0ff42258b3728562724533827e827b011c5ab8031027a09fe5a98233801e14da09ec233164e03940238b5710fa02ac0568a651292051409e83cd07b6046c1d28b371a06136442c4233808e2d5c20187cf2499011e0238b5b00b6021402e808300b202040189011015e02c45a988031aa1011e119804701ca02ac0568885150e2a246ac8909028a2c9c948844b090a50ac59b4233879a0f741d28485166d011e1198b2707c209fc5ad856b07562cdc225804684ff08cc59383e10062222453f8d0d00b6021402e808300b2)))) (q (q (ReplayFast.packedGroup 6 0x12f443f83f51bd2199c5f58fdb1a9a126c094929f06ea045c6a58bef1f523b245f642ab90fe10245f687750f9e0aac412800f1d16205426e44238f9e1dd448a8d87183a09dc1ba85e507824f9c436440997e220ac155c21d11ba2b8210ec21d17ea2fc4155947d18c23f6c82f42ab9b2621fc2048bed0eea1f3c42c94cb03f609f41d782ab10f510265f88409177e20ac211849d9c4a0262211cb6b1b2608745fa8bcf17e22e0c2048bbf270e47645f586ab0e590f3e1ba8d4a843b364c5c18bf1179e10245df887f043a0db41f58d6d10b22fb41068b1917d62fbc64286672a5a1c940a68037047a3804097828581ba15a210ecd93179e2e0c5f88409177e22bc43f8acb173210ac1e78375043a30b46d98a3d234e20044068bef0eee352c289862717ba2d0455a82ab2042226445687cf16d636941428f0f1ce22fb46f0909b0a42247210ed09b15022a54738899903922e6423083cf068a2b2c55a809312e6108c8118b6b009a24ac729906f043a20ac4864423a1362a0455a84191536242454a81c91e1e0f3c1a28acb17ba3cf44a18ff117d640845b5894d190e090412544098846220c32b84088847108c1068bea8847220c24e4409881212745f64409979e2fcc43f8d1b0812292c43f8bf110560ff4a968bdd0f462b2c79e854106da053401b8e010236520c33083a719ee283c23792ab17ea337468680990b223f148dd911505e6108a204c87f081222a43368fdb1aee2fc2525cb99179e2fcc43f8d1b17062dac6d283d5009a15041f88bf1105610ac0688d8904be046c52587b0893b410c5f9406f80de3d5c2dc84ad0939206e6cb881a86330dbc18c41bb837612341d34b2d896220dc1334b2b99de4562594c7751c561e6a3abc7550eae009a593d4f50a62027a402c34b0ff61eec4024ae9834a3272466ccef1199196610e90328b2b13fc2ca8c830cb10bf61f580c511be0bf41528ae88e531ca45bb4b2580d62762058c37701612c8e04d814d1c012c8643f836f05a2264a201c66b08061aca4cdc05713352c0e58185728927124c12544e190fe138258fc32114ae204a58dc1cb0d092c5e08b865285831de49a682c092a3006c4a84b158eee273a589c36d1a112c3604d864e8fff1df43ff46b3821e2c343594b0f821e3b941f48b0da57e045a3ffc8450ffd0c2646583091e292c2e57f925684271dd4720821321ad2c1e297832483c321e40f04b0393de12ea57fc881022e09f40244af790e22bac08b4af3904a27e2284c87f1f4601542848d1a95df1ddc3fb4aeb84e253f256ec3e718a514fe29f937c957b047410e4aa784de5322551c111189a545c03f4a9f90ea3adc08b437d86fa1e7a54ece1d16f529765cf8ed117412946aae8c88945716dc3cb937c8cb316542944005800a0a26415865911a1001671080051a422942002c9c319a6074c2588837079227d425d882b1f7e29a40028a95152e39c46aa8a671bb6221c42e82230512099a002c8b51166069c17185970cf20bcc002857093871da44158fa11a860c5c4e18d56945320ac5428a67144f350c42e470583161c12504c7751411146e007851a94471de43bd81009417209479989f991024fda4f5c0a507da2d7469941df83be06bc218884c93c7069c2f6451b8a36302a4efc61d0a5e15a4986433d905e0cf24e9c80b1012092a4e1ca5d14c52706135883709611f7630e87dc80eb28c403a49bd801e236a4dbc6131731206e83387d510351f7e43785b50fbd26a629b824a930b10641254399a46613c201dcb8b170654ac5c34015807600541cc4955802a255221cc0150871260600a918692f300547f5495b802a4c92060c03b002a030219fc03b002a0cfa28fc03b002a147a4a2c03b002a387a083c03b002a041a19dc01500760cea2e8c01500761742493c03b002a26f2491c03b002a2b72490c0150076328248fc0150076459a29dc03b002a14ea48ec0150076480a44bc0150076225a48dc0150076344a48bc03b002a277a142c03b002a0a1247fc01514450ce601d801506710ade00a803b056d23f601d93f88267005409948f9802a4d8a47ac03b002a2c32478c03b002a3a6a384c03b002a1c22477c015145111ae00a846a915b00ec00a93d8913300ec00a93ca9127005401d92bc8c03005401d86008bd3005401d85e890fb005401d912090cb00ec00a91c890c3005401d8e3290bf005489b456f807600542b7484780763fb2345c03b002a1a2a30cc03b0c311f8e00a89b68f93005401d91008f8b00ec915473f80761cfa268c01509a11dfe00a91bc8e7700548e046fb802a2a7234dc0151641195601d801520c9190601d9098826f00ec00a81368bdf005401d90308bdb0054513456d807600546b3456b8076270a2b3c03b1fa5158e01d90f88ac300ec47c455d807623c22adc03b11e914de01d88ee897700ec00a8c26896300ec00a89268833005401d8922879300ec00a88fe866700ec00a891c812700ec00a80928657005447e4321802a247a035c01500d50c0600a891a85e70054620424b802a245a10ec015145506de2a0868e82df38945be41478daa010a0a1c16f116502c61e3869b078502b69249482810f557408083a681030c8460c4075807629dc77b892080bb2fc435b8be48083005469c8c5b226d00fe30686ad1cc900f627c83012a3d00ee5818075163e) (ReplayFast.packedGroup 6 0x4cd40518afa875b0ff4a0483a9000e1e5c89a439787fa21dc6269409261612043c78f6c865321fc1b7846f243e3134a0440ed90fe1f3c0768faf0f16487a158ca65152a355c8cf8ec31ec60ba44f142159fb6080410a840710fe1f547d180551f261874380900d15aa14bc298807f08420b3210acf9d042a026211bc8770561085630e820110fe1c041f884ad27d20dd406882370eea0a0419484490882062c23890852691009643f87011fb6009430e801b12a21ddc10a948d2a5e21ec04c85832aba27747ce40259fb6004c028877d072e00943e79392872f1c047ed88af072e557448c439780a21df467e8e2300361f3c59e87988713260c25d4309835e007a163c0ef01ee26a2160c0430c3a21fc6764201840222bc47442b18ef2062c9fa420185621f6400782010132389413642b1a85e1c2c100809904da3f6c71290af003635941608a0884030ac4100826d10fe1c047ed80130c3a2294163942f25523d4c969864525d50b1e385935d105221fc45394cb07ea2e6c1cb8b848563080438088010e162fec4018bf90eee1e6c3cc82b105833f6c3bb8aa52a650ac67ed821590fe085400942018e16080210ac61d0d26352a100c26d040221fc3808bfb0f9e2fdc7ed80130faa18745e88b8516322fe46a584910d2508063808fdb0f9e03b206cc0d9040230cc08893a68403036424288cb1e2a080417b80c4840303642428aa913b6080443b87f9104a2b82100c0d9090a232c78a86f30556276c9b58201274e026c3c187f90ffa4e242f0821500322bf419383a109dd080624288cb0556402c26d8cf701361e0c3fc87fd272e52da06cd25b13b6036423a8201058e036423a82012016276c1d686f31e2a1bc445e82c9056242bc469849b1b523e0c68893891c310ac692d89db20160e2406c8475040222145438a35075a1aac78a82dd05820b2445e8a8514ce10045e78bed0bf620ac431833706120ac412b87d688033b6c20042c195b62f5c5fd8b73180626fc5f882c1210207bc3328e69108226121d6c0d908ea4562100c61d0dbe53140c18f0104021f7206cd25b13b60e2406c82c7110a2a1c51a83ad15b62f5c5fd8b73180626fc5da8bf11a0a345c73490810bde0b7478a836a875b496c4ed838901b20b1c25e840908020dac3558edb075a2fda163cbfd058e303a204cbeb179e2fb45f98b9916d62eb42fd882b1b86212c4688a8519a61c443878a67094e1064a538863131a107206cd25b01b110065e88d7917a50e264ed8389082e2fea1c4c389075b35dc4ed925b1fb6036606c82b08713276c92d8bf7180a2f4c9af8e7b102a1aac9a1836ba016496c3bb8815056245643eb848909b2138c6778531221e54bc126829f0b02045c3298103047e0f02163cbf31af23012160c73917f50ac64ed925b0eee205488387990a6214bc6778b490ab2456417b8f14855b44bc90c42ab8de23c5436f82c715e108764a084b0841b118c94a8f88840b04bc4428bf2830b1b143638984830320c425d412f843a04bc5df88e31fb6237c0ad8b4117ba2fac5f88bf5179e083473a87750f9e06020adc21d025e2efc4718beb02b61f3c106415b843a04bc5df88e317d62fc4106877502b6385c5f78205139d056e10e812f177e238c5f5820d1fb6056c57988d082b708740978bbf11c62fac0ad820d0eea2fc443f81fb0856385c83c8bef0c7a52ea0adc21d025e2efc4718beb10fe2fc415f88ab07fa136c271842b02b6385c5f7415b90fe1ddca5d8c7310f2264a082c87f0faa100412c836b055a01540ad8185189e4c2c1d6955d13621e74183852d020a208a113cfab022d04be0978bf083931dec3ba82c0825f072425e821d055623a4097882b044d072625e821d055623a409781c91ce20ac45f683f7179e15043d8825f11a6126c2fc812885630e2409741c9897a087415588e905622e0c1a2812f17ea299454a88631c8a2a4c6ab859f17de0724113c38917d9072609782b105562fd425e8acb0f4638944698d41013222645ee8403006904be1588b8305562fd45658b6b07b62fc41a2812f17da20ac54088d311a2089c69181c9139229946438e4510c62a4c40682f30e7d089e5b582b1170608740978bcf009a2fc45f6882b0556234c24d8e2501320f6c5fa894d1ca608f412f91750bf22e6444f9415072e4b3c5f7412f85562fc40978bdd17ea1f3c1588b8316d621fc5e78a37152e3dcc02683db129644b45098acb044e200445a846304963cf484d853d15021062113c2ab17e204bc5ee8bf50f9e0ac45c18b6b10fe2f3c51b8a971ee61dd45658d650f36147411e894d12fa07246578a65082a433c29a85f1202620944698a93113104be3e7877508122fc415882ab17ea12f426e879b044e08f409784990a26200c5f744dd9002126620486671d761f3c1588b8317e20aac5fa83eb173230b454d89091442026457f877527d1102615584bd11d20872191caa11a6900d63bb80350a250ac625e84091732126402a82ad84b21f5420082ad05620c8c9128df8893321fc2048b9906d60aac25e821d0cda23a2204c40917ba0aac5fa887f09ba12643368f3d17d62d047ed8db3151e331c53b894289bb10245ee8bcf0faa0aac5fa84bd10fe2b2c5b580551b4a0f441fa8bf11e7a23d4384835f10d2026470590d7259a2fb412f882b0a82415452088d28813)) (q (ReplayFast.packedGroup 6 0x128c47c41fb825e18a4457840f228a21220b7c629006221fc02180130f9e1dd404c83b318fa4ca48a781fb04fa41e4499851d0a1a404c412816f26ca0d847128c1516c90ece3148013006221fc1d98099075a010c0078e250a29136e5d0807716e63bf45e3402f805e00ac31b449d964a149a11ac6c11d2a39d20e5caf31c4904ee4e688d511a229dc34186850396172c49340318062009409d8235093a1b0443f81db11a20a743bb8825225e136c45b91f51b66112c04c90fd1b520dd46a58c7307e2362416480dd0a22314226dc62900862a5454c8f0f146a396c73a882b17a508d611a849d8936353401842358f9e18a4457887f046a23a46fb4235804a08d43be84da846b18a409d8025046a0fc424e827d10fe22ac3388f9d01320dd49588b35269a15246f8449d8bf230fa11ac87f115e0fd471882770fa6537c474849d1b420f0443b8dbb046a049c0a98275003112763e9827710fe126c5ae8dbb0efa26f209dc62902760fac1b68025093a2354468849b104a349c8ba8b3504fa4d342a49012893b0faca7f413b87d6009401886290d8221fc021812f093a4e6426e849b17ae2b6c6018077076e2e2c9a89175189606dc392804d0f92097c09d823d1b4513769cc88d1093620ac6938bd30236268c73a449d87d600943ea849d2a750eb602187750759065e05f819702ed066617886850332200434185990aca23544688a77039620943ed85cb15de404226dc00f11a112763bb81da861b2b648ba4031861a18a43bb802517f600c46bb812f17ee0eb6009801b15cd0c36012906c85430ff4a7f40318d6e183456780252a562ad45fb92191a8a29dc41290130a6a542c0188a0f0976285458d40e788b617ba041c00701ce0c3404140e396b216bc15040838132128424e83ad097a237436c8083016e38a4a298f07186606bc0da80e314c23ba43be87210e461a643d240e38d4e162c071449d91ba3a1c007849c8933003c05b9503025d1206a958be0861b4e1c00340e7800e4e1c0038a8d0aa22eec46e812f01ce3a1c5e28e7d061a532c2d8909481cf04bca3e8481001e2f1407388dd2aad039e04c8b9328fa2d945dd887f0896039c5de94fb0faa212c5be40e781322e4c1b08abf11ba183424c899519d2422c3b4876f0ee22f0c42c83cd01ce1c5429e855d026e236a24ccaf51b262df2240c8dd120e3c1c2708c22881321fc41287b3001d0ebe1798279842e08a653b84ba840707f41998960828f17f403589fe800f09e40a387cf229e051c13c82030cce3aec0038c110eea1f3c5e58bdb10fe2ddc1148b8f146e272457f8c6b174a07ec51083af177218ec1b8cd4b058304bc15fc00f243108a60a382790c86080e0a387750f9e21fc10182290026546446b800f11a508a684f8203800e30445ed8be9028e1dd43e78279179621fc24d9445215218ec8a78b8f025e08a45bb8a371426029c8d4414784f2051c15f83710cce37a49e282c10405101e02183ad9a8a04ba15fc0071f7a051e13c814704520afa0a3c87f008640940a3861d0a5e1fd42108704857f0dd4603887f1d9230346a582bf06e3010c10142bf8c3a080a13cc87f26c20dc413c861d057e301c1d683751a96296a1d6c00726c23b045e542bf84f2001c9b08bcb0eea18ec7604279800e101c9d5812f000e0afc5ed8bff075a0e2c13c8c10875b04bc0038bcb17fe38745dc8371180e37d46068777062a144a1b8c007057e2ddc203936117fe2f2c43f8be90ce231ac1b842bf800e101c151c8e91ff5001e0038c0728da0a8c32b8be88547001c8648bdb180e21fc1d98b8f11c60a8c15f82292696284c63688db0f62126c12f83f1204245d41e08b77174a013407a83d502363eca1c5ca31120a3dac053d5692431001e3ba87cf057e04bc1f8838b11c6001c4f98d86800f2ffc60887cf10fe22ac5ed812f0c262ad44bf8b8f000e04b43358be916820eb45188a331e1e24145338633014e4a1c7b08401817a23e2003cbff0f9e21fc45587750ce2100457f80070cf61dd43e7887f1aca194c85181110d85001e3ba87cf10fe19143238d65000e19fc36142bf857e18741278bff080e1024603877508024fa446b44018802304220bc3f1049e21fc7c9908518c5102615f824f28d9101e3e79356849f21fca94824e857f010c3e794e900861f3c15f8ba52a6a3ba46088bff0eea004c46b84019c2e303215fc04310fe004c04c87750f9e28b415f8b010ce20d4c6c3827711ae4bc48b7921d283a3e1a1d6cbff1682548c73a4397a91a27b21b8cba522722d040098ff701310ca6a00803685cf08ac14042019826302c6078c050ed2209c52640ed8ef2143c3cc405186e23a02012c8af0e0221fc100802501da3f6c02880130f9e1dd490e82e7224e0ff468383b911560ca433883ad1aca353c1ae85b90d4a2d441cb8b510c462bea1d6c0510f9e21fc1fe88ab0ce20eb42bb85b529c10eb61dc8ee90d410e5e069808709ce3f92194c87f00a21f3c90e8775002604c46738c9906ba557429686ff1cb90b9e0768fdb002621fc02887cf004a22bc90e82010e020fc4173827718aa0d4ca3842e781da3f6c0098a2d0131085643f8d1b1f3903b610a82010e023f6c8d880ed06520e5c1d6955d0a5e26b47a382e711850eb61cb832907fa21fc07688ab183652bc8c083ad0c8e192417386a50172) (q (ReplayFast.packedGroup 6 0x218c42e82ef0b3e0bca05fc139025e2fcc1e98bad06c2113453f8d5f071e2a2448489ab097a04a438f84cd099e4ee40ce87c5017e464227ec56112c104e64858bac809f013c5b5821f14fe04e45e7421f825e22245f9404f825e2fcc096888917ba1b2c364812f17e62b2c53f8a7d19ba33a47c484fd05de18d4027838701de24fc10f90cb123e141c2a991a889fb1b2c3648a7d19d229fc6af86290c5e0e3c1b183651f120bbc027824b127e14dc27e90d50aa7462c0e881228aa329f46748a8514ce45042138f131ae514564448a7d198e2bb44c2437b86f6527a287c7fd0ff24e242f08ac489cf045c58644e3950e28d407d8f5f124d13866aa80fb00e90ece5838c66870728dc4e4436998b2193c3268103021a14c43bd924e863b28c454a8ef70e6a22cc45b85630b3e217a123c36d24d104c62988d3c81b7324ca21404f809e1aec35b8ac705e5013e5658bdd0d920bca014c12f17e600a45c18bdd0d961b2456588af100222c4401880f048e013c4ba82f301b61ddc4b7888714fe2a2466e8909063a04c45cc82590f3e1474a0080e51e7a18d2098c887151224245428c6d14fe357c1c68b4506c60da413387ac809f091c5ee86cb15961b2440782f3121e20040978bf300522e0c3e881311732221c53f8a851abe279c60e8895072a14d45e7804f0c5e157a123cbdd0d962b2c364880f060225a40978bf30052091c21c824306c6456c3168c20863b21544a2829b899a071426a421f97ba1b2c3648d0d1596286421c88b482fb04bc5f98bdd01ea337431a8d5f0c661b2c3648acb02fa087c18e417d825e2fcc5ee80f519ba2b2c31a817d043f14845e7417d81ea337431986cb0d9234341ec8d5f234e0c044eb896905e6257c125817d071e24ac10f853682fb370c5438d5901ea337431986cb0d9205f431a84610706286411085270536090a18ec3d901ea39dca59839506c614dc233824a82732f7407a812f17e60f646af8cdd00ba18cc31a85210d9605f47f88acb027221a41108a11071e119c17983011b86257c4b48a870486356414dcd8304a3475c6ad413997ba1b2c66e817d1abe34340978bf307b22b2c50c821f07060d9429b88ff116901765f88d5f17ba03d40978bf307b221ac1c8823d2a72119c7b886110c1e219c6868cdd159622147b98a85150e017448f82f3060231b46ac851d0c562e0c2ad88b3043620043d087d117da1ebc3d6855304a2251202ecd5f025e2fcc1ec8bdd01ea2b2c31a863910d6183c30895390d921b2c50883911162119c48f805d17ba1b243658acb05e6263c5c188af0dc22a14533816b175a107442e882b230a036a014c3dd0272221c1a28a851512299c691890900520ecc26d829b099a376426988b105e63914501895f13fa17142fe801706390a6e1ee8345110e2a2448484db150a299c1d98d23005204e414d8a93197a391417988b112be13540e281fd09c227f439f85c306360d1c2fe44e187ba0d144438a891212136c14d88d089b7119496f429b87ba221c5428a6707660d146918029094a0a6a1d9c80d18dd00a6014802d05310a6e18f83dd110e29fc686883108320a6c125431d87ba221c5428d2314fe34341a281fd07660c741a343b390a6171445a841908c6092a1a3c3e121890d0e10883e908de12b417a40cd94fe03344308b98861b288c9854199803a020a0cbc3470126264207dca87146a29ba005c279126e36cc54c8a35152a2664230819700160d8c1c78e7901f5065e6d98a8f139a23542528a7708c209e425880630c321a140bbc1970bea0d940bb415b94ee249a01ac2d118e61d3c578401d8332199c6f4819906fe22bc5168099012e056c01a801c812f199c43f86d5204a18744ef8c59012e062a0ccc03100862f840cc803117ba54ac02e4269842e199420c419980622ef46d98a95120a00c40218bdd17c2378c5e640e99f02323201dc343209900c631480310eea010c0978777003b007490c4031807600c4314887f03320ff44718859008604bc0748a95120a24c46a2811b09363572074c629007606641fe803111c62164021812f23fe112c314803b006206641fe88e310b2010c097871501d23c3c34691fc83f70db402d889b04fa45d20ccc8af007618a408280310332553403b8043025e138438a890b013235140ed8c9109360a741864199807618a40fd8199025d07ee1f5952d06da226a0ccc03b07d60db443f81990e2a283c46a81e3948224c20ccc03b19ba3434357416f840e049c0b440e98d6e183450e8a95033222ca01dc16f025e03a43e7803b055906dea958b9c807700c407487cf0faa05bc09786b726ce026401d83b7036e19b487f84e103c62a545478f0f042e1834319913b01ee13720dbd52b16dd00ee09786b70c1a21fc09680f500760f540fd83f11b12046c134863281d300c4a74914f02de04bc35b80e909b606dc1d9851509c354ac5e141b78d6e136c5c9952b0e2a2e744858775122a0dd404c40e982de04bc35b860d1e6207ec55b8b9516f22e4c5b0804d0e2a426c476890b036e03a426e8a01151e390c459851d0a4220046b28799173a1d9c89f865889bb1c544e68cc704f21a140318176836f1c540db868f014e2e720fdc12f0d6e18340fd83b316ca1c546e3813b14010ece35b860d03c62a547878905042e371435b860d16ce351429e89312276) (ReplayFast.packedGroup 6 0x23840e0802702ea53cc215417591c2016441281751dea121c1aa8dd109e905d60ba88e117e204bc5f98059104a1d842f58889150a299c1f6886311a60cdc6de417591c2070402c8027173204bc5f983d707b22e0c5b59253046623343b0860302ea2d74428827725e107060978bf3110a20040668bf50382083c68f41c1900203345fa88e117e201644128a8514ce07043b085eb10b507064708bf10dde3bd461994811c222fba066cbf100b220940138b99055e04bc5f98c25110e29fc5428d0d14ce469c45a84690925016602c8bf0813b4bb43b48545083e3b240e9892680b301645468bf480b302740138b991596135c0958a7f019a34346af8bad1f5603b48d3805881db0abc0c98469116e22d455c81a510022f741ca8117076608f43bb8d4b0f3e4c7c891405989ae02740138acb025629fc5428a7d019a34345338ce9175a3eac25a88010eee1fdc3fc82cf0382011c45b844b009e110c19280ed0b0e307c00c879f04120ad415382a509dd013e16782c900b200642be89290755011e565880d049624f46af82af004e2e6439788b10bda18a4305817d009e0e344f883630a6e048c02341c1859e0b240e080190afa24a41d58f48896b343445a88b3092620ac5f6877d096a1b245ee8117285912d62258d5f025e2fcc0138b990e5e2b2c4f1824b0c520dd48c28441170602045558b6b1b4a05f47268640892704bc5f982af1596234446984b5144e124a26bc12f17e60abc0138b9915962fbc401812b19d629fc5428d0d149e299c8d38f631d863e84710846907f20c5c24984b58b3a216a249c2f30e7e35ca1fcc7e90fd61dbc2cb85c9092615c2187c5b31c9d0a3e02e817c82570abc10f409d825e2fcc0138b99013a0f3428383d707b22fd45c18b6b11c212cc5ae821117e208cc09585eb0c0633bc46684f910020cdc6a8423391c21ba43778ef50dda121c7da412b842208cc3b0411f82d633c204ec11f17e2087c5fa80271596033404e411f97e204ac24d828f11c2047a147c8e1093633bc26b86ed051d04ae24d812b16b90ac62578fd4825723843018bf119de047e7d0890717dd027e5d680cd111102762568bac804f009c5f84047926a2f3a013c2b117da22040138bad095a1662013c02705622fb418788d50e3e009c0978bf305622fb418782af110e234c67588251a8e103c1b68a7f1a1a2b2c0998bdd023e4b5404e83f925a2027c02384b50afa04ac03e8ecd0ff50c3e0978bf3055e2b2c24d84a925aa0c3c4438bdd14fe343455a81328563009c0978bf3055e1cbc565888719a620ac53f8d5511a234340e9836d0b622eb438e813317ba047c5938bcf05622fba2d8c02708de3aac15e8343061e09fe9d88dee804f2fd44708485018a096c12c827f041e0f94013427f80fe3bd413f45999a06367c00f8c30875320e49438132861f0f941b682af025e2fcc7e8811f061e2dac3db936b04a614fc22581170b850c3e1f2836d1fa214fc0978bf3055e047c5f58b83179e01342cc823d194a16c44448a851a463f3c187812d1596164412981170752170e6e486ab0a62228a1d4c33706fe12f422582e9075211ac17985bd05c212ea2d8c889150e35640cf8d3e8b3301340978bf3055e22245438d59150a279c53f8d0d07ca0db41d28d010896039445a88b71ab60514400811b0e661cc4867851d11aa126c572879e87530f941b68b5d09de49040eb80a115f60f0444082e6823f0f941b68fd117060ea482d82bd074a039429f823d16d61cbc25e82af025e2fcc5658591023e2f3c0268e59150a2a1c6918d591f9e05040cf814505d2070c0ff832b12c10ea61f28b8308964aac2cc8b6b075203942c8811e8a5706842f6411f8e5e18a425e82af025e2fcc5e78e59009a2a1c6ac81450282047c6e481a10d9e31140ff43a996d61644397862907ca0abc0978bf31596340411e8bcf1cb2013453f8a85150e34346918d591f9e22d46e482eb15d217b2157c12f17e60f3428382af07522f742bb8bbf0a562e0c1f08b6b0b33084433480571d4914ae28383cd025e2fcc4428a7f1a1a0db4295888d116914ae5f88507055e0ea45ee8577177e200c5938bee89cf045c29584e68aef04bc5f983dd07be2e0c5b5836d008d0ea63148f3d07522eb4565820514fe29f46868ce910724a1c5f88133a22a106409945698f3e158628e916c875318a41578507079a04bc5f9836f0ac2096475583a9177e03941ef8b6b061a3cf45e7953b0fa245b45f88bed0a3a377c62b8bee8ac304bc5f98b8307c20f745b58343177d0abe0978bf30ac22e0c1ee8bbf07c22dac5f58507079a0abc22592ab0ad22f74102810f0a6229fc95f8d0d022e2b422b4c6c1288d0abe283812f17e615845c1836d07c22dac5f583cd115e0e9c68480e517ba0abc65182048ac3141c12c812f17e615844578b410dfa2a0a2b1c12f288e2fca2b0cbcf0a0e04bc5f58bf306da2fc44428a8514ce15845b583df177e2b743e88b2717da3c0c5f745618156141e5cc812f17e60f5c5c183d3177e0f34283816b175a12b47d48bed17e22f3c2a08553910a2a146368ab5105635dc46980030f621c7c3b6831b165908ce38088d111aa209424d8bf119d620ac1198bec8a0f29fc102433182d634b2184c375065a0cc4310844106120f2a226c40f017f02fc0978d3b17e5067603281fc8273)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa45fa816300c23bd423e848b008d058e014955717e90186013802917ea47640944029806a04bc5f98027177e2fc44448a7f1a1a18a4565806108961194231845108c213045d68b9902c600a436481c1106222620e0ca8514ce21745f8416386de00d40978bf317e2222453f8d0d19ba126c6798ec31c6a2fbc0728c731cda110402788b30a3a04bc5f98bf1111229f46748a851a46299c5658801101a0bcc180877713ae1e643cf87f728ca08f44128b830522218c14c831b0e7e155c4ce4061825e2fcc4448a7f1a1a22dc5f88035004e2efc31480291169012e4918463203900d65ee804b0069017680a85310f3e094c1d18b168097009c5df812f17e60f4c02e4035843e2a1469181c111021e8c0138bbf17e2058c1a28bcf17ba1cbc54489091502071c24d812906ea00d44128ceb1f56045c6a54035804e1cbc5df8bcf17e2058c1a281c10f46348c54489091502071c2528a6717ba012c65e8e450bd617c440084b1106e41bc0268b6b0cd202fc5cc803517ea0184465875d089609ea0e3cf2311aa351c26981c7083212c44ae883725f107065f88bed1056087c54288d118da234c5f88bed1056058c0978bf3179e098c0138bbf09460a0c3eb8bdd1596299c4f38cbd1c8a17dc39f880113aa000c2a0890d111e1d9c43388690aba14a453f879b1cbe02f420a8d5f047a2dac1c880bf1731058e5e7812f17e62fc45ee8027177e2e0c0b18b9915ba1f445f6888f19a62a1425184a501db31b40764163970604bc5f98bf1004e2efc5ee844d110e2eb45428c6d02ea2fb466984a502c505d63ba942d0fa22bfa0b1c027177e2a045e780ed90562ad42a0800301af1ec43b68b2c806b04bc5f98bf1179e221c5428c6d14fe357c6868027177e11345d683751aaa0dfc5ee872f159622bc23091a71ec621f46d98c2d17de126c400880d006a17b408b80ed034a49a4412915b17da21a400140cd88322ab430040bf8cd20fa435940a1855e04bc5f98acb0c163a8428a409f859e1ddc623405d8aee2e62025c12f17e6012c5f6870117e220ac7418bce809701745fa812f17e6009c5df8bf10b8e358438080a1013e21d443888790096033405f8bdc819b21c443a81170c3e09c43e68c490a9502fe8aa808b0a6a046c84e87c2809721e44388875004e2efc2e380a1025e2fcc6b0870117060d144438a851a46242c7108bad17de3eac11881170e8a1d2c5ee9155011614d408d87cd04be394c14883c5009608f405f840d02c6556406b40bf87d233ec9d89200813f027c5f840a1825e2fcc1ee83d317064b545cc409f804e2efc380890b1c422eb481d8bee80bb04bc5f98885055e04bc5f98027177e2fc42e38d610e022b2c53f8d0d1216388446a88d1156a2eb45f7882b06ea3eac5f688810efa21ec08b8bdd15da4a3444c4059804e2efc0978bf3079a0abc1ee83d317ea2e0c5cc847b19f1011e05f8b98804f01646b08bf100b2009c0e0817517ea0334401880d17de027c15a80a100ba011c14782af17e204bc5f98059104a334c4688dc9025e2fcc0138b99055e221c5428c6d03a601644128acb0fc60c6c8d087b0851f2fb4422817d87de0dd459a4047838205d45fa80cd01420174108802717e2200c5f78777013e2034407872f15961aac02386290cd217b43ae8c590326033c03e85a723a210d408b40cfa4fe1562023c17517ea033402c8bf1104a203c5ee86cb040a29fc53e8ce911a623440e9804680bb04bc5f98027173201645f882af10062fbc3bb809f056a2034407872f15962dac02e828f089648cc2b180cf17ba370c2918a7f10d605f2067c6290a6217b43cf823d193e30d202ecb6b0eee01640138b990d561d34153805d18e63bfc08b82c9283611142f092271ae102860138b9900b22fc40ba8bf5019a200c5f78777013e0ad4406880f03820a9435580cf16d60a9c02e8eff0dd61b9c164941b088a15642f09227031e53dc86980a104124b1468e405d96d60abc0978bf315962f746d28dc31cca29fc307805d19ba343431c8ab909390a9e355812f17e6009c5cc844b116e439c54a40cf854a1aac0978bf3004e01645f8817517ea0abc066880317de027c15a81c1042236b43bb84f509e60c9c20280cf258a506c2f0922721a50a96013805917e205d45fa80cd10062fbc04f82b503820a9414782110ec213d427985db080a181403e80ce851f04bc5f98027173201645f882af10062fbc04f82b5101a203c5658b6b054e2f746d28dc314fe33746868d5f02fa0a3c55c860f2a7201ac45889d90a4e18e2153c12f17e6009c5cc8c9f054d0ad624d82b119a621145f642a78eee31cc08b82a7056a14bc2ac832505920ed215ac79f0ca608f4072910907220d7c22142a7822e01ec29886532532442406a8442854b009c02c882502ea2fd45f880cd10062fbc3bb809f03822e649198473054a29fc5428a6711a6126c5e782a70bd6176c2d385af10c610d43fe947b066e10dc00c82090ebe13dc0f48155047e2dac58b828e854f05d45fa802717e203344018bef0eee027c91982a514fe2f3c5cc844b1a1a22dc406880f055e07043978acb0ec208445b5828f0c5214c42f6879f047a3952152c17502562fd204fc2af17e204bc5f98acb013d05d60e088e1118a04bc5f98027173205d41088b6b07b21aac3748bdd1b4a08ce79e8e6482eb) (ReplayFast.packedGroup 6 0x1c0188a0d03ba001c018812f020b04145cb41dd9b26001c0188a0d11d104be3ea83f5229e007402a90d6825700ac0168394825322bc050c0832779018604c8bb680b31ff43fc85e1077500de1b683c7253a00da014c653087614c43cb939a803f02845f7801f17d6384c3bb8059175a04ac5cc806117ea04a40148bf1105650b45f640698f0a4a82030c01f1fb641840958b9900c229f46748059175a007c034849b06ea3f6c468882513f21dd4a1686090052189c32e865f064614d408d8c9b19d637b488793cf0fed01860978bf300c234ec5df412b80c22efc00f8beb02562dac0fc812f17e60f7c565928f03ba128c1198bf5111229fc5438a891aaa343451a89091ad209c6106841904e23bdc343824a846701645d68061003e04bc475809483bb007c5f58061177e4a3c0958b6b00b223544698d4703ba08cc5fa41dd80c22efc00f8beb03f204bc5f983df1596222491681dd150e2a242318a351212134c189827191264a4c7ad423380c22efc00f8beb03f204bc5f983df06fe22bc4448a871512356451a890909a6133c18985d105d226344d989fb08da019c0d181a70e7a215c1a485fe825701645d6836f025e2fcc0308bbf07d204ac5c183dd191e08cc5fa8271005234240878531089632e43294271825e2fcc1198bf500c22efc00f8beb097e2f72119c3e900b22eb46478061177e04bc5f9812b17060f741b7847b103e04c41d392a517ba03943558232825709641f48059175a09c454a8d5502562fd423d8a8284e301645d6836f1b6a0e9402c8bad003e112c23d8e6717e9098e1b68ff30f8e51a2031c4a10f8a132c03182f305be421a12ec3e906da3fcc3e3954680b3018402c8bbe8463114491688d4845321d432585310849087e3bd877510de288c9a683e9065100a60148116840b1de475341c785de29fc6af8a45163d07061b2855a825322bc0978bf3003e01845df8b411b9501865f8801f1fb601845fa812f003e2fcc157888917d62a1c51a8129002e27a45e74129825e007c0308bf517e60abc4448a7702522e6453f8d0d234e2fac7bc8a87146a2b2c0e0856705e61b1439a41c1803e2fac582822880c307040978bf302522e6410283d7170601845f69185025e2fcc0e38ddc840b04bc5f9806117da222453e81c117e238845f7877d038e11d425683750e261104639804f1d0a2fc40e08e21102a2fba0e3cbf11c422fbc674806117da04a400f8beb085623446a68277104a126c9098eb922dd070600f8fda82cb0c6c493416394ee138a094c0a117de2fc400f8beb1fb6081453e8ce91aee2fb412388810c12197c08d8daa82170f941b683c2805300a40508bee819f046c54540a1803e2fac70b8bf0805300a424d8069803e407a030cbf11056007c5704059803e325c5f54029803e2fac0148bad1c2a3eaa014c02900b22fd411c80610556094c9cd8531221d018602c8bf5005208e4155840f173211341b58bbe80b304bc5f982af19e200a45f6801f17d62b2c68682e11a2e48a420c873b17e100a600f90070f0a008c4408377151609f408d83c3079a01845fa8059175a3eac168802880c304bc5f9801f24ae18248d8806880b30f340978bf3003e2fac4448a7f151205ac4848b9925aa0f941f48b83177e1b4c5b5404787a6221c544890914fe357c032845f148a03dc70d886b06c60d948b68e650a42068429b84d512ca0d141214035905621a41b18365150214ec3d54029a6364b6a013c2590eea32643e8879b0b6e499a00fc047173200a45fa80270b223fcc00f812f17e600d45f88fa117de45643558ef500b230da013c02917ea011c5cc812f17e600d43058027177e01841e683dd07be2e0c5b5940104b20c34072810b1a3e15a2030c047173200a45fa801f025e2fcc01a8027177e2fc4565888914fe2a2466e890919623e8468a8bef213623c4266844b22b21aac77a8cf300b3147497b404780522fd400f812f17e600d43058027177e2fc456583d3111229fc53e8a8919ba33a44848d1500b2011c376881f1196112c6588d53099a23c438f81c30cbd01662c88047804e2efc5f8844d175a00a45fa91e306ea007c7d08bef22b220543bb86ef1dea033c16486f90b0e0eea014cbf1003e0abc0138bbf025e2fcc01a8889151224246ec8a7f1a1a426c54080a0803f00a4097802711ce00d40978bf3004e00a4023888914fe337424d862902520dd402c8b9900c21aac3778ef50ea61d3471a8eb301ca369400f816480c30164013802902522efc25284a3008e018445f847d23c616444578035025e2fcc5f8860b0c521cbc0e088810eea5544a1681630fa201c428e8ab51da6522425d8a1b0da107060978bf317e222245428c6d17da20ac0e08283179e23cc3eb891117dd07060978bf317e222245e780ed81da2a120b1c77511021e6c12e8277009101860138bbf094a00d40978bf317e2011c4448a8514ce29fc66e8a7d119620048ac8d1f19d6064c41c88fc80b3009c0948bbf094a00d40978bf317e2011c4448a8514ce29fc66e849b08f60164465880100c22fb496a8b831c8a20546754061900200d40978bf3004e2efc5f88889150a299c53f8cdd0c1620ac2a888fd0326347a02cc6ab1dea38d40728952808f04bc5f98027008e2efa014c12f17e6009c5df8029008f0f4c5cc836d00b204a2014c027177e)) (q (ReplayFast.packedGroup 6 0x7de050801f00e6003c005809917be2e6c5fb925b0c26001c012816b141e36fa050c00f0062001c46f80830016085404c4073801e01cc5e68031000e020ca088bd7003e4014229800b013202840398bcd0062020c003800f03bb24947ce40a1801e01cc5e68031000e21fc74c901b001e01cc5e68031000e020c5eb9411003e40146bb4073801e01cc32b8bd080e7003c1f8870b00e6237c82280a11d922f4a050c00f11be2162039c0730142075e00784110fa6015420b89f913e6007a050c0730142002c04c8a2d172a041646c80af822e3b92050c00f0016026443f8ffd02ce163a039cbd7006723ec5e9400f83ae00cc0058099001e010c7ed9370801f02bc0eb800f0e1604145de400f83ae00cc0188007001e02843e980730f1a09dc3e983f710fe1dd42118dbb02a6049c539400f83ae00cc338878d001d075e00580990142075c057870b26e1075e208805507ea21fc3e98212814300cc007c0a10016003c057870b081505be482831c81d31ab44cf40b787d62162007c0af0066002c04c800f016e007c0748007168200c45de8be51a4a2a6451a899f179904160058ec081d30db40749269016e0b02074c00f016e007c15f8c55103902de00780af0e16002c43f83eb020a0db40b780b71d3e03a43be94d12a3207ec02b889d29de4a6a0b7c00b0132001c01890c2820b0fac08287a901d1041600783eb006621fc4748fee81d3091c05b400f801e1df4005816710fe0db446c81b0801f003c70980af81d20fac01980af014103a6019800b01322f04250939900662fec42c87cf0066002c04c8bc1094202bc47487c1114102be057800b013200cca0c8bc0815f00cc0058099178212845fd88a110fe1704057812d00aa1f4c1fa90d6815f00cc5e0800b013221fc5b6816f076e02bc08287d3289a12846a28e251216228400f882508121c043be8b0101d241220ccc9c71e46134c6a38217040502be005809900662f04250816f020a02bc40e8498820b00cc0058099076e2fdc8528bc0815f05bc0198b6d015e04120b7c03316da001c0188bdf033205bc050419980662db4003803118862f7a0b7c0331335041601980a1801630fa019c083006222bc0eb80a1020a0284041803103ae2ef40cc803307362da2019c0830016026401989c50fa61144250812d07a2133419b80551c8102860058099010600c40eb8bbd170202845cb8033138a28845f240a183ae020c0188b81177a002c04c81dd079a0f6c5b4866d17ca389c02b8be302de444c041803103ae002c04c8bbd09421df40fd80a083bb020c01881d71702002c04c8bbd08a2128443f81dd16d207dc5f28345179a13343e7838283ef075c0418031177a002c04c84a1080d07761b680830062002c04c8be51c4e2f8caa6891917c254ac00f41d7892e199c005809910fe07dc51681d72356389c5cf877703ba187485086d512a2316443d822f01a9077600581dd0131075e005809903ee1284333887f18d654a40eb41f7978e08cc0fb801e8467199c00580992a5228b4a788b9283ef199c005809910fe35fca95909518d507768a2801e83af351400f406f80de001a0a8c22d280d05361c482ba8277283c76a41298e6a1cdc2fd93de803b366400e900281433e3446a4097904a337a00ec5e70bb61d72009c5b905f5002e43f83750016004c30e8d4b00260dd4005887f0c3a21ec04b877512021de43bd818b04e63ee411b4013803a002c43f83750026264c3ba81171a960282009c01d000e020c005837510fe008c3bd8c71236204a40ed82d10bae004c795412f97f22fdc3b494aa82531f3c58541158f0a0dea053cc9103b501be01281da803b00741f8806f10fe0344160800b06ea21fc248877713260b4428740379a1a3d3200ec06f115e002c00e84910eee00dc289401d803a4ef4037c00b06ea21fc3e78aff06e1007600f801d0016199c3c6887f0f9e53c457f94bb057d00760058657003e0074156800b0cce37a443f801f07d631ac3c382bf006f002c1ba887f09222c844c9850f0415004e09788508017004c2078115000e00c409d80a7006e002c5cb4037814e075c43f801302a204a403783eb029a00dc70082848017001c0188be1097a3e34563801f003a2d040058bde814f075c08a80070276004c0188f8d1e7a01bc00f800700622f943e78b69170221fc5e68a371426029c32e41d7822a04ec25e81d70f9e453c15141d7822a004c00f800700620c145f0413b90fe004c0a88129022a001c018806f177a0fc40688d8902764d343c181d7053a2b620ebc87f002605440948115000e00c45de83f11b1204ec9a683750f0621ec28b8ea925b6404a09dc87f022a001c0188bbd07e2362406884ad002605440948f8d1e7a007c0378375081e02e46f786210892112c140926901ba020470081d709ee238c5a0813b151e22da0a8c013022a05420d4cbe31da22f920a8c00700623e348354115822a22bc041800f00262b82097c4b7061104a63139188822b22bc041811500de004c1ba887f2aa2206c4888d4b0eee205444f87cf15b20f1c06e85190a223d42037c12f115e020c0d481dd002604a461e8de9113a01bc43f8e0b07ea0dd433881f7115e0dd40a992cd04de0c540a841f787ea21fc53883c483bb004c00f8d292151002e23088d11d2e20fc0fb800b098e2352097c87f1c16) (ReplayFast.packedGroup 6 0x1b6c00f43898db2007a1c1c6d7003d0dee36a801e86f3162400f43778af6007a1b8c58b003d0dae2c1801e85c73ba400f42558c3a007a0c2c803104e17ec42d8a63149e270c46887111a2e299477c8d1914d2095417181851e11023e35b808e856f0d8415b4139825623fa016c02d0271038e92580e286b7008c59442f587de0bd21a9d55b0141039e35b953080bf1164073404780be011a1a4c8810f690cfe3be90ba8053192c01442c787c235d2015c02b058d0006000833e866b20ac74143298f0252e2193c8850275098e1f48262843f557410f417d96ba05f2191c7750b7d0c560168438809321c4024431386ea0eea184c3e515f50c1630f953c85fb1f441a942fb8efa10fa027c2d1009d0b9640c839285bf0de408b420b8ef6082a160c33503e10afe3ba94588577530c03742b5a99e0182157c4ed03e1079e93281cc830f0b940fd405b879a3f745c983d916ca09dc02d812725e2079c26184b902122f1c24d8fa11a8a2f141df801e80b70f347ee8159172609dc440805b178a2bcc5e38ed111a6234400f849b0e023c9c7d483c110ee21e40848f870fa2132202dc3cd07b22d9413b8881110a29fc53e8ce900b62e9c1ba8fa91662130c3dc93111e3244342a48c7f2699016e13b840f02d62f2c02d8f270782042408d92db1262484c00f85350db2455c71141599fba0f340ac83d307b22f045b2818717862f1c4428a7d19d209b413b8e17178a0abc08d812725b6198c29a9212855f09dc66483c08557221473d8d6f14fe2a1c36386c51a1a28d48d38a77002e15b20c3c2ab02b20f4c5dd888514fa33a45428c6d238a20fc155815907a62eec4428a7d19d22a1463683d90a823c846df88670c2e1efc0c388f8855705641e9826c854f1a9400f42a5978222145438a3514fa33a45428c6d04da3c848e2813513d220bc41681c30ad505665ca815917360f3489382a5173a3f741e6909326422352152cf210236482a0acd1271fba097c13b94c3172a15044428a8514fa31b40ac421d8d52007a064c8850a8229f467491c3019220fc420821c85472e9409d83d31795001e00393448543001c5664201800e080214ec00712a90a660038750851f001c8f44285800e4ed2140c00706b509ee00388a28023001c0084273800e4d0a127c007247102d600380b4846f001c8e74233800e19ba10ac0070819084e00388e683f7001c5c641f7800e2ff20f8c00715bd07760038bc883af001c47541cd800e302a0b7c007181d059e00388e48277001c6094105800e2f62065c0070ce902de00386728143001c5f34099800e2e8a03bc00716e901ce00387d680df001c6024043a51e29dc20c40398c161b0445b8e97152a2a3c0fc81f11e1e241466386330cbe45cc53b88f8806f1a0c34481cd019500c693d8f4d175d009600393ed1815006e3bc85110f3d003e3fc804f0fed002e1e48a5e800f00c400d80070016059c08240078062001c00f861d0071001e012861310fe003c00d80311ac62fdc0398c030bf6010c314840300de02dc5b78b87000e0134358899f146228bc77c8a15006e433c8bf86831006165201cc025180621fc007801b0062358c5fb8e1719da3002012c87f001e006c0188d6300e600e414187a3016e001c01285410132013403b83fd014223ec56d87c913c2157c28e813b189a4e640ed849b09220db41e2879f04a62c8a09dc073013200e4026854110fe003c00d80311ac602dc0038025014223ec56d87c913c2157c28e83fd06fe12f43f292bf022e194c355908502de0e7205bc0310036003c46f84850c962322050c7a310fe003c00d80311ac642bc01288d081330edc43f800f003600c46b1808300ef00c4201801a807300e41db887f001e006c0188d6300ee007c60d808391f62db203bc039077901be3ea8508808721fc007801b0062358c02194111fb5010e43f800f003600c46b18025000d00e6096887f001e006c0188d6306da010c003802510fe003c00d80311ac635dc01c8bfa808721fc007801b0062358c04140398f46003c00d803111f6076c5938b8a8063010c03b8039000e00c4037860717be23ec5f080a1003e0eb48f04039801e006c1fe887f1d32121401c94a8808701bc007887f0036010c01880070ce2196a021c06f0036003c43f8043000e020e17e8e98808701bc039860717ca2da45ef8ac70036002c04c8043003e4a5c7238a31145e200c407880d1df234345f191330eee0c041b68ce713ae4ba45c04043808601bc00782a1003501be00d800f11c602dc041803100860ec200dc00b0036020c0378031093e003a00dc01b001e002c04c81dd00de006c005809910fe001c0188b9717ca181c5ef816b145e009494b93f114ea38848d28b0117c61aac3be89b480df003c03788df0036002c04c81d70b1d02861c580a880df006c821800e8037028403780430c3a002c4a8801b072d01be050806f0086093c007406f8142003ca08806e8143007c0fb87070142174c007813b03ee496caa4801e8277001c0fb801f03f623ec039800b01322e840b5813a83f7007c0fb86b100e6002c04c8b9d180605ac517899e83ef007c03981f7042607ec5ce8b9f136e1c543b489468427007c0fb807317ee1c345fc41f78142003c0fb81fb0cae2e5a0fdc0a1001e07ec32b8be083f7007c0058099010605ac5078de300e5))) (q (q (ReplayFast.packedGroup 6 0x45c38a92191922146a081c02901be0774374810300c212846a28061094205bc71288d50a3620ac380881522b201bc2ce85230759040e0b786e90bfa01bc23e952b0bad037e06f887504aa045c08192190e2a170c412840b102a1fdc8868e2c8207040c06f86e904aa1c543348117004621e443880a71a8a486457f8349093620949838a8b0786447c96185e3029e1d72081c0df04aa0ad412a887910e200a40ba822b102a170206fc6e901be19a41828ac906d219340848103021a1e443ca8789049e4744a1b823a81bf037c11f82b58dd2170c90c881522b21ddc41287f70ff2443417c834b2426102c4678d44847f0ad43bb86e901be365c11f837124ae0de401485a722b2205402a840b0e020eec0d7924f00fe01cc17c82830a1e1fe4a64882510a20f34469830b11124c9ca3381d308fe03b45e3447f81da174a15ac0df005211fca1d8f33056a22245428c6d0ba10ad602d8e25056911fe37480290eea495c29795110ca6178488485db1191037e37480df08fb19a42f840df8bfa1ba401485d70b8220548ac847d23c611fc29891d101be194a2fec7752859175e7f186e90bae456446585db0bf3060c68f423f88460ef43a2864e81bf037c37487590eaa1d14465847f23c64424324823f0c4239ac2be801903d312e40f445f587a6016a2f8c64d06d214c43c892068bcb045c38a8c90860f095418345e184aa06e40d785c70ca5176e12a83bb0b8e4bca2ebc2550dd2478c2d38c751f86465c00f422989422eba014c0291fe61bc411445d389422ed22e8d1df0b971284147441d84aa107432745c9a3661ffa2e3c01f217a0eea20ec2550846107432640298c9600a22e2c90b21ed170e2e185c4805300a446545c5978a3b445e345c38e2a3514485943f1da22ed22e0cf33243116fe1db85588053330c014437daa5601ba114cff308f62c2440f853104520df432945b986d6007a0f0c871022e0784058c26f016116c643c887104de36822d7c1d324dd05d64408175022e08542d4c27d0161169e12a85a72212007c1dd85a925e5169e12a864f0ca61d142d483bc893b163424e85311e2a4dfa2cfc79f047a386a183c8c511920c1c1de83bb18ea54122cec379077916661b587fc8b2f0dc43c187f68b2b0daca4343b18592506c15883b11a21163e35f911b0c7116363ba8ece8b1754fc299458986aa11c4164951a8b0b1ddc10885630562160c23894ec8b070844279857f06d648cc07f807e8aff51ec21a801905c60e4c1de456386f20f6c21a85628af7299c0cb4181906606022b4c77d108a15a22bbc701077915c63fb836b00fd15b600c924705f503fe0c19235037e0b8c07f8371003d13e62fd872f174a059c4428d5114fe0cdc6868f2909f115a61bc87f68acf2034179456389e60b8c2afc3790ab30e341de455388e211cc8e841978e221c3c4678863294e350c0cb45518e0e1ac4270454d86d60ef2224c183003d070e911870b110a17ec09a8d6f150a29f41608a6719d22ad486f81c312f2418c2b543d786fe0f5c0c3408387b22dbc0418b72875b1dd444092571dca108485c820483a335dc521841f12b2074438f8cdd09460d8c1b28de10a420a72117c7750f3e05bc3058ab50a36220410c92371c5a08b4117842101323c1c427886d08920c2ca4c816d075a046c2dd85eb10c62994536890523ee24d4943829c8a771dd444093b30a5a4524084879510f60b8c13e8e2d241e08ea294c51b2431148e3ba8c1d0fa24ecc3cc42d782a2153416b443791021dd413e8c49004604248d9942d078a0e2415388cb086e478c11d86030f4d130e1c484c283a3209c3b485411d963ec452489d10cc2074459c80c7151a23e454081dc8a331aac87783888a27041403b804d225914260c583ba8a0f486412a44f787d2323a24bca95092d13d653b851e89e70e0c1c5807e89db09dc8b744d783120e4c265c44310f20eea264c3892549131e38083ba89870b8c1de44b7910209dc7ca449182de12440e644b5a3b2231c1cb91e2829b0c5c0a6449f8ef214bc3cc449d8eea1f447ba449988be0eea24bc899083d111e1d98446878f3894030422b822e18fc011822b049a08541e3413182620972249c1d71fc512460038e20863b1c1c18e446d9dca01bc0038ec888bf095488480cb0c9d114e00388d0889b15941de4447872e01fa21fc4472002054221dc86511a510e646388c5072e33ba1eac3d500ed10ae71281dc884b35340fb4423877a512400f441da17a39cca3183ba882f242c03043c7816203741e34415839a200c0b7441188c60bca206c6b70c1a343450a8c5e88133924442440786fe0f6415a816b16ed100e440878104fa28e21fec88514fe33746e943f790ba167c43143f58e3e335a02dc05b17862eec2a08b93046e016c5e18bbb0aa62f1a1f8c2cf06250fae305903e86770d0419d434d883a0d3201bc86b006d0496385812485eb12b417a400f80d2003a014cb09005100164018004843f1de410f43db80f21be21e8c6770ded063e33b818e878b19dc31343bf8cee163200fc6a7003d0ef6350801e87771a8c00f418b8316007a166c2cd003d0ede2c2801e876b1b7400f43b38dca007a1d8c697003d060e0c1801e8313062400f43ad8d3e007a1d5c695003d0e7636f801e873715fc00f43978dc6007a1c9c723003d0e36390801e8717) (ReplayFast.packedGroup 6 0x33ca338073050603b2067cba70eee20543e888811afe033c9cd848d15160dac5a882a684572e9c3bb88150052209487e87f70ff227e444093cf145a443c5c98295045a0db433e82d8833b00740aa8035243200a45de80350c1a103c10c8bc7110a29f46748a7f142a20cc943826282ab007440a822b0946128425281550fb21cbc01488af110a29fc5428a7d151228545338d2319d2242413593e717522ad419984b10126258441b8a57052248640a7844b033a1e8c23f828300e506765d887d116f60f741a28e4520de0fdc26a8813009a0672148c777102a209441587f70ff22ec49e7910d11021f3488782f7069509ae25184a1094a00d490c8263806a1ddc40a849b0fb2209441881811f563f244f78ef522b2478c2c881750176246a11fc18300fd08be1c980188457007410cc02911a620543bb88250ff21fdc9e7910f05ee3bd411688d50e0235143bb88150b2e074417182cd077508560a3886283a330cc2b8417f830648d20aac01d005205545da85d3102a1ddc4428a7f1abe389441287f90fee4f3c887823d05ee375477a8ba1273635141b54155805200740bf815503a2486401a41d189360dd47c18ef517ca20947d588150eee027c8ac92a50fee112c8f18ba1279e167c74580710afa443c07a829f00324bc45b9417f803a05ee6a2803482ab0dd41ee83df07a62e2c5b98ba108f6098c37693ae806b1ddc40a85630712053c2bf836b23c5002e0058842803b1cbc014801d006a07345e28bd518122ecc5f1943f110a2a2448488d31502351c5058b8907ba0d1483a84d31e46113c00b9011066614941fe89611bfa07f20a7c389119503ce30687190bde037e35c80f2806b007406f8829053200a400e80df105222145428a6718da55b446885c3233e1c044d2814f174e477c44080351afe08ac60e910d098500d63ba80291052221453e89a510722e9c55f8fa109362a1453392d51dca2df417193f3004609f410580350bde0cb40c98d1f05ad053e414888511a23e840e98a8514ce467c25088071502172c9bc8abb156a08fc25d8b9105e63b940c9948905c6347c28e923681bf00a45e385d317ca05bc46a871511a650ec412877513f2220401a91ab019f0b8c77140359102008c13e8e2d223e14d495980cf1ca1007601a81cd02de3b4401a816f020a00a405081cd0c162ad4414801d0132077406f806f0ed2074447940df871200a401a80a102de04140ee88810bfa037c17188cb00464c241ad843723c6152c0fd853b068a08ba01ac029003a28ec4428a8518da05541c4814f26e6477c2fa8885150a31b46eb82c11e6648245428c6d276e299c53f8d5f03b650ec5408ab50e02126c0d588cb23c616440bf8bd51802011c01a817b01d905fe55a9209150212c425d8807047e0bcc5e98a45121a07020aac88514fa33a453f8d5f19ba29740d48ca70bea055492a860d24321c546a28ed1250e046450590ed063e405c02385d5171212c40e0817b917640420aacce9178e2f5c6a2909b0baa20e490c87150946282c13c901709622e2c0e088bb060d053e3d18029110a2a146918a67003a05ec0bf814f173e2f145ea85f5008e426c5408ab5097612c441b88810bfa037c171802304324c241ad827d086e09ac5c4911f068a20940168290829f0e2451d8029110a05ec71087011f42126c0d588cb23c6164422581d3105200740bf8775150a299c160860b156a053c5ca8bbb0bea201c54084bb05e6522407b851d0b3d053e014888502f62ad41608389147638843808fa1093606ac46591e30b22074c414801d02fe2a14533840f110217f41ba82e300464c241ad827d086e2a2c1e1911f042a213c0aa814f06161d7449385eb047e32f45bc423f9c423e840e98829047d06ae68f88bf0306132a0bfc7a3110a29f46748a851a46299c5f190e5179a2ef45cb8fa124122ad454085f5093612c42fe88370c120b8c10c9309151609ac5c0811b1ca632f42aa866082f70e243ba8a7d19d200a400e8ba1178e2b6c5eb8be50bea426c41c88810bfa0b8c011821901be0d6c13e843711961d2488f844b23c62a2c427853b02360c2c2cf8935097603bc2ae40df8bfa0b8c1ba83891476347c45f818308861d241c691b3054d007600e851b2432037c6e88cfa803b0074799847b2876126c736921901bf17e4264401d910a037c53f8cdd005206a42fe83c5003a3bd428c825b27b900762fe88810eea0dbc23d92a51a3e33840bf817b03561f1ca878517016e007206fc02906de11ec1c484c91042347c0c1843319f610fc028849b074a235446980df0e02209495a8e2d0bba0a9a183ca4505e508fe5408047100e26120aec2e30a11037e0ae80b6805300a40ee823f00c2128406f842480d31ddc40a80691f92045c78a8777102a232c22591e30a62194c072859e84571f44575402984562eec11580df00522e4c11f8ba701122f040ac888914fa33a4183870711a220944fc8ed517850c1e115823f174e0e7406f81d71b2e0c1c38085c483830d8c0e042b5910e29f46748de2847f037c249422b81be075c6cb8fe3045612846a6889084572ebc5d98bb51052337c468839d0e020c1a006c00d0a0a1a2a114c229178105b60b68d8c82eb1e0c2c087f6821b09bc1f9929f10de08ea081c1830b8e194c326810d0195037e06f81dd0206095438a841704aa)) (q (ReplayFast.packedGroup 6 0x31412d825301ca0f94149836d04d6062c0798cdf027a4392079cacf17f22db45028bdf170a2ebc30683e11cb239944688a850d6a299c9f980f31f41062e0048485102a1ddc8ac8eeb037616ac1e84157832e09ac034818b030e22245438d59155e2a144f38a671f3a075c10c815727e22e445d78b6316f62ea44148e21160a476c2fd871103ea0cec4314219801211d4389837506b6060c5508d1f04e655ac15083ab0f1250b4039419784d6062c7ce81d7032e055c4bd8bae832f01a40c58187111229f40eb800908ea0dd41ad82b3032e337c16290e4832f09ac034818b030e222453f8a4f1f3a075c5fc8a0507a60864710867910021faa0c5c25703ae282c141826b00d2002425e805504ea221416f8a8514ce062ca1d8b1d032e17ec7fa8607172a2ea45e983610ed20faa12bc1d704d601a40048a0b097a015413a888519be2a1453e8bf917362f7c5fb8c6d1c423e8430687690cca4e1438d945502c9075e135806903ae007400d81871f3a4fc44448baf16c629fc5428a8719ba299c6ac8b7b172203d455d87770fb222bc1318ba9104a476c2fd8e0f0b1e07d4a538b1e8037007440a800907da0eb440a800908721ddc02a834b22b2111c1d9839729ee095c9e78533003609863fb94872712179c130821c86970024677848709ca16641b5834b2a5e0aa20ebc777102a09ac03481d7030e3e741e541d7902a0eb41358069110a29fc53e8a8719ba33a451a8613243220ac85781d71e750f4e5b68b9b182e2f7a1d6c9f9108a148a034c26b001201a41b680c507ca192c7e88253071314fc06584e6838f0e741d6838880d309ac0e38069075b0e74004845f0e2501a60e3826b00d20eb216fcbf917a2377c5fb41c787a60b7c383806904d6002425e8d4d1c422c140e38a7717aa28b449380171add0f4e16f870700d20ec650588d084eb0fb43ba87d104ea12da16fc06904d605fe502921880d3002440a8777078a39f406c8aa100d216641ce8b2a80d320543bb83c51cfa036455087f9104a337c03440d9902a002488782050a62042467780d924d20b7c8ac40699cfa0f140c3826b173628b490c8baf104a01a204bc3c51cfa2e848d5817f012e01a21bcc77707620de41ed43cb84320f1e38388d1104a098a10cc26b16da2e6c5ef8baf01ea183410c8272835722f40d543c5902a002424e80d8875b0e741c4c0cb08390da65ae8b3486b7002425692dc865b070c5d4404f84d600241ba801d110a1c543098a7d1aee33a4663829117ed00760048475095a1c4c1ba8c731f064b74167804f0039062e00483ed08ea12b43898a47030613bca76807f066e0e5c6ff885c803b06240c1818b05c60064619807f0f061fdc2f3801c81630fb444080b10efa461413b88d111aa209424d87cd250613b48868e050ee50c1e388892685f317ec0cb42c58c1a1ab4162417f873a05fa17bc717124d0b661b8821c85af16741dd8189003105fe004847505ae53140bf82e285af002423a88cb298a11241b883790fe60c9415892dc830f45c40c3429f9a860c6c1a34291897a1c549438d4514ee126c49392831459073e38a8be5243235148aa808b063e173c0e7800a83ff182c5cb4141809a0b1c0a081ff023a13f2135ca8d0011075e35685f30c621c0c704899f21aa075c2a340fb910a1c1c3068a7f14fa2a1c07d8cdd142a15bc51a81d70c621a0c53b866509fe2c0a0c6c18d14fd08663558e6483af1afc2cd41bd872e232a063d08317f1025620182e280533b5c86580c7024500761cb854c801300a4004806f02de0074044c0071aed0026044802902de00740fb81dd012a075c0048a2501321f4408281fb0bf647ec5358a6d146a242410c8a2100c1022604a801d03ae20941484029812a00740eb8029102a002465588c5037a0a444128089053e2f02044c01d03ae02541488825005200240ac8815118a32ac0de808904d60a7e66f81df091e0c0c63d4291902a231465581bd0eee1fe43fb82f918ea01fa135c7d9115e2b3c5ef8bfb17ee42bc0388b9a8113025400e81d700521df40448009144a05643e888871f3a2a145338263104a337c0ef8bb51e822e9a131c8150ff21fdc55093cf221d08b63568e74845720c40214089812a00740eb8815001232ac51288c517361f440448baf2a86478a04ac01d012a124210cd1d903be1aac61d4095803a025410ac2db1122513c70b935d0b8a2ed20e3cb9f12f62e6a04ac40f003a075c0e382150c1a476404a86ab02b2222489491051cca29f46a282db01ee129426e4215803a075c0efd1d9096a0ecc68f41c7803a00a4885419d83120e4c1dd41479ba6051a0bdc41b1bcd055625881c12489053e0e9816481bb0fdc10a40cf8b461694721407191122a14636890d14fa48245338a7f1abe33743058839150212ec25881c1207e29143b688fd0aba27c489d85a5038d00d638a84f4803b033c00e81dd00e205bc037882b2a5600d41e34071803a1ddc40a80cf03ba00a40a7849b09422204030803520760dd41e28f831dea456495291e300e24f3c29687f701ba21141e585230f76253c88340718b1a01c20a7c777102a05ec9f387d1002235141c48569029e4e6c246848b06d63bac2b68393054e2d440ef8a8a819f00740aa88850432067411588d10e022e9c2548bc7222a00a49f3849b102a2eec90c8389029e) (q (ReplayFast.packedGroup 6 0xd6e004897e86ab0024a8043518012502a1a7c00926710d2e0049420867700243a7432d8012464a193c00924390c96004835c860f002477042f98012538a17bc00906a10b7e0048c9485af00249b042c580124c0a15cc009064d0ade00493fa85270024a394275801251d2139c009288909ae004936e84d300249e2426780124c5a131c00915c5084e004821284c3002460641678012059a09dc009027509760048bca84af00245d2424980122dda116c00917d108660048c1083eb002460341df80122ffa0ebc009092907460048b8e839300245dc41ab86f6071c16b837106d60b3c0d541c784aa0dec1de40659a1a36cc61685a502d628546af8a7d151235546748909112e44fc84d8d7d097610644f78a1b143e25744088065252a0bbc36781fd2966246a0dec88711a2309453f8679205506ee25e84e30d5616e47a441ab864a451a0cdc45b1c6d065e134824b031b119471b418b85ee35120bfc00917b505d640686bb1849058e6a187e282af184c38a8d450b5e056a0a9c71514fe343466a91a7116a2ad42b38278828f067409ec56910e5002e67486130e2a4864663928714ee002a09ccce90c2604e42d78d4481fb013407e41398272219490c40fd950e3564179830112be24e450380fc827333a43098d4524324a1c29e831f001504c644c82f30a8a3504348896f0eda32f4133412f91a6046618d94a2812302446a180dc807322245428a6714fe337453e860b1072051c7b080b4800f00240fb813b000e00e2081d287124d03ee66c8ddb083e0c6c37d40f788d245ec6e440f387b2221453f8d5f19ba25c47f88f8b292240fc290836306ca070429b830108ce04e47c440d9910a29fc66e860b1fe229f46748fc70a822a146368d5f1a1a25c41ec9491023a148429b800104961a043df404f809e2212062d17d11a902d64448a7d19d24a1c28a40978ad2165c2a581091c5a0b8c934404f818229fa00ec3bd06e2057200dd2871c9a14840a0400980122a3400d816f03ee013c0e6897b0036013c0e6801d0012031412982e308d9013e00d801d0012031412d8253274e03941f2836d090a07dc8ac8e7d0d56111c050818b0c1a0b1437a401d8036124400d804f003a00443bb881500121c4c4f9800e803b006c027801d002101a60b18d44809f006c004804f0a362a34229404f8036205402783ad00dd013e027801b02de54ac004907701b1013e027801b00de1dd43e883c5050600241f680b504ea0bf460e83c100922c2c02a81530a1a0524328404f803605bc47d826b03ed00fe29782cc803709ac004801b007e121409893a7018a0974072825304b6207c080804f037a06a490c813d1409013e40f915902ea27cc223403f84d600fc034804f012e055c0cb4097803a03648d5404f809e01a401f801b04d6002425e80f31f3a08645d58ba916f622142fd8a85150e299c51a8f61012e2ecc7108fa1160a0c1a079c06904d6013c01f80d91416384a06cc009102a1ddc00e83ad0872036422383b3118253dc1aa8249279e3654171826081b3002440a8439075a00743bb915919de121c24484d906d607447759487271250742d8859c809f013c034803f04d60864a60404f84d62f440278bf9140a01a45ef8885150a299c8cf8c6d13ce29fc4d58d5f19ba38847d081d317362b3c01f801b025a002414180d9227603cc5d794352a1a4cbc81f861501ee1dc415b40f3a30a04ba06cd19f1f4238845cd8acf115e1aac06c8baf286a4454079806508aa42240cd84290572090c4b589671226134439f919c81e723bc36894a714361cfa027c26b007e205400e804f175e0a0c1d6911517ee42bc5e8888511a612a407640d984e6077c7108fa10e02126c0d54097803a04b400484bd065901a600d826b001205e401f826b00d2025c06c8f9d2601036601f8069073a006c1358009097a0a0c04b841d141603644428a8514ce31b40978d4d11a20be48e340d985fa09d40a984ec812f0e7412a82730206347a034c39d00120f148ac8cef0a620dac7a8403f84d6002404b803f17f62e845f287070c1a1ab403483b1171646ac816847506ea0632034c26b007e2fec04b8be50d5a1f6407d403f803604b41358009097a01a406c817f007e337c1eb903c81b3025c03480d9009f09ac7ce8b9b009e2eba06cc777078d01a60348097102a0eb44428a87146a03643838cdf1aee3cec1168bd281b320541d6826b069d025e004801b012e09ac5fd87070225025e135809701b205fc07983d712f62e7a06cc00900360fbc04b81c9102a036455089f30ff103ce00d812d001212f401fc707007e337a04bc3c500d3282c90c403f906620c408c8d6f1d8e23540e281a10ad5006e135800900d22fec00d8485018a094c12d803f05c6111c77291590d3900fe0348b730012006c1498b8b07c2031412993a701ca0f941b6826b17f600fc5f2864b1fa20e2200dc06904d603cc04b801b032f08648d5401b80d2025c079826b0036055e5058a54812f03cc135806917f62dcc5d083d9012e071a079c26b00d22fec5b98ba11b862a1c6ac8a7f19ba0f6400484bd0e0e3c1468288d114ee2f9404b8c09141620ec5c58f9d17ae338c493406984d60024034815705264e9c06283e52762094c12d80f305c6111c772801f0776177ca668fb916ba4f0a079c00900d2055c9d393b10e26) (ReplayFast.packedGroup 6 0x6762b1948700320dac0c48f48819b20947998fab013e1ddc1718c47028a0b24279402b80a654ac0ce8053110e02740418cd3105600145428c6d14fe357c686840f0e5e12f4066802b055e20ac13288d0848720ac46881d314fe34348d38a8518da299c08f82f3101a44fc5148926823f20ac46881d3137212ac18d94a3012100ae8d38b8115662ae47b9890d0055033653e882b11a2074c380849b19d22a1463680cd04aa047c0d58ad717aa2dc49ac913f121a2af4797419d80a602740ce808280570c84180896b0382432c3b6802b04860e420cec887025f334c41588d103a600141418a7f1a1a469c5428c6d14ce3374207872f097a047c5068d390182263c4dc834d09561c740978fc501b9047e41588d103a61c0424d8a8518da09540d58bd526b20c6c07640c1a34e3dcc55c82f2813b014c04e8b9d1722221c8978cd3150a29f4468849b094e31b4674871d121a2e542a080031e5e1ec43b6811b0002097c8c783c0813b014c041872f097a02744438a7f150a34346af816b14ce31b48d38cc5156a20ac66988d10e3e249c6a1831b0f5a1ec4434854101ee037204ec11f1761014e25e8c031742014c1eb888717160a2c53f8a8514fa103c66e8c6d19d203045b9809d227e302421c8c03010644fc2568375081e2e8425e831f17ca4e0c6e392050d5603640a282e318e63eac16884730c4905160ce855f00310366207830b013e249c4c340c198062e8402983d7110e2a14636828b081e29fc5c58adb010612f410880d917ca030404e8c090eee0bd423984712146158c2c140d981060334334821105ea154c08b8715014d0336334821104aa154c17a40539742300c04184bd00a60f645b98bd7110a29fc5428a7d02d631b46748bb5227e378c0a781131811014e1418adb1742300c041872f097a222453f8a8514fa2a1c66e8d0d02d631b46748d59176a03345b98447141a03d40608ab92706371c89f8aed1bc21aac22480530a820362029c52700a627640a28963140d112627d854321aa462c380811b02ba09bca454447819a2dcc4448a7d19d22a146368ba114fe05ac60184bd227e0c7c21cc18b1082486218fcbb51806020c25e825506f606745eb935107ea3364604855f056200640d5830b0e02249c46a4113880a08442c28819214613cc23980fe819b044c0968ba1111229fc0b58bb5150a31b44f382831806020c397938317ae44fc9a883f52316033408d88411206522a089cba1111229fc0b58a7d19d22a146368c0301062f5c5da84bd095a044c380871d1bc6053c12a81ab18110c3e38f908e83770c84180896b0375020e04184428377090ca59855a81074e2c18f84bd0106061c7ce81bb111229fc5428a871a1a299c6918c6d1ab2469c9cc8aaf061e42bc5fb8b8516da234438e890d0e3e247449380f7088d0c3e18f8187111212f421c88fb20324d7c18744479a860c6c1a3809083770c7c0c38f9d097a2fec8d5888700d211340928be481070c7c04182830376222422390af087d111e44484bd023e10e447d935f17620c3e709812503b620941878f3a83770c7c25e8bfb16e6370c08f8069176a4d749cc81db014e29dc468812509c60b8c0dd8f3b0d56117a18fc31f08850a2e5da828b17150c7e18f844707ae4e2a223c31f1f3a12f42238b9b159e42bc5fb8bfb170a23444438cd304cb1c7c53f8a850e3a249c6868a671a4631b47b08265125e469c48687b10aaa247407b8090888f111c444812d097a112422788fb024a2f82227c2c526ba1382224c889025a12f42a8844d11f64d7c709844903b511369ae81db11a21126412830e888f0c7c8d588fb272910ce35b8a7911650c7e9c58283063e42bc21f8884863f111c219840f050604b425e88850aa210fc4128f3327320c3c18f8a0d0d82138a223c283097a05fc0fa821903be22141ad835d078e15ec5424433825a221453f816b08662ec2221c2d7078d10fe9cc8a8518da23449af81d326ba50cc08c80ec8873486403490ae861f1ddc2568375188e0b2411f8817076a14c41b5830f0b7508fe11f8f4887ab45c41ea80988703290c1c08a90873312b41cc43d387a62eba21bc2d703ea03240bf4433a97a2ea4064c3f501910f2e1e58d2c88531ac45ef43db87b62e5a042c77511022bfc210887b010a41ea212c825151e1fdc4e692e4856b2f0c15a8bba872b09041ca441d8d6e2bb44448d45227e29fc02f8d0a882f07d415a817e880f09542fe43fd907222b20afceb302be13cc171819c8537343452788b30fce1aac22640fb88c229fc5428d0d1abe31b46168db313ca426c2d285ed034a0e3c1b1836501f5089614d8bc4840f057c17140d9844a03620f4c62100320e4c103812703d10de60328a7e85d70de4279429b8ed215140a742039f1229fc5448d550d9622b417782eb1abe24241068895053635f41014007800e02821f6caf3243104e64f2813907d7274c731824a87b708b40b58baa8183337435b8dc701810f4e5d58125039101a638386b100d1053e20f8ec9029e376a1e8c4ad1d1d0bee3be825506f606742af8fd900320ac450b82cf05f60dc441e4009801213e21e5c009080d0a8e00482a2878f002482843c5801251b21d9c0091d790ec600487288403002410043ad8012353a1d5c00920110e76004854e872f0024864438980121c9a1aec00926ed))))) (q (q (q (ReplayFast.packedGroup 6 0x53c1e54039895231da00ac0bd02ae005455b8ba116c22de45ca801b91122a1c6ac8a851a4629fc6868113009a02c40cf88b7034206941634015802a055c05e80f1145a12f44448a7d003649541ba80cc803733a45b98d450c261c5438b8cc702b500560ab80bd01e206a44448a7f1a1a006c8d38a871ab22abc6af8cdd0056002439780b701e600e400a84691f8a03dc72a88b716d20e1c0b44015950e35645578a7d19d22a146918a6714fe33740588b690c162bb405a9287049620cc53b8d430186234c00a87011aae17ac18d880116e20a5c09e8557041234dc72140b1956a013405880c505e6048a01cc039179903ce5af8b7f17020a340798de115da25c443485031cee08840dd401b91122a1c6ac8aaf14fe357c66e802b00121cbc25e8b7317164e0c5f28e6f1bc203d45768af90d5612b40db80b505e601ac53b895f13b21c04503813f02362a2c00d852709f605720dbc467072906a605e81570056101c078c889150e35645578a7f1a1a28b48d58b7b16c62ea48d38ab5009a0314058812305e611a407888b702d306841634123950a348c0c084bb053e234a062c889150e356438f80c4817b055c0158775017a048c38a888711a229fc412903d081a05a45cb408f8a02023a0bec669042222041f782f501a2154c13e8116824705f40ab80bd00120844015888107de05a44448a7f1a1a469c09183751b120bd4754844b246647fc45a81a910020cfa091c88914fe343466a8a2d15761c5453b812282d30fbc00482110cd2015c0b4888702363d2a0bec0bd001208440ab802b23561c5444083ef1b1205f417a80d1023648cc13e808b269a2f942a48d48817b055c05e888714fe34340cecba1156a2adc004802b02f22e44187813303162e5a091d3f126f202d205ec157145a04b4015800902f246ac5bd8abb110e29fc5428a7d19ba34345338d2319d2469c5d4818b27e24de40608971250e24fc0c080b511a6350c061831b052e155c2aa8635231602f4091418b910209541bd8421132d00e64b8803882f30fbc44082111b1205f417a80d1246609f41c1934d05c616fa0abc15700560fb4015800902c71f443ba888104ee0bf460e904b22de012488680b91c020e4c10e4157805600240a7c211026b1f443ba8881230a09dc4fc82fd183a4bc48258dbb0a1a3f6400c83ad04ce27aa089c80f068222d41768fce8207206427940b1901a17dc61285a11bf9023e8fc808e803703d412891da801300240ef8257003609246e18a7d19d200ac10c84bd160a0b5c70b8d4d14ee098405882691f3a249c0c59287080e0d4200dc00903be08640bf8885150e28d45428a6706b604b425e8b0501860b5c09a8d4d13d207142b5401799822b1a004c02b097a005c00d8b9b1742449c0048187172a032c6a688851cf6126c09286ab25062e5c62c81088013006c8938ba117362adc00b83cd097a04b45ca8e7b1ade235436286c703d607144bc880f0011006e00b802b07ae46141e5801b06622eba00dc8850056005c1eb918507b212f453f814f02d6044a00bc88914fe2a145438d551a1a299c51a801b156e2e6c5d091271dee29dc5ca89e9002e020c40788b505d23832034c0cb1e69006e4448a871ab2055c5578a7f02d629f46748d5f1a1a337401584bd020601a45fd8baf16da2e141ba8ab517a203342038bdf2a1a529455c80f500350336674802b0c260a42034c1570056222453f816b02062a1c6ac8aaf146a2a144f38a671a1a12f40348163234e2c140668179080e067404e8a77018617eca19419d811a1c440f78655085905e65b3870b0555058e5b98bd717164d7402688d514ee45fc8be892682af222453f816b14fa33a4015888107de058c5d78d8901a2046c13e893102ad058e444812d14fe05ac25e814f02c6044e55d811282c7222425e812d0aa20fbc015888101a209f40abc2e30bf9053e09684bd02f2113a089d4bd05562ea2081d18513f238545d740cd960a469c5b18b7b175217ec7b0809d0e22195204ed1a71ef2020e58284bb237e0bca029d25502ea2612015c0cd081e00ac10c825700a60f5c4438a8518da07d404184bd072e234446981d30e2a2ad40a7809c819b00ac13480538056014c10c81f5010605fc4428ddf07ea54ac1ae8ab5013b040c13040538056072410c81f5050604bc0bf402b813a020c0158b9d07ae0f645b78053097a2f4c4428a7f150a29f4686816b14ce33a455a8bb106ea12b40ab8ad3022603346008b1d2876355c8cf8f630e3e058a04ec09d0106014c0028b9f033a44bc4428d77036e1c7c38e810311a50676041809d00a600145cf802b172209940c38211033a06dc334877704aa0dec2af8b9500e6369c7cb8334833b2adc0ce8b9684cb0a0c0978b94833b221489f8d7714fe1c7c6868132825f22141fa922901d9027604e952b00a5046694f8992813b00ac04e83d700a6020c0978884813b014c4158d770e3e1c7444284bd14fe2a140b58c6d11a62ea408c8926805700ac156802b173a014c0418cd3225e23440e98887000a2e7c04e871d02071ddc24d840f097a0dd406c8927145220040ce402b80561c5446880530056027420788311066184c25e888514fa33a40818d44805700ac04e840f00a6020c25e8375095a03344438a8514ce234455a88d30e3e249c188830b10ba355c4008c010eee) (ReplayFast.packedGroup 6 0x49ca021c001156e2e745c98ba1225e2e5c44380338076334c2518a7f150a34345338c6d1ee63a84098402b8a8a32f418a8b44801f0024000802b054607d410c8397110e334c4688a8504e61c0463683750e2a09541bd82b7077a0eec3bb82390abe05141b88183001e3d640ae82f709bd00ae0158ba1173a00145cf8777225e00045c9800919a6234424d84a10e022e441ba82ad04aa0dec0e3855f028a352c1dd8371142e0b3c0c1815d0fde137c17b8058805718a4004872f000217d4019802b08c2010c4438a7f150a2a246868d5f18da24248d38db3185a04ac2d2806524ba054c295406588c2343c540882b032e01a42f6834509b5010e00085f518062b6c4438379106a234438a80fa805700040198a2d0bea00aa019c0010bea18a4004872f0506221c53f8a85151235546868d5f02d631b4484802b08c236cc6168d0f02561aac2d2887d0936128c0198043234e01940348ab5097626bc4b380f71a5e3952034c1970bda03dc43483630f5a15145964065905606044dd8b6f03e60bca021ca7f1abe11840958a8518da300c032936d17ad00ce00083f30cd20c1406b810904de093408683c1253e29ec43882a90292193a015c001110e2a14636800917862f1c5d382b5177608946698ab506ea09541bd83f5093603640a24009805600040ac8889088629fc686938b001200cc021400980124e2a024c3450036321c06e40098002110c004804917ee2fec5e0952b1aee372c12a87010d561262024c0012732126c709870b21fa102c0538dcb06ea045c1d9806880432fe44018bfa801304b4221802100124e2c019c00102b2222453f8d0d1aaa4cc48d38049156a0abc4068bc1115a2f7a010d38b0c5200040ac88891512242453e8ce9150a279c5338a7f1a1a35540968009006600848d380b1159e2fdc5e090af1bc60d1465e8dcb09b6256a058c0011c261c2c68c90fd04561dfa024ce13108e3cea021c00117f62f1c8f98be4806710dc9c58009000205644448a7f1a1a35548d38ab5004200cc5698bc317ee4d7c021877e806700040ac888907ea0a9454080ec804300cc5e8400998064d740648bd6800300040248021001202c41ea81fb13f227cc0b140b1801200040248211026a00440be80f302f10006004806f009200840b780990276030c03b83d503f60334050860b020a54ac2a0800100c202c420a81cd1f620e0459c4001a27e20ac1b0816b12b2283c521876b0eda3cbc88a800081870024037804902de04ec108810501860044a9582f5089648cc0788415039a509c45a40c3801201bc082854102de04b44158049004202640f8813b097a0a0c06683e3014226844d380c1227e35dc54a871f1ce2164c04940218012031401080d5018603ce0508009027605bc76881cd0e2a184c3ba809906ea23444128831081a283c14840c380424864062800901aa2094061851a81af045c4cb40d58042031400483ed00210086004810502de2ad406a81fb00920314010851b01ae103c0e6813b082a12f40bc8077009a388438f8fa1124e350c18d885d2a6e0a5a06ac04901aa031206bc009002203560a781628043031402480d505f603c491980210ac604f415882eb09ad008607892331032428c279820f030606fc07f802081ab00240628049002227e417e827702c64bc47ec40c5801205bc037952b001202640b780c50142035c030806f1056012409d84bd020a2ad46bb871f01aa10540e68fb1083e290c4938a4f062e29a206ac0d501e30e0c07840b1816213cc11f80f18eee205c1b585630afd0356919823f05920f42010d23523ba008406a90010289035e03781f102760d8422b830f222a2ad40998a951332436c1c7876b0eda03bc14e40c5801205bc037882b009204ec0628415039a1da408280032a56234452182550e020a6a062c009018a05bc037882b2a56234412a8701095a06aa066c009018a05bc037882b02760414066952b04aa0dec4688701077a0eec2b28183221241a432981cd0a6202c403f40cd80de19a4415813b095a03340e685071f62154c7388aab14ca4c4a066c4ad06ea10143bb80b105a60462062c16f00de20ac04c813b00220184141816b020a290c2a08003061e445455a80d6816320642c440498092059c00481f7018a028405880110922384c2568375001204ec360877502de02644128c470102033403b8dc71b3a1f82066c37511020fbc9588ea90732205c19f40c5801207dc709800903ee02c40b780491c2e07340088825018712b405ec2270bf902c6004804903ee38544fc4049801200ae0fb816f002b23ec0374009801200ac00a8257016201241eb40b1802a08640ab81d1110e29f455a8a871ab233a453f8d5f19ba095c134802b04c6002439784bd06ea02c41168351019a4a1c0bc824904ea0c1c07a8e4d02fe360c29081a1028102c600a815704d20dd410c888714fa2ad40158257019a101a024c7d10eea220413b89f9183a36ec0248825221a4ecc7a3921911a213cc2bb4015802a12f40588ab7174202f40c380c3172e221453f8cdd1a1a3dcc0ce8e3b23fe218402040c3830e2e8455b8009005605f45c8888510c2062a05ec02b017a2e5c17e8c1d09da14d491f40bd805609dc8c2888100121dd43e889f9183a2bdc6dd8825221a4ecc7a38eff2432108c32940b1802a002401583d7230a)) (q (ReplayFast.packedGroup 6 0x4d7c9ae8005020e2fe204cc00104aa026204fc0010a6214bc3ca802c807f00041bd8255041e120c08881bf0ca6014401f409d8002011c29f40998a62023e1da827a810b47fc2258373057901a61b882cc80cb0e6c153405b80020f941b680790906524c77d951e808f01f43bb90a306d63baa007c009001d00de01b8886808700a4179811e806f2ec489f8a8518da2ec425e8ba90a820fd45da882b19a605943d8402daaba026c9e4402990564a22012ccd3110e362c53f8a89004a3434484927b083e186c2d28980804b12840754011858e18bc853400f8d620c72004c37f0003003c04c8001001208dc01681fa8013000400781dd02760a040168025002200dc00380a102de07ec1a28099145a07c484d8ab51502106425d80c1152a2a5c5478a9b1292299c4e6890923ce135424d80090e2a1adc0148195050d00261ba8001001e07740b7834500121dd40f8813b008620944228fd915260fdc0c4824b03d2144a021cde5013e3eac27982e3028900de1ba800911021dd40008407010a21ec7928349022e045416892150f260c4c01b87fc805b00243ba800f02de00040ee809903e204ec3e88d87104a00b403080470142182c0348a0f1a1a010a023c00f00121dd43e88d87104a00b40309219080d00b6000800f085500a6000800f02760a048ff8a8f139a2a544cc86b70c1a05bc0ee8099066612ec4ab896100521a1438388cf03fa00b444a4029801e04ec000828102ee0262012c00f0276000428d8024801f00040078fdd00522212007c00f110e2a145448a671212011c5bc805b00ca023c0078ba100022e4c4438a8114fe343412b8ab7172e07fc048cea1251a02d2047c37500122204038c4070bca352a032c00f174200045c982572126322c99488cf20e9016e0078ba100022e4c12b8dfb207a3912023c88700532a145338a7f1a1a00040078ba1156a2e4c12b8ab7001227e441288d3251248646458407172e3dcc44c400f801e019411680010bea222453e8ce9150a348c5338a7f19ba0d4410c825d04c600243d1909b156a2a0402d84b1066612ec4a0883712c201a40e8834520de01c4023804d00520bcc06785f7140500a64448a7d21362a244848ce914fe357c22e824109aa2d1401481fc80e3003c0bf406986ea22044fc8277183a3c640c84065801e0864004805b080e48646a28ed1104a126c05e826080b7000412e80090392072c134403786760efa007c03700b600dc00780010bea00243d18adb17ae22246e58a7f14fa1af468681390015016e0078461000217d44438dc914fe2a2435e8d0d1abe24248d3812b1a1e01665408052806f00dc02d80010bea221c53f8d0d001e016451e91a708c2372461685a51002357c0958a89121229f43558d55001221f46878a81093602741fe8be317be04f40a38189040d016e00085f5110e29fc6868059234e003c2308dc9185a16946af812b1aaa29f41fe83da80b3000400784610bea37244438a7f1a1a30b42d28d5f02562a244848a7d1aaa2f94423883910fa343c36588ad0946016201bc255001200042fa84070c52003c23088871b9229fc5448d551a1a357c0b58a91121204ac5da880d101e200c43e8a811a1e50fc04e92690bda0d7c07b400f80022afc01b85f501ee2f1c4438a7f1a1a469c0078bbd1ee60cac4ab806b13ea05ac50a8cdd00b60d543068ec31c6a33cc0478dce80b700042fa888714fe05ac5d383751a1a2f1c55f800f177a03048d38a7d19d22a14533803701ee0024423860b250e2f0405a81811a86234c6ab885d09362f14400813d0312057a007c001178e17d44438a7f1a1a469c01b80f7157e016c0ba82f302d62e9c53e8ce9001e219c90c92870301016e00085f50012221c53f816b080e2e9a01bc00106c22e9c1b2836310d621a455f8bc70bea221c53f8cdd1a1a28548d3800f177a3dcc55c83010656156c4ab805b06aa47fc01b838509fe18da02dc001157e17d44438a7f1a1a21a41b08ba7001e2ef455c8bc7234e3dcc03589f506ca0d8c180855b018229f46748a8514ce21ac4238ab5250e02d40c08d430122355c29085390aea142a007c009080e003c2f2903a801f00045e390ed178a200c0de4009801e0024050806502de01bc415800103ba02640f8813b0076016c54a8a971e1e299c540920911a62ad4262841907ee092c36586cc80cb003c00480a1001e05bc037882b0276000414081dd013207c402d8a95133239c44868a8124122ad425881c121b60e3c3b680ef0ab5016e007813b00020774037816f105602640f88043818200ae5409209156a12ea004c00f02de01bc41580090002084c00088d124321c0412a837b077a0eec56192850eb5003e000800f0056098c151825704ba07d410c8397045a34ec66988d1150a074c2518c6d06a244fc038890d02a900ce0e9826300d60bcc34d8a5909763a4440984268057003c000802b057617d402d8ab7174244bc5cb8033110900ae0078889008601a4004872f000229fc53e8d551a1a469c0158ad317862f847b983fc805729fc68691a7151224245428c6d14ce357c6aa882b19a6234405384611b6630b46be812b0b4a019475080c1115a1cfc01540a799a629fc0b58d0d19ba000455f8bbd1f8a090a034c0090e5e00046018adb178e2f94230913f11122bb41018dca80b308341778419112a) (q (ReplayFast.packedGroup 6 0xf9401f80ef002222d4459844b034e1aac15e83a501ca08f402f8459010a2abc08c808701e7069c53f8a4f01e9021e000836d17ae2e2c5608b72810b00041f2836d074a094c171825b0eea0da408f920d010e1e541bb8dcc80bf00245da8bab17660484414928925910046000802d0042221c5438d59150a279c53f8d0d0e5e12f401281392782021456d8bd718122f945c580111016425c45b832b13a60bcc225896100be0af4503924301ca0b1a042c88714fe3434401880f222a2b5c5f190970c160c3c28a401182721cbc25e8adb17ae30245f28b8b1016425c12582f312be27f4503805f0022490a02fc00107ca0db41b485bd061e04dc21d403f800229fc6868cdd010a0332010c02d11122a145338a7f1a1a059c010880111660a4c21682c5007e0be402d90a2807f20a47108fa106a6383c21384a9159e04ca010c001004a12f4016888900ea059c5428a6714fe34346aa805b01de14fc2c88021184a22d48928293085a0b144148e211f42383c2138acf00bd0086000816700b614fc03e80ef07ca0db444082bf007e0084a9693d108960af4a8f924924820764a418d0280eb29fc66e80cd194e03ca01fc12d097a03bc01093c127a20b84458870b00e900b60168801004a222c53f8d0d116a112c00087751b0a094c08b811a805b0004012888b14fe343401688b508960af40008111007e14c429f403f80021dd454f811a805b0004004802d02560094191888b150e3564557803f0e5e18a425e8775028204e49e0886117ae30245c58b731016066c07e4141800204ac09f852f0a6255740a08eff249628fa0a0c0010a624aac15e80010a624aac297955d0222192404d807f04a64e8c1d284eb09d2409a09fc001246e1e643cf8a9f25ee3bfc329864d01362a8c1d083a30b0204fa095c00107f619a4359403f800205045158001004a0c8c0a08801184a221c53f8d0d116a112c016803f214609541bd92e3150e35645578a851a461cbc314812b028d05264438a871ab22abc5da8ba916f6006c5b141478eea36441d6823d0b22278c22c82e917522dec7e78b628283000412a802d06f60094191803f0eea46040a080010ca6193c3ca852f14a105060a092370a624d1a0a0c00106f6026c04f820518b22a8c1d083a3073604fe3ab87a6827320344048c08805b00b444384bd027204b409ec0f30aa22b3a09cca871ab212f455780f282571e4c6c2402d800204ac0128887027229fc68688b5089604fc00081350b6e14bc3cb802c8257000401288870272309453f8d0d116a112c355812b027a04fe1298d84827b000412a809f04f504e60008801025604e40118253246e55742989347279104e604f81358002059c12a805b0a7e0ed42738653021e032a095c00102ce1dd402d918082471adc066411f80020f941b6840305c622043ba83691f02156208dc00111023b8a08cc00106da2f545b88ac11711033656380cc821b2df454e8b8482131ac473041078d6e10a207fc02501f7095407b40ef80020f941b680ef0ad20da207bc2470001025600083e5012a3b92066c0cd175503d64148e211f42104c1fc40f39aaa003c5d7886117f503be00083e506da22042b48b5d0612042c97f80b904fa0064171804503ca0b62075c8810b5103364308be4806300c47a68bc0818700248ff86b711660bc43068ba71d423994195806b127627d407380f881232ed46c58bc6811b000477d8d85057a01cc129849f0135013e56d804f17c900de329852f2699009601b802503ea09cc1ae4025811a00945698bb10122300a012c08d006e030c06684a119a62b6c01240cd95762ed466981750076128c0cb40c3974e2afc5e3809190c2221a046c03701222b4c5d88bc328ce300c06192b9019a2f84444860b14fe29f40758cc7016a34340468132819b1cbc95c84510c52221c6c58f8901d620342f64091806e03344438a7f19ba34346c080d50122009484b8bc719a63dcc8dd80dd956a17ba048cba726f22ed46be809081ab3cec4d240cd800200dc109825508161c04066837b017e071c1dd8ac3019f3d9c3b040cda6ba20ac82940c98666485c106402589420092061cbb11786519c1188bf6806f00dc20b8001006e07240fa83970432030c44388d119a62a1453e849b094e348c63683e505ae0d446638921121a27bc064826101464aac29f937d02fe083c3e38b4d047a04bc12483371f9d03264438a7f149e1da40bd9244818700dc4478a8518da0adc04cc00106da0f947e880bd0a7d00de04c80370186222453f8cdd1b022184601841d17c9030e00083e506da3f4429f85c1017b14c43bb88170161028e1c1807b014502660008099006e0f9405e80c300f601e4241838b0f8e0af4a9687cb2aaa0b8c062c0c506e2108a062c4c703b5030e0008037013202f429f85910706221c53f8a8514fa33746868c6d1b020304051c777008e0dac05190a3290d028e051838d109a0a9a060cf33276e375ca1d91bb212e20e42f740bd80021cbc31480bf04aa0dec01f853f110e16442988a7f150e194c6868d59189a2abc0588801116622d422c89e2816300048c0879f04b201ca04cc4bd11122a1c6aa8d59013248648578551231a003a04cc001111229fc66e8167006e0f9402d853f0132360405387772146011c1b587f7246e4afc9c48fbb0b6a4cd415340a783b6) (ReplayFast.packedGroup 6 0x1d65c083e116d100fe00082e30a7e4aac03c838b057a1f2c0629554804b002c5b183e116f5005e00580130062023c066800f097a00944428a7f07a633746868017226646ec1709115010500c6000800f0026002c1e6836d019601ec01f81c9045a01d444083691d52029c10880af0572035c53e871519d2235401890de814f00041b683cd06d216f43d18219045a04b425e81df057229f454382d719d228d40e18a77061e245a03ac03f0196110c15c83c7150a1c5463680a3056d00fe00080cb00f60db4007801300160f34053888106d23aa403a8211015e035c01f888481af0e0c1c68377054d02be99a8b5124b101d6000836d00160f3405383690b7a032c096800f015e003c25e888514fe04f41e98cdd1a1a36040588075221502c640b80ee815f12f405740a78196029c00780b0819700041b6853f00f24832053c001043e003c25e816700b614fc03e8591015e221453f8cdd1b02032c1e980a7214621842ca40cb802602942de835702ce003c00583cd110a29fc66e8d0d1b024e6424d84f1089605cc45b880f052612a42f7813322662f7a057cbe501ae2fea047cb7307c22e2a03ac30f0265003e000801300160f3403a80cd06da3f4429f800f110a29fc5428d0d149e299c636808f01d602ba05ec00101d60db47e8853f0a62045c329809b11020e6c1b3854916ba0c2497f80b92a0e0a9a047c0010dce14c42c8800b079a01cc05e83b9051e3ccca1d81db022e4edc25484a70ca646ec6268cff02e6109c22d8413202229a44d7400f8002002c1e6801300ea0db47e8853f0a62033425e8025110a003c12a808e80eb0004009800b079a043c02b8047257e045c03a83c51dca07d2060c0a5108a1ef203ac00100160f340098057008e043c73f825b257e04b425e8885027a00041b681350a624832023c00104223bc2009c001004e0a0c023800100ea3bec9558013016316444428a7f150a29f401f8cdd1a1a31b40518d8101820a3a03ac0011df64aac241844b28020a0c6268531016220040b9804783ea07240bf812f0431004e0008027000203d40b38283097a002c1e68efb00b64aac0658013110a54b421f83971e6601d40234013800250040f08c4d0a62004c05840f5800204b41418efb0156112c442843714fe10fc68690af21e23cea06bc125110903360e883e10491030e6f98b88817f2e1c1ee8bc2816b0f745c04097817e0002048cb6f07be2f0a042c25d07ba0742031cb7d170a12fc5c04037806e0582029c38d045d003e6aa8551001e0f845594025970a0f845b6401182fe184c8a081d1043209741a2824907621c5c0268347043646d44e0400b8002002c10c817f039200943d1802703a20044028825d04e6221c1a291151a8e00e4682809312e62a146aa8d2318f20662028c00111021c544478a7d19d232d446a40118002002c012802703a208640e4801104ba09cc109888f15122424712890b1f4241d441282d704c2112c04b80fb0206008a008c00106da002c10c817f004a0f944478a8514ce2ad4008849b1f42098407793330129004600081c9061e0f9401381d106da220410c82631a06042c97f827d05c603dc130839d1c2e4fcc8cf8e2103be004438081930a7e2d441c182a707360ddc0b8403189363ce2017c1af054d004612585ef0875002e00080250016222453f8d0d0062033435b88b30022200415f8091101a0b0c3ec91ff05e23374306802f142a218402980c2806300940058889150a299c53f8d0d0022084c03194eb006222cc45a86ab034e112c0118ea3065e20a47d08d57251213046a18abf00bd008e000888101ee021c17190a3004609f402887c7041606cc05b87f10eca1d7c2ec911e80c70004012800b11122a244848a7f135634340088801057e02141618139278222c4197909728721284ab784cd1a1e133c83a8adb00c50216012800b100200441098087010902ce7e2805e810f0004440836d01ee025c1718fd90652008c91b83932806162a042c025100200448708096806300446db814280371dd408d400b8022006c00585c28043009c000400b8002006c00887d90016221c6128a7f0d56343401888b508960084087805101ad008600887d900160094010888714fe3434a75801b150e35645578084804300043e88c9904b22c5429781110041014e4438a89121200444308ba716f62a041a28c87005b085c029400b8002009440082bf110e2a1c6ac802d017e2abc53e801b0f46002c042c861029100b6000802510020afc4438a87146a29fc686801b00220434016844b11622c4c04894db0e0e04a2016ca89121229fc6868ccb17f608a483a8bc0803736dc000801b01fe18a400882c329d622d422581a71d4620a44448a85150e299c6ac956d1c1e2c4c6b99289155e256a00dc0ff005a0004012825501fe004440082bf110e29fc68682c30d5622c49e085c52ada2a244848a871ab24b8c9218aaf061e1c74042880300362e22042c13918122f1c5c5880b0ba60ce2016c01104290086aae8ab0802300b44448a7f1a1a004440088b3024600440008801004200b4012877511020db41f28a2b1b1e221c2798a7f1a1a22d422582bd010a0e949d8952d0f260b8c07b8325064e492415394830166340a02fc60b016900460008025057e221c5438d59150a299c53f8d0d004200b425e888106da)))) (q (q (ReplayFast.packedGroup 6 0x1d40018157019212b46f782e701720f02033c60d01bd01560f98c5b09a9013e1de8ac30083084c06740278abe0fc40a24025801601d40018881019222e200bc00b01361df4001888102d60b4413e80eb0b92045402a83128027069c094400d99d21c5c309800b081e351449887151ed6331c251811d04f2003434589ef0ae6019c35d84dc801f12bc167815c8007000c007800b002605c40b48017010a221c5428a67065a0e5c1ce888104c2020440b806a802f004c001802103ea0864007825d02fe22145428a67067a0a0c1fa80ec80270094001800b0136004c15c871514fa0f1c46a8ce91102078a009c00302d2002c0b88025001e026c0098085110e2a1463680171102023a00bc00300160f1c16b80f1056d004e0018801002608b40b48037026a1e7c07283510ac1004e0b480030432003c0058013012e053c013808503be01740bf87070d563b1a001c00b0006220404080a70eea010400b817100f6102438a88d121ca428c0354041802e029c309800b000622040408775004a01044018801025a026c027816102e201ac5f18b890e2a1adc1ee8e6511aa022c92a84a509461002035d15d1fb23dfc00c404f8082203400b800f0016103c1aa8bbd288e3d3c0044041802e029c02740178016000c020809b004a1dd44408081003605c4171803f023209f493c80b5029610c406b4003814e000c0598003002e1022031cbe1000a2f8a001c0410006002c04d8063002f029c00b800b02e21644054804f1006203c027800f00d654ac05f406b81661adc30988891b9229fc66e8a151b0201aa059c481009f04b402740a9802e000c02040a7812e010200bc8010016026c00b8013006e05640b1811b0f3e039428e852d279e22140808a7f150a10d466e8c6d1a56375a031ce8902c9016610b80588083010403181070016009404d8885288e29fc543844b19ba28d40538d452432039446791fd281d018e031877511020094005809b011f006c171803f04fa02d411d842f0785020625c812e80830104031406b825a39940d1806b060227d449c80e7011d018e040800f025a04e40318885150e28d4059817d02f6013c90c8853015102ce0078081027222149cc8a7f19ba36045428a671a1a018c5e08bfb215e2f7c1ee84a3251202ca0bdc00f02720204031817b02fb003c4428a7f150a3434533817c82f7003c0408025001605c409c817b00f614b402b823300e644f409b810082fb380c5de8be51e7639120bdc00f00164e6424d813902e20204400800102f6442c25f82da82f70b8c0b4802515b216541e08579269904e60bd80818026002c0a78081089605a40399577027105ee005809b002e059401b81590896058c08d8173288e2004162879f10064f3c2969125086a0402000d237000105e654f800082ef3bec000417189ee00020b5c1b1000105a610f800082cb4ffc0004163861a000202ec05d0001042e085800082c31d8c000415f8a7e00020aec3190001056e15e800080832c3c0004009801201020accc8f0001055e6c2800082ab0b940004153989a00020a7cb13000105261848000828f2c540004143aaaa00020a0cb4d000104060808000827b42440004139a302000209bd535000104d6a008000825f4a6c000406d80da0002095d493000104a6004846a824b11dc0004123a6660002090c27b0001047e62b80008237313c0004119a57e000208bd37d000104469558000821f54b4000410da02a0002081cd7b000103fe6cf800081fb45a400040f98772000207acfd1000103ce755800081bb24b400040d59a060002064c3e500010316087800081870db400040b5874a0002055c0090489029e1d3800081370dbc000408f801203e2040c479000101d6237800080ab0e7c000404b84b6000201fc253000100de12c800080630f9c000402587d2000200bc3ff0001000e0008017001e221453f8cdd1b022a244848a7d19d22a146368d0d0e5e04b400584f701e200c400188d327de4cdc75083dd24e200dc012860b250d00de420805e8007221453f8cdd1b022a146368d0d14fa1294012843d07ba000a012cbe11802182c663804a80071294251888514fe33746c08a8912122a146368d0d14fa000c750802480072f34a8e9381000500c6005840f044a2f0a013c00109ee087c58983b500b9009641c80c900bd005e000837b04aa4b8a007c00100160dbc23793ff06860004005846f06de4ffc0b3800107f611bc25684f101020f42005c00b001e005c0428025004e00c401b860b110a0b0453f8a7d1a1a33a41d44037802e003c0058ba707ba2dea018c0b51779009e5e383dd17150096000800b001e005c06d83cd021e1edc58983030756075c0da92bf00ae045c01b40178002003c00583cd002e0db4012825928023bec013826b037202440eb924905fe015429982a9110a315c12f8a850e86079a012c0010016003c00b83cd04b2500477d82df040a044402a809b154e075a00bc00100160f341b687630002003c00982592802087c16f80e50f3e147406a860b22d9004e0558000801f000400583cd0026003c018808f2a5a009400b8885019a29fc66e8d8110c20b8c07b80c314fe34348dd88031ec603cc7614017800200c4007800b002601d40128017079a54b404780cd110a29fc66e8d0d1b0246ec84b8f7310c200fc05180dd2875) (ReplayFast.packedGroup 6 0x18400d81cd003e2c640fd401f800a002c001806f020a005c030801b039a06140fb8097105600340188037026a05dc092850701fa054c77f805d0e1a23442d985ad0e02010410e401b8006002c03788fb03ee54ac01340178016000c037882b001a10aa009c0050012002c001800d00de20ac7b981dd00763a4c23282f30055004600180f10ac60a14024400d8006002c1be800c801f032406180f5028d0036002800b000600340e68415020a01bc4158fb1001e290c0308a4f00ea51441e8400f800600140058009082a073414487691f62107c2f48a42801b000c005800d00e6055403780c901f20b8c47d81f709e635dc380801d07760ef4034809c801b002c001803701e601bc08b80a30111002e001816e8013000c0f840058276000e0068003000a0924004822d04c6008402c81d1019a09744458a7f150a29f45448cdd14ce348c674890904322a041a2800b04c20e747d08e21197a201c1fb873f00aa0bca005c003004203343d1800b0052004490c400d800a07d40018249001208b4005840f010209741ef89cb14fe2a145278a6718da35f410c8397078e0d7424d800d04c20d3c1a58769100e1734268898313de34c486087ed006614140338de6801b002c16b952b01e20122004c005001205fc001824900160084203801703a20334130804d001a09744478a8514ce348c395851f12ca08641ce8389100e394c10d80aa801b00140018009004203340058051080d00260068003000a0924004825d07be333c15b400d800a0e5c005921911a2009c16b4009800a00240fa809904c21c340bf4009800a095400580f300ea110c06480ff005a023c8e8808d0e8e1d1401e40058006002c04d8009079a0034002816100b2036a002c00d00120f3400180810122036c0078213000a05dc22581350006002c04d811f016e038c0839446801f000c04080db026a002c0bb93b1079a00dc09e80fd0122003c002c1e7015200141ef8b72801f0dac1e787df003d003600483cd0006002c04d800d001e058406d80170085003e00483cd0006002c0098009001a002c079800f0b810036005801b080e003200dc3cd0006002c009c0db006e04d40bb80fd02a6112c2988f6502e5003600583cd000601d407980dd095a37bc1e8800f01721d040a84009804a006c0048003110e2a1c6ac800d155e0084009818d0006221c5438d59155e29fc686804f006a3022009c887150a348c53f8d0d0006002c2078bc516ca2df45dd8013178d00d601a83eb13a63eda02cc00b00ea000c44080c901fe056c08780ad1b11004e0ba8f631d86044c0094043813627dc03a8881019212b407f815b02ae023c6c492ff007e4b14a4182d509de11140ea818e8037009400680430426002c04d87750006006c171803f04fa0d6411d82cb016e016427980530eb61d7c5618f67054d01660068009004a221c53e8043003618240018a871ab22abc53f8d0d05b6442c75084bf17f2426c663872b0125010e203800a801300343ec87a3004a010c02c81cf110e29fc6868cdd0016103c0ba804f177a47fc0048e3a809f000c4438a871ab22abc0c6804e80b3005c006404fa51a0162021c00b0053006c171827d00d90096012800d801a00a44438a7f19ba34e43148a7d1a1a50ec41c8aed010202a402180a711324a346044049821a026c024402980d600344438a7f19ba34e453e8d0d0016103c02180290cca1adc8ff8e3b23fa351485882f10346168c44c812880872f0c6018ea110722bb484d8a81251a26ba014c88714fe337469c8a8518da299c68680431d4235f40278f73005220ac0988cd2809f221c6be8a7f1a1a3a840058cdd1a722a244848a87146a355404d80b500be03c416e8463021a01fc0b981831efa186a021c88714fe337469c8a8518da299c686800b081e43f45e388d31c263f145768042801b003403180030016076c799870124320954016808506f6013c1dd402d84aa01d407f815b02ae057c6f7803f01a60ed41cd83bc801b01ac00587d9110e2a244848a87146a29f453f8a151a1a3554001809b005a2f945f08ac716d22ef4669808b001a126c5ef80f1021a01266c68441030649fa016c06b0fb2221c53e8a7f142a34346aa8003001602cc0168b6f15a6300c006909b15024a34013935f17ee3bdc041402d80d602cc3ec8887150e356453e8a8514ce29fc50a8d0d0006002c6be8aaf0092009c0c680bf005200b205fc003001a2dca024c003110e2a1c6ac8aaf1afa2a244848a35150a299c53f8d0d1aaa4e6425280b5005220ac6bb80bf01162ad406380491709031e14180ed286502fe0018e1316d902d60018b7301162fea013c25501e20dec08680268167002c04d8bc3178e43f4669952b156a234424d81d304aa09b406c837b0289018e0318be481532f0c5e28005178d029e443872b14fe34347508a8518da1da420f8545094a024e20c84bb13a630947c486c9082102166e0808526be46c404940858006370490c808502124342049c887014e000c5438d59155e002c5448909146a2a146368a7f149e34346aa840f1afa022c0638bf921a2426c89f87010ed2376c486829b01260f24405898913ea5102053c00312da2dba047c07d009603f2045cd7d1a2e07e49478270810b2dbc5b88f4516d902060058075000609fc0ad406b801603cc007c00b001e)) (q (ReplayFast.packedGroup 5 0x46008800f1da2002a008c0010006018428d842b0002000c007800b00c2004c050851b019200443b787711c262ad488a81f7002a043c7d08017001a000c1c180c91102030c24d84a901aa4bfc14e80b900a6019405d4017801a032401080c302be04441c5812b02b6050c0d6801709662d7402983b7054d005e00680790192220408592b70281005600680c90042220406180cb1d520da4108807b015e035a009c001001a000c0058005000e00840fd851b002623dc0ee4013801a095406180c901ea057c1da85310ca6031405e40118002000c00580050012003c003851b0c162ad41878fa102662a5454b898b14a6106c3f4400f8002000c0e640078002001400184148003000c002800f0c261c5400080130142001c40088171a8a10cc086849b02d9001e001800b000a00240098019001e1c5400381dd156a00542318465002216441d74011801a000c0058105002600042fe801103f605c400b807716220a8200cc00d00060014050800f0e2a1df44bb89f30819005e2888532802b00340018005001e028435b86130e2a1df48ff84252431004e00688810002026c038400f801a00a40004007801a000403a8881005217f406480ff095a37bc6c48c7301c2063c09380b88003000c00380610002084c0ee84a11a8a0034061877d01f603dc04382e3214600fc13e88d5071608ec38080230fe600ba000c00b0022001c02b800f156a00544f980050006003400a871501421adc06488810186018400b8123002600040f68e2c8027003406480c302462204008801316ba0da40a4810b25fe040c00c804b258a0824022880509de16040884013814a004c0af811702220a540ad87fb0b0e050a00bc00d00160014004877d0f8600e429a81331eba3daa00ac00d0192030c07781230129003e00680c9018600443be8047001e03ac091809f027d001e001800500c2059c00a81dd08a2001c001800d03ee387407d401580060034002800b020a07dc02d815f01621ac438380150142183407482351462112c7878c6902b50056006815f00fa428c4408011028e14c4000817900262d74090810b0b562012009c00d00fa0302008c021001b002c0018005001201bc00681dd1056005c050803b0036103c0088415039a0a2400981fb006200dc0bb80fd0896164410084971ce2376c4698223094a0532009c0050006002c0088415002e0284037882b001a07741a28e4514c6343400940118006002c00a81f70036005c037801f2a5635dc00882e30e02428c1c5801c803f00fc09b824f0229005600580030029006e005800300de00344158298802f0014005800300de041400681dd002e) (q (ReplayFast.packedGroup 1 0x3c003802103f61dd400880c30a3617f4171803f04fa08ec159801303ba0d147228f371c42298c23184651a1a293c1fc8ec28027003444080c901a1) (ReplayFast.packedGroup 0 0x2000c2948001001a000c002800b0012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472455 : (runProg 6 (evenMask 217) (s2472455,get4 s2472455 0) p2472455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h44 h52 h58 h59 h61 h63 h64 h91 h100 h107 h114 h120 h122 h125 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2753,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z764,Z3707,Z764,Z764⟩,⟨Z1416,Z4153,Z1416,Z1416⟩,Z2035⟩,⟨⟨(R u7 Z285 7),(R u121 (R u91 Z3040 91) 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z947,Z3860,Z947,Z947⟩,Z1518,Z2289⟩,⟨⟨Z450,Z3331,Z450,Z450⟩,⟨(R u70 Z1099 70),Z3954,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1649 1),Z2382⟩,⟨⟨Z613,Z3517,Z613,Z613⟩,⟨Z1270,Z4037,Z1270,Z1270⟩,Z1884,(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u114 Z2797 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z802 1),Z3741,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1445,(R u121 Z2100 121)⟩,⟨⟨(R u71 Z311 71),Z3097,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z3896,Z984,Z984⟩,(R u63 Z1538 63),(R Z2323 u125 125)⟩,⟨⟨(R u43 Z487 43),Z3380,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1139 71),Z3974,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1695,Z2410⟩,⟨⟨(R u6 Z648 6),Z3582,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1309,(R Z4059 u120 120),Z1309,Z1309⟩,(R u6 Z1923 6),(R (R u114 Z2593 114) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z2824 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z856,Z3784,Z856,Z856⟩,(R Z1476 u125 125),Z2150⟩,⟨⟨(R u1 Z376 1),Z3200,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z3914,Z1032,Z1032⟩,Z1589,Z2341⟩,⟨⟨(R Z551 u44 44),Z3425,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1176,Z3994,Z1176,Z1176⟩,(R u43 Z1754 43),Z2464⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,⟨(R u91 Z1369 91),Z4094,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u7 Z1965 7),Z2630⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2883 u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z899,Z3826,Z899,Z899⟩,Z1494,(R (R (R u43 Z2194 43) u44 44) u59 59)⟩,⟨⟨(R u65 Z412 65),Z3306,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1063 6),Z3934,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1625,Z2362⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4016,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1824 u44 44) u52 52),Z2485⟩,⟨⟨(R u71 Z727 71),Z3652,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,Z4117,Z1395,Z1395⟩,(R u71 Z2000 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2761,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z775,Z3713,Z775,Z775⟩,⟨Z1420,(R Z4158 u120 120),Z1420,Z1420⟩,Z2064⟩,⟨⟨(R u7 Z293 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z956,Z3864,Z956,Z956⟩,Z1523,(R Z2301 u61 61)⟩,⟨⟨Z457,Z3339,Z457,Z457⟩,⟨Z1105,Z3958,Z1105,Z1105⟩,(R u1 Z1659 1),(R u43 Z2387 43)⟩,⟨⟨Z622,Z3524,Z622,Z622⟩,⟨Z1286,Z4043,Z1286,Z1286⟩,Z1892,(R u114 Z2570 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2808 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z811 1),Z3749,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1453 u61 61),Z2117⟩,⟨⟨Z315,(R Z3101 u122 122),Z315,Z315⟩,⟨Z998,Z3900,Z998,Z998⟩,(R u63 Z1550 63),(R Z2328 u125 125)⟩,⟨⟨(R u91 Z512 91),Z3386,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1148 71),Z3980,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1718 u50 50),(R Z2432 u127 127)⟩,⟨⟨Z656,Z3589,Z656,Z656⟩,⟨(R Z1319 u122 122),(R Z4078 u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),Z2613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2853 u120 120) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z3791,Z872,Z872⟩,(R Z1480 u125 125),Z2158⟩,⟨⟨(R u1 Z383 1),(R (R Z3207 u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z3918,Z1039,Z1039⟩,Z1595,Z2346⟩,⟨⟨Z555,Z3434,Z555,Z555⟩,⟨Z1186,Z4000,Z1186,Z1186⟩,Z1784,Z2469⟩,⟨⟨(R u7 Z697 7),Z3617,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1373 91),Z4099,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u7 Z1973 7),Z2644⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2927 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z922 u27 27),Z3830,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1500,Z2262⟩,⟨⟨Z425,(R (R Z3314 u120 120) u127 127),Z425,Z425⟩,⟨(R u6 Z1071 6),Z3940,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1630,Z2367⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4021,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1858,(R u57 Z2499 57)⟩,⟨⟨Z735,Z3658,Z735,Z735⟩,⟨(R u91 Z1404 91),Z4121,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2005,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2776 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z784,Z3719,Z784,Z784⟩,⟨Z1429,(R Z4163 u120 120),Z1429,Z1429⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 Z297 7),Z3083,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z973 u52 52),Z3874,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1529,Z2306⟩,⟨⟨Z466,Z3353,Z466,Z466⟩,⟨(R u7 Z1118 7),Z3964,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1675 65),(R u63 Z2392 63)⟩,⟨⟨(R Z631 u69 69),Z3550,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1293 u58 58),Z4049,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1905,(R u114 Z2579 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2814 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z828 65),Z3760,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1457,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3178,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3904,Z1003,Z1003⟩,Z1563,Z2332⟩,⟨⟨Z529,Z3408,Z529,Z529⟩,⟨(R u71 Z1155 71),Z3984,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u114 Z1736 114),Z2439⟩,⟨⟨(R u70 Z668 70),Z3596,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1355 91),Z4084,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u70 Z1946 70),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨Z163,(R (R Z2857 u120 120) u127 127),Z163,Z163⟩,⟨(R u114 Z878 114),Z3805,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1485,(R Z2167 u122 122)⟩,⟨⟨(R u65 Z396 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3924,Z1048,Z1048⟩,(R Z1611 u64 64),Z2353⟩,⟨⟨Z560,Z3441,Z560,Z560⟩,⟨Z1191,Z4006,Z1191,Z1191⟩,Z1800,Z2476⟩,⟨⟨(R u7 Z704 7),Z3623,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1387,(R Z4105 u100 100),Z1387,Z1387⟩,(R u7 Z1978 7),(R u114 Z2677 114)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2937 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z928,Z3835,Z928,Z928⟩,Z1509,(R (R Z2271 u100 100) u107 107)⟩,⟨⟨Z433,Z3319,Z433,Z433⟩,⟨(R u6 Z1077 6),Z3944,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1635,Z2372⟩,⟨⟨Z590,Z3501,Z590,Z590⟩,⟨(R u121 Z1251 121),Z4027,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z749,Z3665,Z749,Z749⟩,⟨(R u91 Z1408 91),(R Z4136 u120 120),(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2017,Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u114 Z2786 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z792,Z3733,Z792,Z792⟩,Z1436,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z303 71),Z3087,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z977 u52 52),Z3878,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1533,Z2313⟩,⟨⟨Z472,Z3373,Z472,Z472⟩,⟨(R u7 Z1126 7),Z3970,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1684 65),(R u63 Z2396 63)⟩,⟨⟨(R u6 Z641 6),Z3566,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z4054,Z1297,Z1297⟩,(R u6 Z1915 6),(R (R u114 Z2588 114) u122 122)⟩⟩,⟨⟨⟨Z88,Z2819,Z88,Z88⟩,⟨(R u65 Z835 65),Z3764,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1465,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z3908,Z1022,Z1022⟩,(R u91 Z1572 91),Z2336⟩,⟨⟨Z538,Z3415,Z538,Z538⟩,⟨Z1168,Z3990,Z1168,Z1168⟩,(R u43 Z1748 43),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3608,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1359 91),Z4088,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u70 Z1951 70),Z2626⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2875,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u114 Z886 114),Z3817,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1490,(R u43 Z2185 43)⟩,⟨⟨(R u65 Z405 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3930,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1617,Z2358⟩,⟨⟨Z566,Z3452,Z566,Z566⟩,⟨(R Z1213 u120 120),Z4010,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R (R Z1820 u44 44) u52 52),Z2480⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1391,(R Z4110 u100 100),Z1391,Z1391⟩,(R u71 Z1993 71),Z2700⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2944 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u91 Z935 91),Z3841,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1513,Z2278⟩,⟨⟨Z442,Z3323,Z442,Z442⟩,⟨(R u70 Z1091 70),Z3948,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1639,Z2378⟩,⟨⟨(R Z602 u5 5),Z3510,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4032,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1879,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z758,Z3684,Z758,Z758⟩,⟨Z1412,Z4142,Z1412,Z1412⟩,Z2025,(R Z2748 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2755,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,Z3708,Z768,Z768⟩,⟨Z1417,(R Z4154 u120 120),Z1417,Z1417⟩,Z2039⟩,⟨⟨(R u7 Z286 7),Z3052,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,Z3861,Z951,Z951⟩,Z1519,(R Z2297 u61 61)⟩,⟨⟨Z451,Z3333,Z451,Z451⟩,⟨(R u70 Z1100 70),(R Z3955 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1650 1),(R u43 Z2383 43)⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,⟨Z1274,Z4039,Z1274,Z1274⟩,Z1886,(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2803 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z804 1),Z3742,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1450 u61 61),(R u121 Z2107 121)⟩,⟨⟨(R u71 Z312 71),Z3098,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z3897,Z986,Z986⟩,(R u63 Z1543 63),(R Z2325 u125 125)⟩,⟨⟨(R Z495 u27 27),Z3382,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1142 71),Z3975,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,Z2412⟩,⟨⟨(R u6 Z650 6),Z3583,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,(R u6 Z1924 6),Z2594⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z868 u50 50),Z3786,(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1477 u125 125),Z2152⟩,⟨⟨(R u1 Z377 1),Z3204,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,(R Z3915 u100 100),Z1034,Z1034⟩,Z1590,Z2342⟩,⟨⟨(R Z552 u44 44),Z3427,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1178,Z3997,Z1178,Z1178⟩,(R u43 Z1760 43),Z2465⟩,⟨⟨(R u7 Z691 7),Z3614,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1370 91),Z4096,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u7 Z1967 7),Z2641⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z2884 u52 52) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z902,Z3827,Z902,Z902⟩,Z1496,(R (R (R u43 Z2195 43) u44 44) u59 59)⟩,⟨⟨Z417,Z3309,Z417,Z417⟩,⟨(R u6 Z1065 6),Z3935,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1626,Z2363⟩,⟨⟨Z575,Z3475,Z575,Z575⟩,⟨(R u57 Z1225 57),Z4018,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1825 u44 44) u52 52),Z2486⟩,⟨⟨(R u71 Z729 71),Z3653,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1400 u27 27),Z4118,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z2002 71),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,Z3715,Z777,Z777⟩,⟨Z1421,Z4159,Z1421,Z1421⟩,(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u7 Z294 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z962,Z3866,Z962,Z962⟩,Z1525,(R Z2302 u61 61)⟩,⟨⟨Z459,Z3341,Z459,Z459⟩,⟨Z1110,Z3961,Z1110,Z1110⟩,Z1661,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨Z625,Z3534,Z625,Z625⟩,⟨Z1290,(R Z4044 u120 120),Z1290,Z1290⟩,Z1895,(R u114 Z2571 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z2811 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z3756,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1454 u61 61),Z2122⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3102 u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3901,Z1000,Z1000⟩,(R Z1555 u27 27),Z2329⟩,⟨⟨(R Z522 u107 107),Z3388,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1150 71),Z3981,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1724,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u70 Z661 70),Z3591,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4079,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨Z141,(R (R Z2854 u120 120) u127 127),Z141,Z141⟩,⟨Z873,Z3792,Z873,Z873⟩,Z1481,Z2161⟩,⟨⟨(R u1 Z385 1),(R (R Z3209 u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z3921,Z1041,Z1041⟩,Z1601,Z2348⟩,⟨⟨Z556,Z3436,Z556,Z556⟩,⟨Z1187,Z4003,Z1187,Z1187⟩,(R (R Z1794 u100 100) u107 107),Z2471⟩,⟨⟨(R u7 Z700 7),Z3619,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1374 91),Z4100,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u7 Z1974 7),Z2645⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2928 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z924 u27 27),Z3831,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1502,Z2265⟩,⟨⟨Z427,(R (R Z3315 u120 120) u127 127),Z427,Z427⟩,⟨(R u6 Z1073 6),Z3941,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1631,Z2368⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,⟨(R Z1237 u27 27),Z4023,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1860,(R u57 Z2502 57)⟩,⟨⟨Z739,Z3660,Z739,Z739⟩,⟨(R u91 Z1405 91),Z4132,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2011,(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2778 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z786,Z3721,Z786,Z786⟩,⟨Z1430,Z4165,Z1430,Z1430⟩,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3084,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z974 u52 52),Z3875,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1530,Z2307⟩,⟨⟨Z468,Z3357,Z468,Z468⟩,⟨(R u7 Z1120 7),Z3967,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),(R u43 Z2393 43)⟩,⟨⟨Z633,Z3555,Z633,Z633⟩,⟨(R Z1294 u58 58),Z4050,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1909 6),(R u114 Z2580 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2815 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z830 65),Z3761,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1459,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3905,Z1004,Z1004⟩,(R u91 Z1565 91),Z2333⟩,⟨⟨Z530,Z3410,Z530,Z530⟩,⟨(R u71 Z1156 71),Z3987,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1741 u100 100),Z2450⟩,⟨⟨(R u70 Z670 70),Z3598,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1356 91),Z4085,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨Z164,Z2862,Z164,Z164⟩,⟨(R u114 Z880 114),Z3806,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1486,(R Z2168 u122 122)⟩,⟨⟨(R u65 Z399 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3927,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1612 u64 64),Z2354⟩,⟨⟨Z562,Z3443,Z562,Z562⟩,⟨Z1194,(R Z4007 u120 120),Z1194,Z1194⟩,Z1803,Z2477⟩,⟨⟨(R u7 Z706 7),Z3632,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1388,(R Z4107 u100 100),Z1388,Z1388⟩,Z1979,Z2682⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2938 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u91 Z929 91),Z3837,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1510,(R (R Z2273 u100 100) u107 107)⟩,⟨⟨Z434,Z3320,Z434,Z434⟩,⟨Z1079,Z3945,Z1079,Z1079⟩,Z1636,Z2374⟩,⟨⟨Z596,Z3505,Z596,Z596⟩,⟨(R u121 Z1252 121),(R Z4028 u120 120),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),(R Z2511 u50 50)⟩,⟨⟨Z751,Z3666,Z751,Z751⟩,⟨(R u91 Z1409 91),Z4137,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2019,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z795 1),Z3735,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1439,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z308 71),Z3088,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z979,Z3879,Z979,Z979⟩,Z1534,Z2315⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨(R u7 Z1127 7),(R Z3971 u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1687,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z642 6),Z3568,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1301,Z4055,Z1301,Z1301⟩,(R u6 Z1918 6),(R (R u114 Z2589 114) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z2820 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z840,Z3767,Z840,Z840⟩,Z1466,Z2144⟩,⟨⟨Z368,(R (R Z3184 u58 58) u64 64),Z368,Z368⟩,⟨(R Z1025 u5 5),Z3911,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1584 u127 127),Z2337⟩,⟨⟨Z539,Z3417,Z539,Z539⟩,⟨Z1170,(R Z3991 u100 100),Z1170,Z1170⟩,Z1749,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3609,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1360 91),(R Z4090 u100 100),(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z1952,Z2627⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z2880 u52 52) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u114 Z889 114),Z3823,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1491,(R u43 Z2188 43)⟩,⟨⟨(R u65 Z408 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),(R Z3931 u120 120),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1620,Z2359⟩,⟨⟨Z568,Z3456,Z568,Z568⟩,⟨(R Z1214 u120 120),Z4011,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1821 u44 44),Z2482⟩,⟨⟨(R u71 Z721 71),Z3642,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1392,(R Z4111 u100 100),Z1392,Z1392⟩,(R u71 Z1994 71),Z2703⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z937,Z3854,Z937,Z937⟩,Z1514,Z2280⟩,⟨⟨Z443,Z3324,Z443,Z443⟩,⟨(R u70 Z1093 70),Z3951,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,Z2379⟩,⟨⟨Z609,Z3512,Z609,Z609⟩,⟨(R u121 Z1260 121),Z4034,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z760,Z3689,Z760,Z760⟩,⟨Z1413,(R Z4143 u120 120),Z1413,Z1413⟩,Z2028,(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,Z3710,Z771,Z771⟩,⟨Z1418,Z4155,Z1418,Z1418⟩,(R (R Z2060 u100 100) u120 120)⟩,⟨⟨(R u7 Z287 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z953,Z3862,Z953,Z953⟩,Z1520,(R Z2299 u61 61)⟩,⟨⟨Z453,Z3335,Z453,Z453⟩,⟨(R u70 Z1102 70),(R Z3956 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1653 1),Z2384⟩,⟨⟨Z618,Z3521,Z618,Z618⟩,⟨Z1275,Z4040,Z1275,Z1275⟩,Z1889,(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z806 1),Z3743,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1451 u61 61),(R u121 Z2109 121)⟩,⟨⟨(R u71 Z313 71),(R Z3099 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z3898,Z990,Z990⟩,(R u63 Z1544 63),(R Z2326 u125 125)⟩,⟨⟨(R u91 Z503 91),Z3384,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1144 71),Z3976,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u6 Z651 6),Z3585,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1317 u122 122),Z4061,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1925 6),Z2606⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2844,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z870 u50 50),Z3787,(R Z870 u50 50),(R Z870 u50 50)⟩,(R Z1478 u125 125),Z2154⟩,⟨⟨(R u1 Z379 1),(R (R Z3205 u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,(R Z3916 u100 100),Z1035,Z1035⟩,Z1592,Z2343⟩,⟨⟨(R Z553 u44 44),Z3432,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1181,Z3998,Z1181,Z1181⟩,(R u43 Z1763 43),Z2467⟩,⟨⟨(R u7 Z694 7),Z3615,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1371 91),Z4097,(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u7 Z1968 7),Z2642⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2885 u52 52) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z905,Z3828,Z905,Z905⟩,Z1497,(R (R u43 Z2196 43) u59 59)⟩,⟨⟨Z421,(R (R Z3311 u120 120) u127 127),Z421,Z421⟩,⟨(R u6 Z1067 6),Z3936,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1628,Z2365⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,⟨(R u57 Z1226 57),Z4019,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2487⟩,⟨⟨(R u71 Z730 71),Z3654,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u91 Z1402 91),(R Z4119 u120 120),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2003 71),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z3716,Z778,Z778⟩,⟨Z1427,Z4160,Z1427,Z1427⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z965,Z3868,Z965,Z965⟩,Z1526,Z2303⟩,⟨⟨Z460,Z3351,Z460,Z460⟩,⟨(R u7 Z1113 7),Z3962,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),(R u43 Z2389 43)⟩,⟨⟨(R Z627 u69 69),Z3545,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),Z4045,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),(R u114 Z2573 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2812,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z3758,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1455,Z2124⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3902,Z1001,Z1001⟩,(R u91 Z1561 91),Z2330⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,⟨(R u71 Z1152 71),Z3982,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u114 Z1725 114),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u70 Z664 70),Z3593,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4081,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨Z161,(R Z2855 u120 120),Z161,Z161⟩,⟨(R u114 Z875 114),Z3801,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1482,(R Z2164 u122 122)⟩,⟨⟨(R u1 Z386 1),(R Z3210 u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z3922,Z1043,Z1043⟩,(R Z1609 u64 64),Z2350⟩,⟨⟨Z557,Z3437,Z557,Z557⟩,⟨Z1189,Z4004,Z1189,Z1189⟩,(R (R Z1796 u100 100) u107 107),Z2473⟩,⟨⟨(R u7 Z701 7),Z3620,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,(R Z4102 u100 100),Z1375,Z1375⟩,(R u7 Z1976 7),Z2646⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z925,Z3832,Z925,Z925⟩,Z1506,Z2268⟩,⟨⟨Z428,Z3317,Z428,Z428⟩,⟨(R u6 Z1074 6),Z3942,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1632,Z2369⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4024,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1863,(R u57 Z2503 57)⟩,⟨⟨Z745,Z3661,Z745,Z745⟩,⟨(R u91 Z1406 91),Z4134,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2014,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u114 Z2784 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z3722,Z787,Z787⟩,Z1431,(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u71 Z301 71),Z3085,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z975 u52 52),Z3876,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1531,Z2309⟩,⟨⟨Z469,Z3359,Z469,Z469⟩,⟨(R u7 Z1122 7),Z3968,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨(R u6 Z635 6),Z3563,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),(R Z4051 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),(R u114 Z2583 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2817 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u65 Z832 65),Z3762,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1460,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1009,Z3906,Z1009,Z1009⟩,(R u91 Z1566 91),Z2334⟩,⟨⟨Z532,Z3412,Z532,Z532⟩,⟨Z1158,Z3988,Z1158,Z1158⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1357 91),(R Z4086 u120 120),(R u91 Z1357 91),(R u91 Z1357 91)⟩,(R u70 Z1949 70),Z2624⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2863,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z882,Z3811,Z882,Z882⟩,Z1487,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z402 65),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3928,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1613 u64 64),Z2356⟩,⟨⟨Z563,Z3445,Z563,Z563⟩,⟨Z1200,(R Z4008 u120 120),Z1200,Z1200⟩,Z1806,Z2478⟩,⟨⟨(R u71 Z714 71),Z3633,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,(R Z4108 u100 100),Z1389,Z1389⟩,(R u71 Z1988 71),(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2942 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z931,Z3839,Z931,Z931⟩,Z1511,(R (R Z2274 u100 100) u107 107)⟩,⟨⟨Z437,Z3321,Z437,Z437⟩,⟨(R u70 Z1086 70),Z3946,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1637,Z2376⟩,⟨⟨Z599,Z3508,Z599,Z599⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4029,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1876 u5 5),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z752,Z3670,Z752,Z752⟩,⟨(R u91 Z1410 91),Z4138,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2022,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z798 1),Z3737,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1440,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z309 71),Z3095,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z980,Z3881,Z980,Z980⟩,Z1536,Z2317⟩,⟨⟨(R u43 Z478 43),Z3376,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1129 7),(R Z3972 u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R u6 Z644 6),Z3569,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1303,Z4057,Z1303,Z1303⟩,(R u6 Z1920 6),(R (R u114 Z2591 114) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2821 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z845,Z3769,Z845,Z845⟩,Z1468,Z2145⟩,⟨⟨(R u1 Z370 1),Z3198,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3912,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,Z2339⟩,⟨⟨(R Z549 u44 44),Z3422,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1172,(R Z3992 u100 100),Z1172,Z1172⟩,(R u43 Z1751 43),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3610,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1362 91),Z4091,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z1958,Z2628⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2881 u52 52) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z892,Z3824,Z892,Z892⟩,Z1492,(R (R (R u43 Z2191 43) u44 44) u59 59)⟩,⟨⟨(R u65 Z409 65),Z3302,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1057,(R Z3932 u120 120),Z1057,Z1057⟩,Z1622,Z2360⟩,⟨⟨Z569,Z3469,Z569,Z569⟩,⟨(R Z1215 u120 120),Z4012,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1822 u52 52),Z2483⟩,⟨⟨(R u71 Z723 71),Z3645,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1393,Z4114,Z1393,Z1393⟩,(R u71 Z1997 71),Z2704⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3027 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u91 Z939 91),Z3858,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1516,Z2283⟩,⟨⟨Z446,Z3327,Z446,Z446⟩,⟨(R u70 Z1095 70),Z3952,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z610,Z3514,Z610,Z610⟩,⟨(R u121 Z1261 121),Z4035,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,(R u121 Z2525 121)⟩,⟨⟨Z761,Z3690,Z761,Z761⟩,⟨Z1414,Z4144,Z1414,Z1414⟩,Z2033,(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z772,Z3712,Z772,Z772⟩,⟨Z1419,Z4156,Z1419,Z1419⟩,(R (R Z2063 u100 100) u120 120)⟩,⟨⟨(R u7 Z292 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z954,Z3863,Z954,Z954⟩,Z1522,(R Z2300 u61 61)⟩,⟨⟨Z454,Z3337,Z454,Z454⟩,⟨(R u70 Z1103 70),Z3957,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1656 1),(R u63 Z2385 63)⟩,⟨⟨Z619,Z3522,Z619,Z619⟩,⟨Z1277,Z4042,Z1277,Z1277⟩,Z1890,(R u114 Z2568 114)⟩⟩,⟨⟨⟨Z35,Z2807,Z35,Z35⟩,⟨(R u1 Z808 1),Z3746,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1452 u61 61),(R Z2112 u107 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3100 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z3899,Z992,Z992⟩,(R u63 Z1549 63),(R Z2327 u125 125)⟩,⟨⟨(R u91 Z506 91),Z3385,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1146 71),Z3979,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1716 u50 50),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R u6 Z653 6),Z3586,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1318 u122 122),Z4077,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),Z2607⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2845,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z871 u50 50),Z3789,(R Z871 u50 50),(R Z871 u50 50)⟩,(R Z1479 u125 125),Z2156⟩,⟨⟨(R u1 Z382 1),(R (R Z3206 u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z3917,Z1037,Z1037⟩,Z1593,Z2345⟩,⟨⟨Z554,Z3433,Z554,Z554⟩,⟨Z1184,Z3999,Z1184,Z1184⟩,Z1769,Z2468⟩,⟨⟨(R u7 Z695 7),Z3616,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1372 91),(R Z4098 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u7 Z1971 7),Z2643⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2926 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z919 u27 27),Z3829,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1499,Z2261⟩,⟨⟨Z424,(R (R Z3312 u120 120) u127 127),Z424,Z424⟩,⟨(R u6 Z1069 6),Z3939,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1629,Z2366⟩,⟨⟨Z577,Z3489,Z577,Z577⟩,⟨(R u57 Z1234 57),(R Z4020 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1857,Z2488⟩,⟨⟨(R u71 Z732 71),Z3656,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u91 Z1403 91),Z4120,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2004 71),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z781,Z3718,Z781,Z781⟩,⟨Z1428,(R Z4162 u120 120),Z1428,Z1428⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z972,Z3873,Z972,Z972⟩,Z1528,Z2304⟩,⟨⟨Z463,Z3352,Z463,Z463⟩,⟨(R u7 Z1116 7),Z3963,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),(R u63 Z2390 63)⟩,⟨⟨(R Z628 u69 69),Z3546,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),Z4046,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),(R u114 Z2577 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2813,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z826 65),Z3759,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1456,Z2135⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3158,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3903,Z1002,Z1002⟩,Z1562,Z2331⟩,⟨⟨Z528,Z3403,Z528,Z528⟩,⟨(R u71 Z1153 71),Z3983,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u114 Z1727 114),Z2435⟩,⟨⟨(R u70 Z667 70),Z3595,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1350 91),Z4082,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1944 70),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨Z162,(R (R Z2856 u120 120) u127 127),Z162,Z162⟩,⟨Z876,Z3803,Z876,Z876⟩,Z1483,(R Z2166 u122 122)⟩,⟨⟨Z391,(R u63 Z3231 63),Z391,Z391⟩,⟨Z1045,Z3923,Z1045,Z1045⟩,(R Z1610 u64 64),Z2351⟩,⟨⟨Z559,Z3439,Z559,Z559⟩,⟨Z1190,Z4005,Z1190,Z1190⟩,(R (R Z1797 u100 100) u107 107),Z2475⟩,⟨⟨(R u7 Z703 7),Z3621,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,(R Z4104 u100 100),Z1386,Z1386⟩,(R u7 Z1977 7),(R u114 Z2675 114)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2936 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u91 Z926 91),Z3833,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1508,(R (R Z2270 u100 100) u107 107)⟩,⟨⟨Z431,Z3318,Z431,Z431⟩,⟨(R u6 Z1076 6),Z3943,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1634,Z2371⟩,⟨⟨Z586,Z3500,Z586,Z586⟩,⟨(R u121 Z1249 121),Z4026,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1869,(R u57 Z2505 57)⟩,⟨⟨Z746,Z3663,Z746,Z746⟩,⟨(R u91 Z1407 91),Z4135,(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2016,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u114 Z2785 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,Z3724,Z789,Z789⟩,Z1434,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u71 Z302 71),Z3086,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z976 u52 52),Z3877,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1532,Z2311⟩,⟨⟨Z471,Z3372,Z471,Z471⟩,⟨(R u7 Z1124 7),Z3969,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1681 65),(R u43 Z2395 43)⟩,⟨⟨(R u6 Z638 6),Z3564,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1296,Z4052,Z1296,Z1296⟩,(R u6 Z1914 6),(R u114 Z2586 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u65 Z834 65),Z3763,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1462,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3907,Z1013,Z1013⟩,(R u91 Z1571 91),Z2335⟩,⟨⟨Z533,Z3413,Z533,Z533⟩,⟨Z1163,Z3989,Z1163,Z1163⟩,Z1747,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3606,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1358 91),Z4087,(R u91 Z1358 91),(R u91 Z1358 91)⟩,(R u70 Z1950 70),Z2625⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2869,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u114 Z884 114),Z3816,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1488,(R u43 Z2183 43)⟩,⟨⟨(R u65 Z403 65),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z3929,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1616,Z2357⟩,⟨⟨Z565,Z3446,Z565,Z565⟩,⟨(R Z1212 u120 120),Z4009,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1812,Z2479⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1390,(R (R Z4109 u100 100) u120 120),Z1390,Z1390⟩,(R u71 Z1991 71),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2943 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u91 Z933 91),Z3840,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1512,Z2276⟩,⟨⟨Z440,Z3322,Z440,Z440⟩,⟨(R u70 Z1089 70),Z3947,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1638,Z2377⟩,⟨⟨(R Z601 u5 5),Z3509,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4030,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1877 u5 5),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z755,Z3680,Z755,Z755⟩,⟨(R u91 Z1411 91),Z4141,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2023,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u114 Z2796 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z800 1),Z3739,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1442,(R u121 Z2098 121)⟩,⟨⟨(R u71 Z310 71),Z3096,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z3895,Z981,Z981⟩,Z1537,Z2320⟩,⟨⟨(R u43 Z481 43),Z3378,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1130 7),Z3973,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1694,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R u6 Z647 6),Z3570,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1306,Z4058,Z1306,Z1306⟩,(R u6 Z1921 6),(R (R u114 Z2592 114) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z847,Z3773,Z847,Z847⟩,Z1471,Z2148⟩,⟨⟨(R u1 Z373 1),Z3199,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1030 u5 5),Z3913,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1588,Z2340⟩,⟨⟨(R Z550 u44 44),Z3424,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1174,Z3993,Z1174,Z1174⟩,Z1752,Z2462⟩,⟨⟨Z682,Z3611,Z682,Z682⟩,⟨(R u91 Z1366 91),Z4093,(R u91 Z1366 91),(R u91 Z1366 91)⟩,(R u7 Z1962 7),Z2629⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2882 u52 52),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z898,Z3825,Z898,Z898⟩,Z1493,(R (R (R u43 Z2193 43) u44 44) u59 59)⟩,⟨⟨(R u65 Z411 65),Z3303,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z3933,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1623,Z2361⟩,⟨⟨Z572,Z3470,Z572,Z572⟩,⟨Z1216,Z4015,Z1216,Z1216⟩,(R (R Z1823 u44 44) u52 52),Z2484⟩,⟨⟨(R u71 Z726 71),Z3651,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1394,Z4115,Z1394,Z1394⟩,(R u71 Z1999 71),Z2706⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 (R u91 Z3029 91) 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u91 Z942 91),Z3859,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1517,Z2287⟩,⟨⟨Z448,Z3328,Z448,Z448⟩,⟨(R u70 Z1097 70),Z3953,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1647 1),Z2381⟩,⟨⟨Z612,Z3515,Z612,Z612⟩,⟨Z1269,(R Z4036 u100 100),Z1269,Z1269⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨Z763,Z3696,Z763,Z763⟩,⟨Z1415,Z4145,Z1415,Z1415⟩,Z2034,(R Z2752 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472455 ok2472455)
