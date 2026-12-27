import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2457215 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 98967590576260) (lf 138553498501216) (lf 98967590576260) (lf 98967590576260)) (lf 12101424440460528091144) (lf 1013431976714764448)) (node (node (lf 385055) (lf 3473785) (lf 385055) (lf 385055)) (lf 12819243183) (lf 1712209) (lf 139104127639757)) (node (node (lf 2080579607) (lf 12482723847) (lf 2080579607) (lf 2080579607)) (lf 66524279119913) (lf 9076798002144061571222) (lf 139104060407996)) (node (node (lf 12684861589) (lf 589864) (lf 12684861589) (lf 12684861589)) (lf 17114325151) (lf 139103322218653) (lf 3195163))) (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 129207314800843) (lf 59930162520133)) (node (node (lf 401425) (lf 3506559) (lf 401425) (lf 401425)) (lf 434227) (lf 5839151171) (lf 17114718383)) (node (node (lf 31338296188951) (lf 983047) (lf 31338296188951) (lf 31338296188951)) (lf 103916399583387) (lf 12765570287955625001034) (lf 70927023841377)) (node (node (lf 10805829783) (lf 12080414772) (lf 10805829783) (lf 10805829783)) (lf 103366442483872) (lf 52232909938767) (lf 3506473))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 7315628109) (lf 59930565173323)) (node (node (lf 10134659219) (lf 12482723845) (lf 10134659219) (lf 10134659219)) (lf 33538661834789) (lf 51132995625029) (lf 679987)) (node (node (lf 32437673631771) (lf 14227767313) (lf 32437673631771) (lf 32437673631771)) (lf 11658617006051033448476) (lf 1810525) (lf 3482023)) (node (node (lf 15100813471) (lf 14362001480) (lf 15100813471) (lf 15100813471)) (lf 8338874188302428700867) (lf 140202833862815) (lf 3408183))) (node (node (node (lf 1286289) (lf 3211631) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 83418980732527781374738436) (lf 983045) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228325399) (lf 972894631594852500) (lf 206716776947768)) (node (node (lf 2214830107) (lf 17046683665) (lf 2214830107) (lf 2214830107)) (lf 139100905971885) (lf 68725718556701) (lf 3293455)) (node (node (lf 12013854883) (lf 119861129461846) (lf 12013854883) (lf 12013854883)) (lf 954875284410613892) (lf 12987084341976450695248) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3162451) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 16912449636) (lf 3154452519) (lf 3154452519)) (lf 1663051) (lf 1859683)) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 12396576851988690042896) (lf 1135037413930401964)) (node (node (lf 5838659603) (lf 14227767303) (lf 5838659603) (lf 5838659603)) (lf 12416614552) (lf 123709622509781) (lf 1720445434923434078)) (node (node (lf 1302559) (lf 15033172008) (lf 1302559) (lf 1302559)) (lf 12819341497) (lf 9298167940976811278492) (lf 3211553))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 1053962173398221003) (lf 1603340847750594628)) (node (node (lf 1450129) (lf 1089543) (lf 1450129) (lf 1450129)) (lf 483379) (lf 102157552558725185994768402) (lf 140203773485263)) (node (node (lf 10330428896601853558792) (lf 17046683655) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855787295844221082) (lf 12765570287405265141786) (lf 3162371)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 5570601027) (lf 69825364451359) (lf 3178801))) (node (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234859) (lf 15906480331) (lf 61030076801067)) (node (node (lf 12013723795) (lf 14227767301) (lf 12013723795) (lf 12013723795)) (lf 11363464596172608782372) (lf 1531274456545771588) (lf 2023603)) (node (node (lf 10404224882845128286226) (lf 14630469649) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107357) (lf 53332555816989) (lf 3178761)) (node (node (lf 15100813465) (lf 15704342600) (lf 15100813465) (lf 15100813465)) (lf 46734412128323) (lf 140202699612367) (lf 3522871))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 6375989319) (lf 68726792478821)) (node (node (lf 99516071190675) (lf 17046683653) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103820822) (lf 52232641470487) (lf 70926889492541)) (node (node (lf 2214830101) (lf 102264782405656) (lf 2214830101) (lf 2214830101)) (lf 4228341807) (lf 123709890977997) (lf 3178773)) (node (node (lf 29139809902627) (lf 14362280022) (lf 29139809902627) (lf 29139809902627)) (lf 47834058006599) (lf 12987084341976316379168) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 95668720124038) (lf 139653681234026) (lf 95668720124038) (lf 95668720124038)) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 1695879) (lf 3441021) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 15101206733) (lf 1648378493627121710)) (node (node (lf 118208171548823) (lf 14630469639) (lf 118208171548823) (lf 118208171548823)) (lf 34638576115739) (lf 123159866687700) (lf 140204310257855)) (node (node (lf 6375612447) (lf 16912449576) (lf 6375612447) (lf 6375612447)) (lf 12819308705) (lf 53332690034775) (lf 3457315))) (node (node (node (lf 1351813) (lf 3277149) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 5167996997) (lf 1859783)) (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 14295916691) (lf 16040730801)) (node (node (lf 119309428007061) (lf 327697) (lf 119309428007061) (lf 119309428007061)) (lf 1548349) (lf 122610245066907) (lf 3227907)) (node (node (lf 14966841503) (lf 119859250413626) (lf 14966841503) (lf 14966841503)) (lf 6644359235) (lf 123710025195735) (lf 3309873))) (node (node (node (lf 368657) (lf 3539301) (lf 368657) (lf 368657)) (lf 4094009381) (lf 14832738501) (lf 13355938164705535279146)) (node (node (lf 29138736029715) (lf 14630469637) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608667668) (lf 121510599237843) (lf 135255098540210)) (node (node (lf 102814874558611) (lf 819217) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 68725718605901) (lf 3244301)) (node (node (lf 2885984291) (lf 117661971955796) (lf 2885984291) (lf 2885984291)) (lf 55530505183301) (lf 9371954918371161194702) (lf 3178813))) (node (node (node (lf 1679533) (lf 3473779) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 14966989007) (lf 68726792478765)) (node (node (lf 117108525703317) (lf 1105937) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 1540278906820018198) (lf 1711438235534458940)) (node (node (lf 6241361941) (lf 123155503644696) (lf 6241361941) (lf 6241361941)) (lf 69823216705567) (lf 139103053766869) (lf 3211543)) (node (node (lf 55528357437477) (lf 14630551642) (lf 55528357437477) (lf 55528357437477)) (lf 14430036163) (lf 123710025179345) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (lf 10920724715757726105608) (lf 129206375243971) (lf 1859779)) (node (node (lf 927837191354318982) (lf 3359103) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 6107603027) (lf 2089199)) (node (node (lf 963857191810515078) (lf 819207) (lf 963857191810515078) (lf 963857191810515078)) (lf 11584825526706189451290) (lf 1794139) (lf 140204243140798)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 104466222612656) (lf 69825498701911) (lf 3211559))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 6241787981) (lf 1108016365385072806)) (node (node (lf 3422740499) (lf 327685) (lf 3422740499) (lf 3422740499)) (lf 12550824099) (lf 14698569923) (lf 1712305)) (node (node (lf 7969822186296669536392) (lf 12482723857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860077) (lf 999920078253867162) (lf 3326211)) (node (node (lf 53328528777241) (lf 12483231802) (lf 53328528777241) (lf 53328528777241)) (lf 13624713411) (lf 123710025162959) (lf 3473717))) (node (node (node (lf 630789) (lf 3457387) (lf 630789) (lf 630789)) (lf 11611234469) (lf 1695823) (lf 130307900137643)) (node (node (lf 46731190542357) (lf 819205) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571348) (lf 121510330671253) (lf 25233981561)) (node (node (lf 120409073868947) (lf 983057) (lf 120409073868947) (lf 120409073868947)) (lf 12685058205) (lf 53332555767837) (lf 3162383)) (node (node (lf 87650737709102135901454371) (lf 128657088397396) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 97926681079912863791333380) (lf 9371954918370892693662) (lf 3162431))) (node (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 7449468967) (lf 14966972615) (lf 13429788191944845393964)) (node (node (lf 7822122132367603810436) (lf 327687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825541145) (lf 135804250415255) (lf 139104127525053)) (node (node (lf 12684861595) (lf 138548666662936) (lf 12684861595) (lf 12684861595)) (lf 12819325103) (lf 123709890928845) (lf 3424537)) (node (node (lf 88255274414894044026257412) (lf 139652607492186) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 40136939708425) (lf 123709890896033) (lf 3162443))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (lf 1477220814650114056) (lf 1013431976714698912)) (node (node (lf 647199) (lf 3506553) (lf 647199) (lf 647199)) (lf 16040468655) (lf 53331750412365) (lf 139104127639725)) (node (node (lf 47830836387863) (lf 12483354682) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119897) (lf 9076770979996205891734) (lf 139104060407996)) (node (node (lf 14832345237) (lf 14227767336) (lf 14832345237) (lf 14832345237)) (lf 140200551866543) (lf 139103053717709) (lf 3244315))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (lf 58827831894059) (lf 129207314768067) (lf 59930162520101)) (node (node (lf 663569) (lf 3277185) (lf 663569) (lf 663569)) (lf 3959857203) (lf 5839151123) (lf 17114718443)) (node (node (lf 18143619751945) (lf 1106040) (lf 18143619751945) (lf 18143619751945)) (lf 105015911276715) (lf 12765570287955625000986) (lf 70927023808609)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 1597507) (lf 69825364451415) (lf 3522857))) (node (node (node (lf 1368199) (lf 3260771) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 14027432139) (lf 59930565173291)) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 51132995624981) (lf 203416228479026)) (node (node (lf 50031738724379) (lf 14228267092) (lf 50031738724379) (lf 50031738724379)) (lf 11658900734477227884572) (lf 53332555817045) (lf 3514795)) (node (node (lf 10805813401) (lf 14630469704) (lf 10805813401) (lf 10805813401)) (lf 1613893) (lf 122610245099727) (lf 3424567))) (node (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 5302214727) (lf 1062978719843958954)) (node (node (lf 83418980840616371454885892) (lf 1089656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228276247) (lf 990909030104334484) (lf 206716776947768)) (node (node (lf 1946378261) (lf 17046839422) (lf 1946378261) (lf 1946378261)) (lf 139100905971869) (lf 105180088500219139439820828) (lf 3326223)) (node (node (lf 12013887651) (lf 123159664394326) (lf 12013887651) (lf 12013887651)) (lf 116561924366468) (lf 12987084341976450695200) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3227987) (lf 548883) (lf 548883)) (node (lf 3154436131) (lf 17046683748) (lf 3154436131) (lf 3154436131)) (lf 58829979623499) (lf 7181475939)) (node (node (lf 1695889) (lf 3375485) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 12396644407632502292496) (lf 1957999)) (node (node (lf 5838725143) (lf 14228185172) (lf 5838725143) (lf 5838725143)) (lf 1531963) (lf 119311441764505) (lf 1720445434923434046)) (node (node (lf 2214846491) (lf 819240) (lf 2214846491) (lf 2214846491)) (lf 12819341489) (lf 9298154428528259072156) (lf 3277089))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 1053962173263995074) (lf 1603340847750594596)) (node (node (lf 1712273) (lf 1106053) (lf 1712273) (lf 1712273)) (lf 417827) (lf 14430150867) (lf 17114718383)) (node (node (lf 10330428900450345598984) (lf 17046757502) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844155546) (lf 122610379350227) (lf 3187075)) (node (node (lf 14966579355) (lf 12482838586) (lf 14966579355) (lf 14966579355)) (lf 6644342851) (lf 69825364418639) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 14027432133) (lf 58830516477995)) (node (node (lf 12013756563) (lf 14228168788) (lf 12013756563) (lf 12013756563)) (lf 11363464596172608782356) (lf 1531274456545771540) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 14630920282) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091067) (lf 51133398294605) (lf 3211529)) (node (node (lf 8264866511433774596240) (lf 983112) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55530505150531) (lf 140202699612319) (lf 3359035))) (node (node (node (lf 1679493) (lf 3359091) (lf 1679493) (lf 1679493)) (lf 3288719399) (lf 7449731143) (lf 59930565189709)) (node (node (lf 117108257235091) (lf 17046741118) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674166186006) (lf 47834326425623) (lf 70926889361469)) (node (node (lf 4093911069) (lf 116558433779736) (lf 4093911069) (lf 4093911069)) (lf 4228341791) (lf 139103322218715) (lf 3195157)) (node (node (lf 55528088969251) (lf 138552827412566) (lf 55528088969251) (lf 55528088969251)) (lf 12027628456416746422278) (lf 123710025212121) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 16912449656) (lf 22542605918217) (lf 22542605918217)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 1433759) (lf 3473789) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 1008921229322190992) (lf 1958123)) (node (node (lf 118208171532435) (lf 14630838362) (lf 118208171532435) (lf 118208171532435)) (lf 11584834534455804051498) (lf 119311374647448) (lf 140203773386943)) (node (node (lf 2080595991) (lf 17046683688) (lf 2080595991) (lf 2080595991)) (lf 12819243169) (lf 53332690034767) (lf 3522851))) (node (node (node (lf 1613957) (lf 3342685) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 6241755211) (lf 2023663)) (node (node (lf 3422724115) (lf 1187973) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 14698602707) (lf 1941713)) (node (node (lf 6789122479188201341064) (lf 1187880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064504365) (lf 122610245001371) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5570650179) (lf 123710025195727) (lf 3375413))) (node (node (node (lf 630801) (lf 3359083) (lf 630801) (lf 630801)) (lf 7315234853) (lf 15906480325) (lf 13355929156955920744490)) (node (node (lf 46730922074131) (lf 14630821978) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447573) (lf 121510599237829) (lf 2089207)) (node (node (lf 120409073885339) (lf 1187940) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 68725718605853) (lf 3260685)) (node (node (lf 6644080675) (lf 119860995244116) (lf 6644080675) (lf 6644080675)) (lf 55531042054213) (lf 8265145767599913156766) (lf 3195197))) (node (node (node (lf 918828892453732484) (lf 3506547) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 13893198023) (lf 68726792429645)) (node (node (lf 117110136316053) (lf 1187975) (lf 117110136316053) (lf 117110136316053)) (lf 3825639465) (lf 1540282755446259734) (lf 1711438235534327868)) (node (node (lf 6241624093) (lf 10201366552) (lf 6241624093) (lf 6241624093)) (lf 8523341871) (lf 121510733455517) (lf 3227927)) (node (node (lf 55528894308389) (lf 128657491050586) (lf 55528894308389) (lf 55528894308389)) (lf 14430101703) (lf 123710025179297) (lf 3424585)))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (lf 10920724719606218145800) (lf 129207314784459) (lf 1859747)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 1450159) (lf 5704933443) (lf 1958095)) (node (node (lf 1253401) (lf 1106020) (lf 1253401) (lf 1253401)) (lf 11584834533905444192282) (lf 52233044189259) (lf 140203706269886)) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (lf 104466222612640) (lf 53332690001951) (lf 3227943))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 7315529805) (lf 1925227)) (node (node (lf 5570224147) (lf 1089576) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 14698569875) (lf 130857723101360)) (node (node (lf 7969822190145161576584) (lf 12483436602) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860061) (lf 999920078253801626) (lf 3350935)) (node (node (lf 10625473221738958618640) (lf 138550948364346) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14161584323) (lf 140202833862871) (lf 3506485))) (node (node (node (lf 630813) (lf 3309933) (lf 630813) (lf 630813)) (lf 12684992683) (lf 5436465227) (lf 129207851638955)) (node (node (lf 46732801155093) (lf 1089636) (lf 46732801155093) (lf 46732801155093)) (lf 828761849185206420) (lf 990910679573217476) (lf 206716776947768)) (node (node (lf 837756402579759250) (lf 1187960) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980091061) (lf 68725987057741) (lf 3211535)) (node (node (lf 11208532131) (lf 14228062292) (lf 11208532131) (lf 11208532131)) (lf 117111747289283) (lf 9371950412022486253726) (lf 3309887))) (node (node (node (lf 253959) (lf 3408249) (lf 253959) (lf 253959)) (lf 7449600047) (lf 16040714439) (lf 16980484331)) (node (node (lf 1237015) (lf 1105960) (lf 1237015) (lf 1237015)) (lf 8120639529) (lf 135804653068487) (lf 16980476124)) (node (node (lf 14832345243) (lf 139648178307096) (lf 14832345243) (lf 14832345243)) (lf 12819325087) (lf 139103322218709) (lf 3490073)) (node (node (lf 99517413499043) (lf 15033204832) (lf 99517413499043) (lf 99517413499043)) (lf 44535120453641) (lf 123709622460577) (lf 3195211))))) (node (node (node (node (node (lf 286727) (lf 3260753) (lf 286727) (lf 286727)) (node (lf 25841275035683) (lf 15704342628) (lf 25841275035683) (lf 25841275035683)) (lf 1477224663142154248) (lf 1013431976446263456)) (node (node (lf 9961593105864873607174) (lf 3539321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 53331750412361) (lf 16980484301)) (node (node (lf 5838675991) (lf 589831) (lf 5838675991) (lf 5838675991)) (lf 66524279021593) (lf 9076798002144061472918) (lf 2089087)) (node (node (lf 14832607389) (lf 14362001448) (lf 14832607389) (lf 14832607389)) (lf 140200551866527) (lf 139103053717661) (lf 3277083))) (node (node (node (lf 73733) (lf 3539287) (lf 73733) (lf 73733)) (lf 58827831861283) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 1187977) (lf 57349) (lf 1187977) (lf 1187977)) (lf 3557187619) (lf 6107586627) (lf 16040943823)) (node (node (lf 10330320810210796666888) (lf 16912449543) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015911211163) (lf 12765570287955624935450) (lf 70926889590881)) (node (node (lf 14966595743) (lf 12080578612) (lf 14966595743) (lf 14966595743)) (lf 4765294659) (lf 52232909938719) (lf 3260715))) (node (node (node (lf 1630343) (lf 3309923) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 13758980293) (lf 59930564976683)) (node (node (lf 14161191059) (lf 589829) (lf 14161191059) (lf 14161191059)) (lf 29140480991253) (lf 46734814781461) (lf 2023651)) (node (node (lf 50031738740763) (lf 14362001425) (lf 50031738740763) (lf 50031738740763)) (lf 12685107381) (lf 53332555817037) (lf 3547567)) (node (node (lf 123705863938201) (lf 15033172040) (lf 123705863938201) (lf 123705863938201)) (lf 46734143692867) (lf 140202699612375) (lf 3473719))) (node (node (node (lf 1679505) (lf 3309935) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 6375989323) (lf 1071985919098699946)) (node (node (lf 83418980840616371656237060) (lf 16912449541) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 4228177943) (lf 990910679573102740) (lf 2072701)) (node (node (lf 4093878299) (lf 10200875032) (lf 4093878299) (lf 4093878299)) (lf 9298010295745849426076) (lf 105181121531399715726917660) (lf 3391763)) (node (node (lf 8338730055520019054755) (lf 14362116182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1630279) (lf 106390194929471084095471648) (lf 3342661)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10846892702916925472774) (lf 15704457322) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 58829979607107) (lf 6778806339)) (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14027448525) (lf 69826438324303)) (node (node (lf 84023517438318590189256710) (lf 14362001415) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638710399003) (lf 123709622509721) (lf 1720445434923302974)) (node (node (lf 2214846487) (lf 15704342568) (lf 2214846487) (lf 2214846487)) (lf 12819341473) (lf 9298167940976408625308) (lf 3359011))) (node (node (node (lf 1122437) (lf 3490139) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 1679437) (lf 1603336999258325028)) (node (node (lf 1204243) (lf 139269) (lf 1204243) (lf 1204243)) (lf 417811) (lf 14698586323) (lf 16040960209)) (node (node (lf 10330428900450345582600) (lf 10200743953) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846779546229620890) (lf 122610379350219) (lf 3195139)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 5033746499) (lf 69825364418591) (lf 3244337))) (node (node (node (lf 79174032212100) (lf 3457381) (lf 79174032212100) (lf 79174032212100)) (lf 4094042157) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 7748434236364146507923) (lf 14362001413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363446580124630417428) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 10404369013426501156891) (lf 15033171985) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916399665325) (lf 68725718605909) (lf 3178765)) (node (node (lf 1335331) (lf 16912449608) (lf 1335331) (lf 1335331)) (lf 55531042021443) (lf 140202699579599) (lf 3391803))) (node (node (node (lf 1417373) (lf 3391859) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 7449862223) (lf 59930565189677)) (node (node (lf 117110136283283) (lf 139271) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103722518) (lf 1540282755446358086) (lf 68726792364093)) (node (node (lf 6241394717) (lf 117657945423896) (lf 6241394717) (lf 6241394717)) (lf 8523341883) (lf 123709890977949) (lf 3227925)) (node (node (lf 55528894275619) (lf 139652339056726) (lf 55528894275619) (lf 55528894275619)) (lf 12027664488512300269574) (lf 123710025212113) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 17046683768) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 129206509478091) (lf 13060772240729089523746)) (node (node (lf 1695903) (lf 3506557) (lf 1695903) (lf 1695903)) (lf 1369121227842879504) (lf 1728595) (lf 17114718443)) (node (node (lf 711652314142883974) (lf 15033171975) (lf 711652314142883974) (lf 711652314142883974)) (lf 11584834534455804051482) (lf 123159866687640) (lf 140204243271902)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 12685025441) (lf 69825498701915) (lf 3195173))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 7315497035) (lf 2023623)) (node (node (lf 5570207763) (lf 10200743941) (lf 5570207763) (lf 5570207763)) (lf 12148170915) (lf 14430134467) (lf 1941681)) (node (node (lf 7969714099905612644488) (lf 12080021521) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064504349) (lf 120410684874907) (lf 3285391)) (node (node (lf 1318945) (lf 12483067962) (lf 1318945) (lf 1318945)) (lf 6644392003) (lf 140202833862875) (lf 3391797))) (node (node (node (lf 237573) (lf 3391851) (lf 237573) (lf 237573)) (lf 7315365933) (lf 15906611405) (lf 13355938164155175485482)) (node (node (lf 46732801122323) (lf 15033171973) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 121510599237781) (lf 17114783959)) (node (node (lf 102815008776339) (lf 15704342545) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 53332555767885) (lf 3293453)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 55531042086981) (lf 9371954918371161194654) (lf 3277117))) (node (node (node (lf 253969) (lf 3539315) (lf 253969) (lf 253969)) (lf 7449468971) (lf 14966972619) (lf 68726792429613)) (node (node (lf 117110136348821) (lf 10200743943) (lf 117110136348821) (lf 117110136348821)) (lf 3825639449) (lf 12617996332616565440534) (lf 14020102025498287898684)) (node (node (lf 10805813403) (lf 128653061865496) (lf 10805813403) (lf 10805813403)) (lf 8523341855) (lf 139103053766861) (lf 3375385)) (node (node (lf 55528894341157) (lf 14630715482) (lf 55528894341157) (lf 55528894341157)) (lf 963883583311200390) (lf 123710025113761) (lf 3457353)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 10920724719606218129416) (lf 120410416439491) (lf 15772442819)) (node (node (lf 139273) (lf 3408255) (lf 139273) (lf 139273)) (lf 1450157) (lf 5704933395) (lf 1958063)) (node (node (lf 18143619768341) (lf 15704342535) (lf 18143619768341) (lf 18143619768341)) (lf 105016045559963) (lf 52233044189211) (lf 1148553160883421374)) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (lf 104466222547104) (lf 69825498701903) (lf 3408169))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 6241755205) (lf 61030211084363)) (node (node (lf 5570256915) (lf 12080021509) (lf 5570256915) (lf 5570256915)) (lf 837768498751226002) (lf 8043744303020015894674) (lf 811091)) (node (node (lf 7969822190145161560200) (lf 589841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570810925) (lf 990912328639266970) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 139650460008506) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15235326147) (lf 123710025162911) (lf 3522869))) (node (node (node (lf 630829) (lf 3342701) (lf 630829) (lf 630829)) (lf 15906218155) (lf 5436465223) (lf 1071986469458690250)) (node (node (lf 46732801187861) (lf 15704342533) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 8117540287063797563540) (lf 206716776947768)) (node (node (lf 981871590655615122) (lf 16912449553) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091053) (lf 68725987057693) (lf 3244303)) (node (node (lf 11476967587) (lf 138552693194836) (lf 11476967587) (lf 11476967587)) (lf 112163408068740) (lf 1843297) (lf 3350935))) (node (node (node (lf 385031) (lf 3424633) (lf 385031) (lf 385031)) (lf 11879702699) (lf 16040845519) (lf 15906726093)) (node (node (lf 1677910035) (lf 12080021511) (lf 1677910035) (lf 1677910035)) (lf 8120639513) (lf 9076798002144061571270) (lf 16980476092)) (node (node (lf 12684894365) (lf 12080021544) (lf 12684894365) (lf 12684894365)) (lf 17114325179) (lf 123709890928797) (lf 3522841)) (node (node (lf 94569074278532) (lf 128657893703776) (lf 94569074278532) (lf 94569074278532)) (lf 1477224663142154308) (lf 1013431976714764496) (lf 3342667))))) (node (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 2751782947) (lf 983140) (lf 2751782947) (lf 2751782947)) (lf 1477224663142137864) (lf 1013430876934635680)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 53331750395977) (lf 16980484269)) (node (node (lf 2080563219) (lf 1105992) (lf 2080563219) (lf 2080563219)) (lf 12416622745) (lf 9076798001593970114710) (lf 69826438225983)) (node (node (lf 8117414157133615939732) (lf 14630469672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 3178785))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 1053955576194228418) (lf 59930162274341)) (node (node (lf 1319057) (lf 1105925) (lf 1319057) (lf 1319057)) (lf 3557187603) (lf 6107586579) (lf 16040943791)) (node (node (lf 10330428900450345598996) (lf 16912539772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855787295844221098) (lf 12765561280206010400794) (lf 1729453183866994808)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 5033730115) (lf 69825364451407) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (lf 4094009387) (lf 14832738507) (lf 61030076801099)) (node (node (lf 10403111059) (lf 1089608) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 51132995510293) (lf 2023635)) (node (node (lf 50031738707987) (lf 14362484822) (lf 50031738707987) (lf 50031738707987)) (lf 12685107373) (lf 68725987057755) (lf 3383707)) (node (node (lf 15100813469) (lf 819272) (lf 15100813469) (lf 15100813469)) (lf 55530236715075) (lf 122610245099679) (lf 3506487))) (node (node (node (lf 1286277) (lf 3342703) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 7449731147) (lf 1941613)) (node (node (lf 86321931657363) (lf 16912523388) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103820838) (lf 1761367) (lf 70926889492573)) (node (node (lf 6241361947) (lf 98966247473176) (lf 6241361947) (lf 6241361947)) (lf 1564735) (lf 123709890978005) (lf 3522835)) (node (node (lf 1351717) (lf 128657222615126) (lf 1351717) (lf 1351717)) (lf 47833655337027) (lf 12987084341976450596896) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 138554169589866) (lf 11745419427) (lf 11745419427)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 15101206735) (lf 69826438324271)) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (lf 33539064487963) (lf 123709622493337) (lf 1720444884026638398)) (node (node (lf 4228128799) (lf 983080) (lf 4228128799) (lf 4228128799)) (lf 12819308721) (lf 1826911) (lf 3391779))) (node (node (node (lf 1220741) (lf 3178845) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 5436448843) (lf 1603340847750348836)) (node (node (lf 1543675923) (lf 1187845) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 14295916739) (lf 16040960177)) (node (node (lf 119309428007063) (lf 10201735192) (lf 119309428007063) (lf 119309428007063)) (lf 855786745484361882) (lf 122610379350171) (lf 3219847)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 5570617411) (lf 105784551419033653416149022) (lf 3260721))) (node (node (node (lf 237585) (lf 3506533) (lf 237585) (lf 237585)) (lf 7315267629) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 1220629) (lf 14362386518) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 102815008792731) (lf 15033573472) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 51133398294557) (lf 3195149)) (node (node (lf 2617548835) (lf 17046683720) (lf 2617548835) (lf 2617548835)) (lf 46734412161093) (lf 140202699579551) (lf 3440955))) (node (node (node (lf 1679517) (lf 3424627) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 14027448523) (lf 68726792478797)) (node (node (lf 99516339658901) (lf 1187847) (lf 99516339658901) (lf 99516339658901)) (lf 1396149972701069334) (lf 1540282755446358038) (lf 1711438235534458972)) (node (node (lf 4093878293) (lf 119856968712216) (lf 4093878293) (lf 4093878293)) (lf 69823216705583) (lf 121510733455565) (lf 3277077)) (node (node (lf 29140078370853) (lf 123159932829786) (lf 29140078370853) (lf 29140078370853)) (lf 13893165251) (lf 123710025212065) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 139654889193596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 120410282221763) (lf 1925347)) (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 5839167571) (lf 16040943791)) (node (node (lf 963857191877664902) (lf 15033491552) (lf 963857191877664902) (lf 963857191877664902)) (lf 11584834534455803985946) (lf 123159866671256) (lf 140204243271870)) (node (node (lf 6375596059) (lf 12080185396) (lf 6375596059) (lf 6375596059)) (lf 855787295642878112) (lf 53332690034719) (lf 3227941))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 5436448837) (lf 2023591)) (node (node (lf 1812127763) (lf 10201636888) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 14430134419) (lf 15906513073)) (node (node (lf 7969822190145161576596) (lf 12080783412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860085) (lf 999920078253867210) (lf 3293443)) (node (node (lf 53328528793625) (lf 128655343566906) (lf 53328528793625) (lf 53328528793625)) (lf 13356277955) (lf 123710025195679) (lf 3424565))) (node (node (node (lf 368645) (lf 3441003) (lf 368645) (lf 368645)) (lf 11879686315) (lf 8707854109071898132676) (lf 130307900334251)) (node (node (lf 29139004497941) (lf 15033475168) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 119311307415701) (lf 2023639)) (node (node (lf 120409073901723) (lf 15704662122) (lf 120409073901723) (lf 120409073901723)) (lf 12685058221) (lf 68725987057749) (lf 3326221)) (node (node (lf 6644129827) (lf 14227898452) (lf 6644129827) (lf 6644129827)) (lf 97926090784102505085681668) (lf 9371954918371161129118) (lf 3309885))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (lf 4228243495) (lf 16040714443) (lf 13429720636300764741676)) (node (node (lf 6641530511650192507012) (lf 10201653272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120639541) (lf 135804653084887) (lf 1711436585126035516)) (node (node (lf 10537361557) (lf 10201530392) (lf 10537361557) (lf 10537361557)) (lf 11732696719070832476190) (lf 139103053766813) (lf 3408153)) (node (node (lf 88255274378863047984037892) (lf 138553095848026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120453701) (lf 123709890961569) (lf 3490121)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 129206509461699) (lf 15772442787)) (node (node (lf 270353) (lf 3441023) (lf 270353) (lf 270353)) (lf 1466419) (lf 6107619411) (lf 17114718415)) (node (node (lf 18143619768329) (lf 15704580202) (lf 18143619768329) (lf 18143619768329)) (lf 103916399648923) (lf 51133398278171) (lf 70927023841401)) (node (node (lf 10805829787) (lf 123157382692916) (lf 10805829787) (lf 10805829787)) (lf 104465954111648) (lf 69825498701855) (lf 3457321))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 7315497029) (lf 61030211084331)) (node (node (lf 82814444134824463330082835) (lf 12080685108) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 1744981) (lf 811059)) (node (node (lf 1269787) (lf 1187912) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 999919527894007962) (lf 3449251)) (node (node (lf 10805829785) (lf 14227767368) (lf 10805829785) (lf 10805829785)) (lf 13624729795) (lf 140202833862863) (lf 3359031))) (node (node (node (lf 9887797121271134814212) (lf 3162479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 6376005711) (lf 1071986469458690218)) (node (node (lf 83417800140907063963435012) (lf 15704563818) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 990910679573217428) (lf 25233924152)) (node (node (lf 1286173) (lf 16912621692) (lf 1286173) (lf 1286173)) (lf 16980091037) (lf 68725718556749) (lf 3260687)) (node (node (lf 11476983971) (lf 139652204838996) (lf 11476983971) (lf 11476983971)) (lf 116561454579844) (lf 53332689952801) (lf 3547567))) (node (node (node (lf 647175) (lf 3449251) (lf 647175) (lf 647175)) (lf 11879702695) (lf 8781650092566125297862) (lf 15906726061)) (node (node (lf 47830433718291) (lf 12080701492) (lf 47830433718291) (lf 47830433718291)) (lf 31339638497305) (lf 8191327264458147414166) (lf 16980345020)) (node (node (lf 14832378013) (lf 12482723880) (lf 14832378013) (lf 14832378013)) (lf 17114325167) (lf 139103322218701) (lf 3162395)) (node (node (lf 98967120789636) (lf 15033368672) (lf 98967120789636) (lf 98967120789636)) (lf 12101424440460528091144) (lf 8302034753247350751392) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2457215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24fc4a1894f07a62d8c5b480cf099e13342ac8b6b8936127451a4b6986b60b7a5b3c6df145e0ba25b0c93303e624dc0f38b6106b60b7c26a86fe96c3046c0f9893703ce0d6c5b04b65856a0adc0104b638c1619ac1ea862896c3018445982d705be0adc07c4b5f8c1618a426784c90cd6126c5ad47758f7e226c3ba4b5d8c16125c5a984cd019e0b6a5adc8ef115e026c06980d914692d661a88b5512752d5e05480a70aba2c6437b4b5585521b0a5a9c29f0d851cb6444872c947728ec0424b5187a624fa5a7c76901c52d3615082e88cab19543278435081d2d2e1ad89369693035c1654b47864e24ea5a2c6990d752d0e3a6805e9683163c3014b3f86061b7250fca1f10f92cf61be839c9677036c2654b3987a618a259bc87b0db128e63958a38966b220c40c84ca96670bc4598c891165f1cfc43e86dc965b02a405386ef0dee1c7c198833712c60e741be893a965718a454e84c896531c2c386846d0b3e2c9e04286910ec220d443242218442089429185210286051c206840b14692c9654b862a8ff3221c3fc4b23877211141f04b21895a14e2560cb1f15461a145604b1f8dfe1bf42c28afc963b182c3498a0c96371d1c44c8a2696330cc41d040c981920452551c35f154511ee38a8719070211ea58bc45107c12c4e58986870d0a29040398b1586be1bfa589c6fb0dfa0d745204b1185fe2c3e023812c948315dc5204b0d86b60b62529ca530dbd2bb62dc85fc8f3f08643cf874115192b6e54088c88d0705fc22a868295a3295436c4ab3913e2aae56f86d88feb21a43fa47b595561ed2552c029004e0a84550caa10db920de101863890430db457b4805953221ea3e9c74311051ebe56688cc8eef2a4c445473590fe20821ffc89b1039000e0828002824322243e940578d0e0d8437e4003800623841818029004e0a8416687b50e7a21ec36f88e080ab117c5764003919a1b5c00188e9119a22bc4538aa506fe0e0456d8aa68007238445e810105fa233402b8055115a009c0128777025a000c39181bd0f161cd43d788b91566082414a81208007009401388e105fa233407d81010eee04b40da805900aa22b40158003114a1b7443c88810e8e1d0444c879f0fea2b44385870d08da20dc0de87870f161cac39a87e7100a0fb424583fe95a300a4012836705ca0db44608345073a0a4456847778056009c3bb877b0e7a1d0c40988830dba1c7c39188e511aa0d6c58688c9099e150437f4b0d915e008c25585090af6137c38180f515f92b16015802715892c2e159834505ad20de01580250b1e177c2ca88d10966141c1f283fe8ec720dc39dc0850e761d8a584c33706292c1e24f85910a452c16366865e95d312cc5744b0385420b323d1c35b0dfd1d163a287a296032a4c4234aff95f61bca57ec6850d052bee50e87b695f3287440a4af78b321c32462c5cd14ad0ffe1ff88c495eb0a2c04c4af38b4e1a343874af18b761c62552c8af114e2a92577c7230b3a179c576c4610e112bae44787b495d316c42804ae7911e2122572c12d15c7220c570c8410ef52b7e39f887c8eff221c3bf4add8e1a11b43854adb8b9a026256cc08502961d6c56bc8890f012a9638b87190b9e17345524ad5952a1c32569c4ed08d61c22568c21511712b36015802715992b3e34f848f0d752b3624b84cc95971d043cf4ac98d861ecc44d886a958f0f6c26d4ac58aae133a561c6990e2d2b062c186fa957f1bcc55ec87b1577223c4464a818056009c5404ab986fa28a255bc7230b2a1c3255ac58f0a012ace014802515631fac10c4a8995121e7a557c5c70a0d2ab61a886fc95571cf4554c87b0db91ef63a287bc954f1a6438a4aa58d420262551c35d00e52a8643d888f0f6a0b3240cc74310312a7e2668a9d909a21a440b4a9b903221043dd4a99911e204a54bca4f0f712a5643c8a9391362262548ca550dbd2a3e2a386f2951b22043714a8b8fea2a264348880950f22643a388790db91e6e43b879a950b0c4c541c7470f9529fe15187f78052009c16647eb94fe1e7a3d0c7430fed04860908105115a00ac01480250006229410e87a10e861fdc4628a6f080602141f6875d10ee1faa540c499099929fe3a08a7d91021b7a53dc74710f21b7a53cc6df14ef294c3da4a75810a1d6439587a9052929be015802514dd29ce1ad83a094e30d6c37e4a6f8806117420347a590c61e92536c2a3066e0b22535c71f0db529a61e9862c94bf12643614a5b888e296a23dc47b14bd299e11d866494cb1a4c3324a6390262124266862d019e079c16e4a618e3e1c2a326c60b0cd21932429c89b10a5297e146809894bb186c0104a5b88921bea52cc6870df9295e34f871494ab2124529c88f10f5288e511800c94a3056429c4a4f8e822132526c10505d1292e1e984c8948713bc2658a431039292633d865c948f0ca43648716948b1b4c30b86d094871d1c4084a33801a07d45194a418aea01ca51fc2b90576008251ec65f0cca0994224807294771d6c397c05f0e5e1d3a51cc729001928de30e84230cc528d60068a3380be1ca4443874c94630b9c517c879145b226c3df46838d0e01ca340c6830d0201ca515c4210b9214da514c2b3068a0ca2513c36d0e15289620e83c09447021439688890eb528863ad8084943f1bbc50ec73f1121286e435889b10f128661de83b90cb9) (ReplayFast.packedGroup 6 0x162e03280610bd6162c2dd85c50b0d162e2c589430b1e297c4a7872b0cf602ac05486930d751cae4ab872b12c61c8c4ad472b92c6150447788af01362eac384870d04f61a344ad86d910f621f439e873f1026212441e85e3031e02143ac872b0e9a254c49f860b16c60f4c5348b39099e094c0b4805e975722643a3887917531b644ad4ba781b60b3252fca5f12b52e9644f87c390fe1f0a539c1f305922a5c5344a5f8bd616c44a589430932163c2a08a5f126e0a8453988790e8e209c43585210d8610243048ba512ae182c4a94ba58b1619ec5b6c6930cb929ce52f8b6d126d298e30b865c94bf17ac2d8894b1286162c2a084990b1e02a40538089010e290c1ad86fd073a0e8449986670cf60e1c183895312ae0acc497860b0dbe21e443d87470e7a209c43588131092298c2908a5f09962d8c31583a7055607c45ad4a438152029c1788a728b1717ac03280610b1a16c42c545eb8bd614445214ba3904621043e34b9f903e223c4364a5d91e622cc30c8a5c8bd717ac521c943128e256c52184970b1e15045cf892f05fa1b7c3a0c74110f12e8637c839c973f029c052813b026a0bc40678b9d970a294e5298812972b125c06d8b951709290e4a1858f0a82290c4ad80fb128e125c05380a5010e23cc277881d0e8e21e408b813d05e21b7a5cdc3050dbd290e07d8947019e125c5214b9987fe21e25cbc49709a91f4e41187d30dbd2e563a0881097271d1c40e84ee909b21341654b91815602a434a867b0d752e3e19882c8971b15043014b8b8b6a180a5b4c497099121361ff87b28e831d1c40e84d5820a13ba062c95b12ae2d4c062892f09aa250c0678b6912be182c49f83d314d22124426873d0e8221ec40b84cf0a822e265b687a3126d13560678b6912be182c07984d512b624dc5b6887b0e7a21243158b878cce1bea5c0c68b0d752db617b86de96d3182c3348b691286143c4ad894f0e4a2dfa5b4c95b16d2253c2868947127e125c5b04b698e4a155c37788910e7e20544258b8516da251a062cb53018a2da45c0895a970b125c2654b83836e179a5c0c9570c1602a4053862b074221241788a5296ff2b443154b7d94aa18aa5bdc6d30da1286e3618a1b0dbd2de6032806109aa161a5bac60b0c552dbe213853e96d3031433389570cd21bf44af40c592ae0314334895f06b6256c19880cf16a624dc1818a7905a10b4e43d86de818b256c19880cf16a6255c30580c5126e0c0c59282d0818b0cc44ab860b05a618ac425873f11220d6c062895f0a821bda5b0cb3907a62a7a5acc5990e112d4e056895a943b0aa4174477b943a212a056c0ad0e7a21ec3bd4b4f87420d6c17b89368ef704c4499472985e21b72098c2fb0dbd02b64ab860b109221b4446893303e624dc05681310e520cc4169835b068a257c49d866916aa18a437b849516f91d0e2a084e28e5324cc09881f3126e1ca4183892e8e53256c5ab893302620bc436f88830e861dec43c87470f7e02b425f81f3126e07ac43681e712ae182c47788af16c20b7414f8b530942128c08282eb001a2d64109872902561cac0b48b4e96c3256c5ab893302620bc436f88830e861dec067810516b12d7e1e8862896bb128451c4b5985e204a4023893e826302b44ad8b5709ce24cc0f9893703ce04c449783050dbe21e444187470e861efc3bd8b5905ae0b7c14f80cf020a0bac109812896b324cc446895706622d645ae895f0cd21bda5aec1f316952d66198893303e624dc4ad888d0a820d6c0624131814e029404388f301e60b6c09982b7023103164ab80ab0152029c032806312be1a245bb87250e3e253c4b18603073e1c4c35d40ad96ae24cc0f9893710da204c0f38957128602b45a88b5c815b255c409886d126607c40f581f3126e2d5c424894316c6182c24b8b5303ce23bc457809b0116019403088b316b2257c098892f16be15045b082dd14c603e41e6801d015a0314061800d084e1ca4395874d00be153c29e894a96bf2d8c5af84cb079a2d6a5b0c957109224cc0f9893716b20d6c4af4b599286182c5b7413182622d6416e4b57926607cc49b894716ae0c1c4a38b57126607ac0f881f3111a21240f389570c162d844a18b6912be2dbe3348b6e96d3212449981e7111a07cc0f881eb128e2d5c5b08943126e204c4978957127e0f4c5af85410f452d8649789471266256c49b808b00ca1424255894f16c21c944af835b0dfe134c2b884d508522dd25b0c509129e24fc02384ab12ae2de45bd84d709aa2d845b4895e96c3182c33486ef0c5210f41e38b6096f712ac4ab860b05ba2dec4af86690dde18a45bec5410786138a5bdc9570c162dec1e184d30c52199c3804b7b8956022c03284e316e215c42144b7986620d6c4af8b778cd21bc25bacb7116e70d6c16e4b7191e622cc36682b5056e00841f883c096d3138c16986fe96c30bc447788af01361c9437186ef110615042ae874309c6017c3bd80cf0e9a04a4395872916e12d5e499895b03d607c4446884912ae182c47788af01362d844af86690c520f0c5b6892f060a2da428484ab127e253c02383d1078e1c945ab86e30dde017c44185410e9a1d0c271872b0ef6033c394812916e303f40064b6f967224fa5b6c50b16d324fc59c894296c324cc0f9893703d607c4424881303ce255c47788af01362d84497850b0a1a)) (q (ReplayFast.packedGroup 6 0x2b42a0871f0e9a253c2b38943092e2d423a6c83f12be256c38f8953025e026c45785410b321b6443d887d111e21fc446883d113e1bcc37785e10bc62d6457b816b04aa19a4339805504f6017c348874d10bf221c42f483f92a60d944ad80ad0ad6253c41f812f0ae2250c24b854116a32d44596483f8e4620fa5dcc2a305912ed62648a9d0c592eb644886f6975319a43774b65916623cc5b2481590fe2052594c6a30e29212e43f884a825f04bc4ad477990fe1de23f9c87f0fe504be4a3812f175a258c4af871f0a822ca436e871f169f02ac05480a710f621f4447887f111a227c37786f30cce0cc435d868b14c20d9c1ce4b2986ca02ac053806100ca2ebc17e858d125e14343024a5d96621bba51fc0ab0152199c35d869312ae19a44a947bf82d6178a39ec0ed05b104be4a386d7015a15ac4a78947175a258c25983650152029c51f84fd0a0e03ec097873d05e22d3a39ec72311de026c04580650dba21f443c887f1136227c3df870b05da0ba4345827904060aa45948639127618ec39e8a5c8f931f7c3e44a3f815a12cc1b2808900c622cc479808b00ca0fc431886d1147e2ea429f84270cf61a4c32f81e304792eb61b2865b8d32226227cc65b065d04be1b380a9014e0db449d834b072e04bc27c4ba9810e0184065c0cb02b52e8636b801d07e204542834b678d16197a599c88f166513e604388f3022a03240638328815b0d9405580a700c2019405684f90c0a161a37ac6f5059913e64ad8b670af6253c4a583650dc2258c39185950db221f443f84f896df1c8c5b74b79952a1c225b7cab30e112d9e1b280ad00c2019405580a70c0a1622599c88d0ddd2cb636c8aa7900a132252fc6d509f91e0625584fc815b252c2a080ad0f02251c284850d12b6250c49f892f09320bf452f48998daa1c52424cba305d11e063c0895a903b006c00f84bc8f03252c1b287810b4620fa3aec75d0109204e55e86d88f0302b44a5849f11de026c2a0811712c6212455386dd10f621f443c888f10fe226c409882910da227c40e85210a461c2438684ed09de09ec2358199075a02dc042875b11121e043fd8b2d128615ec44c895e965b2e1426481630862052420883110c8e1b0a553c71f12be15ec4a18541127e297e36f887b111e204c521c4c907a6254a424c11712c602a405382f1169e0bc42a0895f0e3e2eb232bc2f7148624da08bc3650dc102b64a58365014e02940308065129e161c2c48b79022e195c09982f1015a20fe4b186e18d321b4c38a40ad92b6142c4a3893f0a82127c2c88723015602a4370895310f621f443c888f10fe226c424883d113e20742f0870909da0fdc34586bb0cce19ec056862e8caf256c497894f06ca195c4b182fd0dbe21e444d881d154e1b544a38729893e164426a4657925e253c2ca872309f221fc43e8b3f126e02a4053835b0e520e8227cc723015602a4053889f0e121c34345836714bd045e04388f301f620fc4b18b2d0cae13e408b4b2d8b2a23bc04d85410236142c4a3895b093e1c8c277881f103a208c447889b108220a441c88a10a46178c2f08af70e1205840c5805504f62c66042875f10c61e2c0dd4657907e258c2ca808711e6045c268895b010e23cc32b80c90da1297e5d086ba8caf258c39180fb010e23cc08a8baf0036031c32b8a5f12760db4154870d174a0ba252fc6cd06960ca232bc6cd0112021c031838706960cb437e8657047d20fe1b28541107e24ec52f84f912b62ebc07d871905520d9c5b34a7b94f61efa52fc9470b22127c07d88ef0152029c04d808711e622bc08b82a9025e13bc40f888f0f9a20a45c889570442297c58c831294bf02a40538367073d20fe1b2837d0f971b4c38c4747908220fa39ec01d02b22dba37ac1f3126517ae24f84d48b170cdc37943658b162ed452f85eb128e15044af80ab0152029c1b28747073e0e8438983310d76199c37a888d0e7a21ec5d447478152029c178830712b624bc59981050de61b741988879073a1d1c1b3837d0f7e287449d436592be02ac05480a700c6018449b8b2d0e260df435d893b06ca199c19b83a10f961bda596c95f0152029c1cf839d06621bcc3e5cb3312b5192e4ab86950d75162e5da895f14be17ac4a3858b0b1e15044ad8725129e159c4a5849f0c96127c17886990fa60bc405580a90d76199c36f84d510f624bc39e8307111a2cb449b464b8b1e02ac05480a7073e0e841b3871306fa0cc435d893b0cce0aa437b888b0e8e1f2c413886b06261484361821f0c961024304866512ad2ed62f5858b0116021c2b8857b0ba5297e2f5858b0116021c2ec85670bb517ae2f5896314be257c5da8bb78e3e256a5dac95b0bd6297c4af89630b16163c2a08baf113302ac05486db10f221ec3a3873d1132223438486ef0d162ece33386ba97630acc1944baf814e029417882f705fa24dc497850b027b03cc09e4bad8152029c1cf83a106ce0cc43868bab8eee1bca5b8c6ef0eee1c225abc7450439297e2c5808b010e15c42bd85d68e7f0a84164472b86ce1c5a37cc0cf078613822f5c08b00ca171403085bb0b122e4421489570b161b5425584e7015602a405386990d761c5c33386f906ce0df41d0895312760bc430582a912b624cc36f887910f61d1c39e87bf10920ba4315862901f62d5c0f983c30a0624dc3188b710da1) (ReplayFast.packedGroup 6 0x267c47e8935133a266c2a1849909da132c2f1852309de11ac0b480b1023a28843b580de9897178c57785551475312648f8c47913e2b7c622c6dd18870bec17b897c9883310462189ef0b46278a621c5950b322782620ca0313da16444fc4c3f85520b9a116c22d0cc130f64ff854713e928f611d8a3c987704142794c3985fa0bec4b24c37860a011c10e4c359406151c4fc4c33834a072a618c20f0c7130be4dc891f142930b611d8c0b0cbd30ae605865c8b13025c23a8665111e08f2033c06b00ce16243a64c29808a01042814c239846309e5088669141530960d5815a984728444938a0a9843022c04385d8974303144a94b598cd218a2495c86f10c6249e30586289247024c2eb491f86da1c3248dc031005e0b6a2eac61f056a1b422e8c5d5012a174248bc091011a1762489c4af0c3a1b42487c1af0231242e16c82df056a07f201fc0a5007d241e0ec87c49207003c00882bc91ff27ec2a389f091f704144b748f7803e078c212866491e70adc25886d091e321042a388749137006c15b889a91cf01bc0ad48b3806200bc16f48ab808a010c31c44eb89d60baa453c1f314d9226e076826185b60b6413081fc911f197412e8664911312d45d048878e422d62010c8cf004121fe465887e90ef239c43b487591ae21d2439c8e310e521c6475887090df237c437486d918e21b2435c8bf10d521a645b886890c7236c431484591762112421c8c3108521064698840813322cc04c4835916620d2416c8b1105900d645480348fbb008c3ee403f805a00fa025c09d0095012604e8048809700dc0254049806e012204cc8ab0131006600c8098802f005c04c4015802a0262010c90f004121fe485802090ef249c0104875922e0082439c923004121c6495802090df247c010486d920e0082435c8ff004121a647b802090c7246c010484591f60082421c903004121064898020906b23cc010482d91e20082047c08f004102360468020808b011401040438086008201ac03500411f7645380208123024401040418082008202fc7dd00bd00363ee800c810b20d40424737906a1cda30ac8630c291d4e43187528e73218c39c473390c61cca3b3c8770ecd1cc643b87308f2f21dc3cb477390ee1dca3b6c8770ed91fee44487fa8f2b22243ca476b91121daa3c7c8870f1d1f6644387d8901721fc4054829911e21b23b2c88f0ec902fe44780be904f223c41447cd911e1f32404c89b10111d7e44d875e8fbf226c41347618fbe1d823abc7df0ead1df63ef877c90472104416480f9082208a0ecc86903b11b0e43a86c2901b21cc361480b90de1b0a404c86b0d851e4e43886c28c2b210c30a4791908a1852254c80d09511e3e40484a88f1b203c2544767901612a20ecc79103b11d963c781d88ec31e4c0ec475f8f1a076205fc765017d1d5e3b380be810b1d8404247538ebe021202fc75700bd1d463a8805e8e731d4c02f400d8e72003239bc73700191cce399800c8e631cc40064a678c3e299a60fc6dd13fd1a0e0538682974300645d0447b808a11ea58bc6d315852a9617b8aa4821b00e4086429581420a52532c61714c906ee04f81ba837b027c0de40e1804e0382071c02701c507e601481f883ef00a40fb420d807608321f6c03d07d90fae01e83ea87b300ac1ec43d780560f5a025c02500950126012804881cb009c072448b8146122a244c0a30911037e01380de87eb00cc58b40c9808203221efc04507e9013601983de807f00fc02644938156124a07bc02f01ed03e601780f88397029c0e5411580820452108c043042104660208118840300c410043e180660f821eec03307b90f8e01983e283fb00c40fe41ff806207fa5a8c44516a12c8e0198b22983b0fcc31c4c1b8c0617f40e48512983319ec37e4c17950e2bda60ac4210c2e1a9432e4c1385ea293242cc86910b1223644686dc98232a1c5ac47b790fe1eda5ffc6d70da1215644788548eb705d41cd474f98061a34042875b11121d3c5ff86710cde017a446c88d10f5303e24f89d0981b124430146838dfa1a0c37f4c0b8cfa19fc0394c0982e21bca3acc7590109301e20a865c980b097411f4af18daa2bc2601c55d18030cfc3794bff8de21bbc19f833d0ab6017a5fec27b04f20b9a5fdc37517f3167c3864bf781ae0cfc1654bf582e20b2a3aac05f106a1d525f9c5a3093e13b25f8c6bd0c512fbe2a389d297db06941cf4beb838e0e72396c72d00192c1658283268fc721dc3f14be984da09ac1734be786620c9a5f2c34b0df92f8e0f081df064d2f8611f832697bf151c377488d911e22343784bdd84b20c9a574cae90a0212dc0ae4b6f8b2a2dba5edc23b064d13fe36384fe97b307040ab81b297af0cc43784bd5893e274a51ec32f064e05e451e47e7910e1f9a5e9c62b0c5e18341eb4bd185520db418a47bf912220f42ae87bf0de52f3e1ba85ad0e192f3653b82c8979716142c18072979315fc2c0807296571264595486d90da1b0a57ac04315e92f1e35083830e2d0a2e021828b04212f16017803309c12f0e4d689ab13622f0624c8a4a976b07cc1e98bb4977f248c04c4bbd8e3206b42834b9f8daa27a25aacb55173e13523acc8870eb12eee54b82c896a30ee42134181805e060457e487d8d862e7c276474d805e00cc27141178e9a045c4b1474d907e257c4ad8953025e))) (q (q (ReplayFast.packedGroup 6 0x25744928a130df307cc30583010db621ec43c8ae715d62a4c3158c8d17710c361868c7089530a7435d430d854612fc2738301061a16544f888d11292182c0f986db10f62b9c57588290c5618b416482cd016a19ac33683a9066a1e3c5a1430d86020a8c25f84e70db621ec43c8ae715d62a4c386870906e20dbc346830d13e224444a489c30c1607cc3a988090c5a0b3405a83c709510c3618086db10f62bac4138ae70df20c04151860b03e618ac16486670c7a0cc418687030a82149237cc95311b62b020ecc647142e27e44d481d90b26165c6378a151416182c151899303e6258449488e909560c0436d887b11022b9c5758205159618ac164850b0cd619b419a897b139e2d0c0238c370eb209ac10c41d99352285c0ec8a1487ef0fdc2f0420595ce2bac31686f9059907661518a0b132607cc4b0892911d212fc18086db10f622044418ae715d61d1c16682c918de0cc419a83330c16327c31588290c5a199c33584a70e061d445a187310a821db43f182250bc2178c07083d703b212140db82050eb1327e30884a5105132760dd85e899372de436d4c99932231a45094c978a8a325624385e099270ccc0f782c8992310443fc8b42991f220c3a385e099131f3c4158221062532161b682e898eb22fc49b8ac098e3256c4718ac098d30c045c7c6dd150331a443c4647988217441858a81171e28244d08a0b13e2281c4f2849f054627ec4a8891911b6262c46c8953097e320c43d887911062bac413882907fe2a4c3a384ed09de1c34384846b076206641b7875d18ea16140f48a050e62191c6384b8f8ba20c2c54084bf18822e3c4fb8a01134e284c47289eb1322285c24f8c8303e632125c7cc41171e27a446789ed130a23344a38945121a266c1808c8303e60a8c43d887915ce2bac549858505921c3438489e7066a0ccc1b8836f0c161a3463fc62b144219ac3974b8f98822e3c4d4899f117a23f449a89a5133a127c63f86d916de21ec43c882710520ffc54982af056213b4277870d08d606641b783110eba14a41d68730971f31041518b8f191227e446889111292234c4c3894b13ea07cc1808c8310f621e42c28ae715d62a4c4f9862b0592323638687090d1a19ac336833519170dc41b78a3a99130a8c24f880910f2322450a8c8313253226151849f18c9320e18086dc971f320c620860b18de2e3c469894b190f16144f94b8f8c162e3c63dc933117631ea642c87b10f2220c575882707fe2a4c3a384ed09de31d43864b8f8c1631b418086dd152a2e3a636c8e312b616145064b8f8e1a0d9c0f9860b0d7a0a8c25f8c8718da2bac4138c850b0a029c054895b073a0c045c74c858e1a008c47183010dba21e4642888298db1c341b887090c161af440f883b09da31642358c6c990f1c3450688dd06021b7443d887911062bac4138c8587fe1d1c2768c7509dd320e15188d7129e26244f789ff093e0c0436e858510f627f4305882899031ccc3b74c7f926e22fc3058585134531f60a38a3498f716144c64c798eda1d4263ac19918b200f41b7870908d61d4c3ac876f0f1631e429185e3028631d263cc2a30a9215145a18333059e2ee405782ff01c131de2358b2698eb0c340dd82ff177131c605b852898df23ac4b18585142131b601e836f164e1c2262cc0a3013e179a617c67b0df516163f085850b061a0455186fc950330bc1b386e115013136413852318e2148260fc94b0032005400b8840978723444888949130e27d40f983010dba317c43d4a8198822f0c62c870d113e227440a873515be307c6378c7518ee127c27684ef1502260c62689da9503209c54085430996148463684c898ef27a4626898498eb281c626898a98e70a8c4144c6f930e27d4626cc4d0db9307e4c489ff189a307a5e1cc41178531b61e983cd015e31b25e1c9b3135a26f44da89b1135e150c6378a991785314e629814898e313b42778c6b032620a40a482a50e621e0a637c9ad136626c424c85431272240440f883b113a13b427785e10bc61c34384845d031a09ec3a9878502c2148c4158815178505860c680b702c20522636cc6b10520abc3f64c6b8c1e1fb23f0c6fb0dfe0d7c34043eb88c60f643f087e707d531a6549891e98cf1dcc3ae4c65923e20a444e4c6383761ce43c547ed807a118c1f5800d0fd9318644e891e98bf0a8c54c8aeb10520b345dc860d0c1e037406a833314722d0c62ec55518b70f542644c2f8f9630ba62bc99d0b22266a62ac6a313cd30be6208c5513b623844ff8921140e27d44dc89e9134a150c24c82a3185e227c44e88a1102a202c413874718ae2e1262acc591882316c4d989ad120224e44ca89b1135e150c24c86d916de21ec43c88831532209c1ff8a930e8e2e14291852109de1c342f080dd01aa315262dcc591882312262ccc41142a282c50188e9125225844c989bd13da277c4fc89a903e6127c36c854306020a8c43d8b2d15322bac413882907aa0f3426582c90a46183c0588163066628d262bc60d0c1e148c2f180b102c6036c51c81450f0e06ea62ac1930292116c13d8c5395ae2882628c8f9117224c4386837106de1b64627c54310f6220c54c882710521d1c26585230a42183430785e10162116c5114c4d860226644cf899d0a86126436c8b6f10f621e44418a99104e0ffc54987470a461c340a2836f1332) (ReplayFast.packedGroup 6 0x21ec43c8abb15d61f34549858b18060c54386855b0b3e330264ac55b1929335605784a309dd33363978ccd1441334e06784de99a31e2451081bb090a179a667c1bf026533362ce83c900aa156c63185e69997190c1144025804e0094001812899930a8c19b8959128212b404e80a30dba21ec4408aeb0fea0b2c06784e30786331e203893c8f771eec5708128998b2ee446981e91469330e25180b709dd330615188d305961ce40588785029507be0ec81ef1406264c17985570b16224456f8cbd8dba28520f7c1d906da07bc65e4cbf91a60924542ca850f6532f64c4833713fe0c0463689fa83df0a8c19b85570b16222c5418a93062a0c4c385870d04ea07ba65dc64904512b1606e82ce83df16742cf85570b16224456f81ef188a263a0f7c5190aae162c44887b7102a0a8c19b8ac503de0c04490895914422b5c65a814b01ba0b3c26581e9195d32d624e80d5099507be2ab858b1122205456288950e8e222c5498adf0f6e0a8c19b86dd17722cd446982cb124225640f480d503dd2b4e2d58ad2994711ac27641ef83de0f262ce8ca283df1d641e48a2083b307640f78cb49973182c4d14cb5996a269a1e4cb4307921cb265ac937117e2c4a655c7fb14410c46307860d0e5908562cc8c7a83df07640f78a01129e235c58941ef83b20c440f78991142e08544bc8cab142532be24d849d0e5932ae06d82ff12ba24941518519167e21ec57582cd06da32ba58dc1df047908564c882f30a32264410a8a12956b1f0444e82e90e1a1d2607d8ab4842b23944ae89250236085436e887b15d6234c59a88830e8e21e454981e9195e32ac1b8836f0e0e1d220f7c31103b207bc58d4ca5892e27b262fc809108e18aa58dc96311d62c4a0f7cb1b03de0c0465a4c4b87a613320f7c519163607bc65a86dd10f622045658c5f12a2246410ac36d04291d2665281bb1895085615186dd10f62bac16680db01aa234c59a87f711061d1c43c8a9311022b2c3e6870b0e1a167c2ce879119521d6451087490f0e1ea45a18ad7178606ec0a585e90636121c0ea804b052a085262fc2a315d61fdc65b8c5f006e00ec10c4cb7813a028410e4cb592b6238c5894cb387a6132435e8a688f2309bc13c821688b709d451d41ef8546146401481f303d207bc50386dd10f621e44418a9915d62a4c3a38b3512a224646558caf0e0e0dc41b78c4b194a06ec06d8ca900aa1a342f0855508b61d5441484cd07561e42654c6dd10f62a646544caf8dba21e4549870d0b3a167c385887b15d62cd43e68a9903d200a41518caf0f9a2a640f781e903e600a415185551786116c3aa8a2110521a3c13a879107560c4c16384cc995f329c657849b099232c61d58828995f1ccc39887850eba052c13a831a995b1b7443d8a990f1e133c32383d5168532ae36e887b15d62cd443c8a9315321c24385859f0b3a0dbc654c7590eba28845a18bc30792329c3984c5f95d62b9c15181f30eca317a653c49d01aa1e3a1e4c49b07921322633c2e917fa319c0864ca58f0e1e243ac8bc3194701542f04ca187a618ba64cc60b13cd324e1e984ce991b064c1744c87893618444054c7f8462197a63dc49709dd2cd6151833501ba0b2a58dc8bb16690c460ec83111636285a63ac1a50739010e00c801500852c6e58d8c9898e30b2c0b1831498df011c10d4b1b8b3a167c4c88a1306021b7443d8aeb167621e45168ae711ca257449282a3141207cc6368335163631445fe8b2696372c6c43c4c69890e311e02384068623311c1884c518c161a3c63f4c47895a15c43a68c4718d20c046284c69988e15c437f833118d231b425685710e9a254c5894c6d83e61ed45dc4c69895a15c43a68c5192b62c4a627c667078618ba624c1f30c5d311e2b884ad0e9a2cd64998b1295b309d456c43119196250c58942058d021bf20ecc1d9040a26a44cc899f117a23f449a899d134a26842a184990b2a1b6443d8879104e2a4c291870d028a0dbc1888c4e8bcb267c4ce8595123d08160ec82050bca27fa3c7cb350db917964f789d5131227ec1808499129a235448a82a303e61b6c43d8a9915d620a459d82cd0c1a183c06e80d514722d0c217c54b18b508160ec820511d224a44b0899313be27e424c8a1506021b7443d8a0b03e6317a102c1d9040a10bc2f2859513a61e3c4f84bc38ab215543974b3b8602234e1518c928f1f0c0436e887b15d62b9c15181f317861d9616686f98d7a131431645e598d20812217c42f123e16544fa445b83d207bc5b5442f91421d1c44e8827113e205415189db11c224844fa84990a8616544058b3b0a4614840a18147028a281c1da860b0c1e1cb400687890ffa06ec2f2842f08b61042323c49b093a28e22c2c4990a86292a102c2a31306261c4c78c471316165424c8c5083b3191c25581d91406245450088d5129a235c4a7898913de27ec4cf81f3054627fc18086db10f622045738aeb15962ee419a83330b0a27f430586f9040a18ac2d385a90a1619ac4b889c50ea22d0c61b876504d61d620ecc1d918ea269a186c4a70e6107660ec830d0f1e31244698c689297199c37e46798cf2017c42e48d38b2a234c4a58c8713ed31266368a128f1f0c3463d8990861b07641868987131e165462447658c160a8c4148c9f094e1cc40f682250ec90c360ec8647061a27dc504859511ca)) (q (ReplayFast.packedGroup 6 0x69c08a4d378c32186c4374d3588d206745104d3385d209dc1754d3189420f9c2784d2f81a20a9c1654d2d802e00640204c6d860231b2695c4a10e592bb62478aec9a530f0c26d4cc7814602746634d278b462792692c4910c0d348e24c85229a43030407b4cd383e6334a68fc4a11051334e66982cc94ef036c59f8a77059534760e981f69a37125c2778b990db9345e3e7889f1a2d3466095877d1049345e189863f0e15345644587df0a41344e40c880c9a2307243004d0f892e260a686c3b707b9342e6838a20989712b42b384de8ec7036c62545af8ec616ba684c3311771341e18888089a0b0efc23983de8fc32a6c26642058fc216041024d03949e1e4a680c0a7015604bc3014cfb996e07cc4a8436586ca33ea67fc02f0066232c2bd84e486cb029c05583650c0d33f625584de840b1f84102835d179133ee05380ab0c0933e610e8cf7843209ac14a4ac585460cd45624cf580aa11a42024cf385220e5a678c55d19df0cec3794ced907a1efc64a8b4299d7094c3784ce986721bc2673c6710de12f0e15482e918ce127405780b717861e3a672c4db19c70ee4670c44507b931fe3628c7e99bf12642644cdd87ce335a66dc0cf09c5332e0eb8cca95f72bec1654cd9895612b46204cd7894213b2664c49709d9234e17f818b11a61cba638cc710a6d179e2ab85e6993b152464e4cc1941a32fe3058a06993b050c2914c85808e100a638c1ab0a790c5e0238316986b0a8c61a4ad985460b2c18a831301aa065c56c4c35866a2fd25e1c31b062a091c13a8bc314412d261f284048bcb07a4166418b85460cd45a44007800e26a40c589a5156617925f7c3390de20924189436f86e20dbc5104b2f890a0fa4202431780aa11ac2024279855232120c5c0070316227c56f81d98db226920c5c007134a07644d4899f031609e448f42b18e1a0dbc1b886f30dde17841e48339087628ea13cc97d060a1b744408acb10f61f3455d8519126a23f445e859f0b3a2cbc2ad855d06da1c2c13c8a2115ae1cbc19c86f104920c4c18b82b1029509e61828278965f16742cf897d060a1b7444087f5159621ec55d893511fa22f437986ef06720cec1b6870b04f22884397843b087e311c4cb427984de09e410d8047132d062e4b389a503162664256899f123e163c2cc899b0a16310c154836d0dba21e451682e901f61b5c280418b934a310c0c544438886124a0c5c97d03162692552c937002a006400b886a8317267c2ab86dd10f62b9c54c8abb0de61bbc19c833b126a23f445e89a10316265a42dc3c90eb233343c3843b1939062e65983d30ce607ac5b584c8800f0764003818b13260bcc4c98c350b1622443db88a71415062e00381d903160bcc3d2482f8aae2fba3d2c00703b21e940c5c989130e0db40c547a5800e07643d2836d13de27fc41783370546162c36e851d90f621e43e68a93062a1474386482f91222b7c53547a5800e07641b6818b11a2252466b86dd13e907be25584e08317151c2ca858b0eee1c3205ec4110ffa017c476800c800f001c4c982f303de001c4c98a030a32076405e818a8327064c05b814a831728543da818b0bcf2cc42c5418b866e0a8c16588d30bce2584474855b165e1d443e7876d062a1b744e78cc10162220c0c9818b01c22b841d8c047025502f60f7800713be12b44c98a0303b202f450a43af8d26197a05ecb31066e162c60186f10a82156c3da833713be0a8c59787cf12c224a44748bb911a60b2c0f487510eaa033c3b687a709c60f0c36e89cf10f622043fa80bd01c23314023840307620ebc41440bd816202d418c882904e6332a003c1ef0a320764003898906da0bcc4ff894d11aa0a8c19b80bd0f4a222c5418a93062a065c38647a585460cdc2c586f1088232fc59786150f9e059c18a46158ac61ce441840bd96620cdc636894d11aa0a8c2c586f1165e1f3c05e8171048b1ed416540bd88820a8c19b8563105e20cc418877f00be234c12486710f660c640a58009001602f430a8808800f07bc28c81d906da001c22d82448ecf005c422445b9886263a122c8b912620a8c19b85e708b61c3444f889d0f6e2aec3e68bb90596162c18a8313048a0744058855b0ea21d5439c87970f4e1e140fb814b16ee0204114445b8bce23e449882a3066e167c2ce845b1122222c3db8a8315260b2c18a83130e1602c456c445b8b3a167c2f388f9117224c419b858b0de2156c22d86dd131d116e151887b10f22bac3e68a9317720c4c385825308b5001e17980068c93005c4394007800e179e151833718e1001e28c82a3066e179c448888b0f6e2b7c5418a930fee2ee446982cb062a0c4c57b870b0e1a07a405882750b3e052c3c187850eda1e9407082290c92202c3b3800719b22cfc4ac45e78a320a8c19b858b0de215042ad8cbf1992179c42d88a1954a23822f3c70d113e227445087790f6e1f343a387f705960c54397873901623304400876f0106064c0c580e10bce04ac023848890b7335c42d86dd124131c6601889111161edc5418c7099b316742cf82a3066e216c448888b0f6e2a0c54982cb062a0c4c38580d115b1216e2ce859f05460cdc2c586f10ab632fc39787551442216c66c870b113e22743db87cd19820c5266cc2a3066e1a3c13a83130cee1f3c3db88a6997f0a8c65f4c7998f2038266bc2a3066e) (q (ReplayFast.packedGroup 6 0x2aec54c8ae7053e22c4454802316ce1bbc37986750ce62c4431384c5059a22fc15988c306760db46568207187d2c4635e88b11152008c267862d02de2c425b3c6bd116222a4011855f0ac21304314862d0cea2c460f58b6a91bf236c55d8ae70026004400788df0cd2182c377892b098220a2481c1730abe004c008800f10e61c7c14f88b100460c8c45f82b311860ce448f8a270e5e11b45fe88610d210c8e62481f3057b131c166406b9aaa019e0098011001e21cc14f80670e3e1c8c43b88d70af615ac4658841093201ac46f82bd0cce236c3058809108e0c8a035c67b0579019e2a080130022003c02582f1053e22c4454802300d621ec43c8ae715322aec03388cb11b6240c43b86ef0de609543398ac31622189c267816f1686191c0f588449623003c00980110d7a29a44364ac3953220a431084c89207012c178806b10f2019c46582bd05e2004c008800f00d621ec46d8ae70cce19ec46f860b06472ce4436406b8026004400786dd10e5019e2a080130022003c439804b05e20a7c45888a900462a4c03388770ae235742bd88410e1a1c2446b827b057a199c46d867b11be1b74305868d10f6220c4048ae7193e1d1c25385e3031e2884396884503d618aa033ca930d9e2f142a080130022003c439804b05e21b9436e887b1102220c56f8abb15961d1c37786f30cce095446d86690ce621bc19189030e1201ac349806692071f7c54986cf178a150436688b11152008c345870704f61974204890311ae178c1e487bf031e28ea481c5410026004400785090ace233c42088b3893e1482191c6cf178a004c008800f0e1a1c2c345806700d714242b388cf0b462102033c6cd0cbe197446d86cf178a004c008800f10e601a403588d700ce166421080210a16231c24988690d760a4414d8845047a30dc15981f310d5012e0098011001e21cc36786cd116200cc0178023116621ac025887f178a138c2a0890311d62b0c43b871f0db221ec440887911062aec5658a930e8e1bbc379858b0cce0954198833f1086236c334867305ee21bc3978b1106ce0c8c5b38a609623150445888a900260044007839907360a442fb884511ae07cc1e48bfb042e08245104ac38022004c00788b3009621fc48188eb10e600cc01786cf09c615046ae857b11ae1c8c36c887911062a4c3a3870d0bc60d9c0da839b0696001c461490391661ad648186c91585012e45986c9009623ac35a89030e2e1c64350869f0d5e2fb404c490386fa240a35ac6b511b600440078013116621ac43982f7002600440078873053e1b7c43d8aeb05921e960f988ba8d6b012c4758011001e004c459886b0d920cc437e8877066e210c1be8bc70e2e1c641cd869f034a0262025c0130022003c43988b310d60a7c025871f10ee211418086b50dfa236c19881f314f20b2235ac0130022003c43986670cf6237c46d830103e614463058a910c55012e0098011001e21cc459886b05ee00440078013116621ac6b7887b15d60a7c422804b06620b240f988da809700440078013116621ac6b7887b11022b2c422804b11062b841d081b50a2221a406d8b1110d91446008800f002622cc4358d6f10f62204565884500960e641d081a306ce21e45168705097e1b2414f86cd005e00b40e487a510860de4108809905d203ec34d81390c720fcc288404b95d62aec54c8ae700260044007829f116222a401182910d6a236c0f982c9059a087419880db01aa037437c86fd10ee35044148d3f0c1a0c4451c874b1686012c2af8cb29adf004c008800f10e61b746b6c0130022003c43983011175359e0f98b7d0db535960d681329abb1b3c019802f0026004400784e30ae215ec420859511ad22ce6b28d5d11d6359c0098011001e21cc45983310566230c1ad88770e3e2cdc0098011001e21cc38f86cf15761f343798bd10a8204fc3a68539119615344204d678566230c0098011001e21cc4598331053e1b3c45880230b1e0d6c43b871f123e227c44e873515761f345f786f30de22f442a0816708821d345a188cb0efe155c2a688d71082064c2d88c7b119d35763648d5d1ace17342e780991ad71a841bf87169acf1b246b34d5d8d9235746b3c7190e2a1a8434f8381013135764678d6511661b24017802d001e163c4878d671ad222dc099838d0e2e1a846ae4d69802600440078873053e1b3c019802f020a0bf417487c70f92203c44284d518f6127c43f86dd1082138c2b8856710ee1c9446b4d678b1e233c0098011001e21cc14f802f005a172c0d288410266127c43484d5020a0bf44244d658566230c364836706da2b0c4754d638c1a183c51c42bd857a1bf23f0c3d314d20b3435e87e097772eec6244d618e2e173c2e6837f0131357e35e84cc8f771eec166484d892e036c42684d49abb1a7c04c4d5b84f628ea6acc3d5079a28d26abc8091115355615e86fe9aa711d429e42bd8022003c1ad834b057933f62848cfc96eb07d45ba4d5181e60b621b1c06f00da1a221b0c36106c601ca6a7c35306aa2f2c03984530df535360bd832c9a970ca412d832e9a9318ac6a3c6bf0591351668186289a87253c00b801510e9324641388290a46149c1da86410b4e10d46484a3383da28ca6a0c33d0cea1bc269fc60f054a20a269ac03d0e5e34d269ec3370a9a2a6e1658a9b099534ee1838b0a9a73) (ReplayFast.packedGroup 6 0x238a011c1f30fc1003e035804b005e00c400788bf00270d1416e4011842218e2007c06b00d223ac0098011001e211401188da805b1a343ac402385ee0a8418580130022003c0f9802d10ee0d2c01187d10dbe21ec5738aeb059a0b240b7834304aa2dd460c886e80470bdc15084dd001e004400988770e46235c36f887b0e9a07cc454802315ce2bac624862b059a0eac3078a3901a203541c688b689bb003c008801310ee07cc17b82a1116222a401186db10f621e45758827152628b4166832309ba22dc3a68d670d7a183c3068a3901620354057887f071a34cc38888d70eb221042ca87090eaf119c294474d801e0044009894b10ed137617b82a103e61b6c43d8aeb059a0b240b78879152628b419188830e8e2b9c442877f116222a400980110046003c06d80d110fe052438887571082125435e84a50e9a359c3168a390a8215ec12a843f040e1d7c46b83c90e5e0b9c1398a20805b07cc17b82a1061622c4011871f14d621ec4408879110a2b9c55d8aeb15962a4c5168d41059a0b2419f80330e5e2d0c3a887ab0efe1f8c191802d01b603440a487570d7a18b41d483d7186e2fa414a432386ea0ba40cd870c806719cc624843d0ddd00b617b81f3054229ac43d8aeb05920cfc166830b0efe00b4019809981620522019c71f05ee29ac43d8abb1a82008c1508aeb05920cfc45886ef0ce61d443b6887915260b344418747145a22a401988d7013203840578d3310b50266573809880672b9c01980998df22b0a019c8b7116200cc01780130022008c007887f01c2143c05a8c911082159c25684dc805b22dc17b81f3054229ac43d8aeb05920cfc19882cd0e3e2aec6a088830e8e21e45168a9315ce012c45888a9005e00b400980110046003c3768d6706463124305860f0c1a21fc21e886f14721cbc05782e91a660d9c6668a21064e0ca446b8459047207242878099034e04d23abc2a11152008c4148d3f0c1a28e407e80d10ead1f1e1ba810105d11e9636e8b9909e11c46019802f0ae2179e25684e284e30d0c39c87d480d701a4461827100d51476220862e80d701ac45b88eb00260044007887310ee246c43582f70a3a179c46b8a7b039200440078013123621ac17b836d055222c4454802f005a008c17482e701f604d4463850d108a233c1038209092e042c08486df10f621e44148a9307fe1c4438784ed08d60f9c5114711916222a401185ab14420c4446d45e786da22c445480230e461b7443d88790f9a2a4c5168af711961c2c56e8bc28a3b246c475838d11ae1c8c003438d801e004c008887f0a1e33fa035c0130022003c439887711d60db415482fd071a21fc03588d719fe15ec284874d119e1254256810510820ba42d187c7101e13521c6c00f0022004c43b887305fa246c43582a901b6236c3d28a79059901ae47587230bba00cc01780130022003c48d886b167e21e4549891f0b2a33640354271918609c44718069071a22fc47589030e3e0db415488b111521b7443d887915be2aec3e68a93145a298448f8add05d20b9c5fe819b010a1e9c38f82a906da2fbc025802f00260044007803105ba0cc442286f10626081c68b8228871b177447580130022003c6b688730e3e0cdc1b682a9116222a4011888d0dba21ec43c8abb15d61f34549858b17de298448f8add0a3a30d42208ad90c2909c646180130022003c46b827110d6238c48185e684e301a447588c30e420db4154804b116222a401780130022008c007803105b60b7443982f106621b7443d887915761f345498a2d0de633c45f7831317f62b74173855b168609c43ac4069809601a401780130022003c01886990dc20e3443b8b1706ce0df41bf83810e2208f404c8849117e0e2616d838905b9212600780130022172442085cd119e127c2df88f108ea11e446182a90b1e35b419b884910de162433086090cce202c5d64849855222c4454802319121f0c405883785ce182441b44bd85360e721c6c38d1206238a1c6c6990dc23584467800f121e163c0098011123621ac15088731ade1254363871706ce0dfc1c080990b9212f41c6886909a3041442484d4871b00bc016838d0dfe134409c839102690e36017802d071a0e240994d618daa35826b7c6e10d3235ba035c06b108135be008800f0026246c43582a100961b4c36887170c120dfc1c080990b9a172446788411ad3127c50d4bf989322fe26aec6c70e29179e2ee87251662179a6aac10b09dd179e46b80130022003c2f3858b10fe150447884ad0e9934f639c87d5068132b62e0871897f3036c69e4bed8e4a1b725e2c80910f12d9e1be834b064d246e025802f00622dca481c04b05e20bdc48d88be91bf0d1419348cb86e22fe245dc17302de2e1235ac337111918861b98bfd0e15131611c865e80d715c42714067853e286a025c0130022003c03388eb00961b24035830710d21a6438a87170b1e06c41b3837f1ad202642e6802080d7019c35a88ea80cf012c0098011001e1b3c033874d119601ac43b88bb11b6004c008800f10e61c7c17886dd10f228b4549887b15d62a64573829f11be18ec262880916221884481888c8c4315842af860f0c1a0bc414f88b11152008c37686750c4618845a182c9099a28e445f80d3060e22da588cabb15861bba262c0130022003c439871f0dba21e4516887b15d6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc44464a43948624fa5d0c49716592e4e2b086f2970f157c1e784c896b7033c07d813482632d6c680895b127e254c49983d316d22a6443d813096b702944af80ab014e15046c786028ad712fc2b584e70a260d921eccb1107b12d2e08185ad09dd2be62368ca295a70ffc5498ad294a312ec528456b8ad6256a344caf9071915ae49782fd0ad51a0635e860d0c1e2d6c266456b825e251c052895f11de02ac053809b0112021c457808b0c0634042c785b112c624fc60f871f0a9a126436e878f10f621e406c8a991576209c54984c909ba1bbc69185210e121c341e78255032a119c6ad40a58ad602ac05380a506ca180c2c786810cce256c34482f105fa24bc286850f128e24fc4a184970cf6254c5a98ba107a604cc31780fb1726211a344c56b0dfe2d2c4ad89530ad61bfc19886810cce0d9436f887b15ce2bac6a4867b16a51a0637d856b8ad602b232bc65f12ad0316062894312a624fc1e9895b0d12257c41f86810c12195c371887b15ce2e1c3144d9787a62d1232bc95b0d12195c4af4d93907e1e8a062c06516ce03125a2c6d914aa18b2062c9530d12257c41f86cb09c6136c61780c48d13045c5a286cb00ca1a244a18b6709b52aae54c8b368d131a044ad8689014e02ac5a285ff129e155c4a98aab1122364c3774d958cd218aa6c9c6690c2e255a6c8c2a115492d1630b8b4498132bac55d833f18120b425a2c95312b61a043048b448d13256c34086090d12254c30b8b4592ae2d4c3348b7e8d1324fc34489630b1e1a043658609015602a45a2887b10f22b9c54987090d16364426d894312a62ecc59c4d9180ca2d9a5a2c95b0d021b62344c6e5168a018c03286170d112d1605580a91689363e04480870116155c2a6894f0b6a307a6c6c54d0ddd362e1de83e09b13056429e464b815602a433386690c95341e52788930ddd2d9e1de83dc967b02a40538b3c8d031a044ad4b25877a33fa340cb2512c61c8c4a786811a0e257c3048089010e022c4a9883f0dfe1bec3d183310696199c33d8aa512762d4c6c4885116ce1ef44a38bb90a1a0c0c4974d898c1218aa5b3c2a3108e214440487bd092e2ee44a183030a1e24ba592cd0712be2e443668609015602a4044808700c6022c30d869912a6045c11f86bb0dfe24cc33383310cae1e8c5b38aa5127607cc5928bb89b0f295459c4d07815602a403180650dca2edc4b186170d122d12680c9470b7634025bcc8290f82293237acbe30421179615285e485c32de407d8681014e029404480870116254c08b8d870db221ec43c8aeb15261c3468386c105c20414497813b026a0c1c06786f51549341e34089530db221e454981171b0e24fc5bc83ff0e1a1c2413d819911de026c0258a2111de22bc08482e31a0d2de649f8681022e361c36c8b7910f22a4c1ff8d3109e613bc63d84950d7a128c4a1870d04f624cc34086d910f22a4c08b887b15ce136c49f83e912a623bc04d88af078618b40f5872d179e28826c3c0ab014e163c2cc85ff129d361607984de9b0718b435f82cc8d031c8c1b2894e86bf0d7c34048d78da6235a275c6c109d5338650c8ce09b0308ec3314d7f869a0d3c0394c7784f6166410a8497033231dc2764d7d8a8e16542924d7b8d920ca4197818504b601ca6bcc455030a01ca186c4a5061935de1598d5098a705d40ae45298d3616e423f435586aa16045e48afd06a61bf20b3c5290a4206540b38c5286ab1bfc37d835515f935d624c8a1a96bf19cc5af4d738ace33f26b8c02b005218ba6b7c05f10ba19da6b6c6231a8d358607680f502b9354e2568d531641353e4978017003200544344b6189322d8266bc3a519ad003e0078d4e86c3003c1b04d2d801e34b2021c00f008530b60078c2c947b003c51e408f801e023a48bc00f122d30ae0078c2a811b003c0464041801e0102048c00f012130a60078c28808b003c02248ab801e22aa341c00f0d052f2e0078bca9793003c5e44c0b801e302a58fc00f163d2bf60078afc9583003c5604aa3801e2a8a589c00f162529060078a4080e7003c0394681801e1a025c5c0ab014e2e2a6afc18502f60caa67fc45307b932461ee84e294b3168c3844445888a10920e5c17902b5019e1ad8a5906b61bfc0078c9110e60bc441a8b1310820d6c5e5887f09321bf433d8afd10de060c43181fd0c16019c16e417f82fe072a67bc17b02b9324641a835b19220a7437e800f15fa242c0c186fe9923003c1ad868307412f3617b82a1179a1b6a5f4c6170da618e2519c6d70c7108160078204879b0f541e68a3288d313c423484ee946b07c40f58a34978707b415282cc975b04140934805900a13325ccc0db11d52cfe30b84c58d4e131256cc8011237011c62387d50805240e356860291e31cbc3a887ab0fc60f5c0238cf7186d23ae1e98a9f0045238e1e98c8491b716a438648d78d2a1c5a467c54d1659230e24f88c2804707cc01186bf14d1231e1e3860d0c59230e2d184ee917f168c38648b7893e164427748b18aae2da2454c49709e1221629b885b88fa1972424c18f03221c323f0c2ad093a20a23eac45d0915117e2f4845f09111d7e1e28a348e9b0f4c6af8b388e2316fc38a44dd8a9a1bca1c6c4990a9a132a0f7c50b03dd01ae3cb81f680d308e41c1832e809716ac1f484ec80631834398402f8e1a2b742d7400f801e) (ReplayFast.packedGroup 6 0x1c944998aa915d62aec0db803112c6229c08b86f080c7018c4ad40c595322b9c06240ab95ce2bac6a440638062258c49f80a901561a6435d86671722255c305883f171221ec5738629167218ac1e1894316a6136c3678062836f00c43258962825f1a541be8716822f24ec1988b3c80c3018449f40c597e2132204dc2a105d50196080812a80c300c44b1895b0d3202944a780610da6031405580a90112019435d866712660c14023809b0c722a44108801f03c21b7c1ee887b11022a6456587f5043207c4031894316720f4c634868080c700c44b180a5010e022c03184ab095a174c6ae4063822e00c44b1806309b5026e1f28047060a02944a78061022e00c44b186df110221e44418acb0fea0ffc5708219080a100c0f9812f07860f4c49b8947128612ac1f884db16ca018e5228b5280c300c44b18061014a253c49f82030da60314031863907ca24cc4ad82070412011c36f888111061fd457084050806121424383c7013606dc095409b91de026c457810101fa288a0dbc0a5129e1b7c4418ae110f228b44408acb10f61f34023803111de026c45781b703722884042872f0e5a1f6c0f880fd055a30dc09482e9049a090c058831906ed04be0828c3b0bbe04aa06bc60f039e18aa031c0310d32258a030c2f9126500c65b68881159621ec575808b0112021c0308aa512b602944a78723013622bc031892f060624cc0f980310d7a1b046b38b4505920b345d38255087e0ea406b88f08063022c044808700c22a9449981f312b602944a78b6d10f62aec573872311de026c457812f12be300c6a080331a7e1d4401882a70e62231c49f4031915e026c4ad808b0112021c0308aa5014a253c031892f06062db443d8abb0e4604bc4af8d4118062b9c49980330ea234fc0f98aeb11de0b3441480d1006104be08b895b011602240438061154a02944a787230e0a001c49d893303e6018c497830316da21ec5758ae7069604bc1668ba7019e250c3808c4f05c3138c27284ab0a2904be0458089010e01846c84063811602240438061154a018c09782a11286046c5b688830e8e21e45168a9310f62bac573895b014a253c39188ef013622bc17b8bfb126607cc16680dd01aa1be441483110ee21e2408681bb1a662bbc510412f92862db443c83ff1526256c052894f0e46166463d8af705c6125c052894f0b322db443c83ff152621ec4ad872311de026c57b87091052182c63b4063811602240438061154a256c17b80a5129e018c28589470b32256c5b6887907fe24fc66e84bf0236220c3a38a2d10f62bac0458089010e0184552872311de026c457893303e60a845e682cd02de335407087690ed628e410382e706e60dd4668406396da21ec575808b0112021c0308aa512b60b844a3812f09562ebc1508cd3126501864ad80a5129e1c8c59b80611b26257c4ab86690c16195c4a180870112022c052894f169e151c60f84ad0a822b9c4ad872316fe18a45a98d2880c31a4c052894f12b61c8c32b89430db221e454980870112022c6c9895f169e151c60f84ad0a82209c55d8705018a02a405380610ad6199c3788331106a199429e853700c6163c610801d0e1a056c1b382b3072e1b4418384f709f628fa41acabb014a253c4ad87231b26257c33386f10662195c4a186d910f22a4c043808901162d3c2a38c1f095a0314211865916ca1b4441a836706da2d1a41ac95b014a253c3918af70dae251a2b5c0c50cba197c2b588350e1a247c1b38a2912752d3e4ad8d9312be02944a78723169e2db64ad80a5129e1c8c36c465792b602944a787231566256c052894f0e46364c4af855700ca018425f858d018a02a40538bb7068a0acc32b839705e21b7443d8abb104e1bbc5d4866712ae0c9c5148b6d0ad704fc052894f0112021c04584091afa15ac60f465792b602944a787230112021c045836714c22bdc386868b128e163c2ca8c1f096614e41928813014a253c4ad8723018a1bbc5d486670cad2ede6c9895f014a253c4ad87231276232c2ab87050152029c0448087144e247c1c3859d176e0bc41cb833117af204c3794bb786da0aa4052894f0aae256c39188ef013622bc36e887b10f22aec3e68a2d0dde33c45f78bfd0ce628ea51fc0870dae28fc064850297570a846094b8b97561c2a521c5570ddd28fe06286d0906b02944a78089010e022c2c78595183e15ac29c4741888210ec2f445ff8c162dfa2b5c42300c50d96334860b16ee18ac19881e705ad076e2a38ba88263076c0fe4063810e0184031801b0476056a031c08900c620d40ac823c815b163c64d40a58ad602b4052895f015602a405386030b1e256c09885b512c61b6443d887915762a4c384870d0d160d9c35d839d0cce2f5a098c13112860d942848947010e02240458c1f093e02ac05380ad0c06256c287892f0b1e15ac3a086d88ad702b40988943014a257c05580a70112021c04583650a1e14244ad892f128e1c7c4b182fd0dbe21e41ff8b8b0c06307c2c785ea815b04c44a18567015904c6052895f0262258c2b58bb7147d15ae2b580ab014e0224043808b092e12644a3812f183e14342d885fe947f256c36c887b1532290c2a08a3e99471c340ccc19909dd28fe052895f0ad60d944ad813112c61b6443c8a930a1a12fc05580a9014e306c2c7870d06ce0e741cf8a3f0662)) (q (ReplayFast.packedGroup 6 0x34b600c8015002e0082694c7db0c621b2c28347d588061f542034b958c3618640204ae395762f7a426c305008e1b8c57181288f3f0c14023879e8aab2e545d3884d0aae15642aa81f504e100b6347802c99ef0e0438b4cdb8e46250a282c0ef05b113fe27f850499a715342934cad86b20d5c0394c6b8932150c3c7495f92be14e2629c4ad1642257e29b8153083601ca2c5c88f115d160e58f858b0dfa1bec2c183608b171a141b0435392be314c43c8a2d152621ec255858b13da334c1a989af128a243424a8c6b05520db41918bfd1052334430589e498d7289c4f64c538956162c4f68cd318d5162e25584b1095e008456089eb18a6162c4488adf18d7257c36d4c538e4a1c444f1495f89560bec4c2458b92be0bc42558ac113d60d4c4d784b1095e008425689e10d9e1c444f18547151e162c198899b1aa230e24afc4ab158227ac25689e106a626bc25884af00421b1c24a86cb0e22278c2a38bdf0cce257c1bf8381002e0aa436d869f10f6357441388290b1e11d4290865d0c82279a4afc71712be2792388c6c70e221a8434f801717cf0e046564237846e005a388c6c71aba1c5c0d885bf06fe005a1d7c6ab0e2d0d4e1d784ab19a627b425884af00421b1c1a98bc70e4a278c1be87170e321a7c2e08016875f12ac1d789e48ac711f423c86388a370d241a38072875f12ac38889ed095a27842b18cdb10f22a4c43d88551576251448688cd09621b3c3658ac113d60ebc1988c6b065a0c9c0d4836702ba314c3858add0e1a01bc0af868b0b1e33642d48be713ce182c3348ba90d1e154428d87590ca6091c5a14be7895612c42578021095a299c212848f0c050ebe5bb86f113ce199c1d7471189561c441a9c9eb0c962c7c1a98bca8e23158c66d887b157612ac25884af004212b436787110d3e1a844af80170de20e145f3471193c21b3c36386cb0e22279c32f867d14ce109423a8d5c8e232ddc334833117be0cb419389e303520e0c38880168ac7336c43d8855157612ac25884af004212b44f086c7043e08d411d89e70c16158c4f68cf713d619a45ef864f13c61a2c38b8715070a16fc00b4cf7895612c42578021045e34a22b1c4ab096212bc010822f19b621e4549887b10aa2aec5738cf70ac627ac694cbcb0c95158e365868b095612c4257802103be1b1c11d89e70c720f7c04a89c1130a1a3425681dd128a243446686cf097e31545bb856303e60cc4386899b06ce2ec4680cd6105b933de38284ab096212bc010823b13ce182c10f864f0e1219a466c835513d5336e36e84ab05ee266c17882fd12da0d146bb4cd389561c7c56089ea99a31c2c56e8b2686bf27fc2a189f4806300c41af4ccd806235e2665c0311af50d560188354840b00c4102400f8062003a1b0c03106c130b60188c2c947b00c451e4c2b806230aa00bc031002d00560188014803300c400c4bcb80622f2a5e4c0311791302e0188c0a830300c40c04b1f80622c7a57ec03115f92b060188ac088f700c423d4aa380622a8a589c031162529060188a4080e700c40394c7784aa34f2635c32d064e06a467b4bc5892e2f1436e4a3194621b6a634c0310ae615bc0394c558c163652627c61b0c3221ca324c031003219225dfc0310b92172c5df4c4d8b1e16445cf8718921700c46bf421581de0c1c485411d8e461b6443c83ff042a220c3a38a9310f62aec54c8adf0b32125c2ab8887090a2cb426585e30f7e1c34379843f023a09ec12a895a9863155c5d44a438e42290a3b3c03100321d9a610cc210a0212ac25b80f89843030408a4c13806215e42be807297f315bc29e4bf18cc61974144823c97d300c400b80150032210a5dbc65d0cc2187c5d7c28704792e4623983bf08492e2600f841f047d2a3615d82b910d520c60d38a8c8a530fcc247852887fb0f4c1fe45638c162ddc3348ba90d1e18ac5af817304a21ce439788311442167c2d48562832f072430240998a4e14840cb809896eb182c50d446f853a0e82089c1130119110e237844296db0db415482ee96cb07043004b59806217d40e38c0b0d752d4e414889d0e1d2d3e54987df0e1a1c24290827b08ce2c9a5a3c60b16b12cf615489949637111c2134b199aae1bba57ac9b503e625fa55fc53f0a6e05ec0ad4a8d818e056a53bc031002a34b251fc82f13aa15344f74a358b9a1aa438a49638062005c00c801510ed010e018804292bf19a462a495b8e4233324abc30314ed250e15f8942909b0a8442649538cda2dd24a7c49f1899251e0148a34879b00a41e649438e0a001a49fc2a317f124ee1808d66909b0bd442648f7813e2c623f6c6cd11ed0eb61d687ec926f0ed4635458988fa1622462c6d5118924ce30d8c30925f187c6c048f18d462fa2477c249199522be1428b1a907f031c69c48358c2e34da3edc031002a006400b88aa8ed700c457a4043802e010a37ccabf0dc51a0666d82cc8caf1df440d464b86961bfa2b5c36d187d13ee54c8b68890f2d4429b40f7803603da018c03112a5121639086ee872f1c942ab8a5c836f036c17a82ca822f03cc28a40a9866e1bc2053c251049a085a052c1e10421022e0ee81fc80c70d4438040618476197a018c95b00c224bc052894f0152029c031895f036e1c94018830707420cc4044c8130de1021e5278a8c8063022c0448087154a0bdc052894f12be) (ReplayFast.packedGroup 6 0x30e443d888110f2220c55d87cd0fea2a4c5168ae1198e37c26f9ca151bb625ec52782fd14f937c653f8def1bdb37b44da4def85520db45e88a2704f20c8c5f78add06762ff401c8a3a9bdb2d1c4db4deb99c60f7422885369bd307cc4d34de38ae20fd26ecc29b0d7537262e485cb1bd1371e2b383f49743281c4eb89e51b4e2e826d5c22d162d355e0f98da49aa716cc23f43258dae13f218ec3830b920062116cdd9077a0ee4116831d1aa631a46e3832496a30bdc4d04325863a354c2b883c3045a37641dc83b70ace134c63484b91aae0df46e083bd003e0074228836706f20d1c14e801904221a6c5a886391b8a36ac62586c90a7e11fc192848104ce079c0ff8dc91aa21b6444087f51bc636946d44de3931a272462389749b8f08cc3314d578362371a6a4c6d70da20aec15c8c28993332644f24a5f8b8a297a29dc2b30a752c8e26983f4964315b4039418593ba125c4f541838306061416e4a53812a355a389ca5316d108b618e8713164206c4296822d1bb2286423e80188e272c8c2c78713063a354c2b8856706ce378a5a8cd0d0a0635245b38a329647354c38984ad1646371c1c345ff9b82001c4db89b5137626e46df86690bfd2c8e18e8d53095a025c5a88b231bb1355e04b83868e270c746a9856708a22c840d887130b92124c6ab801907b937a64b18bbf1bcf006400b80151a8621bc43187250cd22b4656889269bc3182431c4b219aa612b418e8dd9003a0ee45904dd9863a373e22883dc9b8f02540d48b510a7d36864278a4f103222046c5c6d913b62da44f44d53863a338622883e296470074590c53f02f606a40ad4589952a298229dc90b05b90c7629d8589063a12b4671853d064a185c331453b8b120c746a98b231b9e362429d8b2119c211f46ec4ce18cba198436583250a792c861468a19011d14ee29b853b0d960c943314a2b84ae1aea2c4cd8b1aa60c742c48b21070e354c18e85891642362c2568a2b003236843898ce11bce0f726c5c31d051a338411645899646373c1168dc71bc214dc2c4847d1b16379e0388bb69b8f2c8c6e380190a7a0f84365807117e108b6146822d176d362625d8d889b9737042d98871003200546e589629bcb20c429d4ddf995a0b7253fc0251169239e6e989af09aa25a2243ca7f11810c766a9836711ce12b459084871b2a056418e87011bbe14dc1bc837d1b57163c1e18de50b6621c400c8daa9bcb163c6f1c3c31895377e5a883b9012136fe57a8994890f239c5908dbf090e0e1a6e6c2f7135136ce53d8a4c9b57258c431864910de1c7c30586691b55312e6e08dc50e1a227c4258adf1b99121e1468281090e025c6ef85f11b2a36cc625448791ce12b404b84869bbf124c35d4dbf91ce36540d48dbf0b921c4c2da84931aae006400a815b00de0f72249c44b092536fe4738da1895a338c29b48e78df6239c6d0837d1646373c1b383c31b7e377c6ecc0190099372e38f88729b7f2c8c29b84b90099368614682811bb21aea65eccbd1bb61c3444f8adf0db6372a473cd5311ce2c8c6e78dbf070e2c8c6f18dc71b41378e2e485371bc312e425d80909b43368429e853b0ed61b2c36387130c71371e00c80151b8d377e2c785b31b8a36f4386889f113a2b7c55d86d913b6281c5068a13186227fa6eec1cb0e01239e5918d531bba239c29e4db3818636ca473c09311cd377625c84bb011d376e6118a1691cf01341f1801d11cd376622583e29b7f0edc0264d539aa636fc590801705020a3400f83dd1baf112c35d45f18be21aea590c1b103522c826eac23503c9374614682870cbd32f64238a4f152622043868cbc9b9f06c40d4853a9b6705dc0ad4d53812a354c04b8db3070d37066de8a151ba2285a6d9cdb3095a17246e04b0985462c220f0c6d30c7207843684db3803e36cc6e74805900a1b6252fc4b314bd374e4d784971359373e04a8d53012e373c1c34dd18e4a280a6e7cd53012a007c00d8da11b8f056c03783e09b4f369c4eb4da18b9214ea6a9cdbf1aa60c743808dc708ea24bc1e18da10b6637146de858f06ce1c3444f884b15be1c041e1892f1b8a36f46e6c6d91b9728345038b47142536f66e58dbd1425372e38f8723140135461838d509b9328345038a1313d227fc62a8b0115ed371e6df84ad1b83007c6e085369b8b285450b8a030e4a1b646e1ca551845368600f8da11b83104c1ee4db5942a285c4ef8a030e4a36d26dfc01f009936862e48da09b7b1c844ff4dbb85ba34ec07c4db9942e27ac2cc8a009b5336a44f24db793da280c45889de9b6b155c5964db388260f826d8c9e90b3227fa6d7cab30e1936b631b81e49b571c3458086289b5316644fd4da78aae27ea6d2c60b1689368e3698a569b4314dc6cfc4ad0099140e36b85029b3b10e430a4d9b8cce1bba1b5c67304aa28ea063c1a7018e04621b4c36906d628826ccc5bd0b7221c600b88709b2b12b46a98b510a79364e27180cf048936465b484c909322782282c073195a14126c7c33b0ded1c76351871c9b030adc15a8d669aff0d4c6bec50b1b0935ee0888a7683df03cc0f74c7d828631f26bcca99099135de3bf81489acf0fc40224d618c3618e434d869d002d35761f886389ab72a8c3814d5785021aea5e5cbcb0e0521c600a801910e1352634d869d14ed34e63cb87509a6f0fc41f980150089))) (q (q (ReplayFast.packedGroup 6 0x227c40a8adf1b150086009800f0a5a0ef46f9885b003228dc634825704b60694116839c8027003c116889b0026378c22883e108a214bc6658b230a5631a42b3804d1a960aec1e18020809b0ae4117832e8043023c6e484f88027003c228822d0a5e226c6658b23002614b42958541078601341fa86cd05762a34331887318520bdc119802118d21c4c43f43f58a5e0cbc1198c6907e9124e2e185c700310f6e2d985b700310c7e15986d08513383c4fe40a5814a249c4d140a5924e31244c6400f801e0ee425c80a50a6d072e33489b6814b003c1dc84b9003a02940e5853d18e237720e5c3db014a003c1dc84b9003a08b429e8c71184a072c1448175063e3702225cb010db221ec43c8ae7152637bc38643db87b616d42e48493001e12e41dc8c711bee00621edc3c3045a003c05284b9077231c41de85330a7a00740e58c2502ea163c18f832186420e6a18fc5b3063d0c861788dc517f22c0218fc4bd0031029632580a4853326640f98982814b003c1dc84b918e2007c11680a5051237046e5829b1b66112c2fa851b07390a262e485b50511029600784b9077202942da8c710b920a2600c827f892637da13ec90b064d099e1158e02814b003c1dc83bd0a6612e429e815318e208b413382b3068a0ef419380a504fa0a22052c01f014a08fa133c00f077212e429e8c71077a14cc0a9822d04ce09fc00c869d0532112c6ec4299801e12e41dc8c710a7a054c1de8533045a099c13f80190d3a0c8418f807304be0a3c31b86d084ff0cc42c783c308b2170c2d987011b8a097c625807307b62e845ee8c15198e182c4d281ed1b41099e00f81ff077a0edc133807308960a6434e86bb04fa09fc19386c90c710a6600f8019047e084419386c90ac5099e1de80a505320a2413340a580321c0412b83270d9202942b1470188e211f435d428984560a246eb80728a6712e463888851be6006227ccc29122d013649785330099135e366853309f1083e15c8bda809b0ae426b400f94c6367c44d8013045a013467183dd1bd636546c48c7100e2080458b800f0572186c10787010da20c846d6420f9b3e226c6f58ce318e2004c0268d89045a2c5c00783dd00e2080415c820f0b8616cc22c81cd0b1e10b41e18dc51b82312c66389a312aa247446e8a0f17ba0dd41b9833f067a28ea663cc1511c224844ac89e9134a284c50382a106ea0dcc334860b1a8a28842518d2a982b1b64621887b1102326c5738abb0fea331c62783751829313e6d289270cd213da60ac68f11b224644d089fb0e9e28225eeca0d140a268c4c681f31799003e1e1887310d6023c431886f108a182c0f983010c5a293c44086db1b96003c3814b7b8572083e30d8dd5041e005a5a3c22f03c914c6439886b10c621146ab886e89ef37a44c844d784760cba009c89b045a0acc026801308a21364634890b17ba14ea009c89b009a12b4159822d0a62338c1ee8deb1b1201c400984d709ee023c11f88de89ef0acc30d84f70a2a291615983451aa1135e6388c150c2e291427b85d88027013425685311136135c6f583dd089601c46718c7105662d1c0fe8012968f16cc6d980168a63226c031804d095a08b41e184df1b0a033c07a80ed0a62338c6f58c711866298c5a3861b189e023c7054b4785662dec6a48dc1068a0e6c1788b47131e284c4e58a0713d228344bb80470c1619a4082862902521df44284b478db221ec5738b47132227ac4e68e1312f12d1e7088b471c2b25cc4e3898b1c262792708c9c913ce25d4709898c9c1721dc0488de68a63013425684df01da033c6c2889b00c608b46718deb18e2382c708853110e621b40478869108a00846e58e13820a2132298c5b30a620a6c00b44f7896613dc29b4e118b6a1c6436385369c1f155c4ec45318566186c00b820f046a0a3c19786330a621b426d0cba10c5a2d146d089db1426155c4ff4ba1974228226eacdd5002d36ee15983451b7537966f2850089ef13dc3684e0d820a09e2705c4b30b6214da704c50f1b092a2e5458c469c0f033c16e4aaf89662aba702c9bb1366155c4d64db5994a36d26d8cdb11429329665289de910b10844424e03852e099a42dc42110b538064d98599135d37fe18c831504e608a26fec7f711791d6e0bc875a9bf71c944b14df998b225326fbc6a11bb137d64028171165922ae3ed89331155030606080409be7197414486629be3289c4da471d8da61c726edc0a9133d371e24b8d4482ff0e741cc830702fd36ae6e08006997b0cdc18c4b3d846e197a44dc89b14c7338c3498a6294fb0a8459e489b9b3e226c6f186fa913736ac6f5889b1b8e0f0c1ee804d089616cc2db858f14fa32f46d980171b9536ce34e8dd8997b2c045fc8cbd0a1e30e2580c9b9140e28345098669123e2c044934cbd97f230e46c28c4297f332f436d8ded10f62b9c6d94a7d942a376c4c98a4f05f629f244dcdeb1b56163c1e18ce307ba01340378bf9184a37c42ff8307113537c66e28dc11be226e44c7897706da0be465e4df18db230e443d8cbd15ce37be6d98ded86da26ea6d9c36d1bd928be4dd8a1313d625e4154836d187236ca449cdf3145e37c4423884f149e2a4c5168a830f4222044498cc70db223844dc898f12ee0be46f74a2f9376284c4f5897905520db436c8c39145e29326f8cdf1140e2d1c5064df18db2) (ReplayFast.packedGroup 6 0x19fc32f4a2598aa37221f7c3ef1449372e00c80170081372665089c892bf0a844d0427784ee01c42b4895e8eef1c343bb86f082ef27ac4ee8a09139a269c4c8817712f10a5e14b87649b8b071c0c341b7854206da6dac3b712bd28ee46e891d12aa28ea6d6c8d91232254451d4041808a01042834da185ea2e9a5c9cb930659367e33489a296371bcc3788be90cd2369a2ffc53f163614e2229c5ff0a0d0f8e22983e295f72bec37945558542125c26a881f15d615526ccc2ad0e61362e6a5823e9b130e1438c4d7f8372178a6abc70d0e120d9c345892e981b30341644c6598161aea269c2a918c90ebe6ab84d3177e30cc1d74d578e32134c6194d458ed2037a6a1c0150032350a436c0150032005c4364d43802e21fa695c785032534a606e85590995344e06e84ca85631c84158474f8d1e1d3a13ec4b504f9336e2ee8cda94ef1b5c53b421586b20852669c49919a528d636a8a3497231a8c2e2861711ae231436a87150b9e1f6c14386651ba211243b58b910c71344602b8bc90f450ac662c82b089133164244455585ea1552628c68d18a1226e390889a8e9f1c843a74bd39ae22f4a687c4b31bc928661328a1894eb028453a427d87e209f20ffc2b303fd114615c845083c3186c0f04a7794ee34a210ac06d042933be34384a8997b0a8c65e431d83620c72674c4e71afd179618085e4985b187c6164ccd8b7636625c4c09717112a363698d6a888b0acc54643b987721112132c26519992e660588dfe96bb128c5ae4177892e03e617f8b988187030c0bb80f899cf0f4c670cd130991332e02b8a410f45331e6f88a0a99170f4c4e7452f802a14ba407c80f101931d6687898498e320844c24c3198621dec4934115803a0452634c36d1359314e4dd87251365313e2488cac98970bcc4d24c0d81ba3032619c37f07020fd2617c9e7149a25d2614c9ad1ba6132a449c43d1125135e0d181ad02751316350837f0e3501a62628c0b02a601a2262c2390d420e0c26284d70cc120ce2108832984b0c04453452f802e0064431422d8a5e08b25f4c289141d22660e3860280d301a43648bc68ecf00545f48aa50ece218c19b8c6c89af1b1426b87188b8b171444c4c15821e0102606c0d50799245e36084ca9067223c48b456580be20cc2b24b4d85ee2d320f2c23b03c92fe605a80e097c72b9c59c4bdb85720cb250cc6b314322bf25d0c1b118e92e4e143832897070a8c4044181868e146c1db8c0c82f315c458f8c2f0df62bf40c081791b2a179a5b5c50f1a212d6653c8bb8968f1a1c1ae8702966700646a147658a360de41ce474b95ce2bac3b2882880931d2c0244b23858a20122f4c0a3013e17a213bc51b04ed2c865af86bd170d2c0616284cc913728dc44d4aaf8ac233ba439c49110e5298e4a9877b1a81297e2ad86730ddd28f626784c901ba2daa51bc67519d128be6a08b42809301242034a2b83920e8250cc17d0c0521d643f855710e90d861b086fe925f187c15c8a3c8913017c3978807144212245c1491798d2314a487c0150ecd226e6788c8a8d2f1a5c14d837916b20e72442c90b056609de194832702a62212136c79114c209b413b821690e719f40078872912711043144885846601ca439c67d0836115e2b4845690b70cfc5c9408b84b2022a380c56111761bca324c3d50ce618a21b2cae715760d9231bc1f318a917fe07d812a8b1b12440394533808e25ea245c73b100e122a0c8c19b032114ae19b82a3062506460c8812a8917100c20284370915141617d897e89f30d1c12e832689b326fc2ab89c4851f0a6c14744d38b92295a249c48d0d7511c625c85390a6e054c20b807288a30d1c5f18b4688970c1c28243f5802a19221f0c37b17610ede2b48b20832f14340cb432186f212f2133c33d19cd097e19e86f2822f136c08b84e2845b352c63441ff97620cb4143823e80231434688400f802208b43e5800e804312e400c81570a7d003e00780210ae23382010c011001e08b4010889b14c6114468684b9077214fc0bd8831003a056c1db819f027e15041e183e309a613642b38dc11b8a00fc2ff8135195a0e6c19082f11b6236a436d8893145e21ec3398b328043338c12f84ad002214fc0ab800f08a234342b38dc1045a31a426c80210a820f0c5318deb003e07fc28d829d04ce006434d847f09020e740da83e1131e281c50989ff141a26940f985e918aa212c41e43e18db221ec4418ae70e8e17a44fd8c4f13f90ede36b8aae84fb0c94286888884bf3384007404d8bf20e72010c53b0566096413e4013833e0e72008c00f08a20f8c026800f0ace15c4269801300420edc0088a5f0b1e0f0c6e0844b1b890046010800f0ae2013400985670ae6114411683c304be00421dec77b18a900461de83b7003e163c1e18dc10bfe32b419081a5186617646a8809708fa1b24008404d845a003c2978c6908a2004c0268493045609fe28d832a809b003c2b8856700420f0c026825f8b9209fc6e4404d80260074116800f0a5e31a46a5890f0566114426c84d3009a069428d803f026a08be184839a809b003c2b38c690bb2013412f8700809b11f4238800f045a14bc6348a2b0655008600983bd003e003c29684510786286451b885b1be61a2c1ed8493003200840268bf100da096c37e858c809b172c2c78541046629046e08db50e12)) (q (ReplayFast.packedGroup 6 0x14c460f815d118601bc082844b1a9d14c6439888482b7006400b801510860db400c8015002e210c1fa884510f228b4549890f008a20b401a870b0e1a1a2c2c78a771a5a168c2d688410a6222ac363815b0c760bec1548bfd19a114c600c80170d96185c0ad4041921e0fd400c8017002a019c5528c8310f22a4c0208531144e210a298c53117c20eba138c2cd059205bc12a82708a63010448783f5002a006400b8067154a320c43c8a930e160db4421834b0a5e243c1fa80150032005c0338aa50c16252c49d4041802a006400b8067008221b4431853107a62b0443f40418d160fd400a8019002e019c55280450086185c5198205008214ba5f0c34b1831294648782fb07e90d3e00c8015002e0aa442182a1154a0a7c0348a51068a3402197c019002e00545528445065e0574036834f17c116261fa85891089334e1e48a5591ee178a528c019002e005415082a9154a2ae442141db8e4a076a0e2c0f1038a04d2422c6dd0032005c00a8a5080832ccc69682f708e21b7443c8a930b32326c2388019002e005448781f300822f3443b8331183111c63918b33002e006400a871f10ee34442388b13183e21fc5528205075e218c2ecc60b1bb511c600c8017002a1c7c560887686d712843088828823b34b444385990e422fec00a8017003220b43ee80350db2047443c887f145a0ffc6a88d4f09aa041417e8c3b0d82128425182eb08d62884396820710890106345872110da1b6443d8a990032005c00a804110fe0dac1e988b10b1e29dc69640418e421b64441874710f62aec5738adf002a005c00c882d0fba00d4022804308e212ac36b804110da163c64a870d0e121efc3458a330c1220d4487866918aa2ddc346893b03e2226c69e44718e0a177469685d910da243c4438af704f6166436c88830e8e22043fa8acb10f62aec56f86e5002a005c00c882d0fba00d448f8bfb05f6210c43a82411a8219d40f88aa5111a1bbc522824d186e11c243acc950f7e33b44ad83170eb10dae39085dd002a005c00c882d0fba00d443f887515661c345fd837306d62fb4528c2fb10890dae390887b11062b7c55d87470f7e290c37983c906d521764ef8557142d19de19884dc87b30d4c26f43c58dbe295462a42c3929201a44b0400b95762a6424c84dd0dde132412a816f087e2d0c39c805f0ede1f9442e83c50016037c1618a511bae20a2005c00b01660f621e2ca990932132421f882707a60f1433b8a5101be02cc05888290c82334a528ca99099210fc65a8dd5147121a6111831289f713ec40f44718a8225e42a3896f08e229444344d5593c6125c4ea4ca5994a01a45eacbd51aaa2742613cc27142d37a64f889f70cd227ca6f3c8fb13c137961c684cd1bc727341e98a0897ab35545ea4d7f8dde1bcc21a816518ed15262a48d7e86bf0d7c4ed4a3f947e27dc500854313b9376e17b8dd9854235d26ebcd630c2219da6eacd3f054a19dc6e5c613105136ee4ef8ca5099936d64ed835f1aaa132a2e9c5d300d217626cac4550b0d355624c849713c1046600e81189a870c0c15380d105992e565738c5503da254c55d860b17522ddc44982c1067e20a43a8830d0c29043e0878b951ace28ca67dc5010222332a3f6c1e30d9a1fb432f84490cc9063e0c7818d05d1322e1ba810b16992f9e4ef8c8b141517262e489da957f37246da486f8da62f9a2e5c3451b76096419345b58cde19c43a843af8032005400b886e80d301a42da86e080d32c4c03486d3151a375437083af0b960e0a2ffc37d162d056e00a85ff157e00540ad8426999700546e54c0d95322bac60684c8977f1b4c5944b3783be0842454c60b10d70bdc43548138ea22d0c3988813021234ca130c61b04c1096612c823e90d70a845e24833807a00e4454890c90271d6451c810908d11dae4148b368ecf0f4c40245c993960f4c503459b8b363552034c6e1151a2efc03485c90b96350c00b8dd9002a011402188f10ece258c436852f07a6379a3b3c5cb0b9237640218017002a011447880691a86332c436852f07a614c2355c9fb0e4a28222e2c93519f624c22b8c2f705fa259a0adc06f082e02340ad4453887a10dc2f043fb941e182c50443ef87ca0fec22943df807e04ca1c2c0f305bd0e0e6fd8b3280d301a434c85c482f328244d3893b132101a603486a30da61c5403486a30c2e17242e583ef02f2108c1ef88f10ed6235a0bcc61712660a1c46b40698dc205e42da86d30b92172c35580690a822a345df8dd9070501a60bc86d30b92172c35585b500d212b45468bbf1bb22ccc00a8963070a1c9408b8766870b003c6ca836302b508b66ed89b280d31b4c11686170d4601a41f788330e3a0e143ed43ef8da617242e587da845b1b4c34c822d0e290c7630c83ef003108b636985c90b9616d4355886b0a8215c418e822d177e0e0e00a852f1666258c437872510262ea2116c383045a023a435c6d30b96172435585b50d3212b4325831d07be2f1c5df801500861f6c2978b33121e258c4378de11bae1c94334893b022e21aa18ec31d162d37765068a070cd2284a116c2bb04590d36159853b069a09641964dd98b92172c00c4b2599c619846718b250cc9375e592800e9bab17246d14d8b819e04a2499c6a70cc91aae00f801707be1aac499432f9b160cba6e9c3d31ba307cc4c04dc98466) (q (ReplayFast.packedGroup 6 0x304c2f7829680871a8c021431d8b6e2f620ffc69303fd057625c831c81db12bc0ae408d81da02320a8c151011905560aa808c81cf039c04640eb81d60232074c0e9011905660ac808c82bb12c4046401d803a057200dc01b02b92b364c8879f13992afe4bc8991109a2732489c0cf100905f62d2810b18f505d60be81750a5d23ce479891301192aae42e8a02954b23245558acc953b125c5694a77892e2a9c36e42bb85720aea021c617111e010a52ac16b02e6178a528c5470b22127c43d887911062b7c55d83ff0e8e1efc379859b192e178c19c8c628b97151c2e5496381f6230a4a5c08101061a42495c5990e42204454c881515262b4c41d87bf179e006452a490f953a3122478c2a103e6317a457c37d073522ae57f82c88ec7150c1e98b2a8e7b1b3439e86190c3602323a4c9e712ea1d24617465583aa19522fbc76312c911be2fb846e910b27c424c89d68b0f01c40368587168d21fe63489de90ef0fd435d40f981f2266a066c0cd011921ce65c89a0847f0e041ce41e382f6357c19481e3047d21c64de82a3135121b669389f08b7f30e4621886d131216fc4c9871f108626422dfcc4310da262417881c910e217044398381002a123c34f86030b7e1aec13283a08b7f0e2c2df4873839221c42e087ca90e30a6c1bf839e8b7f07241cd837f070200542df86e090db1c944c8886386b61bf410a8afc908b2634334898a89f3115413284f888df2f241ae846e90870724183835b0742085414e8afd17920d6c381484182860c5241ac6ff1b2a1bf2416c99b18ae166403489a88fbb041417c84d5174609e215bc2b5056e02323edcbc90df517062df85c08ebf11f42e9474997461ca22e0c5c100290aee15d808c8d9704ac09680af01c50f2e39683cb0e5d1a9e159832c896f1a9460e44498cbe19942248424896b12dc25a808c8be3173c00a45cb8e4216545b844f9865213e40bd80728b170a846d045898d123632298c499071a13245c380d901a61d7a297c23b17b513d607a857d09bd13a600a82110ac5098e13181fc8087185c351804311e112ee6b383f3002a0d141bd8155176111c650589fb0b2a27c2225cd7111b111161bd832687eb1a943538014850f2ebc14383b586f600521d7c4bb09720232047c5170a010236046808e81231e1c0de408f8122023c00a438397ce36da1a7c51b06f60e72197c0db03e60bcc1508ba7152e008a12ec69d04b909de289860084bb1a6c00a412f8c2e1a6c3698bbf025e11d42b1858b14c9075e3e7882b11220c5418985210dee075c1da8435049231f207cc96d130a27044e880f913c907fe30b8c2a83b71af401e803909e9059e07a807282b716ec38d411d952628b448f84e904f1019e15582ad0e6210340b340638e9209e2022c1ed00122f0c164816f18f1010e4578664808319042904035807200ec04d40198e1209ec386401785660d4419681ff00da01c412e858700c50056020887100d2307c00b8019002a011402186d314a2243c1fa869910da378443186df10f62a64575803510ee019c55287a30b0615045e0887e80cf0a846ba81f3059221fc1988b1e806b019c1fa890f00860104438801700320054022886d14a21b4c34c88630dbe21ec55d8ae70fb61b3436588f11bc201a460f83af105a1f7401a81db04ee2ea462a866916be2ddc5998aa50a8205cc2a681e703e207ac495833116861d4443f83c705ba28e41868e09019e20a46a780b91099019e1fa8043008221c400b8019002a01144368a510da61a6443186df10f62b9c4788de100d2307c1d7871500ce258c1c18c550cd233340f38b391a5a21fc24f834f1051019e02088710d321b4c38b804110e21b4c34c83f50086005c00c8015008a37840348c1f14a2019c560837d10fe29f46ba404187ea11c40ad83af023a0fd40208963108a21ec573890f002e006400a82778c6e218a12bc55f0cde1bba0adc61702b61a4c3ed415b8082258c1fa884510f22a4c12b87090b1e16241b3815b0032005c00a86c70d921b5c696888714b22ccc13b884084af185c48783f5023a0c040208963108a21e41ff8a2d10f62bac55d8ae7002e006400a8045105a1f7401a80430d1628cc6968c8b05422ff412b852f006635040f98c09059a1cbc5a1875119aa28843b68d6308d61d2c61d80e084af0fd44228879145a243c18082a117fa34b4645887b0032005c00a882d0fba00d4383846d169a288408484e910520c44297411d82b60fd442288791526005c00c8015023a1c2c386868b0b1e29dc6968599117e2ccc4208257075e0cbc41a87da865f1b143638abe84af0fd40208963108a21e4549811d0e1a1c2c345858f14ee34b42d68017003200540ad830b10f62aec573890f105a00d401687d110c62ddc5d48c5502e607c41a0411d8082258c08e815b0d26005400b801906160fd4422887b15762b9c487882d0fba0ebc431886d16ee2ea462a860b16be05cc0f88d3c823b0054552801700320d9c0ad8345088a0c2c1fa804112c6211443d8abb15ce20b43ee811d0fb6182441a861710c60c9c11f8b77175209040b988931a79047600b8019002a2a941b3837302b60d1422283f50082258c422887907fe2a4c36386d7023a28a41938d2d1666112c197823f180a054c0388257001e172c213856709b617c429b444b803200542228aa50466) (ReplayFast.packedGroup 6 0x5862f5816114a219a446e426f99862fec5d242698d3611643728de901063014617811f0dbe21e4549887b104e330c5ec8c270e3e09a400c870d06ea328c2a986f902ca14942918409093e14a44f342698e3e123c04a86e51bd2163c2d189e704fa14a421584470bfa14342848be118ae14c40eac499024f0f4c46740838dca301408f86df10f22a4c3338367010617fc1bd8c2704ba005438f870d0b1e0754334812708e221b4247827d0a521aec2158393088e180a093c6e5180a047c36f887b15d6020c2ff8c270e3e0dec00a845903aa21e4549825d06ce1c340e58cc314c21a3c2548b8717ea19a42c7888315c228b454c8667001e076c0dd8da90aba1b5c1f984b30df2141c0b5816f01f6049c1748be1122e291462b41db891e0edc2398c1c83ab21143728c05023e1b7c43c8a93010617fc613837b04ba005438f83670e1a072c5308a2d11022b2c4aa80bd0761072e3728667179e16a45fd89e71bd206ec1f983b6817b281438f8c2f0c420824136826f0d820a8410d81e70c4e2fd4023834517c20c1c52282df1226315a041c367108a1b94602811f0dbe21e45168a9310f61f343b282a9039624744aa8083187e082405e8c270e3e334205eca050cea0d9c66186e500d20e046f4801508b228ec19d88408107281433a88dd0eca0d9c3728cc303120e1c0348de90dbe051404182a910f621e43e68827145a0c5418d8c3f05d21bb419d81d5020e066c2928523076602f20e5c6e50eca0aa41b38cc30396309c03483811bd2005422c86df10f621e40ed87cd104e28b40a282e9062a0c6c0cd86ed0c8a14920edc66912a2236448c8671055221ec43c87cd193e28b461f8209040e12a463e833b0629072e15483670e0a1c7c535838710f22b7c0c48a93145a345c56e8621067612a208fc6e5180a330c134811f06ce0de41bf8c270e3e29ac43c8adf152628b456e876505520c8c651804f0676345c1d8411f8dca072c08f8c2683970a6c34e8c2f0dca301433380690f9617fc6fb8de90b1e12040e5815b0bea12444f3839d093e0cc465686df17ea29f443d888110f220a457587cd15960ffc0ed8d6d1a8e074c6fe82cb0b8a337427684ef140a26d405783e902160da20e5c6e50376322c2a38c8f0db5047e14d8093012e1b9460286670e3e29ac43c8a93145a047c4f386d703962fec1ba8ba303761c345fa8db30b1e16a4248827d1bd232b421384b3073a0f642fd85f9038e343a0e5c11f13ce1b5c3728c0514d621ec5758abb15be1c7c1348c2f108a330c0e581bb06ae328c5c387bf0aba33c45fa85950df237a419884b307b21d964db866913690f661598bb1064e1b4411a861902b10ec648e8cd086af29ac441874710f22a4c44087f515be1c7c03c807f0b3a29bc64d88750d1a19d450241cb823e279c36b86e5180a29ac4418ae110f62bac38f829b04d2024c61788451986199c6d984910396328c0af8b8700e62fd41ab8bdb073a0c1c0da85f50bf617e45f08c21008e0f6409680d918ad072e3338db309221b946028a6b10f22a4c38f87050536024c04b8c2f108a2b74666836d0e0e163c2d3827d1bd2109c25981cb0eca17e429b41cb8396331a08fc6e5180a29ac43c8a930e3e0a6c1348c2f108a330c333811f179e36cc24883b1194616ac666ca6b10f22a4c44087f50e3e0a6c48f8c9b062e1a345f089b703921d921d8c11f14d6220c570887b15d61c7c0af8b8700e62fd41ab8bdb073a0c1c0da8be1020a0ec2661c6730cde281265ccb0f17c130462dc85bd00292e9600c8ca291371c7c60848398cd219cc48e895511ba226c4db46419c1a2e94410416199ba2814338895111b2246424f854702c220ec41c8abb104e1bcc291852102ca330c32085b50e620aac40441618a8e22dc24f85e30db221ec56f882719da148c3bf8a5102c1325614e8c1298f30c1c65680ef1aca0e6a442c3730e1514c662b8a99140a19c44a888d912321b946f488850a9a14c4597c2ab1b95047e38f8c9703761b7443c888315be2a4c3a387bf192a047c1e48cb8837731e44fd411f992e1c7c36e844111061d1c6fc887915261c241ff88810fea157465c868d15de0fa446e8a0509e619d439c8b2f0f16047c0dd4cb98e3e1b7443c8a9300321c341ba8ca38952281433a8a3a895319c43348dac876f123c6a985b30952104c1db4c9789ce166464b4c1d88ae12a41dbc073076e2262602cc1d180a211264bcc791b51322e355872518f319a44fe4c698b5a328a4f3c9e70cd2279262bc9d90cd2275a617c9c90cd2271a60ec991180b0bec6ee4bf59b3e26825f0c9750cd225ca5edccad07360e640e3829d00e52f662e0871a88730aa417d8b74879716545c7423f8a120fcc27e405d838208fa024c05d088210e41e58c4900912ebe42481bc848b26544dc8a7d05ee09125d4c6d9157a216a5d1c2f705420c8a5c3c2a105ee0cfc5fa86f896e3143c27242bd8c4a0af25abc5d501192d1e5ab88508caf03fc06984cd0cae04a2418c1c710612cce0f684b11a7d2cae427881916d12c7e5498bfa95ff11b4137875894ef158406c878e90d31b7443d8abb0abe29dc21f86ee8a3b147426441bb909206ea2f7c59f1092178a005ca9900160e3225cc2a701aa0b32258c6bd0d821d2a1e5c3110c5618a40f683ca86d30aa4398872d0eba0da443444af8af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ba040c2a3157602a4007863b15d60cdc1678bb9057e02045a88a0681032aec19b86f302e202a4220802709061f341518d411a7e1ce43aa87850ede1e9c1878dff0a9a2aec42d83370de602a43e682a309860354414814b032a14ac584808111dd0ee655d83370de6154c054844109061f3415183b908ee20a217fc6d30d4612320fbcabb015212fc338833716ee1bcc2a084410bba120c57582a30fee29b41658c350c2a033c2da8c9f09be1e5c287841f000a00dc47a82ff03ed107e22084830f9a0cdc151841f077220a220fc6130ce2107a0c6c4c50d3e063448145298d3214a22a2c71101d90ec634c83b08a6324844708a2287630ec4294c6d3091b1c5c38a837f0b810ec624683b113f5123624683b10e4a281a27dc367162d13b64fa872513dd12361d8806915760cdc47f86f2883f1f3464f86430a510ee628f830d03a232f21d8c06915760ec44fa89ef0e4a02a40078695066e1bcc41785410cce1f34151853107720d9c295821f0c2e197a1dcc0690e2e1c6c363847507720bdc6c943b1904e1f3455d8337054613ec27687250a8e1bdc333800f0d2a14c420483b10e2e31344598b9e87630a8c19b87cd0d2a14c40348367186614ac462841f082a087c24686c5076114c6330865d043e1b14395831289db2bac27689fe8a5331f418c44fb80d22bac55d83370de62a3c61e84ed984a262223bc2531a7211da246c7150e2e0d9c0d8852b0ba6087c23a8660810302040a5448392b22bac029804f00ee01e402880751b5a309449844778c46347217fc2ff066e34bc0c582bf11a633143c48477173601ec01c82ff11062b840de812a88ef1b942ee87251b562a3c218c06912210fae1d48cb087570eac2908cc9086224dc1f5447393260c0450a447185f6264a215cc8310f62aec54c8301194e07cc6a086ef096210ac561446b856e1b42233c6d7011d115e55d885a855f183c157880888571b041528d5909910e9e39c87510f0a1cc41d38098884f05ac0b7812c882319cc683864887b70aec36843d984b619821dbc1c1069d0ec632f866308ee1092081c10301fe288a1b4c4fb19910d5e30c861b01190c7668c88c2862f0cf46758d46862b0c140238ab0861f03840048b9884fb1ed4168425f8a8e097a137c5930a8a120c2f042698c361b4211fc203096d076e2e08d890029072e2a9875083771a842e0418d838200520c0c7211122227c5fd874e82c3127c2d2810309dd002e2a6800a82bb157437c40b98b22151c43d887911062aec1ff87470de6095405c411f8b9a17c205cc827093e13bc52a85e30bd220a4291818d01722d0c1878d76817b154c600400f8dca003c6ee4083978e170438a407f8dae08fa010c1c10d6212441a7400f8dca330c3338845180a047c36f887b110221e455d8aeb15962a4c516808300fe01a40078c270e3e02f4010858f03022554502826904ba00540ae84590396076c65183b10376325c5c3883913ce2fd436b83f302c109a60c08a050cea23744aa80210dca21146028c2f0dbe22045658879152628b403f8069184e02f438f80830fea21ec5758cc303120ec41b6876504de2fd45ee82a1067e07cc6518d35059a16742d5805507fa033c0dd89e71ae6315a0c0c0210b1e1b944228c050dbe22045658879152628b403f8069184e02f438f808310f62bac56f8cc30cd209a40c4827d194616742d5868d0376279c66381c1063a0604137839b02220c2213ec6e500d2309c38f8b8717ea09bc3b2836d05520cec68b426f82ae28a2134c0210b1e1b944228c05023e1b7c4408acb10f22a4c516807f00d2309c05e871f0cce003c041887b15d62aec661825d002a057422c81cb03b6328c0dd8da9170e33c436b83f317ea1d940b0c34505660ca437a8d6102b100863728845180a047c36f8881159621e45498a2d00fe01a461380bd0e3e199c007808310f62bac56f8cc319361c3448f83750eca008433886690d1a36b40af8b8717ea0d141598a29064e055c045801502ba056430d845100e6123420984570f7e06ea010c6e500fe01a4613871f108a301408f86df10f22a4c3868375193622045658a2d017a24744aa8021002a1164593402180fe1b940348c270e3e21146028c2f023e1b7c43c8a93123e1d94386837519361a2c4408acb145a02f40418cc3012a055c5148bf517ba0cfc1988ca306521bd41ab86cd0d920aec31c81bb077e0f6c010407f81061b946028c2f023e1b7c441874710f20ffc6f48269002a09bc03f8c270d321f2c2ff8bd90b9e1d940dd8c8b13ce31640b0407f84de047c134801503121b946f48845180a30bc36f8879152622043fa887b104e2bac661871f0032326c48f876504fa328c03c807f00aa11ac18b868d17c22374502867507fa1d4462b8a4517ea2f7415080450dda0c345a7427d809e154c37c81650a4a148c1d984670c7a104448e8caa84df047c134801503121b946f48083108a301461786df11062b8443c8a2d15262204565887b15d6330c2c787cb184e1c7c2ca85a70376070405e8ca3170e154c5fa86f9066205ac0b7839b060e32e205ec71f0c420dcc1548a610eca1a3c05e42698dca37a40418269037609bc2c785950f96309a137c26903761b946458c05185e1b7c44187471bd2151c2f48459010621e41ff8a9315be1efc1378c270f9617fc2e6876513ce) (ReplayFast.packedGroup 6 0x1e417f830f11f22444480891d121a03de24f8438807b241416189151242056c01b8039007a03dc48686d9110221e444187f507fe2b84202840309e213cc24083c3093e163c48885670bce052c30180cf11ea06d409240f7920a0b0c48a815b0dae12ac28481db038216f430080830a021e04609857d022206b41f8829d073a0f740898cad01ee13820edc9050586245418c81db00290c660ad807f895616e403f41db920a0b0c48a88f9061e24a40ad85090956248401b803d1b66120424883190bda136c1e184010fea076a18cc15b0a1212ac36b892112320b6c492803b006e00f43c082fb1a1a1b6c26d887b1102150455d8acb0fea1bbc10c862708010c3e0ad82e3895621bc2dd807f098a0052161c91912420b6c49287250db221ec43c8abb07fe0b0c48682e3125201a45c88911001e2f7a171c92102b60b6c49287250db221e41ff82c306a6243401b803d11021fd420183c310f62aec01d88f9061e150424286270f3e0b8c47a81ef11f90c3e0ad89210072136c271850b019e213447a42e385b62494490803b006e0c0410c8a8914d50b6e560815b91f2248417d815a83471c8c5598ab682b7248436f803700762204565821911062b8443c8a2d034624a401c8b6d01360bac47e829f03ce24041a2803700720b7469d815a8347242449080691222126416d890d11f200d447e81a305f6241436f887b153213241e98918806b23e44908301006a23e4490830114f5068e03489110a82150c2a68915124a16ec57886fb098a23141b08015089e068c30142db921224840a884e7106620943e4803b007213ec17642c3807200f427988b70b3210c4494425b9ad6047a0edc03b00721f144408b6d1202076c38f83551249076e0a886da82b7033c09488f482a30bec47c412d85563662071c04f07fe31ec0848a93153a1c3400c82e31a1502b6416899e814708ec1198155029e106403940a18cf61bf4349867b0c2e197452d8aa2813f157c62d404f809e24c203cc6d300f1027634580ad1205020e2bc8d2480f3020c5e3869f03b501de0408aa880eb0d2c364864b09f21bf202bc15100e5014e2a68b6880a3150422a8b811715013e16d895900ae04b4364804f013e0142027c057060e013c028c86312b9013e02b80a3025a096c14f805100f2014c03b804f00ea28ec18c86db03ce21ec5738abb1b5a12a41dc860b0c522ddc414833109820c3c16f405792b224b4051812d04b60a7c028807900a601dc0278075147602744ae858300ae1e8c4a08a41129212645ba8950813b256409686c9013a027e392871f129a258434c848c813b256409682b70746028c15f825b053e014403c805300ee013c03a8a3b11da028404e88ad06321b6c43d888115ce2b2c10d81cf1b5a24f4305876b013e02d42548b391902038a096c959025a0b0c49a412d871225744ac812d03ce056c589835b05e20c14586892d01e603bc421883487130144029807500ee01e40278dad12b204b40f380a314763154428874505f632da096c12d05b724d44ac82c38602014403c805300ee013c03a8dad03e6056e3f58cb6825b2564028807900a601dc0278075014628ec0ad80cf05b625746d6800f0c16107c38f82c3013e04b4496409f860a0e2404f412d819e03cc4a08b611279027e04e809f060a04b220fc05100a601d403b8079009e36b405182db12ba056c51d840706620b5c067809d013e0bc418386dd15ca24b216dc15b019e027404f82db06b60b5c183892d025a0e2657088830dbd0b6e178835b05ad056e1c4815b05b624b418280a305ba0cc4007888c82b7056c1c4cb7312b9056e16d892d060a014403c805300ee013c03a80a314761c7c392896105862534437825d0bfe24e41c4815b128a0aa424f8b751b590b6e18382da880f1b6455e8b768773003c52e431986321b6a196c30114d50c665448cb68147028c12dc2fb12b1028e4ac825b0142027436f888115961fd410d82030c2e027405186930c722d2449e430f81e6250212dc6170d8e1b2431986d712b2251449e82fb00a2014c03a807700f2013c6d6809d01461b7c440888315961fd457085c5196e101c0f383c307a6250418782dd09c609940c1865d0cbe111c12d8072861f027c06780f3175a24b217ac08106022aa2167c45f0bc5094e0e085f910ed09261838a2a83ef08cc196408195d60ec40408a151326309450541cb95162e6a054c3c309c902060548081131d052e2b38b6a8103020412480a995d62aec19b871f0de602a417b8c3481531c7c4a1871f057e17740a58c430546120c040802915760cdc37980a9088211dc414849504a61d543d385dd0f9a2bac16584c30c2a072c28f8005121207dc6ff414b81022aec38f80a904a60cdc37984410052120c3e68aeb054630941b6830116120b2c61a8d6f0296130c16741cb81022aec0548253066e1bcc220802909060ee40e5424983e6281a040c3b1066e2bac5dc808104920bcc4c742cf8a3e1852124c2bf0e3e37320a5cabb01521f34151882906da190c295408195d60a8c19b82cf15761bcc0b880271772020426180b502960bd4070414b95760cdc37980a908820ec424187cd05461da43b7877f0e7235041248bef14160c641b8851f0295020657582a3066e0b3c55d86f302e202a422080271772120c4148081060603444908a071ac6)) (q (ReplayFast.packedGroup 6 0x1eea054c0a905a1059e06784e4824b20f4448889f0f7e178437786f3056210ec25440438c2e0c7a018c03100862832018c03100d227d41be89b9010a30cc22c838106fe0d9c4ff88e1118a27a4323849f197e04945608a13187a082c4158857074632740b385210a460cdc19c86e90c9e103420581451052269426181f9061e1f040e68bfd05e21d14369873d09d1082e03489f5093e0df4042880a824b01a44fa89e9093e191c1be89b9010a30cc22c836713fe23844ed835f10521b0c406880b10fa338440f882307460e94277859b105e32740b38109024a1da43b7830f06ee0b0c10582510ec104964f4806913ea127c323837d010a26e4414881f09de04244ff880d1046327440c8db506ce23841af880b07462d54382812501be228c19b8726824b0d7c4ed89f513d2127c32389ff11c220a4406880b16aa207c40c8823074613bc6da882f193a0424161833301bd00c60188043198100c61c5833100d227d41be8c33024a283451a86a913d2127c0188a13187a0ad433386f70cf2222a15ac6bb08860ad2018caa306ba00c420a8bb6824b30cc462806913ea27a424f864707160df404289b918661a7c0928aa30d0a124a092c33113ea0d9c4708a13187a202c1d1401786a20acc41a8125030605ec0ee801683a7261c034899280d715842af8aeb1532133416682cb057a074c19e806b0441210e333867b13e627c43058d870dbd21061828c6e907325bc4d882fd1c1a0db415487c7005d20ce1508d32905f102c2a585208bdf220c3a38879152617ba416ccef1791204e43c8a2d152621ec2b582070075201e2ad866f0909200e70689728ff3268c06d8974800b001440147f78c36186407482608fd702bc17447e585fe219c34845b9802a123c2dc81968fbb07cc65947d987a6249a3dac1f30b15100e06f84030edd0526058816302911ea656b83608bef17dc4c0477585d21dd409445558fba15523cbc15506511e5666a84c08ecb277451f8bc08ebb017c4034285850a2cda3acc3d3153e32823aac0d501ba14c21c2c307070902a606780a8834f0c040f98aa0833f067c0d3813a806f274c4fa89c307a6261c17d875310f22a4c43d8a9903920c1c46889e117aa36445e788050a82038c067858f07be306c07d848f092200dc6568bdb06420ed23a9c6d913e90ede35d848f09220edc00a47218e42297a3a8c5b503f111ee08f847a8e9f0acc46f47458da6368c619871880872efc46b837d186611d423c80428e77034c241473982521cde095830f012305a4048473180be1f921ecc7f903f10ad61ec8bb684d30ad413446318dae18c43984733811a137a397c6170e5d1cc66c086d08e5f1a94332472d8eda0882078c0f1030d06be0d780c8834318040d08c208e5727ac2848a008e2b242c5c9471184a21bd60b984488d6319ac138469d801e1bba34dca1316ee281a33cc08510111986338866f03f1191e4ff89e91b62164403489f48c8b310c625898e80eb0df403a4231846201ca01cc721107a00e2321c08b0cbd18f61c483188c67100c3c245e79056224444f85230a42247c2f3453186ee07e2096c30f03f10016002812c81c70014071404f809e14c2313c04f1add10ae002804f085518560278c62874f001402783a68093001402780488bf3013c6ce400b800a013c0054103800a013c081402f800a013c0174181800a013c0c045f1809e001457f45ed800a24aa033c04f000a019a022c04f0089075e002804f03ad17a6002804f1ab1179e0278d7e8b9b013c0028b9484e3013c13845c5800a013c40945bb809e00146064555809e15522dac00516b916be02786788acb013c2b245a9809e34f22d2c00514e9122600284888b27013c00285ae8917013c002848a89e3013c0028a3c898b013c0028cd0898700140278c7c898300146b1402d800a013c01644a9809e31da246c005009e2d3a186c0050619120e002804f128d0f36002804f079911de0278d3488db0014657445f800a191a22ac04f000a3142188c0050621113e002804f19510dbe002804f06dd11260278614888f0014027895a8863001447b42b1800a0ac220fc005009e319a20cc0050e6d0036002800c880700143994401800a1cb21d1c04f000a32221c4c0050e610dde0028a3886c300140278a2086330014027875c861f013c002875885ff0014027873a85b7001402787528587013c39c424b809e1d5202fc04f00bd088602787508437013c39741f9809e2d0a0edc005129d064e02780050e9d059e002804f0441056e62a8a0913ba0fec6f1862c82a3304c0b38c908297304c67e4137893e168c3ee412586a2353441a4085855226e203ec66508ea112203dc1bf022204da01ec379065500ee02780050f9a0aa4513891f06da09e4310832308da319c04280bb016e1e9c4148bd10636091c65d401d80d20c1c1a282b315720df401d875b037e007400d80e905b100ee1a288ae8073001400c87bf19a500de1ff8a2d04f2230c4d8403586260c6c0b28192800b248400286df02a22482002c92111f20bec0278879145a2204565887b15762b9c4908905007a00d447c866705b6249403e803b006e001403d8039114a086410d824b052a1ea43d587d90f2a07e417682eb0d7e0aa45af83770e5e1c7c37781730de100f648c890512420b6c49282c3122a00f438f892900d2) (ReplayFast.packedGroup 6 0x2740dd89f8813b00bc010818d13ee01742a0831f13ea1c7c0a7809c831b1ab4357868515fa2a8c2c081c7073a180c14681b108fa005202ec02f00421abc4fa819b0e3e27e4350869f0b8200540c6826500b9066e18f80210cce29744fa414f805e00de0e0825c8043270c010899d13ea0bdc017869313e600dc4fb89f513e200844ce819b0e060cc41a589b1029e261a0cdc9f511a215042bd8bc913a609041e986df10f62b9c54c8b3316c613c201bc9f513e200bc2ee852913f21c7c349803713e5028e1508620809b1c2c1398076805f01344fb8021133a27c40cd887b15ce00bc4f98637130d00be010899d009a27dc01789f1033621ec04089b111022b2c051831f04fa2c1414782390d720eda147cb05041e27c435d8291130e07cc10b86170406197402b83290d920aec1df863884fb00844ce802f009a27dc4e1819b10f62aec4fa80a3010226c413e89f90e3e350457385dd11a2199c37886ef130e07cc0198ca10de909f638d869717b1028e02689f70042267405184910a3626c4040887b03370c7c36f89f481470cc4051866713e2261c18f89f5004226740f980ab05a5028e198804d13ee0c7c01789f5004226742ee88d10d760a6c4c38bd913f21c7c53586f905ea21ec4d88abb15d6146c378842d13e207cc6a08d6d04fa30245a284c7089101364f8802f0146066c147804d0bea1adc1ce428f833600bc4fa8021133a20b438186670cf62bf44f981c70c160e6c178898705031b7c0f98b7c833727d4010899d06620d2c4d889870602053e0f98b588147028c551857f09221a1430183950d75028e051804d15fa1adc5f5404d8922356c35c804c814720b4381889915f9015e11c82330146005420a8b8900ad04065d189f480ef193c3288611086611941ec840e805f27d4010899d05ee00844ce89f5033627e40a789f70e3e00bc24781bd00ee26c2017c9f5033627e40a789f70e3e04041b38021133a177435d866714ba29ac2a08879152628b4530870d0b1e180c1508323169a2ff40e488fb005d053e0cd89f902020d9c14086bb105a1a1457e89f1154622642c7814f130d0a06140849115450a0656089d3004226744fa89c310861c0c2a086df10f62b9c54c89f10fba261a0dec3790769066e080837d07020dfc2e089b1002a066c2478acf105a286437f419b93ea00844ce89f707620b4a080c6b90201053e4fa8021133a07cc0cd89f7105a1c0c333867b0a2227ca080c101050217040d88c110bb6163c1b3814f14a5066e38f8ad50659053e4fc89f506aa27dc38f870d152a1d4a080c987053a0e4c1c789f50042267446886050c0611bc2a08c1313ee274c08089f90e3e320c43d8abb10b610ac4f8410193ea0df44d880bf81020b4a010c9f5074a008438f80be806f182c01b4021804202fe29489f8806f27d418f86db10f62b9c4f88b5f157623444f9800f0d3a2ddc23b8c5480430c7c4fa8a8713ea0e9401b868b144e26c4384858f063e02fc12e8a5d038200845c640bf806e1a2c51389b1068a1c2c1b3898704ba02fc0e0896f060e0e6a05fc9f5074a0c7c53588810fea2b2c43c80370d161c2c1b98709020217744e1804719ea164c0de824f0b4900de08083a5063e27d415f85dd11a229ac43d888110f2220c55d87f515c200dc0a7824912de0e8c18580bf0902270c4c38047039610141f2819b0cce0edc19081b50bf617d409580fb09fe379a0cdca6b11022b2c43d8abb14ba1bc421e81730b520536128819a817f27d41d2831f14d621e42ee887b1576053c12483a305660c2c4b7888115961aec3338a5d0de227c40b98ae7057e234414781e704a216a41a088930fa21af435f860f0c1a1dfc1bb814d01fa381c05f428f82e627d4468862f087a16a44e189870337093461b414f866232b43788491176500de4fa83a5063e29ac43c88811596177414889871386053c0cd89e1037a25bc183813d006e27c20dec9f5023630dc08283a303ce213415983451c0d053e01f829b053a27d41d2831f14d621e42ee848f092200546568073038231e41d1814f07c1066e14d8c1109ce270c4c3829113ea0e9418f8a6b11062b844408acb02021774468819712de30dc0238841041200bc172812b109a06d40b489f10c0606f40f885410f1229740c4c673043504064fa83a506ea1c340cd8a610d16062418f8a6b10f228b4191827905da1afc4d882030926040400a837904720a3a249c9f5063e29ac43d8abb15ce177446889f3138627c4007869d18aa224c5bb847796721c42080c3750e1a163c5e789e1091e065c4b7831f020108fe0e38c0a8203185c5e7810113c20bb436b823e88a3063c0de43a59a2227da1d1c9b1145a2a4c4fa8839055218821c5c9f5063e1b7456f86e511a227bc51f812482bb1b744418ae1084e05721afc0ed158e082a09ec1c90a1e00fc09e431f93ea0ae617d8986856b035c15582e683a3074411342b182de16a2109c10b05d2067468d40df899a37d406f412d8e3e1b7443c8ad310d204b2035c71f05421b7443c8a2d1526188443d8aeb157620a418b885b05d60ba4035896d10d21e9423b8d1a80d71b744418ae110f62bac15080db0b161e3c094821300d5079615c81e4841703b4399403995be17bc01c40b988a201ca020c87b104e2aec2a38bdf008202e207fc2b711e5034615380ff01a2))) (q (q (ReplayFast.packedGroup 6 0x23c391809d158227e45ea86e100ea2c5c4d883810ba604bc4c381bb13e5023e010808f02fe278408f819b012e248a0cdc9f5002626744f8819b13e6182c4c383010db607cc43d8ae7158218b40d489c28337023c0bf89e1023e27d4009899d0042185c349867b1492110c23a86d9130e001c60f8881060226c41bd8acb06960a3a08fca8d023d05fe047802109ce174427d89f500262674010808f09ce174417b86dd10f228b443d82a10da623445a682e70216042410189870412081c0bf83810ba611642b183610c12347c200417f8042023c2738b170ba1023e37089f9011e27d4010831f0dba21e45498b8f13621c341b38ac102fd023e01089ef13ea163c37089f9063e1c8c560858f00421b8462089f9033627cc4e989f50026267436e8879145a2a4c43d8aeb153200844f7859d0b3e2344150862106c20c643b9808f0d7a184c3088d29089e100406a84b904a20b2a047c7fb0026267415089d310aa2bac01089ef0b3a167c2cc858f11a21f844148495093611b4047811b021a0ba404d87070ca9023e4e986d700262674010896f011e162c07d81cf0135066e2c7802103362efc620419b8b1e1b5c5948013133a0a8431d89f50b1e1b7443c8a2d152600844f789f90336167c4d8836d029d066e1a589f50026267415082f7031a066c1f983f102a9066e10784b505ee1b5c30b850701f61b7443c8a2d0136080c349863882ab083c15d8329064e055411c8c1e831b1b5c30b8367037a12dc1018a3082ff161c1a588350c963064341832103c501d61a5837d00ea1c6438b875f17421abc5f2409d804227bc04e89f482bb0d1415981fd05b9005e26783d3059d004e00989f30d26005c3698a8d025e33dc60f4017802627cc349861702ba27dc00b89f5063e1b7443c8a93057e00844fc818d136205fc620819b0716355c1b3874f1452015c615865d00de03d4131853a82ff004c4f9815d13ee27e40c689b10566185c00b89f5063e1b7443d8abb00421b5c0bf86670dde28fc03e88f282ff1b5c3498617167e197c11d8211097618e20aec01303be27ca057c0af0801005e00989f3004213b40ef89f6802727d4010801313c218ec15f89ef11a227c412d86d910f621e45738abb145a0ffc00b89f7063e1a745bb8c55039a05fc51f855d0662079c1c285a91bce0aa41b582eb039e057200bc9f513e20084009825b0c1618ec00b89b105521dac2c18bd484b727d401080130c7613b44fb80170b0626c45ea8439130d0576678815d03f20aa42da859b19e205742e241cd8ce2094444641a58b362974446855d04a217120bfc55b0cde29720aec67106722232009c01313ee0afc05a89f9004227bc276875310f22a4c5fd887b1576201c573863b11a227c434e8b7718aa157412881f90b5203360168a26816b1b5412d865a802700844f789f500260276391826513f2047c3704013804218ec00b89b1055227d436c887b0026125404e8828802727d436c8879145a008431d80171362004c4c382fb019a02d413c80fb0dae141a05ac9f9016a1b5452b8bbd199503364fa858f171e27e405a811e802f192c5608016816b024c01089f90daa0dfc0ae401382fe27dc4fa80cd13f200844f78013034a21ec55d880715ce18ec13288d1138627c46f4869d080e315451f855d04a2261c0fc81eb01690696132875282ff004c1328753002605fc1bc89b1019a27e413283e509ce27d444087f5138627c44c382fb10260694642417f80260a6c010835b012605fa0aec27305061c5a066ca8d002700844f789f500261c8c4fc86d508f5004e4e183f3183e004c4c381cd07e20adc01089ef13ea0f9431d88d105f61b8c43d888115761fd4066830712de011c6428405086e09f44fb815d13e237a434e83c5147e07c405a81f884fb27c40d2c3d31582274a066c9f513e209f4305835b05ae079c0fd8d9716fe274c3338bca80270fc44e1863b13ea044c4c3803f05f6004c18380e9199d004e4fa83e507e20084371888115961fd400989f710f62aec08984b5056e25bc0238c85080a0f0c0d280cd0356119c27185410d3906964b789f513ee00844f786e311062b8456f8113096a1b5c15f88d1019e0234587808f147e177c2e7812513f1004e4fa8113096a0adc1ad81a5060e25bc642801316e602344f881a987a6274a009c2b703ce0b5461b80cd052206a400941a586b6044c25a82b70dae00844fa8b0d05ae023407481e7011e25bc61b81b1034a33ca13ec9f513ee0c7c36e887b06ca27c2139c35b02ff05fc3d14265804227bc4fa872313f21b546b541df86b6306205acae713ea2344305892712760f0c1e3899d06ee07bc156896f105203f405a884c837710e44f8419b863e00844f789f5182e278203ec19b11ae066c35186d30c3e007c03e8bbf0337187c31d801f004227bc4fa89f90e46066c1b3831f0dba21e4549870d1882336436b83db031a26c20cdc9f5057227e4010819b136227d44f787230d261b7443c89f5004227bc391861f152628b4410856b13c20d4c10186d7096e1fb4368419b8d2624ba0c6c2a906da0c7c4fa802113de1c8c5c786dd0b3e21e45498a2d029f1884262407d80fa06c40ef8563046d027630589f080bb10ec21f81ca806f011c365402f93ea27dc56a8a6a804300bc01086ad031a27dc02e8541013a00dc301409d805e) (ReplayFast.packedGroup 6 0xd761b9830e828337740a086670dfa0d743ed4393838e1802179c49f085105060a08a06845f102c11742ef8b2a04920a0c6671bba05045f289b8845f0f6403941a98d4e2e4c0d44093812606a4222414188063774333814113fe28542ca820c8283199c5068ddd080610ac21b814084470efc1c98014841b1bf437d83d91545050650a866d0cd6182c470836d045e2694221844d044618fc5a9870f093a125c236845f113e22743b8879903f21edc3e187cd066a2cd45e881b705e60504106810d05dd113622189a506da182c470844d0e1e1a34347898f0c8a07cc2278335150a2b12227c21b03f20d8422f880b0d861f3c3e48c8d0635113644f889d190e1f343f0837706260cd40fc4443934a0db4305822503da263c3228207120e30fa21bc2a314e22692215c42b1bb910ce30d8d4888073774201842b9582276a201ca0d08063772214c0b513d1100e0e784990c1608bc4d289ff039e150c4e582ed976a263a117c66714e107661768978815b1b642a68a1e808314a44cf89a5039e1c1409780410e4a269c5608075016a26646528a7d0a86265c4d0887319cd01060ec80b5133614a44cf81cf10f20ffc45b81090e52127c056887b104e2a6445e812f1346010459789a7158201d44cc899514fa150c5c28c9d193e100a020c99f134a22f44cd80ad0e4a127c43d80410cde2b8a02cc6bd045d012602c804880cf0aa403341d78d7e075a022c4970089056e31d815a80030a9400042bd8d7e0af2212c4991bc9015e030805684c31b341304075816a01d215cc6d705710a5e36b82968037146400d44238a322072210c5190851107e28c8424802714f4009441d8a72004a0acc1590025106e2968012882f107400944158ade004a209c5730025102e2bb801282a7054c009415782ae004a203c53500250f8620b801287b315d400943bf8b8e004a1dac5b700250ec62d98012875f16c400943a78ada004a1d2c56900250e8e2b38012872b108400943938b86004a1c5c41300250dfe211801286fb106c009436b875e004a1b2c4b300250d6e2568012845f1afc117434d804e0e9a024c43d00910146226805080cf1b0403340458b321552000c00100890bde2dd8a9a81470bdc051434b8dca2c6a196c5190ec90c7e24e865685db2b3450942eb957e284a172c71f10d10b5e3348c3082f305e450942d5860a2c3a081c0270ea9000e001810285a700ac2f442cf80e20d32165c6d9142501d61aa8074827b0c1c09e42b98c32357214bc617096d071628781c4851f01c414b428d8c2e24ca145caa511c10a0e3558a0684fb314c4dc42738a0a26e2133c5bf131d099629b801284c714fc009425b934e151c4cf420b81da02341058dcf09c109661e98b2c825f02d429486950da61b840978cf70ba508be306860f0b8901a6034801313d2127c3238a13187a14820f2c3890f59078e0678186828f0aec3cb40578cbe015c32e41438992132c06c85e8813b23844dc8a0d028e050c04e41dd89aa27a20e7c069002506be19281af0a05073636687f6837731540f5830c81370bcc150809b0f8e20cc0d8c2070c7906a60ee8258833704140aa417f850a0a2c1954155893e203c277411f8c3e0792059cc0700e50276206840b0a61018630f8060811f02cc3f5400995ba0aa401d8009083d01f635e862510090036006878c805f114c1eb4021854e0e22009c02f00261b844fc4013811e27dc009899d004213b44fa831f0dba21e45168a93014600844f7808f13ee13b44fa831f0dba21ec55d8013133a01f460188d113e6201c133821b10f22a4c5fd80950b3a0d8203ec013133a023c4fb802109da27d418f802f0dba21ec04089b111061d1c43c8a93157627bc468863b013a27e4601811f00fa1bc4198833d0496086c432810102aa0d8422384c515de046c1b381b5045d05560178013133a023c4fb802109da27d418f86dd10f602044d8809d13f221e45168a93014504062cf894b0e1101f6010808f002626744fb84ed13ea0c7c36e887b157601f46a089f080fb004c4ce808f13ee008427689f5063e00bc36e887b010226c404e89f90c2e1a4c333865d10f22a4c5168155147e01f432f810100ae2cfc37689ef023e2aec601863b11061d1c57588d10442086c313879b02fe0d84262845915de0d9c60f81b50e7e06cc0f981ed01f6083404d417f8026267404789f7004213b44fa831f005e1b7443d8081136202744fc887915262204565898703e609b20aac11f005e004c4ce808f13ee008427689f5063e1b7443d8081136202744f78abb180627e4441874710f228b454988d10bde1bbc37983c904aa086c0518360823f00bc009899d011e27dc01084ed13ea0c7c36e887b010226c404e89f9157627bc39089f0813b0df438e40978102318204ac87b10f22aec54981930e1100be01781b1012a163c010808f13ee13b418f8013133a27bc4fa88d113e21d4c43d888110f22b9c55d808115962a4c4d889870c6e07cc4f98617012e27e42e8872104da350460187090dae092c34587b1052a085c5e68203066235740aa402f8b1e008404b89f90bae11644f88021011e27dc276831f13ea004c4ce89ef11a21d4c0178c9b10f621e413d8abb152635043908c0304362fec1b040978042023c4fb84ed0026267404b808110f61d4a04bc5ff1361023e01089ef13ea)) (q (ReplayFast.packedGroup 6 0x25fc39185950c16126426943cb8796282c4ef8a110a7626f21e5c2fb02fa1b7c43c8a9306e61c8c2ca81a3123e16dc43f88c107d50dce4ea89fd0a7626ca0c1c1df0305001e56080a1000e0bde5038cc1028227fc10689db0ec6272a0edc49915322bac5978c9f099a132459d854a800f2b04003417d8796282a003c0070419052663a81f3096101d6391859d0d1a326a003c64506e615ec003807514fa1b4c3708b170d320d9c1c085d308f21b7c43d8879105228b441b400782fa0dcc2bd86450776001c50589ed11d226a44ef83d50dbe0a842a1867b10f621e438982f7173a052454c83ff19ae0f4c45d8cd50616076a003c00702fb0dcc32289fb11aa26244f1899f13aa1b7c0f9856d054221ec43c874b13fa2bac59983ff0c1a351c097867b02fa0cc450181490e06168c18585410ae90dce1b980b50c8a10344ef86df0a86126443d8be71af110361b980b5000f191439180070dba21ec54c840d0cf62f942d5440d8c8a1c8c36e840d08ce2762206c6450e461b7443d8aeb0ade1b941f5899913ae260c29f82a105321ac449d43eb8e46165436e887915261c24346801910f6209c2a1849918d6348c29085ef165e02c4206863c87ab282c50889a9132615b44ef4373816a19144fd8989133e27542b689fd0cf62f941b943ab8496011c3d88cf886e70c041b98a0b1406264c4de887113be150c24c86df10f62a645758d3f158603142b18cb516760b4a1b9c63b075626cc1b9800687571c8c66d89ad08ce1b621b9c2a306021c8c4fd898913aa07cc36f887b15ce2a6457584b11a7e20a41668b3b166a12e430682d30a3a040a0a4c57b0292282c4f688e9140626a423989df132626f4438859103e6150c36f8569173a21ec43c83d301aa209c3a583ff075505260a489b3133e0dcc00341498e46001c4ca89af135a0c040a4437385460c0439189fb1312278c6aa89d503e61b7c2b4887b07d60f545758d3f167614da0a4c5a30e46150c36e85ef150e21ec43c801902922b5c1b945b793fa26dc3918b8e89d3281c4ed85c91b8d05562d1815488cf1c8c23343cb93f626d439183ca845f0a8450d420d841a1a1c57e822f1629108e0a9827e83c31b4c0e780150ebe13a423c842303c114c610385308b6725ac181899889d70d9411184b6836313ac25084a303610d5e255835717fd12de25b841d02ae00522d8ca0513921fe43a645ab936626d44d685851355167e70088e68b370ffc549891f11cd00a6273887915262e3c513836d0b1e00a22cbc6d1035f0fc40d74587894610022c1c96712fa238c4cb403b84f203f401d458182e615922bfc999092e266a157c2af10f515ee24c8c0e8aef042446140e39332266c2d180e28aeb2a640a48cb50c6515ce2cb818f0bc5159e081807d05990d465a3862a83071e8c1a882b3155a2bf40c1817b0351119e2a18595093221e42f7848c8293126454c8148858b2b9c23389531532182c599845f10520a9c16984cd058a3692265c60b0cda159a0a4c82709960524691456783e218aa233cb630acd00a643d8879152628b413c800901f6046c23340278056009c0148d83117915be45088bc820f041c187456d83e6126430586df16ea21ec15282a715ce2a644a9862d0ac60b4a2b4c6df0e2621ec2a08aeb1a121c0a2b3c95303f1158e24c854f1a25155606c875c8a97152c081453f93b2182c4eb453d82ae0ed420e453b893210e2231c5a708c6148227ec365075e13f229cc60d020514de08182cc855f2b9c54c8829160229a2057c3ff092e337463d8767055e02ba29ac49701c514b61da8014885f1264217410b8b5a042c68d444386d6110a010c2a50041147e06781a68a3305bc16444338dae0c9428083f108663052288c37d002611f623e815707e914162718ce3002513fe1ad8ce504c913ee50589bd13da2844154849f09e3182c3b544758dae09a2210c9690e5226ba043c0870c5d105e1e083f1084211d43c043bb8b2216544f641bf882e06fa170c51505c2137c1dd8cfe89df12ac6be42378b5608da276ca1512f6282c4d48a11184e0c0c548892689c307242878082833b07cc1e24199833a066226bc5951935131e478898e896f0e54132441f828228344e58a0713b6172459587d882eb123c00f82bb185a299c11d8175069211d46a6860280df007c6168a6700de107a1dec00f142a27fc5038a0d077a290a25ac3a5085632b414e867f04a60e82259c6530c9e1a3420741ab86fa198a065c01304ca06ac06544ad8f9a327c2a884a70a3e08841c482250635124e02b8a2888fb054c23b8c2d02b111ee2f688b088ef0dfc30e865c88df1c843bd8b5e830f114c1be8bf1002609940d5818688db0e540de43e98a1a018459f84b507d1119628683e888b72cfc30b80610cba0e541bf837d037a005428d814688a7185c352845287d3304467d437395262a745e78360851b0dcc1ba8446846f0fa42794187802a08dc14640e782a614bc0c3836b01ce0dfc0094453872a1972227c42b06d60efe1ca81bf8762099201cc879152616542a38038833f04440df84d7033e0efc0d9444d82a6004a180c2bf0602116a222c1bd0651110e0ac841c886f0d544dc43c1803e18641f884b5078110ae1d283a700e510a60ab83b5038210741b282768817123c1d886028807055c1da83290d9e10721ecc3210029) (q (ReplayFast.packedGroup 6 0xffc5498c690259012600380df0c8a01ac08d89eb1412061415089cd1bc61b7c389887b11022b9c54c8aeb1a7e20a43fa84cd0c1a037406a8049020607d46a382550c5d037e00389a713521c7c4d088bd00d6046c622887b10f2002c51680df0dae14341d78365020e10cc07d864504f2265206fc57f12fa191400389a71532027c4d48a9307fe1c7c4cd8c6915761c0451688bd02362b9c4cb83d301be19d40f8862e81bf2a6411080590eda1f8406f41b78dba15bc0c6c00b10f5041e1d783650a0103e61d783650865038e00786df10f62b9c5128dd3014901f615786de80d7001c03581cf008204bc03c807d1426276c4bb81411372153406d83370d121bda03ec00700d601e4020807d13ba16cc05f89ac80fb073c24c8079025e010403e864514fa038c4b989750c163762071c499127e26d45ba89b680fb001c1fd897913760c0c1518a1a80d7038c003864501f201ac46489d713be25ac4ee871f054226fc36e887b15ce2aec5758d4117ee260c14c80331a860c54463853080ef001c4ee800f13ae14fc49d898280d7001c07c864500d601dc30b869300fa2824505897312be1c7c06d89570dba0cdc43d89b5153206346e4838d125e10ac1d7836504ca0dfc221407d80d601dc349861701f2191436b810700fa25ec45a871f0dbe21ec040800b12d20d940bbc45b07b60f8c1bf83c080fb185c36b807d0e3e264c19789ce80fb036c322856f0dba21ec54c8abb15d60e346a0885b17860d94368829f174e01f450d849d08be0f340fc855f099d041e0038979139a0cbc4c84077800e03e4322810711b228245028a0b12e6003c38f80db0dba1ad4446820d10f621e419e833f15762bac42a8a93145a1a7412b858b1746028c12581f9005a1e9c38481d100ed041e07c8007020e2f9c27641078c8a041c007871f0ade1b74446887b067e2b9c54c82c50b61041e00385dd11ca283c1fd89790542036c50d8499139a1b7c43d8ae715322bac5b18953192616040db40f9800e191403585dd134e26844d489990e3e1b7443d888115ce2a643fa80f90c2e1a4c4cb8b21132e0f4c4b388bd09ce25f42c181cb12360f9422e87ff100228cc3f3820307da1e7c24d81f11bea086a07cc997000e26844d3800f10e62ce2035c06b01c7281c4d289db12ee263c19789ca80d7001c32281070c2e1a4c071806b13ae277c4b589dd13a21c7c08282a10dba21ec43c8081145a0ffc4d68bab1186372422d83670612260c215867d18161d6c0d3851b038e078a035c00701c6191407c88d9141201ac50540f981c6191407c897b03be264a07cc0f901c7001c0838645134e22f44d089a91332259c4cd857f0e3e041436e810b1a3621e4071858f145a38344ca86170d263724215845b047e09da083c0070c8a05dc08389d713b214fc4ee86690502260a083c645048e041c5058a11194a182c1174107801e191438f888d0ade1b7419e833f10f62aec34e855f03f2041c035c97313ca125c082806a820f041c4ba88a912d9041e36e887b15d62a6406d8bc308be133415e8106848f001c1fd8185045d05de0038645134e22f44d08873134626a44cc8967133615fc007871f020a0b9453b888d0dba2f143d2887b05520ab41558ae710aa16a459c8247075a194a0abc1570852352c21540f9800e05dc38f8ba90ae21b644418ae114fe21e41ff8a9311022b2c43d8abb153205242fb8d41013e03e40f981f918d22b4c136830e841b1c7c2c4419d800e285c5058993033a2842083ca1b14ee0a9415382d2800f001c6888106840b25a44d781e1820a230a083cac1000e0814083408f854621ec43c8aeb145a2ee41668335011e03843b484c118e5060e129839c820f041c5038cc1041a276c4d28499131e001c21b81f31706211c53489ca820f0834003810703c2060c294899283c3041c00381db8a52282a0c1c1070306001c0ed85291421076e18080070ada14a44ef4183808226a2083c107131626344be85d91305041e322800703062684502895f13ae041c1aa89b4831706f400a81c10735041e46c89c71aea184c308836d0dbe21ec43c8a9915d6076c5498a2d0ac62cec1e78af30ad609e411081f90412041c1c44183800e0d543228a7d030627644d189b703e6126436f887b15322bac5998c73085e2cec29c82cc830729f40038183039219140c5856d03c226b217bc1f30c162b9c57584cb0c5a2ee416683d1066a1cb45fc41e183e61b7c5ba887b10f215ec5758a2d0a1a0b3413c803f16b5060e00381e106aa060a0f0c64513b2268c4ba81df94f21ed20c1c645000e17740c5856d030625aa0c5c9990a7626520c1c5710dbe21ec4408ae715322bac3fa84cb004e060c4cc899709322d8c1e980470faa155426641838dbe21ec57384cb11022b2c575860b03e615b40c1862d137e062c1e883aa83071b7c43d8ae7099622045658aeb0c161b942b681f30c5a26fc3158315186e0f441e3826b052a09c401087ac814303f424140079582028417b8007041a077c0c183cb0e0a29c405a8afd194a08540f0898b131226344bf898512ca182c2c88b5483c3001c10681df03060f2c05a8705194a29c457e821518720dcc1ea82a9151a1b8458b836707021d240f084390c1227945bc897287ab1f4c210437386e627ea1e5c0070306077c10683cb131626244c9898d1306) (ReplayFast.packedGroup 6 0xd9c22c801501f226242a383c881f326040248985057230440e08113036503ae33a86db10f62aec05e867304961ec414a8221043619a443c8a2d1526220456581f3042e2f345d182070dda0d8418685a70919039600386db10f62b9c575802710f228b454984f705422e8c0728dab140209c42ca866b087e110424686bd0c59039600386db10f62bac5818bcd02de095443c8a93145a2e8c051899111022b2c33380e3139a19ac21f843b0092283c26281cb13d61a4c6f689790dae01fc1f440e3800e2bac57384bf0b5e092c110860b0f6233e44e688c7008e008413882f710110356003802301aa0d6c4d0897d0db621e45498881159621ec55d8ae7135222f44d380e314ba1bc42a0833102e603946d5899f132a156c5fd85a904a2132c13689a3098a1a4c1b3845b1816054c22686590655039600389a713421b6c43d8abb0de20cc452e854110f228b45498ae7117a008c25f85dd01b6182435f88730c160c8c3108693098a0d9c1b6899508b6372410784031816113c00a81c70641038e0038a2d152626844d38667001e19a4349845b132a29f406fc36d0646053a06ac007134225f436d8881159621ec55d8ae710f226a445e89a7004612fc06f8a5d0de22f7c2a0825b0aa2154c4cb80d513361424071824104a228dc26580a7049a080431789951346080c61b811f07861a4c15c896701d61392071c0e30b51037e00389a112fa1b6c56f89a9117a269c011800f0cd219d433980df0df203946d5899f095216543df40e5800e1a4c333888315c221e445e89a7097e17744cb804913361b5c03f80e5067605ac0b7899505aa0fa44b340e58952038e04f881281bf001c349866710f225f445e89a7097e1bb412d85470aa608844cb876d0092266c36b807f013e259c072881307d2091204fc047013d03765498049005a296206dc1730c56224c128844881ab2a4c02488bf09960db42d4409f91062b8443c8a93043608843c4876d175e1b2a024c3ff1526127c45f8a5918d2012c13d87e4808b330415088088047191400380231426276c02489ff0aae269450389cb008a073c097849919820bb2022c049004601144d24077892e11ea022c0071b82276c50982a101ba28544e585c9140e263c4a180df01f226e403b8045092a126430b86930dae05da03bc0071b82284c4ff8557140e05045068cc1077a0b5c58c849d0799011600382a11b82285450989ff0aae238432389e9092e01142f68b1118ba20ec44e828d0e19008e01189990602001c011899913ba275c02489d50e4a26fc03b863b025e277c00389dd0e4a266436c887b1576350460188c90e42086c43087ab11061d1c43c8a9311022b2c4c1829900fb33e413680470202111a011c645000e012401188d914120a0c6d389fb1342271c36e887b10f2220c54c8abb08ae2a4c51687470d3a1bcc377863b025e0cf43138a0b079e1d042f783c9099e036c0518430804701240c68023039e04bc24c80e3000e27346f183fb00f9008e00380491b82063401186dd10f62a645758abb1a82027c573802701a9027e35f809e8047001c0248dc10dba21ec011818c836f001c5008a17152637045fd88e51b7214d44f5418d800e01044d388bd133e26a44cb8dc10aae2fb41cb83d304b221ec43c88830bde19d433986f90d822a645498a2d0e8e133c1e4816f043618841b040d58dba21ec59980d4813f1af4307809e82931a4c22d409f8c1a027c2b340c9864e09fc36480c915d104b62af841081bb0cfc2b080dd15f5042e0a98c0b08f9035636c887b157635045738ba90c9207e422f876b054e0b4c5918b4480d7063436c40498092276c4d2806b01aa172432282a1131e001c4e5850d134a281c50980f9092a1af424c8a73075e0cdc21989b881f3037c0f988eb0216183c30680f88217340c5344103866e229c1b687b703ad035602489e9134a1914150898f000e17244e589db092e281c50988eb01aa183c30680df01f3040c339890f013d037e0f98675067a2eea06ac0071396281c4ed849714262ed453986ed09d101262948007009227744ef871f133219144eb88c900d61b7443d888110f22b9c55d8aeb01022b2c5498a2d1a8226b44c182990066302413681f901aa2744286803f17462c0c5e6830f019e0cc40e48459026a0c846bd40d5800e277438f86450dba21ec43c83ff15262204565811b137e001c4ee871f13322aec6a08aeb15ce23244c1829900663024136800103f216d40258c69061d012606f864500d6046c024850d0dbe21ec011808101aa282c4da871f036e03e206ac0df0c8a01ac02486df10f6008c04088810fea2bac54c8ae701aa2f9c4e7899303e631245348cb30dda351a06ac50d0dae046c38f81b7075e0d9427e843307ca26ac1fe8481032d008e0038aeb15322b9c50489cd1bc62ccc003899109ee008c6248a691966231c6a3844104aa040a024c0df0c8a012406a8a0b13ca1c7c172886b02161b7443d887915322aec5758a93145a2a743808317014636b206ac04901be191406a871f13da2f9c4c986df0e2607cc43d86e70dd602aa06ac04901be19142b786dd10f621e454c8abb145a0ffc6a0885b01aa27b4652809f054221ac109805881ab1b7443d8abb10b6350443c8a2d15262a6457381491666027c05180d5130a27040f988eb118e040a06ac6dd10f2))))) (q (q (q (ReplayFast.packedGroup 6 0x19f4605851b0826070c0734021800e008c00080d50042262c0178dab136a001c504805d13f612fc36d8a5d10f621e42a0855b0aba2aec5498a2d0de20cf403e80c1140a2e8c0038a090db621ec55d86f1067a21e4549885514ba15742ad88d900ea02540c9804d1b5901f646c82c30ede092c3d881f90db6220c3a3887915262204565887b15d627ec4f28da900320a5403e85b5094607a42f280e119f2048c5778c37091101f61ff8a9318d22b4c6d6405d8cce0524007402f800e262c50488d906b612fc2ee83a3138e29ac17a887b136a2aec0178a5d0de20cc419e833f0dea17e421e81cb12e607245b5840b064214b2017c6670156003a010c00700ba36ac00080d5004200bc01186dd10f62aec03e86ef0a8221545758ae7111a0cfc19e835b097e009c080824b0442017c22487a70fc61ff405180a5010e2dfc1e186bf0d0102960f981ed15ea0294060c14909d619f460583790472108a052c0a5131a18941e380750966103c113868f0c99028e6e88bd280fb1b5c011835b0cce003c33a86730c2e05244d98dbf11821b6c368887b10f2220c14f8aeb18122a4c51687470592028c10d86ed17460f241b0402f800e36ac011800106b603544c884f713761b6c43d8ae7005e05e462486bf07f60f0c0d38149019e302c20984e2805f001c36d887b15d626ec472866702920302010c00700ba36ac00080d5004612fc36e887b110221e44418ae715762bac5658a930e8e035c6a080e50dde1bc40b9802f004e040437a81f90496008442f87b1130a07cc31b807c82031c84019898880431b7443d8abb0de21bbc0b98d4110f20ffc5168aeb15ce1bd40fc82210b32337401081010c561e54166410183da16d40d240f9858216d4414402f8dba21ec55d86f10dde05cc6a08aeb15ce009c017898503e600cc3988bd2805f1b7443d8abb0de21bbc0b98d4111061d1c43c83ff145a2a4c573802f010e312431481ed0582262435e860d0e4231a42e2402f82e610f437a82210b321f8c66b802e81cb1b7443d8abb1a82220c3a38879152622045658aeb15be199c00786690ce61a4c22d89b3135e36fc700897f090e1efc44d801904961ec44328cf902021a442238aef02462c0a06bc00700ba1b7443c83ff152621ec5758dab0002035427b89eb1b721c2400c80d702f21af43058c6915a61f9206bc0070d1626ec472866708b60306507866b054209c202ec00100ba035205ec5fd16d618041f88491038e0f7469084e48157116c59f83f5076a12da02ec023074612fc36d887b1576017404080bd0dde1b6c43d8abb1a8202045738aeb004e1774055888d01b60cc437a8609085a0f4401980a512fe1a4c6e48073038e102c07383210612062a05ec02306b6199c00786170d26197422d8ce312fe138c53e851e81571b6c43d8abb1a8202042e68ae7130227244d581f300661a4c604845b0892366a02ec0070db621ec5738aeb004e21e454988811596264427b89cd118e02f4060897903b230dc6a1805d01ae3124055838907a2093411040c1800e0e8c0e48b6b0816163c1da8bcd123e005419883211375017661b824f00ba038a05ecbcd02de2c0a04cc3ff1526127c2d18a5915a631a400c87e480030354011800114160264003898b1412236436d82f514ba21ec4408879110626d42a385510aa62aec5658a9315c227ec3788331067a271c125821b03f21ec43c48baf014e27941a986d700fe02c44b9804705aa0b1c67c40b183920c8423240a787fe2a4c24f80dd033222fa04cc023000e282400786170cce1a4c4c582f5136a197420486db10f62aec05e8dc9167e220c3a388791526209c31d88d9013227ec2a3859509ae097c55b85250032189c0ca826f0fc902660038a09001e18ec60989c700922794284807f18222d9400a4001800e035401184bf014e285c474899303e61b6c43d888115ce2aec56580bd1a8200cc12582210f621f8c000893b14ba021c5ef8bd319f21afc2a083c31406011c0d3897b019e2dc2000c007142e264c36d887b15ce18dc50886170d26199c32e8409157600cc6a088e9017a092c3d88881159607cc25f8cf9139e1b6c43d8ae7157600cc6a080bd05861e14110882715d60bd40f988c7008e008400081a705920c343768098814f035401180e5014e12fc36d8a5d10f621e42a0854715ce2aec0408d710de2173419880b1131225fc4c68693130201241a989850dae142403f806f01d60c9428085fd07e2030424883dd09c903ae34b8c10816329742a986db10f62b9c6b88551157635040fc821b10f228b454988811596209c57581f3127609b435e84c117462c0c1b080b10b4e1d5c64d40a7800e039406a899109ee05e436d80870d7a1afc1fd860b0c1e183443d83c3034e02ac07c80cf0db621e4549887b0f9a029c07540f9800e0f444e640a7800e1b6c43c8a2d1526220456589910046090419980a7040226ec101811f01da03e4500859517461d0c24640f9800e177460984e5139a012439540eb800e05bc472824b03f21e9c3eb8377068602c41b6831b0e1609d4114405b80b610fc22084350c5a360c35e860f0c1a0264293878301620e22072c66701aa008c36d887b10f2220c5738abb15d62a4c5168747004e039400786690cea19cc04080bd0146185c10d80eb12fe1a4c5d18b3f00c2015c26283610422) (ReplayFast.packedGroup 6 0x2d44f4849f0f26203402288591046222c58386f7027e0cc419b816b0656291c10f868b0c9d017e000805b025e33044ff812f028203944d281cf0a8e0a841798b1880b7000402f89e90c8e053c50a89ff134a281c07288e1004601a44dc80a300662834660805b1122222c4258a9318aa006438481ed0d1a0a845e7880906c212842c3405b940e2694072802313d2028c0198a0d14c6330447081b30e42300c0fc8097113e2274425805b18a9025e0728a070e42269401189e9014600cc5068a6311c2300c04b81f8806718ec0c0888b15261c346ab836701da00cc2a3849f02fd028e50380e511c2199c0a0866900ba185c3498547093e197420485211056209c4118735113a225400c87091806028c4308af90d2101a60a78a1500d226920c0c48517be15040314147805a2214187409797f6064c384870b0b3a0d72034c09701c9017e0a78001142a27fc0348141141a330400089a5140e039402f8891109618dc4c7405f8002281c4d280e514c623843908c0317be017c3fe819518aa211c4258a9310a60a840c088090e1219342ce83b3081d01a60008023140e053c50a89ff134a0394034804d0a8e16540a38bdf15c62244445889d109618ec386817f0d7a18ac0cac1f3131d05fe3ef848d032a148a0a3c9ff01ca151c3498617140e199c0308b3f00ae19744c7840903e6047c19888ab0de61b0468a411f8c2e1b5c0bf8639052e0ae469b81bd028d01a6000811f1371001e00380688387001c19641b3800e1a6a0d3c0070e55056e003815a834b001c602419d800e2aaa0ccc00705d5063600384248313001c6f14185800e06120bcc00710b905de00383fa82df001c141416b800e09f20b3c00717d1058e0038db882a7001c165414f800e3702091c0071c09047e0038daa8233001c6f64113800e36f2080c00706c503e600388e481cf001c50740e5800e284a071c00712f1038600389dc81af001c50040d5800e285a060c007139902fe00389ea8157001c50440a9800e2642052c0071375028e33a8188811f001c50489fb05062f7a043c35b07460992031c35b021600cc2368012806700cc085851b04fe0ca411982bb00e60dfc209801280b707b407c40418ce6156c52e4033882a19f4288402f82160ca45c981bd04460e5413140278cea1bc4128862a80071424605857d038e0d2407586008003001c000800314120a0c38f81da8007001c000802f000604bc6e04003805e000409786930c2e008c001871f1352264c4e780bf137a3724609802713da0d4c36b807f0a1207cc38f88e90dbe21ec4408ae715d62b2c46380330c1e351c198833d016201044bd40338dbe21ec5758ae703e60a0431686e90151009e09786930c2e1c7c4de8dc9182607cc47486df10f622045738aeb1596231c01386bf0c1e351c166833d0dd2033c0208c4912f60f0c5b840278dbe21ec4138aeb15ce1c7c4de81f30d26185c140862d16be199c37386e90cea017432e82c905a2127c20482a5054e149c0b1834c8007001c017812f0046269c27b80071322185c50b8693139a00fc00186d7095601fc28480271376372460980c100b62e6c4bc84e10065016e43d8ae715d6209c02d862b18921afc1e181670599016e00388e50542016c1384027800e0c2c47284bf0dbe21ec4408ae715d62b2c4638b3b004e1af430780411bda023a020c0471a86079467c4003800e273434986170c7612fc4f586df10f6220443c8ae715d62b2c1ff88c7008226ec6e48c1300c61afc6a382cd0662033c00181491816054c6e24003800e05bc35e804b0c1e23942d188c319aa13043b487d101c20d0c61b82930005018e36f887907fe2204565887b15ce0a0431680270cce093c0a4821d07f22fca020c007139a27ac36f887907fe2204565887b15d623941518b3b059a033c02083a3004e1af403189790a1e07242708b6b09ca04d41da807d82320f72031c04b062a30dc5a5826b0b49009e36f887b15ce0a04316843f004d010636f887907fe2a4c4408acb0b46127c6b48cd500960c441b788610e1e1e44348402f800e000404380630bfe09f4020802f0e4a27f403e8988810f14a4031407d914e2a5c31b4063800200bc38f819d135100ce28d80b0805f001c1fd8a0f000e269c011899109ee0a0400389910cd619b436f8027800e239443d888110f22bac56580e3054214645814001800204bc0038001039e009c504802f13f6151c1dc402f800204bc003802714120004020800f000e282403c86b51369009e017802700660002013c023000200bc2ee8027008100ce59881cf025e003c5ef85ff0459009e25f86db10f62b9c5758081004e17340978079136d00be00380010082264401780330bfe26ea019c33518d900be0038041025e0fec27b89910db621ec573862d15d621e450781790cda19ac47281cf004612fc16182210ede1f8c1508b03193e20245fc83d7061a081c18a4021945a2a4c1b680630e19000600380d5004600040108a1700fa280c4e786d910f622045738abb01022b2c60189bd000e285c5058d4111d2264c0ce81f30066092c3d88cf9005e14ca03ec007004223a45058a170002035401184bf0bba0e8c36d887b15ce2aec04085cd1a8226f4508807d0cce264c3788a5d00661bd203ec69308a611dc59f80610a5a110a026c1490182104c605402f8292)) (q (ReplayFast.packedGroup 6 0x940a787250e3e04f44de89cf132627b44bd8b9b093e0aa4082804710f2220c51683ff15c234cc0b084690e710096000808d025e016431d86db10f2220c51683ff15c200942ee813d008226f44e7899313da25ec24f82a909aa04140b080470b422134699873680830ffc5168a9301be0812012c6db11061d1c43c83ff145a21ec55d8adf00b218ec074817d004a2f7c2a383bb0f7e010447489bd13da19d42f585e3055215cc30a40e993c627140248a02811b0234097805901d21c7c4ef8be709321b7c2a68aa681d30164097808d0c761b6c43d887915322a4c51680e90932153407f817f141609644e740ff9356292c4da40e993be037c4d640b3810621ec55d854d0aa615444df89df135a275c0598982811b000409780590c7602343338c0b0cfe03d40a5814f01d229742a38a02811b1a4c04640e98db6009436d8879152628b406f89b28187020c4418ae114fe053c2a385530aa226244b88a03138a02ce51b809e811b000425586d70c2e11d432f80ff050a0ae202cc1cf0c7602cc00f80c30cce302c0a8851300b2053c38f81c7074e181c4e7899317ce05544bd405982be1b7c43d8a9901a6220c570887907fe28b455d8ae70de21bbc2a0808d137a282c4ef89cf132625ec4f6833916422ce40238b9703220162046c5130dbe02342c7839310f20ffc5168a9301be167a061c0010166007c36f887b15321a4c0e786170c76197432f847706fa34140458285056e32b407486390d8e0b7406780c302461c7c36f8879145a2a4c43d8a99011a163c20e854101be30a2091cbe71b75023636f859b10f1007e000869306b601c433e8c0b0cfe32b407a8413042a0b841df84e31922071c592801f047a0a1c25e40718002185c038865f08ee022c15b8ddf01ea08c404640b3839e139c36b8365026a048c0a787250e3e02cc1d78a0b13be273c4c98be712f61b7c02381cb10f62204441848115ce2a643fa8ae1164232143ea845d07de1ffc0da87e70c060fb42a0849b0991048e09a81cf0c761b6c43d8ae7153205143338c0b14ba057c0a8812302fe282c4ef89cf132625ec59c855f0e9a3284306873a82ff1b6c43c8a2d1526037a0aac4810395048e2a08c0b026a048c1d781c70d66180a0a8c2150001051600083650dae1a4c30b847708d5037e15480de81d30004656830705be03a40778230826b00041b286d70d26185c2ea80ff05720dfc1428a6480e30d6c30b8071082a061a02dc02d00b5047e36e8abd00f9047609e8000821b01ac4b54103810626d4078c0270b5103b600081c9060e143409d40d38f5e2322068c6d106fe0ada064c71f144d002638f8a6b10f22a4c04084e7023621e45168a9310f60db40048a268123020c048408780020d6c1d1808706fe0df40a88c910cfe2d5c63f808c818f29ec70640bd85521b6c43d8879023a20a2058c36d05522a4c516891f0c422b7405840b781061374158838c816700041d781c9060e143425a860081630c8c2c940a3874e302a04dc0d30285025e3338877001d0256041814f141627ec048c54705dd020e15f8000807b047c11c803c81030dc446d40659092019203ecbdf0dde15344ea406d8a7a0efc00a40698b5a0dc438640018c8a000202fc33b0aa61bca02dca59144e26ba027c5bd038214240418601192a0d3a026c3a70692012e20583d8808b19840fc85510ddd00a61b28028804b151c441874715c221e45498adf0b2a00e438480190bde0f2401287e5012a0492018c10b04c60dfc1ca82bb0889008e209841500e5000600085290061000e6e480b28003000450a80310bba26945038023008a000c4f4849f009626e44c7803f009e0724270804d00da0a74147834f04ba0edc3338c0b1982131a027c9cb03e60a844f4849f0b4623844bb8047020a13440688155063a1eec1ba84c10121013660981c909c2146c03981c5018e03c2025c001000627a424f85a30062269450380e511c2008c04087c11c1a09e44bb80fb021213844c7804b007e040c26081c50aa2154c039824103f1000e0188001134a281c0728023095601fc36b804f137206f44c781f313960a840018141141a330431b88510f7a0b2419880b112ee0c24023839905220d42001c50900fe06f436b869300060fa402d8b3f18220132027c4e70002269450380e511c20a8c04083370f3a1f044c781f3114e272c3dc87b3149e2a0c62a88c706da09e42b58bd1062602dc1038209028a100420c87710f4e0434114804704860872026caed0c0217f40e381c10922005428d807304560322025c2a31592229a022c0310002269450380e511c2008c1ad83a3008a05045068cc1009a27a44c781f30c6e272c01f884710a228b41ff87bd14da26e429e82a111e20b3425084a3019e012c4bb8105046e026a025c50f0392138409a807d09c90116011803107460d6c00089a5140e0394022805f137202043ce881f139601a44c781f3114e1ee4527862b1892231c35e860f0786012c28784da8097272c4f48977008e012c5a58219043a0344135804e80d31a4c30b8a0701ca199c32f898f043e229c1b687b3150614aa02fc3a300c5016e609829d068e060a026c6d7004614241d183af09fa02f408340458a1212ac1d183af009a180436b841d10621402018c001134a016c02f812f054233045068141006227fc07281cf0a8e) (ReplayFast.packedGroup 6 0x2db201dc87b10f22a641ff89630075002e38f80530db221ec43c8a991576034c02f800b13a226fc4eb8041014e28dc02240b3801602c604889d4815f0bf407140a587ea3192028c01114560e7c1988cad06ce01442488b411b5d0046000813d05360a7404c842b0022313c60d4099876214b2046c13b022216e414d83a1073e0cc4656836700a23492043c993060a25ea01ccadf0072024418288b881030bec4c4405980020d9401f850b1b0a07bc10a819f0a8210546718b6700e61a741fa888e806b098c132817b185500a6007814f19e21a7437881790aae0a242ad83391196232405d40259a66063c01240098052073c0048035017e127c05280a9025e039c21c80aa806b02d4014c0290012029406a814f006a000404180bf01f202ac36f887b10f22a6451682a9018e09e40718109027a03840c2818910522da426684c102e2351201dc001027a07240708133019e063201ac02900120354391814f014a046406082a901aa03e405586df10f6220443c8a990fea2a4c516856b04f203ec01a80a9007e082407680e30f8e03f4023803b01c2062424c842f1052246c188880080771b5c27383530a121404281858f07ca1c3c2028461091500d606086d709ce0ebc1b281070a0e069c28683e501c2038c0c48c85015100a600480a500520aa40e7812f02ee35a405a80be8053002405580d5014a00d407086df10f22a4c516802909320aa427880de805302ac36f8879145a2a4c06a80290bba02c406f860b017900a607080c10dbe21e454980d501ae232c01480d7152602ac06a80f9017e058c57b80af153a0dba01ac001001202ac06a80a501821b6c43d887915ce2a4c51681190e1a1c2c2c7868b00b20d6c01a803b0bba04f41d1808701c6039c49383c309b638340d3403b81aa02ac36d887915262b74385870d145a21ec42a80f901ae058c4658af7026a039c0bb8ad10d1e0f441e382ff06c21ff425982250076100202cca93156e22fc05f81a706a61b5c01040358002002436d887901aa029401a85dd027a038c06380b0806b002436d8879145a2a4c43d87cd01aa029406b88cb02320aa451380df04f22b74310863f0f5200d201bc2c31a55009616d878b08a1002601b8009039e0094294800f023e1b7c392816f10f627544fe89c50c162f8a01bc009004a00dc02c86df10f62aec2948725039e003c046816a80b300dc3928009039e009400782e302de05ac46a898913fa271430586df078a07ac21c887b03e2129c2528ae715760ddc5af81f90aa6363a01bc001001212fc0e78025001e1b6c52e887b10f2220c2a085530a8e15445738abb145a2b8422580590de20ce419881f904420b0c3b6878b0102023409e85450552114401b8c9f011e02641b382e9095a2cbc41483770212326204cc6990f962f642f984bc811f137c26d80cf0786249c4e3898b05aa25ca01bc083139225d401b898c811b023c4c489fd01ee278a040c00f0896073c171808f131227f40dd843880b700042a0835b097e182c49380db0786177408b4009804a016c004871f00d32f9c6e186de8013016c012800f07721b6c43d887915ce2aec549844b00b21bc419d8339019a0024034854d0aa202044df89d101ba07e2034c05b0012009436d887b15ce033455d8059001e1bc419c833b0662112c43c8a2d15260ee42a0803f0192177406f80b100d2004404c82570119004600083070492072414d829d08160e6c00a81ad076a04cc60d80ef0b19002601286db10f62aec5738059001e112c02d83b9001200442a380b302190046012805b0db621ec55d8ae700b2139c06683b90192177400840cd97ce308a008c6db016221e2004c3b90022153400489de8023150406483af0021032600786db10f62aec378833906762b9c2258879152606746d384d902ce182c59c80db1126030e46580bb819a07e202dc001004a02ec02d871f029e26f45058a11132604f44bd8b9b10f62b9c61183c3018603dc4f640c380021b5c25584750a12136c1058579082d016e05d8025001e1b6c52e887b10f2154c2a88ae715762a4c516844b00b21bc419c81f9018613ec040805b01bd030e0008541097e12ac23a84ef0186142467e820b035e0d5a061c87b1576030c0be40bb800200941ad80bb0dbe21ec4418ae715c2032438f814f139e27b40e98c23027a0e8c1e1897b09c6011c067810502510326012800f0dbe21ec573844b10f228b45498abb097e223452e8059066205cc19c8541019602645058a1113da074c6118c55087210f40f58750813300940078a5d01be032404c8802819700041ad80f3042a35442718ce3019502ee000835b0dae02ec0a7813d075e0e8c2848cfd09ea068408340bb96620004273835b097e0094007869d0de215040b984ef0db621ec57380590192282c4e781d3142225ec6118c550c160aa41e1843d078e20a42718483019e02ec42640c98672009400786db10f62b9c2258879145a2a4c0b980df0132331c0588bfb0d1a1a3c2ad8dac81330ce436d8879152621ec57381730c16036c44988cb011b07e401680c880b3003c225869d0de205cc4db89b50c16224c0814053935626b40ea89b4804b023409780590c7600942bd86df10f621e454c80490e3e026402089c1024e2792024c9df17ce014c4f64041937e277c02489d0804b0004046812f00b2))) (q (q (ReplayFast.packedGroup 6 0x264c04383c50dbe07c40f5887b1532026c1c6405b9422002402f800b12f601ac4e78993010e2e6c02383c51106079c57080ad019e02f409482d5020a06d44f683210dae304402785091841010601d800f0e3e002c020806880af0dec0ab4041801e1c7c01d8a110012017c005897b141601ac00d89cf13da264c04386df008e04141e2888303ce2b846c580ac80770024007805f029e1c7c005806b0c2e1a4c6e48087002600e40fe800313be1b7c43d8a99071a033c05640039b92000c08680bd181500e60ba806e804701ac5c980990839007602f836b047614bc10784070e5e06f200dc0010011003e004830b00361b6443d8ae715760104007869d0112112c0b98039003a15444eb89d90046260a01cc00b0036010400780890db221ec55d869d02e62b9c225888115960024185803b0bba00e42af80db049a09445128973131630dc4e340538012002c36b8365075e1074444883f0886141c1f981bd002a014611a80fe8077006c020800f01121b6443d8abb0d3a2b9c01d404180361b6443c80090c76185c3498dc900a2014c009801d0081014e00d86d910f62a64058805280a31a4c005801b0db22204565887b1576002401780b1003a26fc2ee805113be23244b58983007a199c60580890dde057c2a8814d010500f630b805f00ae018401e401b8012017c035830b01d2003c04a808f0db2022443d8ae71576112c34e817300b6154406d824101a6033c056808d021a022c02f806b0266024c07f825d00360de41c78101076d034e007800b0112002418586d910f62b9c2258abb0d3a05cc2a880db04a221e41ff812718aa25cc50581e113c9016e2a0800900be01ac1ad805b019e02b4271808b19c603fc13283790131016e00586d910f62b9c225805a811f003c004805f001612ac284804f00fe30e400a86db14ba0c8443d88830a8206d45738ae119fa023c0678975131a0b544e4409581d2003c004830b0db2022443d8adf15ce2aec225869d02e60254074800b01ba1b6443d8abb0d3a150443c8a9315ce0d6c09d83670a2a034c27f83c30b1e1c34611413b8012002c36c887b15761a740078ae70896022402f806b01fe022c05680cf00b7049c02d8e14824f002c70840dd81d2003c004830b0db2022443d8adf15ce2aec225869d02e6000404acbdf0aa2037404a89fd0047132c06d400189561b5c035809f0002049430c8159004503a6004800b00d618ec30b86931b9230e436d887b10f22aec08c80030cce302c52e80bd0a820434031806f17be05d407440039b92049c03081bd021a02f400141198c2e1b5c2558103023101a6043806881631b6400e8adf119202c44ef40dd932602444c4401d8db221ec55d854d003a1bba015c379047203fa00ec4990a9a002418586d917ae2cb443d8255005610fc00e402381ba008c1ad8504813f01ac1ad86d08107020c04f400186ae0002099c1a90001049e2498000824b11d40004123839a000208fc20b0001046647980008087010c000411786be0002086c15d000104260418124820f020c2f3410384d2000207fc74f000103de318800081eb0e1400040f384920002078c2b7000103be25d800081bf098400040dd859e000206dc0830b51034e08b800081a3291400040cd995a0002064cb0b0001031e1ac8000817b03d400040bb81e6000205bc0ef000102ce0418340815b0b7400040a785be0002046c2d9000101ae159800080bf0d14000404983f60002013c3070001004e21580010566042c013801280770a246d380830c161bbc0b98009061635c444980f08073112c4eb853f01b5004e1b5801300da0df438a40278002042c11d852f0c3e242c33e81aa803b2a6455d80b6801700ec02f80010012007401d8307148a0d1408d803f004e07241248321073611c401c837b0e3e16e4008800b119a01aa013c14f0db221ec56f8026807700040048a45060e0d1400e804901aa02a405580e1007e062436f887b10f22b9c54c808d03920924190839b06f616e405f803b0021023600080c101c200241a2814f01ae070c04080e702b62d8c0f382df019e1d9c267849b093a15642414081801200bc0db40498002002400e8a45060e0d1408d803f0dbe21ec43c8adf15322a4c01381c904920c841cd836706f616e4069801100921c7c03588bf13a1009e55d8a9915ce0024185802700a62b6c0a7806b0166277a013c083029e003c34e834b0896369c26c81730512182c0138b5f0b51014e0008009029e0d14085802f145214bc1c1836706d636bc2c78030805f00041b28345056600ba005c28b00d500260048c390012017c0048053001600e40e7812f034a02b417d826680a704740058009039e020439285470db221ec55d812f0d3901464c1830512d500e617d898280531a941ca888e801700040148009187200e409e81c9007e11c402f871f02360bc4005805080730024238805f0e3e09cc01486d9010211c402f871f10f22a4c17d8c708053000400482f1187211c401f805f00521c7c0e4850d011900a600080090102053c02f8c3905e2073423882730dae014c36c887b10f22a0401c8abb1526163c1b280290d26034401a40538002002402f803f05e230e40e68273095603cc2858ce903de085403d81390a82338c23a825d01f630ac087820300a5017e17d80a880a71a7444880458f86) (ReplayFast.packedGroup 6 0x27a43238b69102a0422001c009002e006400080030a2e25dc4ff89db139617242ab81cf029e285450386d706ca263c17c82d7141a00bc4dc808506da008455a88471022222c5888cb30062126c24e81eb06ed000e004801713fe00044ed85c90aae073c50a811b000601dc4f44003802e002401380010b92073c0a789ff140e276c1b2812305ae2834349800301ee28ca001c693004e048c14286650cbe0df4605867f019a02dc09880a68003000429480090002001c0e7812f198217fc04280b5001225dc4f486470335000600b8009000200340358a15000e25dc503805f1396002c00789e90b46127c08284d5103e2094573877d131e0be40238129019e02b40f38c55141a185c34980390005003e000800d000e01fc2558509009e06f400a800f00a2047a007c3f1022a140a005c001001a017c1ad83a30a7a008c12e800f00261b14005801d0116012407f8073037a12441c583b10c6a11fa00ec53d001e03245bd83b1081609941c8838b0171002e1ad83a30a7a003c02f802300d605640df81bd002a0c9c190822b00e6002c2f9811680270d6c04f81030025000600480170032053c4ff8a15000e25dc00089e90082002400b8019000e25dc00089e9020a191c0a789ff001a0c2c50a8a0700ba00cc5068cc1131e0be44e5804708de0074448888b112a212c3bc873515262c7c3a38927099604a42798887005a0fdc0b881f8803b002400b8019140e12140d9855d01b6094412683508003006400b8009001a053c4ff8a15140e1b5c2558043141a050466080010b2a2f7c2e58ae31122222c44b868d0d1e22743ef8bfb0e1a0c641b3806710160c344c781eb040e1d8410f80fe801b00244c7800d137228540038977140e272c023808506da0be400e89e9020a293409b87750f820d6c02583a3003e033c5738a0d09c60f0c493401d801a001c36b84ab0a12049408f86190b2d0036004898f029e27fc4dc8a15000e25dc503808505f20074006864113d1007600b801905f20db42ca891f113e22743e18abb05ce28743908a3719e2081c07e81f904420c3426084d2801b002400b801909ce001c4bb898f05f226e41b68085140e12fc0258135141a33044e5846f003a224442587c31016249c50e82b5075203f4006401d802e0be41b68a3719e2007444f884b0f86202c62a8927143a0ea4050401d8032030a003c009140e0474068801d025e02d46608007131d0076004801701a226e408e89ff004e02ec50a814f01be00742a38595123e227455d8ae30de61a7433383310d26190c07a401d8012005c06889b9142a0db408e814f13fe012c00e89e90c8e20843bb889d06622aec2428541019500761ad80bb004e034436b850b00f6007401f813902060974101810e8097002433381410d2601c2003c0170012073c4ff854713d2127c0a080851016317c41581f103d62c1c04e8006808b005c01381c901da03ec0888b6d0b721f0414d8abb0cee0e82015c05f01d600ac0138197091e062a020c7290e6a024201dc009002e00645038585102a0242018c009002e281c39080298012005c00c8a07155e28dc0fc401d8012005c05d80271372142c02c803f0272224407d804480330024470401780120392009c61902b1003e0e3804c801710541f082648013003c0048017017d0026005800f01c6002400980af0dbe21e41ff81cf0e5201e406b4017816a004e007801301ce002c00c80e10156005c00e8499015202bc36f8b7510f622045738a990fea2d8c265800f0032038424c85dd0016038c05580f905560ab40a1854f05a6086c56c80c0803b1774007817701ce002c071801901c202ac07c800900d6015c05780a90dbe21ec440888315ce2a643f087f515c22d8c265801d00a603040c4815b0a82011c3ea81eb0992117c3ff401d9532002c07180e101f202fc0c28b2f028615940b680d91759005e00780ab0032038400980e7029e054c43d8ae716c6220c3a3887915262a6406b80d50016038c07c80af17f601d40a387ff0152132c0fc85590372036400b401b8c2e00ac035801d029201b427c842b005206f2009c617001200ac02f800f01aa002c07186930036004c01c80af04221b7c43c83ff03c202fc0778a32802701ac08581f70025006e31d800f01aa006407080ab029e035c0a98467010221e200cc019001e00c40bb80e70016038c00485ff01aa02a4057801b01822e6c43c888307fe2b8401d81e1017d00ee023800900be1b5c2558509009e01fc00a8321036a04ac16a80fb019e14042578cfc8037003c06a80ab0016038c07c814f01ae00ec36f8595034601d443d887911062b9c41387470a92132c34783750632115403381eb061a202200cc00b001e038c00d80bf039e03541ad800900be02a405786df020a220c570801902260e8c29e80c1008e04ac0da804a8033003c00580e30062006c05f80af01521b7c4418ae110f20ffc5498105039e03540738bcf003217740608199008e08dc095814702d21e1c5d74019801e02fc06a800b01c61b7c43c8a93179e0ffc51680f901ae058c03a84d5003206c461d403b801e2dbc06b40318016003c071800900d604bc06a8031023202bc05f87d303c100c6004835b00c6017c0188413083607fa007c00f0bfe0022007c00b001e1c7c0a78a0b11d225ec01d8a110082016c4ef854d0932)) (q (ReplayFast.packedGroup 5 0x1bdc4bb80fb0662059401381c914560f7c4c7829d019e02dc3ac8073085a120a005c0070a52005c0048a070002276c001854d000e172466f8817149e00144e5881511221bdc198898f0c52183458e86090c5e07c43ec8a0d10361df43fa88110fbe28b42738499142a002c4bb82f9008e321421383e508c628cc1f682030fd215ac09080b2801700fc0138a2b039203b4015829b073604441c34007802e00240028003140e00044ed89ff1396161440b8815149e224403e814f025e1f645064005802e002400089db0006153424c8667028204bc30b8693142a172400289e90b46337c40887df0a42102432e4005802e002400c80050dd200040a086930cce17240978a15140e19cc33a89db0006153424c803d1372021466f8ce1102218343078a8309862f42002c0090032005c00081410b9204bc50a89db0006153424c800513d2168c66f8815020d00160048019002e281c0a086930cce272c4c780010b9204bc50a867313b6000c2a68499007a26e4042800512ee0be40238cdf19c22c4440a86230f3a1f0444e8891020e08743e38a270be200a2002c009028200143498667007a26e401f812f142a185c001800113b603b4022811104060a5c59e810e800b00240a0812f142a00044ed800313fe053c01d89ca8007002400b8019039e2854503800113b6000c2ee800713d2002c4bb8105139617244c7800d003601745068cc1083e1f64274855f108e213c1ff87a11a62001448d400d8012006400b800113b60be4023831f092e26e4042836d1c1a2de43e087c509822b9c54c87f50ffe2c8448d400b802e002400389e90006000401f801101e6017c06380cd010a12441d28c1b076a025c0528cc109d1001e00480030bba281c00089db0dae0ebc1b289cb0b92001c4bb898f05f2011c005800d141a05043ec8847109e28b440c8ae10f42321462383e5090211741f78507036a03ec30181290a82036426486c10049003600480170032272c4c7800712ee0be400083af0dae073c50a89db003626e4006800f07ca32143f887ef15ce2a643e680c5145a2c8464986750dd209e406c803717a1003e349861706ca0ebc36b85070c7220fc142841d0146197a006c009002e25dc1b281cf142a1504375841d027e20fc5e885070f9e0f943f98c848017002400b80031396001c4bb898f008e281c17c80010b9217740e78a1513b6002c506814119821f640968847109e2a4c57087a100ca311c48d8055028e1ffa005c365075e1b5c30b8693006a0dfc07886d0800f0ebc01381c90a1a065c30084910856033414e8a2a8007002400b8019039e285400089db13fe053c2ab85c90006) (q (ReplayFast.packedGroup 1 0x1c00085291429000600b8009000e002c4f480050002276c001854d0932281c2d189cb0b92337c1b48811102a0f9c1ff87df1122077463d85770a46) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457215 : (runProg 6 (evenMask 217) (s2457215,get4 s2457215 0) p2457215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h51 h58 h59 h61 h91 h96 h100 h115 h116 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u114 := (R u120 (R u116 (R u115 Z2674 115) 116) 120)
  have u124 := (R u120 (R u116 (R u115 Z2678 115) 116) 120)
  have u84 := (R u120 (R u116 (R u115 Z2680 115) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457215 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z897 u84 84) u114 114),Z4145,(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,(R Z1822 u52 52),(R Z2484 u128 128)⟩,⟨⟨(R u7 Z295 7),Z3862,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),Z2011,Z2787⟩,⟨⟨(R u27 Z480 27),Z3951,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1390,Z2219,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),(R (R Z4036 u84 84) u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1570 96),Z2371,Z3443⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,Z1892,Z2547⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3885,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2078 57),(R u120 Z2841 120)⟩,⟨⟨Z533,(R Z3973 u124 124),Z533,Z533⟩,Z1462,(R Z2297 u61 61),Z3267⟩,⟨⟨(R u71 Z717 71),(R Z4056 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R u96 Z1639 96) u128 128),Z2393,Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,(R u6 Z1925 6),Z2706⟩,⟨⟨(R u65 Z396 65),Z3911,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1274,Z2122,(R u57 Z2928 57)⟩,⟨⟨Z583,Z3993,Z583,Z583⟩,(R Z1502 u32 32),Z2329,Z3335⟩,⟨⟨(R u96 Z775 96),(R Z4103 u100 100),(R u96 Z775 96),(R u96 Z775 96)⟩,Z1687,Z2418,Z3574⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3820,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z443,(R Z3933 u124 124),Z443,Z443⟩,(R u27 Z1328 27),(R Z2167 u122 122),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z4013,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1525,Z2348,Z3388⟩,⟨⟨(R u65 Z832 65),Z4123,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1744 u114 114),(R Z2456 u44 44),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z903 27),(R Z4151 u114 114),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1852,Z2488⟩,⟨⟨(R u71 Z302 71),Z3868,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R Z2034 u56 56),(R Z2804 u114 114)⟩,⟨⟨(R u27 Z490 27),Z3957,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R (R Z1425 u84 84) u91 91) u124 124),Z2250,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z686,(R Z4040 u84 84),Z686,Z686⟩,(R u96 Z1614 96),Z2379,Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3735,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),(R Z1902 u69 69),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u27 Z1229 27) 57),Z2086,Z2846⟩,⟨⟨(R Z551 u44 44),Z3977,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1477 u125 125),(R Z2302 u61 61),Z3317⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1649 1),Z2398,Z3545⟩⟩,⟨⟨⟨Z162,Z3776,Z162,Z162⟩,(R u6 Z1067 6),(R u70 Z1941 70),Z2713⟩,⟨⟨(R u65 Z408 65),Z3917,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1291 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R Z601 u5 5),Z3997,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1510 96),Z2333,Z3351⟩,⟨⟨(R u96 Z784 96),(R Z4108 u100 100),(R u96 Z784 96),(R u96 Z784 96)⟩,Z1698,Z2422,Z3579⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3830,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u7 Z1976 7),Z2758⟩,⟨⟨Z450,Z3937,Z450,Z450⟩,(R (R u27 Z1345 27) u59 59),Z2183,Z3173⟩,⟨⟨(R u6 Z644 6),Z4018,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1545 27),Z2357,Z3412⟩,⟨⟨Z847,(R Z4129 u124 124),Z847,Z847⟩,Z1751,(R Z2461 u44 44),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z945 u84 84) u91 91),Z4161,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z310 71),Z3876,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R u120 Z2051 120),(R (R Z2829 u51 51) u56 56)⟩,⟨⟨Z507,Z3961,Z507,Z507⟩,Z1440,(R (R Z2270 u100 100) u124 124),Z3256⟩,⟨⟨(R u7 Z695 7),(R Z4046 u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1619 96),Z2383,Z3483⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3746,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,(R u6 Z1912 6),(R u116 (R u115 Z2623 115) 116)⟩,⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),(R u121 Z2100 121),(R u120 Z2895 120)⟩,⟨⟨Z569,(R Z3981 u84 84),Z569,Z569⟩,Z1481,Z2315,Z3321⟩,⟨⟨(R u71 Z732 71),Z4081,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1656 1),Z2409,Z3550⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3783,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),(R u70 Z1949 70),(R Z2724 u61 61)⟩,⟨⟨Z424,Z3921,Z424,Z424⟩,(R Z1295 u58 58),Z2144,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z612,(R Z4001 u114 114),Z612,Z612⟩,Z1514,Z2337,Z3375⟩,⟨⟨(R u1 Z798 1),Z4113,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1705,Z2429,Z3598⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3839,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),(R u71 Z1993 71),Z2762⟩,⟨⟨Z460,Z3941,Z460,Z460⟩,Z1375,(R (R Z2194 u44 44) u59 59),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u6 Z651 6),Z4024,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1550,Z2361,Z3424⟩,⟨⟨Z858,(R Z4133 u114 114),Z858,Z858⟩,(R u115 Z1786 115),Z2466,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z975 u52 52),Z1884,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3880,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u120 Z1193 120),(R u57 Z2070 57),(R u120 (R u115 Z2837 115) 120)⟩,⟨⟨(R Z526 u91 91),(R Z3965 u114 114),(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1453 u61 61),Z2276,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z703 7),Z4052,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u96 Z1635 96) u128 128),Z2388,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R u6 Z1920 6),(R u115 Z2646 115)⟩,⟨⟨(R u1 Z382 1),(R Z3905 u84 84),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1260 121),(R u121 Z2107 121),(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨Z577,Z3987,Z577,Z577⟩,Z1490,(R Z2325 u125 125),Z3327⟩,⟨⟨Z752,(R Z4087 u124 124),Z752,Z752⟩,(R u65 Z1673 65),Z2413,Z3568⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3806,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1089 70),Z1958,Z2736⟩,⟨⟨Z434,(R Z3925 u114 114),Z434,Z434⟩,(R Z1318 u122 122),Z2161,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z625,(R Z4009 u124 124),Z625,Z625⟩,(R u96 Z1519 96),Z2342,Z3382⟩,⟨⟨Z814,Z4118,Z814,Z814⟩,Z1716,Z2433,Z3606⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3858,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u71 Z2002 71),(R Z2777 u56 56)⟩,⟨⟨Z469,(R Z3945 u84 84),Z469,Z469⟩,(R u27 Z1383 27),Z2206,Z3204⟩,⟨⟨(R u70 Z667 70),Z4030,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1562 96),Z2366,Z3434⟩,⟨⟨Z870,Z4139,Z870,Z870⟩,Z1803,Z2476,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z4146,Z898,Z898⟩,(R (R Z1823 u44 44) u52 52),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z296 7),Z3863,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),Z2013,Z2788⟩,⟨⟨Z481,Z3952,Z481,Z481⟩,Z1391,Z2220,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u70 Z677 70),(R Z4037 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1575,Z2372,Z3445⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,Z1019,Z1895,Z2548⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3890,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1223 57),(R u57 Z2080 57),(R u115 Z2843 115)⟩,⟨⟨Z538,(R Z3974 u124 124),Z538,Z538⟩,Z1465,(R Z2299 u61 61),Z3270⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1640,Z2394,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3771,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),(R u70 Z1935 70),Z2707⟩,⟨⟨(R u65 Z399 65),Z3912,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1275,Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z590,Z3994,Z590,Z590⟩,(R Z1505 u32 32),Z2330,Z3337⟩,⟨⟨(R u96 Z777 96),(R Z4104 u100 100),(R u96 Z777 96),(R u96 Z777 96)⟩,Z1693,Z2419,Z3575⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3823,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R u7 Z1971 7),(R Z2751 u125 125)⟩,⟨⟨Z446,(R Z3934 u124 124),Z446,Z446⟩,(R u27 Z1334 27),(R Z2168 u122 122),(R (R (R Z3078 u44 44) u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z4014,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1526,Z2351,Z3390⟩,⟨⟨(R u65 Z835 65),Z4124,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1745 u100 100) u114 114),(R Z2458 u44 44),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3701,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z909 27),(R Z4152 u114 114),(R u27 Z909 27),(R u27 Z909 27)⟩,Z1860,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z303 71),Z3873,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R Z2035 u56 56),Z2806⟩,⟨⟨(R u27 Z493 27),Z3958,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1428,Z2253,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u7 Z688 7),(R (R Z4041 u84 84) u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1615 96),Z2380,Z3472⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3737,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,(R Z1903 u69 69),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2093 121),(R u115 Z2850 115)⟩,⟨⟨(R Z552 u44 44),Z3978,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1478 u125 125),Z2303,Z3318⟩,⟨⟨(R u71 Z727 71),(R Z4078 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1650 1),Z2399,Z3546⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,(R u6 Z1069 6),(R u70 Z1944 70),Z2719⟩,⟨⟨(R u65 Z411 65),Z3918,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1292 u58 58),(R (R Z2140 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z602 u5 5),Z3998,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1511 96),Z2334,Z3352⟩,⟨⟨Z787,(R (R Z4110 u100 100) u124 124),Z787,Z787⟩,Z1699,Z2424,Z3589⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3833,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1116 7),(R u7 Z1977 7),Z2759⟩,⟨⟨Z451,Z3938,Z451,Z451⟩,(R (R u27 Z1346 27) u59 59),Z2185,Z3174⟩,⟨⟨(R u6 Z647 6),Z4021,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1546 27),Z2358,Z3413⟩,⟨⟨Z849,Z4130,Z849,Z849⟩,(R Z1769 u51 51),Z2462,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,(R Z4165 u124 124),Z954,Z954⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z311 71),Z3877,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1164,(R Z2059 u100 100),(R u120 (R u115 Z2833 115) 120)⟩,⟨⟨Z513,Z3962,Z513,Z513⟩,(R Z1450 u61 61),(R (R Z2273 u100 100) u124 124),Z3257⟩,⟨⟨(R u7 Z697 7),(R Z4047 u84 84),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1621 96),Z2384,Z3486⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3749,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,(R u6 Z1914 6),(R u116 (R u115 Z2625 115) 116)⟩,⟨⟨(R u1 Z376 1),Z3902,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1249 121),(R u121 Z2102 121),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z574,(R Z3982 u84 84),Z574,Z574⟩,Z1486,Z2317,Z3323⟩,⟨⟨Z735,Z4082,Z735,Z735⟩,(R u1 Z1658 1),Z2410,Z3563⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3801,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),(R u70 Z1950 70),(R Z2725 u61 61)⟩,⟨⟨Z425,Z3922,Z425,Z425⟩,Z1307,Z2154,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z616,(R Z4002 u114 114),Z616,Z616⟩,Z1516,Z2339,Z3376⟩,⟨⟨(R u1 Z802 1),Z4114,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1707,Z2430,Z3599⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),(R u71 Z1997 71),Z2770⟩,⟨⟨Z463,Z3942,Z463,Z463⟩,(R u27 Z1377 27),(R (R Z2195 u44 44) u59 59),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u6 Z653 6),(R Z4025 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1552 27),Z2362,Z3425⟩,⟨⟨Z860,Z4135,Z860,Z860⟩,(R u115 Z1789 115),Z2468,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z976 u52 52),Z1886,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,(R u120 (R u96 Z1198 96) 120),(R u57 Z2072 57),(R u120 (R u115 Z2838 115) 120)⟩,⟨⟨Z527,(R Z3966 u114 114),Z527,Z527⟩,(R Z1454 u61 61),Z2278,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z704 7),Z4053,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R u96 Z1636 96) u128 128),Z2389,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R u6 Z1921 6),Z2700⟩,⟨⟨(R u1 Z383 1),(R Z3906 u84 84),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1261 121),(R u121 Z2109 121),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z578,Z3988,Z578,Z578⟩,Z1491,(R Z2326 u125 125),Z3328⟩,⟨⟨(R Z760 u32 32),Z4088,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u65 Z1675 65),Z2414,Z3569⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3816,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1091 70),(R u7 Z1962 7),Z2745⟩,⟨⟨Z437,(R Z3926 u114 114),Z437,Z437⟩,(R Z1319 u122 122),(R Z2164 u122 122),(R (R (R Z3074 u52 52) u58 58) u59 59)⟩,⟨⟨(R Z627 u69 69),(R Z4010 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1520 96),Z2343,Z3384⟩,⟨⟨(R u65 Z821 65),(R Z4120 u124 124),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1724,Z2434,Z3611⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3859,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1130 7),(R u71 Z2003 71),(R u120 Z2781 120)⟩,⟨⟨Z474,(R Z3946 u84 84),Z474,Z474⟩,(R u27 Z1384 27),Z2213,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z668 70),Z4031,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1563 96),Z2367,Z3437⟩,⟨⟨Z876,(R Z4140 u114 114),Z876,Z876⟩,Z1806,Z2479,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3692,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z899,(R Z4148 u114 114),Z899,Z899⟩,(R (R Z1824 u44 44) u52 52),(R Z2486 u128 128)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3864,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),Z2016,(R u120 Z2793 120)⟩,⟨⟨(R u27 Z484 27),(R Z3955 u100 100),(R u27 Z484 27),(R u27 Z484 27)⟩,Z1395,Z2221,Z3211⟩,⟨⟨(R u70 Z679 70),(R Z4038 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1576,Z2374,Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3724,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1022,(R Z1900 u69 69),Z2551⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R u115 Z2844 115)⟩,⟨⟨(R Z549 u44 44),Z3975,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1468,(R Z2300 u61 61),Z3276⟩,⟨⟨(R u71 Z721 71),(R Z4060 u124 124),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1644 1),Z2395,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3773,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),(R u70 Z1938 70),Z2710⟩,⟨⟨(R u65 Z403 65),(R Z3915 u100 100),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1277,Z2126,(R u121 Z2936 121)⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,(R u96 Z1508 96),Z2331,Z3339⟩,⟨⟨Z778,(R Z4105 u100 100),Z778,Z778⟩,Z1695,Z2420,Z3577⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3824,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u7 Z1973 7),(R Z2752 u125 125)⟩,⟨⟨Z447,Z3935,Z447,Z447⟩,(R u27 Z1339 27),(R Z2169 u122 122),Z3158⟩,⟨⟨(R u6 Z641 6),(R Z4015 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1532,Z2353,Z3403⟩,⟨⟨Z840,(R Z4125 u114 114),Z840,Z840⟩,Z1746,Z2459,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3703,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z921 u51 51),(R Z4159 u124 124),(R Z921 u51 51),(R Z921 u51 51)⟩,Z1869,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z308 71),Z3874,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u120 Z2040 120),Z2820⟩,⟨⟨Z496,Z3959,Z496,Z496⟩,Z1431,Z2256,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u7 Z691 7),(R Z4043 u84 84),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1616 96),Z2381,Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3739,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,Z1905,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z368,Z3899,Z368,Z368⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2096 121),(R u120 Z2888 120)⟩,⟨⟨(R Z553 u44 44),Z3979,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1479 u125 125),Z2304,Z3319⟩,⟨⟨(R u71 Z729 71),Z4079,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1653 1),Z2401,Z3547⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3780,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u6 Z1071 6),(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨Z417,Z3919,Z417,Z417⟩,(R Z1293 u58 58),(R (R Z2141 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R Z604 u5 5),Z3999,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1512,Z2335,Z3372⟩,⟨⟨Z792,(R Z4111 u100 100),Z792,Z792⟩,Z1701,Z2425,Z3591⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3835,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u7 Z1978 7),Z2760⟩,⟨⟨Z457,Z3939,Z457,Z457⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2191 u44 44) u59 59),Z3178⟩,⟨⟨(R u6 Z648 6),Z4022,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1547 27),Z2359,Z3415⟩,⟨⟨Z854,Z4131,Z854,Z854⟩,(R Z1772 u51 51),Z2463,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z4166 u124 124),Z972,Z972⟩,Z1881,(R Z2511 u51 51)⟩,⟨⟨(R u71 Z312 71),Z3878,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1187 u32 32) u56 56),Z2064,(R u120 Z2834 120)⟩,⟨⟨(R Z521 u91 91),Z3963,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1451 u61 61),(R (R Z2274 u100 100) u124 124),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z700 7),Z4049,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1627 96),Z2385,Z3489⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z1041,(R u6 Z1915 6),(R u116 (R u115 Z2628 115) 116)⟩,⟨⟨(R u1 Z377 1),Z3903,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1251 121),(R u121 Z2104 121),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z575,Z3983,Z575,Z575⟩,Z1487,Z2320,Z3324⟩,⟨⟨Z739,(R Z4083 u114 114),Z739,Z739⟩,(R u1 Z1659 1),Z2411,Z3564⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3803,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1077 6),(R u70 Z1951 70),(R Z2726 u61 61)⟩,⟨⟨Z431,Z3923,Z431,Z431⟩,Z1309,Z2156,(R u121 Z3037 121)⟩,⟨⟨Z618,Z4005,Z618,Z618⟩,Z1517,Z2340,Z3378⟩,⟨⟨(R u1 Z804 1),Z4115,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1710,Z2431,Z3602⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3841,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R u71 Z1999 71),Z2771⟩,⟨⟨Z466,Z3943,Z466,Z466⟩,(R u27 Z1378 27),(R Z2196 u59 59),(R Z3182 u61 61)⟩,⟨⟨(R u70 Z661 70),Z4027,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1553 27),Z2363,Z3432⟩,⟨⟨Z863,(R Z4137 u124 124),Z863,Z863⟩,(R Z1794 u100 100),Z2470,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z977 u52 52),Z1889,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3882,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u120 (R u96 Z1204 96) 120),(R u57 Z2074 57),(R u120 (R u115 Z2839 115) 120)⟩,⟨⟨Z528,Z3969,Z528,Z528⟩,Z1457,Z2280,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z706 7),Z4054,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u96 Z1637 96) u128 128),Z2390,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R u6 Z1923 6),Z2703⟩,⟨⟨(R u1 Z386 1),Z3907,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1263 u91 91),Z2112,(R u57 Z2926 57)⟩,⟨⟨Z579,(R Z3991 u100 100),Z579,Z579⟩,Z1499,(R Z2327 u125 125),Z3331⟩,⟨⟨(R Z763 u32 32),Z4089,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u65 Z1676 65),Z2415,Z3570⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3817,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1093 70),(R u7 Z1965 7),(R Z2747 u125 125)⟩,⟨⟨Z440,Z3929,Z440,Z440⟩,(R Z1320 u122 122),Z2165,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z628 u69 69),Z4011,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1522 96),Z2345,Z3385⟩,⟨⟨(R u65 Z824 65),Z4121,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1742 u100 100) u114 114),Z2435,Z3613⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3860,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1139 71),(R u71 Z2004 71),(R u120 Z2782 120)⟩,⟨⟨(R u27 Z477 27),Z3947,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1385 27),Z2217,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z673 70),(R Z4032 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1564 96),Z2368,Z3439⟩,⟨⟨(R (R Z894 u84 84) u114 114),Z4142,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R (R Z1820 u44 44) u52 52),(R Z2482 u128 128),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z900 27),(R (R Z4150 u114 114) u124 124),(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1825 u44 44) u52 52),(R Z2487 u128 128)⟩,⟨⟨(R u71 Z301 71),Z3866,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),Z2022,(R u120 Z2794 120)⟩,⟨⟨(R u27 Z486 27),(R Z3956 u100 100),(R u27 Z486 27),(R u27 Z486 27)⟩,(R u96 Z1413 96),Z2222,Z3231⟩,⟨⟨Z682,(R Z4039 u84 84),Z682,Z682⟩,(R Z1586 u91 91),Z2377,Z3469⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3733,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),(R Z1901 u69 69),Z2560⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1226 57),(R u57 Z2083 57),(R u115 Z2845 115)⟩,⟨⟨(R Z550 u44 44),Z3976,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1476 u125 125),(R Z2301 u61 61),(R (R Z3286 u32 32) u56 56)⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1647 1),Z2396,Z3524⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,(R u6 Z1065 6),(R u70 Z1940 70),Z2712⟩,⟨⟨(R u65 Z405 65),(R Z3916 u100 100),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1286,Z2135,(R u121 Z2937 121)⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,(R u96 Z1509 96),Z2332,Z3341⟩,⟨⟨(R u96 Z781 96),(R (R Z4106 u100 100) u114 114),(R u96 Z781 96),(R u96 Z781 96)⟩,Z1696,Z2421,Z3578⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3825,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u7 Z1974 7),Z2753⟩,⟨⟨Z448,Z3936,Z448,Z448⟩,(R (R u27 Z1344 27) u59 59),Z2170,Z3172⟩,⟨⟨(R u6 Z642 6),Z4016,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1534,Z2356,Z3410⟩,⟨⟨Z845,Z4127,Z845,Z845⟩,Z1748,(R Z2460 u44 44),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z937 115),Z4160,(R u115 Z937 115),(R u115 Z937 115)⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z309 71),Z3875,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,(R u120 Z2045 120),Z2821⟩,⟨⟨Z504,Z3960,Z504,Z504⟩,Z1434,Z2262,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z694 7),(R (R Z4045 u84 84) u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1618 96),Z2382,Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3742,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,(R u6 Z1909 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3900,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1234 57),(R u121 Z2098 121),(R u120 Z2889 120)⟩,⟨⟨Z563,Z3980,Z563,Z563⟩,(R Z1480 u125 125),Z2306,Z3320⟩,⟨⟨(R u71 Z730 71),Z4080,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1655 1),Z2404,Z3548⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3782,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨Z421,Z3920,Z421,Z421⟩,(R Z1294 u58 58),(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z609,Z4000,Z609,Z609⟩,Z1513,Z2336,Z3373⟩,⟨⟨(R u1 Z795 1),(R Z4112 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1704,Z2427,Z3593⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3837,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u71 Z1988 71),Z2761⟩,⟨⟨Z459,Z3940,Z459,Z459⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2193 u44 44) u59 59),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4023,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1549,Z2360,Z3417⟩,⟨⟨Z856,Z4132,Z856,Z856⟩,(R u115 Z1784 115),Z2465,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z973 u52 52),Z4167,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1883,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨(R u71 Z313 71),Z3879,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1191 96),(R u57 Z2067 57),(R u120 Z2836 120)⟩,⟨⟨(R Z525 u91 91),Z3964,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1452 u61 61),(R (R Z2275 u100 100) u124 124),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z701 7),(R Z4051 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1634 96),Z2386,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,(R u6 Z1918 6),(R u116 (R u115 Z2629 115) 116)⟩,⟨⟨(R u1 Z379 1),Z3904,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1252 121),(R u121 Z2106 121),(R u120 Z2901 120)⟩,⟨⟨Z576,Z3984,Z576,Z576⟩,Z1488,(R Z2323 u125 125),Z3325⟩,⟨⟨Z746,Z4085,Z746,Z746⟩,(R u65 Z1670 65),Z2412,Z3566⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3805,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1086 70),Z1952,Z2733⟩,⟨⟨Z433,Z3924,Z433,Z433⟩,(R Z1317 u122 122),Z2158,(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z622,Z4006,Z622,Z622⟩,(R u96 Z1518 96),Z2341,Z3380⟩,⟨⟨(R u1 Z811 1),(R Z4116 u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1715,Z2432,Z3603⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3854,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u71 Z2000 71),(R Z2776 u56 56)⟩,⟨⟨Z468,Z3944,Z468,Z468⟩,(R u27 Z1379 27),Z2202,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z664 70),(R Z4029 u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1558 u32 32),Z2365,Z3433⟩,⟨⟨Z868,Z4138,Z868,Z868⟩,Z1800,Z2474,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1890,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3883,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1216,(R u57 Z2076 57),(R u120 Z2840 120)⟩,⟨⟨Z532,Z3970,Z532,Z532⟩,Z1460,Z2283,Z3265⟩,⟨⟨(R u71 Z714 71),Z4055,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R u96 Z1638 96) u128 128),Z2392,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R u6 Z1924 6),Z2704⟩,⟨⟨Z391,Z3908,Z391,Z391⟩,Z1269,Z2117,(R u57 Z2927 57)⟩,⟨⟨Z580,(R Z3992 u100 100),Z580,Z580⟩,Z1500,(R Z2328 u125 125),Z3333⟩,⟨⟨(R u96 Z771 96),(R Z4102 u100 100),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u65 Z1679 65),Z2416,Z3572⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3818,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨⟨Z442,Z3930,Z442,Z442⟩,(R Z1321 u122 122),(R Z2166 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z633,Z4012,Z633,Z633⟩,(R u96 Z1523 96),Z2346,Z3386⟩,⟨⟨(R u65 Z830 65),Z4122,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1743 u100 100) u114 114),Z2444,Z3620⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3861,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1142 71),Z2005,(R u120 Z2783 120)⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1389,Z2218,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u70 Z674 70),(R Z4034 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1569 96),Z2369,Z3441⟩,⟨⟨(R (R Z895 u84 84) u114 114),(R Z4144 u124 124),(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,(R Z1821 u44 44),Z2483,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457215 ok2457215)
