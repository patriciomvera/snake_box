import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2470644 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 14362001425) (lf 1351717) (lf 1351717)) (lf 11584834534455804051498) (lf 972895731106496662)) (node (node (lf 385041) (lf 3473719) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 126456320278586) (lf 101716705222821) (lf 101716705222821)) (lf 17114325175) (lf 15839297700)) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226795) (lf 98531217785703672605851654) (lf 62129856897071)) (node (node (lf 120409073901723) (lf 589829) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930775) (lf 1712209) (lf 140754200232120))) (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 100065759117336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 846779546229620890) (lf 121510733373595)) (node (node (lf 1695919) (lf 3277119) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 131955623329876) (lf 11745468587) (lf 11745468587)) (lf 17248542897) (lf 130857454854310)) (node (node (lf 118208171548823) (lf 3441009) (lf 118208171548823) (lf 118208171548823)) (lf 16174686383) (lf 12101424440460528091144) (lf 17114718439)) (node (node (lf 12684861595) (lf 17046683653) (lf 12684861595) (lf 12684861595)) (lf 100617327796375) (lf 5704933395) (lf 139104060407996))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 117659019165736) (lf 100617059377319) (lf 100617059377319)) (lf 16980091067) (lf 1135028616763703452)) (node (node (lf 82814444134824463330082835) (lf 3457353) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 136354877866086) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 16040960171)) (node (node (lf 31338296188937) (lf 3219847) (lf 31338296188937) (lf 31338296188937)) (lf 12148170899) (lf 14698504387) (lf 141303419363565)) (node (node (lf 253975) (lf 589831) (lf 253975) (lf 253975)) (lf 66524279119913) (lf 8043744303020015894674) (lf 17249067249))) (node (node (node (lf 237573) (lf 3260715) (lf 237573) (lf 237573)) (node (lf 31338833174537) (lf 138550545711156) (lf 31338833174537) (lf 31338833174537)) (lf 34638576148511) (lf 8523571231)) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 11953832472922519257092) (lf 16175177901)) (node (node (lf 7969822190145161576584) (lf 1089543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 679987)) (node (node (lf 725166411895472272) (lf 17046683655) (lf 725166411895472272) (lf 725166411895472272)) (lf 12416622745) (lf 119311307415701) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3260687) (lf 286727) (lf 286727)) (node (lf 10773096719422698307588) (lf 15435874321) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 105016045559987) (lf 119311441764505)) (node (node (lf 647175) (lf 3211577) (lf 647175) (lf 647175)) (node (lf 128105521225897) (lf 139650460008506) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309471) (lf 56631493189671)) (node (node (lf 47830433718291) (lf 3506535) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 127008023044291) (lf 69826438291503)) (node (node (lf 981886983818403986) (lf 14362001413) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307581975) (lf 5436448841) (lf 25502392428))) (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 117657945423896) (lf 30239724216359) (lf 30239724216359)) (lf 33539064504349) (lf 120960977551514)) (node (node (lf 270353) (lf 3178821) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 17248526497) (lf 16175145191)) (node (node (lf 118209782145171) (lf 3359091) (lf 118209782145171) (lf 118209782145171)) (lf 8855234388183685070992) (lf 1663051) (lf 17114718383)) (node (node (lf 14832378013) (lf 1105937) (lf 14832378013) (lf 14832378013)) (lf 855785096552530070) (lf 6107586627) (lf 141304358887615))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 136350717116456) (lf 127005338427555) (lf 127005338427555)) (lf 139100906021037) (lf 745551)) (node (node (lf 14161191059) (lf 3195211) (lf 14161191059) (lf 14161191059)) (node (lf 90673421238059478307651620) (lf 138554572243056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644359235) (lf 15973843114)) (node (node (lf 10330428900450345598984) (lf 3441021) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824099) (lf 7315529805) (lf 141303419347177)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 11511308765289750265880) (lf 1531270608053633044) (lf 17249018097))) (node (node (node (lf 630829) (lf 3211569) (lf 630829) (lf 630829)) (node (lf 10920724719606218145828) (lf 116560447045686) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216672815) (lf 663585)) (node (node (lf 86321931657363) (lf 3539287) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 14295802051) (lf 16980484301)) (node (node (lf 50031738740763) (lf 1089553) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995749) (lf 7449747535) (lf 2039929)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 136901614280857) (lf 972894631594852500) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 11342749859) (lf 16643981329) (lf 11342749859) (lf 11342749859)) (lf 103916399583387) (lf 119311374647448)) (node (node (lf 1302673) (lf 3391803) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 15435874376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 1612345298024710182)) (node (node (lf 47832446984211) (lf 3309933) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688745) (lf 1035945575395639430) (lf 16175194343)) (node (node (lf 1946378261) (lf 15435874309) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835849238) (lf 132505178595533) (lf 208915598770236))) (node (node (node (lf 565253) (lf 3522845) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 136349643374616) (lf 56628540137507) (lf 56628540137507)) (lf 68723570810925) (lf 139103053766869)) (node (node (lf 1319057) (lf 3162439) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 855787295642878112) (lf 132506789404841)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187619) (lf 120410416455883) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 11274616839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515577) (lf 14698586323) (lf 140754603065534))) (node (node (node (lf 79790579942186610048679940) (lf 3408169) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16980091061) (lf 1040471)) (node (node (lf 12013756563) (lf 3227987) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 139654889193596) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 1941613)) (node (node (lf 119307280507029) (lf 3359103) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834773) (lf 13758980293) (lf 9445818464107210014928)) (node (node (lf 855771900802187414) (lf 15435874311) (lf 855771900802187414) (lf 855771900802187414)) (lf 136901614297269) (lf 186922681532436) (lf 3195139))) (node (node (node (lf 1679505) (lf 3391797) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218129416) (lf 131953610063926) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11732696719070832476190) (lf 1594330349826490402)) (node (node (lf 117108525670547) (lf 3318163) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 47833655337027) (lf 16175177901)) (node (node (lf 87421711769747) (lf 11274616837) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 909391) (lf 25233924152)) (node (node (lf 87650737709102135901454371) (lf 12214255633) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136901614182553) (lf 5839151175) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 17046683665) (lf 99517413531813) (lf 99517413531813)) (lf 102816351084699) (lf 6107586587)) (node (node (lf 1433735) (lf 3277117) (lf 1433735) (lf 1433735)) (node (lf 25841543503907) (lf 17046683720) (lf 25841543503907) (lf 25841543503907)) (lf 12819341489) (lf 131407277777063)) (node (node (lf 84023517546408279781031942) (lf 3309935) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11216124826914660876304) (lf 44535120453641) (lf 140203907735783)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 105015777091751) (lf 1728595) (lf 140754468831452))) (node (node (node (lf 1613957) (lf 3359011) (lf 1613957) (lf 1613957)) (node (lf 88859811120682653817520134) (lf 100066832859176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 11658900734477227950108) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 136354072559706) (lf 4094009387) (lf 4094009387)) (lf 1153025970560958624) (lf 16712016041)) (node (node (lf 31337759301653) (lf 3449251) (lf 31337759301653) (lf 31337759301653)) (lf 3691405331) (lf 14698520779) (lf 1657386792662171696)) (node (node (lf 2080595991) (lf 12214255623) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 14430134467) (lf 141304359002353))) (node (node (node (lf 756683911430455428) (lf 3522857) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 139100905971869) (lf 6107619407)) (node (node (lf 29138736029715) (lf 3473749) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 1613893) (lf 1639378441399271468)) (node (node (lf 6789122479188201341064) (lf 3473791) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93089501971846011145191444) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 10625473221738958618640) (lf 16643981319) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101717107875993) (lf 121510330785941) (lf 3260675))) (node (node (node (lf 1679517) (lf 3522869) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 12482838586) (lf 101716705222823) (lf 101716705222823)) (lf 12819325087) (lf 15906414757)) (node (node (lf 117110136316053) (lf 3473761) (lf 117110136316053) (lf 117110136316053)) (lf 11879702695) (lf 56630687899719) (lf 16980484269)) (node (node (lf 120407060603027) (lf 12214255621) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 13893198023) (lf 141303956054201)) (node (node (lf 11476983971) (lf 589841) (lf 11476983971) (lf 11476983971)) (lf 34638710399003) (lf 119311441748119) (lf 3195149))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 14362484822) (lf 29139809902627) (lf 29139809902627)) (lf 11584834534455804051482) (lf 118761685827734)) (node (node (lf 647185) (lf 3506487) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 131953878499386) (lf 128104984289445) (lf 128104984289445)) (lf 17114325167) (lf 129757942939812)) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 98531217821735768159698950) (lf 69826572574799)) (node (node (lf 120409073868947) (lf 1089608) (lf 120409073868947) (lf 120409073868947)) (lf 31339772698647) (lf 5436465225) (lf 136904768684216))) (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 855786745484361882) (lf 120410684874907)) (node (node (lf 927837191354318982) (lf 3309887) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 136353669906516) (lf 102815948431523) (lf 102815948431523)) (lf 17248542881) (lf 1071984270166769830)) (node (node (lf 118209782161559) (lf 3457393) (lf 118209782161559) (lf 118209782161559)) (lf 11879686313) (lf 1477220814650114056) (lf 16040911055)) (node (node (lf 14832345243) (lf 17046741118) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 6107619411) (lf 2089087))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (lf 103916399665325) (lf 1135028616763637916)) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 138553901154406) (lf 4094009381) (lf 4094009381)) (lf 5570601027) (lf 15906463915)) (node (node (lf 10330320810210796666888) (lf 3375485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550856883) (lf 981897982156300482) (lf 141303419363561)) (node (node (lf 516127) (lf 1105992) (lf 516127) (lf 516127)) (lf 66524279119897) (lf 1744981) (lf 141304224751857))) (node (node (node (lf 368645) (lf 3309867) (lf 368645) (lf 368645)) (node (lf 26940786647049) (lf 139650057355316) (lf 26940786647049) (lf 26940786647049)) (lf 69823216705591) (lf 8523538511)) (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 11953868503918561476612) (lf 2072813)) (node (node (lf 7969822190145161560200) (lf 1106053) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608667668) (lf 1695823) (lf 203416228479026)) (node (node (lf 1335331) (lf 17046757502) (lf 1335331) (lf 1335331)) (lf 16711622837) (lf 121510330671253) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 10773132750418740527108) (lf 15436226662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 105016045559979) (lf 136903762043033)) (node (node (lf 385055) (lf 3227961) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 14227767368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 61029808136231)) (node (node (lf 30238650343447) (lf 3539303) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 127008023109831) (lf 13503521126143398363182)) (node (node (lf 981886983952621714) (lf 14362386518) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437260579666835947558) (lf 62127843418185) (lf 208915598770236))) (node (node (node (lf 73733) (lf 3244315) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860085) (lf 990912328639266970)) (node (node (lf 401425) (lf 3195205) (lf 401425) (lf 401425)) (node (lf 11745452195) (lf 126458199326806) (lf 11745452195) (lf 11745452195)) (lf 17248493745) (lf 16712016103)) (node (node (lf 118209782210711) (lf 3391859) (lf 118209782210711) (lf 118209782210711)) (lf 1466419) (lf 1486230763086635074) (lf 140203773452495)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 828762948696850582) (lf 6107586579) (lf 17181958382))) (node (node (node (lf 1630343) (lf 3260711) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 138549740404776) (lf 127005875298467) (lf 127005875298467)) (lf 139100906021021) (lf 1040475)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 139654083887216) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 130857723052202)) (node (node (lf 10330428900450345582600) (lf 3473789) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550824083) (lf 7315497029) (lf 132507057856689)) (node (node (lf 10671579287) (lf 14362402902) (lf 10671579287) (lf 10671579287)) (lf 12416639157) (lf 186922681647124) (lf 1157564759124410608))) (node (node (node (lf 9887797121271134814212) (lf 3260721) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 117659958689846) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823216672799) (lf 23622975520)) (node (node (lf 99516071190675) (lf 3359067) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 14295867589) (lf 16980484269)) (node (node (lf 50031738707987) (lf 1187973) (lf 50031738707987) (lf 50031738707987)) (lf 99517816152213) (lf 647243) (lf 3080313)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 12416524441) (lf 990909030104334484) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195157) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 16644186232) (lf 99517413499043) (lf 99517413499043)) (lf 105015911276715) (lf 136354006220952)) (node (node (lf 1433745) (lf 3440955) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 16107044936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 1612349146650951718)) (node (node (lf 47832447049751) (lf 3342701) (lf 47832447049751) (lf 47832447049751)) (lf 62125695672361) (lf 1035945575865442438) (lf 17114734831)) (node (node (lf 4093878299) (lf 15436128358) (lf 4093878299) (lf 4093878299)) (lf 11437260579116744491030) (lf 114912791199888) (lf 141304224653533))) (node (node (node (lf 1122437) (lf 3178785) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 138548666662936) (lf 56628540203047) (lf 56628540203047)) (lf 68723570810909) (lf 121510733455517)) (node (node (lf 1450129) (lf 3211591) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 1153025970829459632) (lf 136904835915945)) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 13893214411) (lf 62129856946257)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 14295916739) (lf 140754603065534))) (node (node (node (lf 79791760533807327459983364) (lf 3424553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 12080185396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16980091053) (lf 712735)) (node (node (lf 14161240211) (lf 3375445) (lf 14161240211) (lf 14161240211)) (lf 11879686309) (lf 14161600707) (lf 68727060930637)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (lf 33538930286613) (lf 14832738507) (lf 9445818464107210014896)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 12416639145) (lf 121510599237843) (lf 3219847))) (node (node (node (lf 1286277) (lf 3424565) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 136351656640566) (lf 97318121824421) (lf 97318121824421)) (lf 11732696719070564040734) (lf 15906709701)) (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 56629748359235) (lf 139104396091597)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571364) (lf 14027448523) (lf 25233924152)) (node (node (lf 11208532131) (lf 12215001142) (lf 11208532131) (lf 11208532131)) (lf 9150418326558640242840) (lf 47834326425623) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 11611218085) (lf 17046839422) (lf 11611218085) (lf 11611218085)) (lf 855787295844221098) (lf 1558295504352788506)) (node (node (lf 1695879) (lf 3309885) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 117661971955796) (lf 32438613270563) (lf 32438613270563)) (lf 17248542909) (lf 128108608413863)) (node (node (lf 100615582834835) (lf 3342703) (lf 100615582834835) (lf 100615582834835)) (lf 11879702701) (lf 44535120437257) (lf 132507192058063)) (node (node (lf 10478020867438799962132) (lf 16644087928) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 101717107859607) (lf 5839167571) (lf 140754468831420))) (node (node (node (lf 1105927) (lf 3391779) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 102265856147496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12685107381) (lf 139103053717661)) (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 138553095848026) (lf 7315234859) (lf 7315234859)) (lf 1153024871049330848) (lf 136905372803241)) (node (node (lf 18143619768329) (lf 3473785) (lf 18143619768329) (lf 18143619768329)) (lf 12282405043) (lf 120410416439491) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 12214919222) (lf 4228112411) (lf 4228112411)) (lf 66524279136297) (lf 14430134419) (lf 17249067261))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 126455917625396) (lf 22542605918217) (lf 22542605918217)) (lf 9298010295745849426076) (lf 8523571287)) (node (node (lf 46730922074131) (lf 3490133) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 46734143692867) (lf 1974509)) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782372) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 10805829789) (lf 16644104312) (lf 10805829789) (lf 10805829789)) (lf 136901614297257) (lf 117112149942421) (lf 3285391))) (node (node (node (lf 1679533) (lf 3359031) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 116560715481146) (lf 97318121824393) (lf 97318121824393)) (lf 17114325179) (lf 15839592644)) (node (node (lf 117110136348821) (lf 3490145) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 56630687883331) (lf 1957999)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 16040714443) (lf 136904835801273)) (node (node (lf 12013854883) (lf 1187912) (lf 12013854883) (lf 12013854883)) (lf 33539064487963) (lf 119311441649815) (lf 3244301))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 14630469649) (lf 29140078338083) (lf 29140078338083)) (lf 11584825526706189451290) (lf 118211594469526)) (node (node (lf 253959) (lf 3522871) (lf 253959) (lf 253959)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 17114325151) (lf 1892455)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 118211393151171) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 14227767301) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680279) (lf 62127843434569) (lf 1153058409375531192))) (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 10201137176) (lf 30239321546787) (lf 30239321546787)) (lf 1548349) (lf 120960977617098)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 138552693194836) (lf 11611234467) (lf 11611234467)) (lf 17248526521) (lf 127558852591782)) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (lf 16174686381) (lf 1477224663142154248) (lf 16040911023)) (node (node (lf 10805813397) (lf 139271) (lf 10805813397) (lf 10805813397)) (lf 7010591510958326464662) (lf 5839151171) (lf 8523735103))) (node (node (node (lf 1122439) (lf 3309861) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 126455112319016) (lf 127005875314855) (lf 127005875314855)) (lf 103916399665309) (lf 1135028616360984732)) (node (node (lf 10403094675) (lf 3539273) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 139653412798566) (lf 7315234853) (lf 7315234853)) (lf 6644342851) (lf 16040681643)) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12282388643) (lf 1679437) (lf 132507192074417)) (node (node (lf 10805829787) (lf 14227767303) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 46734814781461) (lf 17249050873))) (node (node (node (lf 368669) (lf 3457325) (lf 368669) (lf 368669)) (node (lf 31338833158153) (lf 102266795671606) (lf 31338833158153) (lf 31338833158153)) (lf 69823216705583) (lf 8523538463)) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 117111747289283) (lf 1941709)) (node (node (lf 1269787) (lf 139269) (lf 1269787) (lf 1269787)) (lf 103916265447603) (lf 5436465223) (lf 1728691)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 101716973658265) (lf 990910679573217476) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 16107044881) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648939) (lf 136903762026649)) (node (node (lf 647215) (lf 3277113) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 14362001480) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 1612349146651181126)) (node (node (lf 47830836387863) (lf 3178861) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 963883583311200390) (lf 13503584177088541343790)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 11437260579666835947542) (lf 7583965261) (lf 25502392380))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 126454038577176) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860077) (lf 120410617757850)) (node (node (lf 663569) (lf 3227973) (lf 663569) (lf 663569)) (node (lf 12550791339) (lf 131955757547606) (lf 12550791339) (lf 12550791339)) (lf 17248493729) (lf 15638257833)) (node (node (lf 6715326495144419672198) (lf 3424627) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691421747) (lf 1486237360290619458) (lf 140203773452463)) (node (node (lf 14832345237) (lf 10200743943) (lf 14832345237) (lf 14832345237)) (lf 855785096552431766) (lf 102157552558725185994768402) (lf 140754603065534))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 12685058221) (lf 745503)) (node (node (lf 12013723795) (lf 3457357) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 15839346858)) (node (node (lf 88520954929301) (lf 3506557) (lf 88520954929301) (lf 88520954929301)) (lf 6863008549520194945170) (lf 12249124497688531386436) (lf 141303419347121)) (node (node (lf 12819095707) (lf 14630469639) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 1531270608053633044) (lf 3162371))) (node (node (node (lf 1286289) (lf 3309873) (lf 1286289) (lf 1286289)) (node (lf 10920724715757726105608) (lf 119858981978166) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11732412989545260630046) (lf 6913024067)) (node (node (lf 117108257235091) (lf 3391835) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 954875284410613892) (lf 16980517101)) (node (node (lf 10404224882845128286226) (lf 10200743941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447589) (lf 647239) (lf 25233924152)) (node (node (lf 6644097059) (lf 12080021521) (lf 6644097059) (lf 6644097059)) (lf 16711622825) (lf 990910679573102740) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 16912449553) (lf 11611185315) (lf 11611185315)) (lf 105015911276699) (lf 136354006204568)) (node (node (lf 1695889) (lf 3522875) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 16643981384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371806279240076607646) (lf 13208364209366475784230)) (node (node (lf 84022336846697872777953286) (lf 3244399) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215841098488869093392) (lf 44535120453701) (lf 16175194319)) (node (node (lf 2214830101) (lf 16107044869) (lf 2214830101) (lf 2214830101)) (lf 105015777091763) (lf 131955422773392) (lf 141304224522429))) (node (node (node (lf 1220741) (lf 3244321) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 139648178307096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11658617006051033448476) (lf 139103053766861)) (node (node (lf 1712273) (lf 3227975) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 126458467762266) (lf 3288703019) (lf 3288703019)) (lf 1153025970829459616) (lf 16712081641)) (node (node (lf 18143619768341) (lf 3408249) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 120410282221763) (lf 62129856716849)) (node (node (lf 2214846487) (lf 12080021511) (lf 2214846487) (lf 2214846487)) (lf 31339772813337) (lf 14295916691) (lf 17114710206))) (node (node (node (lf 79791760605864921497911300) (lf 3457321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 116560312827956) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 16980091037) (lf 1040463)) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685025453) (lf 14161633475) (lf 68727060930605)) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 15906480331) (lf 8892402629997261095088)) (node (node (lf 2214846493) (lf 16107044871) (lf 2214846493) (lf 2214846493)) (lf 12416639129) (lf 119311307530437) (lf 3227907))) (node (node (node (lf 1679493) (lf 3473717) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 138550679928886) (lf 92919941079177) (lf 92919941079177)) (lf 12819325111) (lf 15906709669)) (node (node (lf 99516339658901) (lf 3408225) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 47834058006599) (lf 139104396091565)) (node (node (lf 120407194837147) (lf 12080021509) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571348) (lf 14027448519) (lf 141303956185305)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 1531963) (lf 5839052823) (lf 3293449)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 12148088997) (lf 92369177608216) (lf 12148088997) (lf 12148088997)) (lf 855787295844221082) (lf 121510733439179)) (node (node (lf 1433759) (lf 3211583) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 119860995244116) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12819308721) (lf 131407143297191)) (node (node (lf 118207768879251) (lf 3375473) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 1477224663142154308) (lf 132507192058031)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 105015642841255) (lf 6107603027) (lf 140754468700348))) (node (node (node (lf 73735) (lf 3424547) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 11274879016) (lf 100616656707747) (lf 100616656707747)) (lf 12685107373) (lf 1135028616763703500)) (node (node (lf 1812127763) (lf 3408201) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 139652607492186) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 1117024664621465768)) (node (node (lf 31338296188951) (lf 3506553) (lf 31338296188951) (lf 31338296188951)) (lf 12550840499) (lf 13893198019) (lf 1657386792661942320)) (node (node (lf 253979) (lf 12482723847) (lf 253979) (lf 253979)) (lf 66524279136281) (lf 14698569923) (lf 141304358969585))) (node (node (node (lf 368657) (lf 3195179) (lf 368657) (lf 368657)) (node (lf 31339370061863) (lf 131953475846196) (lf 31339370061863) (lf 31339370061863)) (lf 1564735) (lf 6107619359)) (node (node (lf 46732801122323) (lf 3539285) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 46734412128323) (lf 16980517101)) (node (node (lf 7969822190145161576596) (lf 57349) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782356) (lf 15906480325) (lf 811091)) (node (node (lf 10805829785) (lf 16912449543) (lf 10805829785) (lf 10805829785)) (lf 136901614297241) (lf 121510599237829) (lf 3293443))) (node (node (node (lf 918828892453732484) (lf 3408183) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 117660227125306) (lf 128104984289447) (lf 128104984289447)) (lf 12819292335) (lf 15839592612)) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040468655) (lf 56630687948871) (lf 69826572574823)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 16040714439) (lf 140754200363224)) (node (node (lf 12013887651) (lf 14227767313) (lf 12013887651) (lf 12013887651)) (lf 34638576115739) (lf 118761685926086) (lf 3260685))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 11584834533905444192282) (lf 136903762043093)) (node (node (lf 385031) (lf 3178809) (lf 385031) (lf 385031)) (node (lf 128104447385737) (lf 138550948364346) (lf 128104447385737) (lf 128104447385737)) (lf 105015911309487) (lf 61029808365639)) (node (node (lf 30238247673875) (lf 3457383) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 127007486173379) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 14228168788) (lf 981871590655615122) (lf 981871590655615122)) (lf 30239992635415) (lf 7583965263) (lf 2072701))) (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 116558433779736) (lf 56627600613411) (lf 56627600613411)) (lf 33539064504365) (lf 120960977617050)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 12550774955) (lf 139652204838996) (lf 12550774955) (lf 12550774955)) (lf 17248526513) (lf 130857387475110)) (node (node (lf 118208171532435) (lf 3506545) (lf 118208171532435) (lf 118208171532435)) (lf 16174686377) (lf 1477224663142137864) (lf 17114718415)) (node (node (lf 12684894365) (lf 1187847) (lf 12684894365) (lf 12684894365)) (lf 855785096552530086) (lf 5839151123) (lf 210015244632126))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 745559)) (node (node (lf 12013707411) (lf 3162443) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 136355548954736) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 15973843146)) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12282388627) (lf 5436448837) (lf 141303419363537)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 11511025036863824265240) (lf 186922681647172) (lf 17249050865))) (node (node (node (lf 630813) (lf 3178801) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 12214403126) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705567) (lf 12913288354633530064926)) (node (node (lf 83418980732527781374738436) (lf 3490135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 13758931139) (lf 1941677)) (node (node (lf 50031738724379) (lf 1187845) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 663631) (lf 1720498)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 136901614280873) (lf 990910679573217428) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3358995) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 16107315312) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648923) (lf 136354006221012)) (node (node (lf 9961593105864873607174) (lf 3359035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 14630469704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 1612349146651181094)) (node (node (lf 47832447000599) (lf 3195245) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688749) (lf 1035941177349128326) (lf 13503584176538181550126)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 11437233557518980268054) (lf 7583965257) (lf 208915598770236))) (node (node (node (lf 303109) (lf 3440925) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 131951596797976) (lf 56628003266595) (lf 56628003266595)) (lf 68723570860061) (lf 121510733455565)) (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (node (lf 12550758563) (lf 136353804124246) (lf 12550758563) (lf 12550758563)) (lf 17248428193) (lf 136905372803303)) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959857203) (lf 113813212455107) (lf 9372026984762097385646)) (node (node (lf 14832607389) (lf 10201653272) (lf 14832607389) (lf 14832607389)) (lf 855784546461073558) (lf 14430150867) (lf 17181958334))) (node (node (node (lf 40134926082057) (lf 3375401) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 100067638165556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12685058205) (lf 712783)) (node (node (lf 14161207443) (lf 3195219) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 139654620758136) (lf 12684992683) (lf 12684992683)) (lf 14161584323) (lf 15973564586)) (node (node (lf 101715094462613) (lf 3539325) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 14027432139) (lf 141303419314353)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 101717107974297) (lf 1531270608053633044) (lf 3187075))) (node (node (node (lf 1417361) (lf 3375413) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218145800) (lf 126456051843126) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11732696719070832541726) (lf 6913024035)) (node (node (lf 99516339626131) (lf 3162463) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 1630279) (lf 16175177933)) (node (node (lf 10404368998033204142098) (lf 10201636888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 7449731143) (lf 25233924152)) (node (node (lf 6644129827) (lf 12080783412) (lf 6644129827) (lf 6644129827)) (lf 16711622809) (lf 1761367) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 16912621692) (lf 12148056227) (lf 12148056227)) (lf 105015911211163) (lf 1794139)) (node (node (lf 1302663) (lf 3178813) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 16912449608) (lf 1400875) (lf 1400875)) (lf 12819341497) (lf 131407277777095)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11216124826914795126800) (lf 40136939708425) (lf 16175194287)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 101717107957911) (lf 131955422757008) (lf 139104127525053))) (node (node (node (lf 1351813) (lf 3277089) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11658900734477227950124) (lf 139103053766813)) (node (node (lf 1204243) (lf 3260743) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 131956025983066) (lf 3020251173) (lf 3020251173)) (lf 1153025970829394080) (lf 16175145129)) (node (node (lf 13745439023113) (lf 3424633) (lf 13745439023113) (lf 13745439023113)) (lf 3691405347) (lf 13758980291) (lf 1657386792662171728)) (node (node (lf 270367) (lf 12080701492) (lf 270367) (lf 270367)) (lf 66524279136309) (lf 14698602707) (lf 141304359002361))) (node (node (node (lf 684626317392527492) (lf 3506473) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 117659824472116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139100905971885) (lf 1040415)) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 945866985711370435) (lf 1639371844329504812)) (node (node (lf 119307817394325) (lf 3441023) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 2214830105) (lf 16107233392) (lf 2214830105) (lf 2214830105)) (lf 16711622839) (lf 121510330785989) (lf 3252619))) (node (node (node (lf 1417373) (lf 3506485) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 139650191573046) (lf 128104447402149) (lf 128104447402149)) (lf 12819325103) (lf 15637979301)) (node (node (lf 117108525703317) (lf 3440993) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 56630151028807) (lf 16980484301)) (node (node (lf 102814874558611) (lf 12080685108) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 16040730831) (lf 141303956185273)) (node (node (lf 12013838499) (lf 12483436602) (lf 12013838499) (lf 12013838499)) (lf 34638710399019) (lf 1540278906820018198) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 98966247473176) (lf 12148121765) (lf 12148121765)) (lf 855787295844155546) (lf 121510733439131)) (node (node (lf 1695903) (lf 3244351) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (lf 17248542905) (lf 130857454854342)) (node (node (lf 100615985504407) (lf 3408241) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 12101424440460528091144) (lf 140203907735759)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 105015642841239) (lf 5704933443) (lf 1153060608667254972))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 116559507521576) (lf 127004935774371) (lf 127004935774371)) (lf 12685107357) (lf 995415378645057692)) (node (node (lf 5570224147) (lf 3424585) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 131956831289446) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 16040960203)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 14698537163) (lf 1657386792527724592)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 31339638497305) (lf 14698569875) (lf 17249067257))) (node (node (node (lf 630801) (lf 3244331) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 136351522422836) (lf 26940786663433) (lf 26940786663433)) (lf 34638576148527) (lf 8523571279)) (node (node (lf 29139004497941) (lf 3359063) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 46734412161093) (lf 16175177933)) (node (node (lf 7969822186296669536392) (lf 1105925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363446580124630417428) (lf 15906611405) (lf 811059)) (node (node (lf 10805813401) (lf 16912539772) (lf 10805813401) (lf 10805813401)) (lf 12416622761) (lf 121510599237781) (lf 3326211))) (node (node (node (lf 253969) (lf 3424567) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 12819292319) (lf 15570862244)) (node (node (lf 7822122132367603810436) (lf 3195235) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 98530627489893313900199942) (lf 62129856897103)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930791) (lf 1071971074416656582) (lf 140754200363192)) (node (node (lf 801734203301724323) (lf 14228267092) (lf 801734203301724323) (lf 801734203301724323)) (lf 34638576050203) (lf 118761685926038) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p2470644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2edc5e848798fd621e25ebcbc9176e25d25eac3ed064e0a4a5e9cbcf11a92f465e38974979f1f8c5e6c9350edd2f2e229807c97532eb43b74619931200144b88223027a06e40828061000225745d48979023220543e9882902da05bc5db8975065e2f244cc8b9910ee1fa446d8618979300bc0168bc78ee224d44a3887106bd2ede19d83cd07552ea64c4800512e2088c09e8165020a0e1c1c48ba913321ae45db4bc58fd2236a5e1c7c50f012f061af8bbf91b62ee647e8876976f074c099896712be00a41f68bb71322015c149831d17712ef645e8bbb928e23525dcc96712be1dfc35284a10a1607440514bb7806200ac3bf87bf0f9226044d089950b1e1bf429387a7175622ea5dac3e70f052ea60998ba897670f7c10e828c97631bf43b98baf8f4e2eb64998bab92a625425d4c9710446259c4af802f005a00a45d48771126a1f8c438835f12ea0f7c10e805705212ea64b8803100561dc449d87e711822604293858f0d6e26525d3c58f0a4d2e963468ba396a624ca5d0c937127224825cfc86102dd2e764608b9b924a24ea5c4c347068a009a5b2c93110912d861eb877e916f1c44350484b972e1dfa002cb61044604f40dc810500c22594017802b00022574002810f12f2212c4cc8b6504e2213c42887ed0fc625444388b8912fa05b41a188b710520ebc2b187d308ba122c40289a1011e0bcc3d34b8996be2e644ba4b7b865e0d7a5b2c22312f22e241728b5f12ea01844b2800112ba2d9404788050fa620a40b6832f16ea2dec2008b6d8fda223a5b2c56316c922de1a188b7075d2d964b3895f07ae0eb423f847d0145212e09e802f0056212c5b248b792ce257c24484870145212e1728005037201844b2800112ba193c04788050fa620a4323816e8fb71fb4499877086b31eec3cc400596c2088c09e81b9020a0184017802b000225741ac89790232205440b88190fa61f5c3ed8829100e212c45b816d000a26645af8975173221c43f1885116da09c25ccc32f172700bc016835e97170f5c3c04b6d84462d7c4ba832f12ca2574172808f16ea2dec3f68b6d171311741eb83ac96eb0c340e98425085626741eb87c509752db618681d3111e2544200842507ae2e4c25d400592ca2574002822b16da023a5b2c271116b2e2442a4005806200bc01580050006257411d808d05ca260428182710a462e3442b435996c204f40dc8105070e0e24116822916ea2e2c4cc8981131201844b2803100560014000895d06b2023c40288070fa61f5c41488b516ca05ba1acc30d03a600bc0168b5b117622f43f687e3111e25444388b9908020d644be8975172610ec1f184ba97330c340e9802f005a10945c984bb172f0f8c1af8974972b1aac3be4b938f7e1f244d0899517231c0c3d34b8b837204f4114822d13022e2c5c7c965006200ac002895d011e201c3eb88b50ee6140c49e8523171b1fa44614b8b827a2d6c4608b898fce24ec3b84b878dc61e6a5c2c48113412e0e27e85710d192e061f18b7f8f921dfa5bac965006200bc015800512ba09c442b87e9118626045ad852316df023c281880716cf24c445a4b6183720bac031806112ca000c000895d16c205bc5b38b75131219640478b6f10092df64c084f90a452dee017802d10de24cc1ac897516be2de63b8899896ef0f2c5b14b7585d6018c001800112ba17bc08c881516df1f4c42e829c96cf01840dc800105d62d840b7813d020a2594018802b000a2574087822d16ce26645b7808f100e1f5c45a87730a0624ec3f388c116e7148c4c04b718b3a17325b7c13d16db1dcc49d87e711822d6c4c04b6b805e00b41ac8b698ee22cee59d887096cf26244b28031005600144ae89810c92023c40387d7116a2d962818523117a1f8c46a8619806200b430c85c9969617244c24b5b806200ac5ad4b6388a212ea5b0c2eb00c6000c430c82d0fb6218414e4b5f86760f441d54b5d88a21e6a5adc5230aca149a5acc91710c12d5e197842b06b52d564378b5392a624025a8c6d30daa01aa5a7c4eb0bc20de42278b4d889a01f259fc553167d2d2e2d786070bfd2d2633f867d0aba1bc403e4b478cfe19f42ae84ec8f7b15f43de4b45855e1b3a5a1c23f0d661a925a0c7110d9d1ef618480a28a631ef43d5429f82f6060c0c0829f004e0a8c154807d0a62028a14fc17b030214d429d807d053e028a59fc5550f312cf63b2840f0c4d2cee4a389349673044c0888aee966f220459ac925120d2c5e58b862c9667035c2e54b3186b62cbe1008680965b123c3da4b2b81ae0d7a594c1830c4d2c9e23c841c964b11ec20e4b23821e0e32590c22d07152c7e2af86c6963b03742e54b1b8fda234a58cc6810cf61ae41104b178b7e16f40134b158c6a01f2589c44b15ed2c461a4834b004d2c3e36486cf05ba155403e4b0d88f6106a585c7290e4e028a584c805160f01ac582c7d30ff12c0e3e68012960315043664aff81ca2bf6009806b0f9a24fc3fb4afb92662be64a9887a95ef1bac374807c95eb14fc3124af3867a10ec20e4af188c61e9a577c23104662bb6009808f0fa225044024aeb8fa62ba6402808e95cf1e24572c7e512912b8e26686c695c316e42dd802695bf08fc3524add8246180256dc2450d492b6610b834106d6009c27485e895af083c1bb4ad581f217a2569c035018a067c0c2809100f9) (q (ReplayFast.packedGroup 6 0xbc016802b0296207441087e30fce21c442a88c1109609b44c08c4792e2149c35d8c46987b0f8c3c045c9805a00ac2e48c0f988226625bcc94710e117260308965000225743df8c0e8707000c016802b187a17241c183870296207441088230fc61f9c3f48871118224f45bc89811872212e017802d109530e6018802b1872149c623c58f13292e5e017802d172e1e022e4cc3d000604142e483b107720ef44b88999188b1ae43bf4c438dea01f261ec003037200b40158c3d0706052c40d88230fda1fa44a8893d188626843df8b78988701844b2800112ba1e9c32a864b05e62f2261ec003020a00b40158c3d13421efc4cc83bd18831dbc0a5893d187f23f44114c3d806200b42e483bd13321f143e4899d132a2d2c4c285d111a6235446b87ed0fc61f944a888f512921e9c33587330f111726018802d0056052c40d881d10461fb43f187e910f6235449e85c898771f9449b4827927e209a61cc6af0d7626441168970986f15c43d345c987161dbc3b085c913312f26047816f100a0ff64a088288007041409e800307fa043c5e44c35868630d25e4c97903a62f24618c481185d30b6018802f005609b44c089710a4613e46088990984f14bc26b4bc992f200bc0168bc913320f5c5ef83a9075a25d41958343068a25f4613899d08560d7c615c8730fca25243c64c2792ce257c3e284b509721dfc22982f904fa0ca43578250979325e4017802d00561dbc49a893b0fc61f9c438885517922f844ba8363084a12d425b83d3061a309a5e4c97917920594615897d06860ea4252841c985730b44ce4bc982ca30c4615897517920cac197897d186b110420e4c338e261eb2618c7bb185f19444d04c2d805e2f844ba8b6916ad30ae22883cb096930a619384b8984f099c4b84c25888e1072611c34307513066018802d18313086291897109f209144c84c1f8e4e1eaa60ec93b166a1a3a60dc4eb00f930662cd85cc97bf0cec1e883a896e31f9c42a4b6b8a7e18b2423c4e50bc90ff65b5845d131204f40dc810500c200c4017802d005600044ae83fd17be25e408c83d717c220541d489750fa60cac3b2835f105221c443b816f0fc61fa445e88db16e2261430388470c012f7e22e81b902ca04145ef4c1784da25c2609c7bf18231acc1f6877e97bf01844b2800112ba2f7c607c9a108c611a40b688290fa6300e4028655011d2f7e0e98c0e97a320a44a0881487fb2dac22e8003027a06e40828061005e00b4000895d13322f444bc811917c220544ba87d3105205b41fe8bc697a326641c28bdf133200bc0168bd1133211740e98165182211740b28c1307be300a60ac6390f3130464d084631821304e1fc8c1195e625f2607c96712be074458587b4980f0f7c0e98c03980e12d42288c02981b2fe43b84c0b926a30264a38944980f1eec601c76f133a2fe649a8bd78fc625143c64b6b93122f5c4cc8003027a06e40828061000225745b58979023220543e9882917f205ba5fdc6070f052fb65f68bfa97f32fe4601899117e630161eb87bf09020ea41d68765049a0012601c68517f62fca600c3d712be00a419d8b5f17c20c14128802103e60dcc1bb844f093603fc5ffc6070f012ff643887e310a209b25fdc1d312be0f5c3df848107520eb425c834505f209425fccbed17e7192c4d04b71806200b45b84bed87b6074c3df8481075a12e413e877e97d3181c3be4b6b97d225d45b5897117da26445f9838b0ec20f8c018802f005a00ac13688510fc623542e6898517ef181c5fac6ab0f052fce017802b109f21ec3f6884f04d92fc63df8bef87c61dfa5f6c031005e00b4015826d109e21443f687e310f6240446a838b0ebe1d8434885cd09de26143038beb8b5e18025f4c02f005a0cb41af8be787162be44374bdb8f7e1dfa5b5c3ed17b60cac196833512ea2dac4be4be588f62bca5edc031005a0e2c5ed887b0c0e1fb44c28be391a617425edc02f005a0e2c43d87ed10de0d7c4ba8bd98d722ed25ebc003027a06e40828061000225745eb89790232205440b87d30fae20a4403816d17b626445ec8bde97c30cec1e583a897b309145db8975065e00bc016824517b12f6e5ef8be106560cbc4ba83cd075212045ed89a097c30f4c5ed89a109020ea419d8bc912e92f5e5eb8bdf92e22f76017802b116b22d41364b9b973621525edc96512ba1dbc49987ed12a21e9c2b88bda97af1f6c195832d066a25d45b9c97d07be2dae21d821d06e51f6e1c587b38fb621ea30cc327097500164b3895f0c0a142c34e80a3090a1eca001c13d037204140028619021e000a1d2cb6906b508e638987aa800725e42f789710446074c099823913320f6c5af83ab075a25d4195834308ba25f41d2800290931504316484789de2dca1d2c96700521094215899d0f8a1e043cd879d0976157c191807d0c761842001c06112ca00bc0168003000225741b1886f0fda223c20082eb046a211c42487d30fae20a4403816f0cb2023a11cc23912f225c41118061000600044ae845d05e208d442387d3105205b41fe83f916d625d419d83cd074908e64bc897104460184001800112ba2f5c5ee8239108e1f4c5db882912ea0cbc0b64bdd97ae1dc449987ed12a224043af8b83065601844b2800112ba2edc1d78975065e25f40b6848b105226843e987a7100a2f6e384808e97b3) (ReplayFast.packedGroup 6 0x30b61918294985308f41d54c238b9a23543f18c21926a1daa60bcc3b0ed5303e49288c08fcf148c46087e712761daa603c71b0d3d3016368867a98030cf43b34bed84461a9a5eecbbb12692f3e16c807c978f0fbc3c04bb787d21e025c7c48107512e163c488e39756250a42ac60b0f0514c638985308fc324e4471400392a6237a000c10500062664000810f12f221541e283c312e225d45f08b85176e2f84122845d0fc12dce047846d1143202448b88a096b7088c3494965843a1adc33e48558002043c4bc80031332041432889a10ede12045f08975005e00b4015893512761f8c3f3887110aa0d7c19583a9075e0f4c1118c1691df1b743cc488f89f21a32000c10500062664000888f12f20f0c5e7802f005a21c45cc835f12fa0cac3eb847507a60ebc4b8822317b9223e001899907862036017802d000b0cb45e34001800626640008979020a25d45f0848113420cec1e583ab08ba00141e28971048a1f864c8876b12661fb44a887a70dfa265410e86b707f71b6c33e4005800626640008979020a25d44c48be109020fec4d04001820a000c4cc89750216203400087e1000a268230cc3df18510016015802d077a312c0a581d302661dbc499893512761fb43f187e7111e2354460884b130a00144b2861912e211741ef84b5084a301a002c9890b5e23040e9896712be00a44c88b7b132a2604477805712e20f7c19386b109720a4c241800491df23045ad8bdd04522e3a30cc1d3077a25945b98b7b12e2265430c84250876100c4be461987be18623f0c02b005a000c4cc83bd0fc22622411c93f11dd2036406898887f71dbc016802b127624f43f387e91182208c1fd814a97bf2b843b3480d800626641de876f12761f9c460880d13421f045bd8994972f00c40158ba696f700c40158c5896eb0cf421d837296e70ef44b2897106560cd45b94965845a2f72406c02b005a000c4cc83bd0fc31dbc49e87e91046052c49d87e7118204141fd47d387be0c9c25843fb806200ac334864b131a16dc30284ef0fa50e0604787e11019000e001838107620fec61181050006043c4bc8c3117bd214621584028a3f24044a988ba870300ac01681050006043c4bc800107f60f5c3eb897d0702052c28f897507ae1f5c4be832f005e00b4015835f10de21c43f687e3111e214445e8c2d12ca088c4b883ad04e211745ba84028a3f000c0878979020a0fec1eb802b005e2d7c1118c4512e209b428f8980870300bc016881d10421f8c3f3887110aa23041c08b7a8a3f00c401588570fd2230c2fa852287f71efc617400393120414001813d07f60ec43bf851f12ea0efc610451f87621dfc28f89810c0e26140998031005a00ac2e888d50fc622f4293858f132a1aec357897118020ee44bc451f87621e021fdc3fb0c0e26144c08031005a1f24607899487f71efc4d0864b07f5000e4c481050a3e000c5cb484b806200b42e840039302181c4c28003134200c40168c630ba2235446d87e30fd221dc4258979180a2fb2425cc390efe212c1f18c66987322f44288031005e00ac61c826d188d319e19689748007181c4c28981006200b40158c630ba223543f188bd0cd2000a632c5b70c09318e018802d0056052c40e87e311aa17425cbc51f1312041461e8975171625e41968031005a2d2c5cb898518c321dc3f488db0ba1317e265850e8a3f26240828031005a00ac3df87c91342265462f8607130a26042c785d111aa1f8c45e80038a3e13bc32580030c09317e018802d005626042c78b4b130a174446a87e3117a147c62ec4ef0c05316e196835e98b32e9c4c04c5787a21e0a62ac4470f41314e377807c988311443ce485984da1fae3f58858962f1b6c3aa48539272214a1fdc5ff000716dc4c6400180060414000810f12f20fec4cc816518820f141e1897112ea259c4af8be1176e11f4240847f047a2684051895f0052196c4c6853f162d31463798c4296fb12045f04ae595ca21ca1fdc001021e25e4001810507f60ec45be89a10f7e12045ef8c2392ea0efc3bf8c218d7225c25f9cae511ad2df6328800092cb00c40158c1116fa26421fdc02b005a052c41087e710aa23041c0897517e620743f18871005e0f5c3eb897d07f60d7a3ebc47518450e1612286a0870300c4017802b16be088c1368c21130101861a1848b0839000600181b9020a00044ae838106fa046440b87d7100e0e14030896712be25944ae8c41078a0f0c4b88975176e09141208be11322120423f89a10146158c0478709189f1e9c626c9510fda24cc3b548298e561eaa3e9c51f1301018622e806107620f0c1d4833b12e901860008061037225741be8119102a1f4c414816d07f21174001810517e62f844ba4c41805a00ac6204b7b96f625d25f9c02f005a00ac0a5836316f220721c2c99900c206e4000895d07020df408c88150fa620a40b7816d1312000c0828031005e00b41c283b117e61e0430389850ba2236c3f488770c9626842408bdf07520eb44ba832b077e0d843bf8971084a09f42594c49860a028a607c5d10b1e235c33587e58fca23da5f9c7bf17e52c6e46d878d0fd225322e4cb1b12a10e16016802b029620743f18871173225d45ef848117e50e0e357877c8703262400181b9005a00ac4bc838307020e241c285c91892303a625c8230fd224f43b74c498062))) (q (q (ReplayFast.packedGroup 6 0x1ebc37d872108ba282c1c6875f0d19361659a88e49a8f0d343b34cc99a8e17fa65bc0b30162117465b8cc90971334e05a80b319a532de05980b1196d360e2a186c69b03305c4a44d7f847e1a822e9c06d00e2174c3214d7d935602542874d7b86861d9a6acc4d91aa1174e2e987bb1ab2281a2e9c5d3140e1eac6ac4d7992b235de39e8d6f924a248a6aac4d913f62cae27c858f0a39174e2e9809300de01b44b589ab012a01c46b78b2b14261b8c6aa872f0d5619ec33e8d710c7e13a42eb85430ece1b346bacb11056135563db879b0f02125c3d74b2b8dc6281c5958d589aa31dac5ee85c696572cac50585d3140e01b4038863f0f761e6c21284510882327c4f789f7065e1dbc49a894710e20d6c10086810cfa175c34b8d50965701b4038863f012a35bc04986850e5e174c50389ab1656317c2eb8d518bfa3542595c7690cf61a0435e8201043a27bc3b589350c8e251c50188710b5e35543b385e906562caa6b9c3410ecd35c604a8071004a07d42a186cc9adf281c3898d589adb1ad43ad4d6b8b5e17f25dcc21d0d5a19fa46dc8db17720d726b4cb770dda1e6c67b845113dd359e1da8d6696c702cc05883e316c5170601080250b81359e08780e3065a33141c68af911a53596356867a9ac70e243494d61871a2ce41c54807900e023a6afcc950ed5357627c85f6974b2e943b54cf18d5219ea5bbc3bd078627cc5bb89ee993f0ec464f8cf113dd353639087aa8ba7281c03680710c7e190c2e986091aa1334e37d8cd28ba735342e98a130c0e3542646c10f1405174e3258a1b13ce174c6ae8a0f1abe1eec64687729abf24ec49b89330c8e249449c89531406230447b887b13f618146aa858f09de1eec33585250f5e04ec22e8d5308f633044f94d5d8c96286c3dc82389ab7023c4048917106e07626a6cd4d1ab3192c50d4d4f99021d9a6a6cd4f13ee35443038a131aaa35326abc8f70cd535360828d530f7627cc3d7833508ba35326aacd2113e6354e3dd8c429aa3191c5014d19816602c468c4d4f88f6034e06987ae9a9b1ecc1c64d4b927a351633588fb91fa23ea3f1c47b01a71efc069461f8ece34cc58840d39a8a1f8c20e861f01a61d9a30fc61f0ecd352660587908fc7284c3dd87e29a8f04141c64d338eca150458084190c591f8e19e89ef068627cc1db89ab12d62c443b2807100da285c32185410c5a1db420c893516021f8c3688d329a8b26ac038806d12d61e546a287651622103c42486429a8b1e54038806d0c8a34e43214d43855e108a6a0c0b1015e0fa43068d1e9a7f1efc05980b109020f5c25c4d3d99c212c269dc42b0f1934e62d88766998333044fb4d37845a0e3a69ac7e31a6725143c44d31884a3032697c75f0d1d34b604889ab029e030c0964d2b8e6e34a64a889531239349e39786c69a4b0cf420e4d23884a12c2690c0b1015e0ec41db83bd13de279c3048d1f81f2058a471c8e30f19347664a876c9a3710ac6064d1988ba12e268bc33b13dd345623a89f69a2702c405781231a230f740b04c87816602c43dd8c869a1f009c686c3450ecd342e0798378976f182c5db4d0996221d9a683c0e306bd3416116868e9a070f744f34d01871633fe4ab8cfd927221fa67dc939120933e61db876e99ef038c67acc890ee133be05880af07620f0c6774cf38dba1e6a678c0b301620ec45b14cef93ce048c0b04ced80da25ac091812901fd2dde05980b116ed33ae038806d0c8933a61f7861099cf01bc4b581f70441339647388fd1105338e19d8766991b02cc05883b1077a32323f2c7e5126d3386212878c8fd31fa446d8cc499bf0fbc0b14cdd8e421eb266dc3c50ee13366001893281a7024403680d3030d335e27c89fa99ab01b44b580c90205334e36e875699a3166c2e34ccf816602bc1ed8c7c999b16fc0c24ccb8df61eaa664c3d713e5331e1f3877e998b166c2e54cc384961a9a660c335071932fe1e8833b06e532f62c787369977163c39f4cb9816602bc1ed8294996f117423184b7088227da65ac5a50f9d32ce36887a0996308b43484caf8b3e168457e4cad95f60e32655c33f0682009a40dc87b12a6206a654c0d706ed329e4d38967014a036c0708afc8fa325043e84b099612023a652c10f0bed147e28f851c99470cb41c64ca187ce0a5264fc0b301620edc6464c9d81be0d7264dcb3913e51fde3fb806a993302cc05883b1076e12c423a89f2992f0f0c3b74c9595ce24da649c47b096d32462cd8b0381c6172a575caeb0ff11f3e3e78b02991f117421284b6991b321c4f94c8b8ed6038c644c93d178a172a643c48109713216071835c990716dc5b54c51811e1c2c40588f11231231e49f88c6873707cc1cd8376982b16c431346f38f8e31445e586f3182931463ce879b0c7631423f6c78d12861fb44a88af0990303340964c7f87a631f61228292979711545e54c7b8ab2155c33d4c7987a60e9a63bcb3f0a8531d63d587af090a1ef2603c50b180d31ce2ad84ec98e30094284869f0d4a1c741274c6d98d21bdc37c8c6c98df31a437a86f318db2c5403e8c6b88aa1e72634c7990f36114c58a4c67877e013c0a54c639566181c5534c598c962ae2625c5b70c5a189430280cb0c6e0612623c1c7039e12da58ac6371629310e24087ae987311441ba4beb8c122faa618c7110d3d30be0d4855f1885) (ReplayFast.packedGroup 6 0x25403884d10a1e2c442768d751a1e1e5c3c98d4d092a12da6bac9ab012a134428786970d7e19ea5bbc5d3140616dc2fe8b771a9e1d9a40fc939103d353e6cb8d4f17112dde2e98a03072a284c20785b716ee17fa6a7c4d10c592dde04889ab0f8a1e041f78d4e881f103c1ca8a13140601b403886070c89103e5bb89f3142e280c1ca8a130ba616dc037806d0bfe04146758d7513de362c20789f708b634ec4a4893910fe363c50d8d9508ba36763df87ae9b2b0cb41c683b11b231efc3c04d8f93ee34ec4a4893910fe27cc19680b30162024c04887a308c612541c683b10961103e2e98a030b6e17fc2fe80b3016225ac4d58b1109a2132c31685e9081e105469684b09b17174c6608a0287071f241c14d758ba633ac1ca8a13140616dc2ff8b77012226ac6a08d4e9ad31efc3d54d198f9230f2677c67706ed334e3b085ca96ef280c1ca8a130ba616dc03680710c8a181c5a585fd0c0e0f5c3c18d13025216dc355806d12d626ac04a8c5f0bd2338c07e461f927222fa1caca03072a1dac50b8c4b143624d44a389450f1a10943c486d1126e24e44ab861f0ba616dc5bb8d9113dd2dde05980b1012601bc4b589ab079612c422e8b770f4d187e4f98d8f1896286c50b85d30b6e25ac4d58cd308c627dc3b68935128e25143c486d10c3d334e4f98c4b1436285c2e985b7012601bc036896b135601c43228d210eda24d449b8947127225144ab87890f4e1b445bbc6fb1a1d0e565018b77072a283c6258a1b0ba627cc2db8cef0bfa181468c87c71436334c6274885914e2212677c5d318960e5450785b719de174c50d8d690df61b744d580950ed624dc49c895715e21d9c2878d3313ed35a62e986ed012601bc4b589ab1a1f1d9c36386c90a8207f46ba4cef8ba616dc049806f12d626ac284876716221b7438886c903fa0ac25bbc5d3140616dc5bb86051b3a174c2db89ab012a368c2874b7794060e5450781290246279c67784ef1a1e1f1c50585d30c6227fc6698b770ede24ec49289070d1a1d746b44d0f8ba616dc6874cef940636542e94c8f820a1812625c395141e1c4c1ca8a0f11ab1f043d543958ba6312c46a8631142e18242ee87310ed216dc05980b1191e282c3b38cef0f961dac49a8947128a1e243c686d1084a1a0433d84b709760d9c356839507e533be6478a0b0ba623546258631142e18242db809113561c846a687b50fc612044fb8cef0ed624d44a38d89128a34ec4f74c8f8ba6312c46a89fb0b1e18c450b85dd0b6e1dac49a893b126e24cc4a389251272254c4a2892312ae21ec6478d8b08ba120423d89f313ee348419a8d3b071627bc3c4822d0da227ac10e86809b1702cc05887b501a61bec4fb87371a761b444f7878d084a1a0425883670ecd323e50b87310ed202cc0588a1b0f961bf43c68c8f0f4d35f63dd87ae9a3311744f980b30162118c4fb84410962054c6c54c4b8ba616dc6be87670ba616dc30281051b4227cc67588d5016602c404889ab065632040a9876b1266254c43d8c4b067a27bc1db838d08ba11042584c4b93e616dc3028105019a26ac0488c8102a634642a08c4a9a330cac4b589ab1622009c4fb833f13de0edc1c684631a321eec50d4d7d8ba633ac2db896b00e235f428484ed0ece3624371867b0d021ab46734da7812201b46d2c0d1030935f62e98ceb0b6e024403687671afa008c268862d030a1b8c6994da18ba616dc6d08d9b0b6e368e268862d1b2e1d9a6d0c5d319d636562db8d949b3f038c2e84d9d8a12366e5c487669b332e7428e4b8992d626ac5c44d97812201b41a1834703093656048896b13561d9c6c9c5b70c0a04a41a18345189615040134cef804614240968604998316dc3b348d58ba616dc46a8cc119de338c4f74cef8b6e285c677876d126a251c4a28d919a7635ec4fb4d178df61b22687c96b1356343a660c8d5142e174c6608d1714161dac2db85fd0a1227cc49a8933128e254c4a2887b1b220edc6c489ee9b2304144f9896b13561e342128d8913de34ec19689f7071a2c4422e841b1b160abc08e80269b1325ac4d58cab0ecd345e4f98cc1020a235450b85d30b6e17f468b8a1b1b1e1db44998d8912a61bec43d87b50f5611741c683350fc627da6c7c06d00e234843224d8989de1a144f985b7012226ac49a893b128e24944a289070d26088c116878913d61b446a785b7016602bc4d58095023a0fac145821d0422143c3b38d330699345e27789f3016602c437e876b126a24ec49b8947124a24e44a2890712ae1e3434987a715e21094116845d13ee27ac6c58d0987d612c2660c5d30b6e17fa46ac5d30b6e17fc6608a1b0ba616dc31889ff0ed624ec4928907126a251c46a896b1356342409181290bfa279c2778d171416343e2848d0e9a2f1bf4346875d0b961d9c0718d169a1327cc6608a1b0ba616dc3b5893312a621ec05980b1012602442fe8d0907620edc4f784510962300424a4d0993e604142e985b71a1236241c64d0993e604142e985b7016602c422e846313ee11042588d8b1a1236366c4838e9b1702444d58d87825a3204065841c9a1325ac4d583eb13d608b450585091a1133062e985b70ed624cc4a9887b1276249448385fd0bfe04146c38123198227ca6c4c32b0ecd33063dd87af193e117423d8cc09b0f041427789e71aa627cc1de87bb0f56)) (q (ReplayFast.packedGroup 6 0x37ec3da4e178da21a026fdc9fd130a271437d8721153e13e4349868d1bc619b43278b3896173794534855915462a2c3b58937127223dc49d8925120e248c49a894710e2163c12c89c713fa26144ff87b50df61cdc39e86d50da60c343908b0b1be62a7c52a8dff065a0edc6fd842506b60d74104884511e21ffc03581950cd537ee4e389871bf612c40ee81c71b9f18542ff455987da15646224d879246249447c45598ab2373c54d4bdf927222fc29245598ab22b861f68c44920b13bc2fe487f8c161e022acc55907da379453487bf0f921f145538aa1154a2f7c52a8e190c161dd451383b5120a2a7c4e389ff130e015c6f28a6914aa0cb4545858f10fe109421f843d094e01f41498295047e0804570835b10ea1d9c4928b111246139c602873690ff271c4ff89871516163c6f28a691b0e0c3439e8921127221fc3258a9d0b6e1d9c58885090d4a36d63028223020a0e3a6c3cdf709621d945888d8712a31424302490594aa29a4545858f138e27fc4c386851c32182c3ba8a2700ae241439e8737061a1b4414982951b6a07cc3b3821b1632095c588830715c5241619689fd130a2714490891f123a24e44a3895310e621fc482894512a21e9c234846b0caa192c0478a9d100a16dc4a08e170ff2088c148820106be037c5a887889c331ae43c14bdf87da37ca2acc3ed13fe261c37d8bdf1c322a8435d83270ea612cc3ac843f087a156403e4e198df61eb455386fd18222a7a5efc6fb138e261c3df87c9154e2a8437e8a9f0d661a7c3508509047e2c445ef47d18fa2004a70bc38f0d26041427786049beb37d418a894110d13856499895310f624ec4928907071e1a4c62ec10518b937d636a8df4960b0c540358b0510d122b649888ac853f192c54e85b7138e27fc4c386d11c2a0a9c58a8625053e189a70ac41b16022c42709c2e705ca0e2a455c941115538465528e0f88821e6a706c0c5033e040a705c7210d4138260fd81f90835381e0878a269c0b1c8c34f4e038e421ed2700c6fb0f6937fe118866f0d1d37f637f87011143023c45084709bf71d945708df9855e106a6fbc41d1bd612c26fac7f910822d4410480df06bd37ce10e8b749b0f071c2548d869bd707140ce81e097472e8c3b54de39bc61a326f2cdeb15360f4c6f28aa31b9e31126f8c6bb0efd37be28285fc9bcb37946f58a9a9bdb14f426b4deb938e0f4c1a183a7130e08f45ef4de9924a1bec48386929bcf168c54e4de587a60d0c1d38245153e088c3eb81050ed624ec499892512a6241c46f8a8b09f21a446f1c75d0bed3786299853d00fa009c21f81770839377e39c878b1812247a6eec223020a0eb2587c423083606845874ddb85f20bfc258843f161d376621d84b09baf1b4439f4dd58dc61b226e9c6d10d91314e3788c529ba30c54047880310cd22c649f88b09b9f1efc6e6c651154d372e12283a69b930cd423184029b8f092c1d74dc58b6218c43ce8c150c4a0b740d08b3f00f9370e0e78b4a9a5734ac5784dc18afa1d526dfc63b0c7201f26dec4a509360e9a6ddc37706e606ac07f4db988fe047c1d44b47968e36de01c867e9b6b00dc1088ae09b6715642c9492b92561d8a6d8c2110cf936be5de8522989301246244dab806a00e42f44da98d6a1a0a6d1c32f065a29926cac5af0c0e179a6c7c1cf0c09351e01180251a8d200e49f88029acf00d401c85ea9aab357c5094ceb88f61ed246ac71911a9327e197835a966f1eec64f48c389160eba1cac8c3141e034c2e983950c6227fc6c78a0b1b2a1edc3d78d9708ba2d8c69f847b13de27cc4fb832f1ace279c1f789fb0efe13e435c89eb045a0ecc3498b370715326e32880d2872b0e5450788c39186034a56cc0b501661b6c480c7c90eb5230e328853114350e566c78a0b072a103e37e8daf1b2d0e560698d8f19d6103c2e985b1141625ac4d589fb0b1e0e544808953123a22ec39b8d550da22b6433d43959b1e282c06989fb09f2285c67585d3081e16c44b589ab072a251c4a28789118636b43688ad98d721d9c3408ad919cd0e56470839491cb34fc50d4395934e02c405780a512ce1a4c346875d0cda27ec2c78da30bee193c4f3810516720e540b048c3934e02944b38d5513f6230c46084f911fa249448488e50d1a1a4c3ae866d0ca2193c2fb8a1b1a7e326a207ca1719d6034c6c78a0b016602c42ee860d13ce27ec2c784f91b561d742078d970d1a240c4a389451b51103e05980af0ef21dd46d68949127222fc48285250d22013c111840e9b57363c5058ceb13f6034c27c858f0c1a279c2ee8a171b46251c4a28dab0eea36b26d7c7bf143536b660287889b5702cc0588da98f121e3436884250cf61dec25d4da3917a238447a85250bee04ec3354da1884a1e3a3f4c0e30fd225326cbc6fb0dfa1eac50d4d9596ee034a674cce90efd32ae4b589ab1955364e3908b769b1f034c3288a1b1b171c846b44b17816a02cc3888b1691af24e446b4d7588321d9a573cae711ad34d639b8d0f9a6a247a5bbc6511435103e14989ea872b0f744f940d38ba602444b589ab140616dc1ca8a13081e2ddc30580d30c0a1d9c6c98c8081a7103c2e98a030b6e024c4b589ab012a1d9c687862d1b4e105420c8b1101a614243678b010dba1cba687c5d3140616dc20787671a9e18c405980b101260244037896b1356) (ReplayFast.packedGroup 6 0x12412b425180920942110c037044137ae0588dea9c1b00d470647cd8cda19bc00982090f9a24fc41f4e118686372a6f0c53f0d9922fe28586a684f322fc551827908f62a9c22e8de1189d37c61f68df09c0b14fc3634df78ea615dc3ad48bf917e2b82491c45d0f4d22fe13c847b154e248c45f86b113fe271c23c84770146301c6fd493784461f6a491c93715462a8413c88bf08f62a9c4e389ff08ee11e40518a8b0b1e37843b5893b124a248c3258737153a1b446f2c53f0e461b1a6f0c27908f62a9c4e389ff08ee11e46f080a2926f22fc13c847b154e271c4ff847708f2028c49b86b31c0924de2858dfa917f09e445f8aa308f62a9c4e389ff08ee11e4051845d0ed624dc49c89570f4e378632886fb1536192c54e853f1906105c3674d498a7e15fa617c5b70bf922fe54f8279093e128423a847b154e11dc22e89c70f922a8437e87a712ae256449c8925117e248c35c8a8b0b1e1cdc368867b0cfa1364108852704ae01341494b51876a2c8a43dcd490edd21ce10d829490e31b0433e4805927221ca3fcc21b0cf91e7e0ce84b48ab31b9436385510cf509f62d18a9a84f309f44ff898704f22a8419387f904f22a84193855915462a2c3cf83eb144e0f7c52a8de514d20ec44028b508ff32a9422084b70f3630bc3ce42798ab22a8c545879f07d6289c1ef8a551bca29a464b893312a621ec49d8925124624d44a38871076209f412c82790ff134f657b879a920f0a9c20d42798ab22a8c545879f07d6289c1ef8a55192e24dc49c88f716a209f437d86fd153e241c5528d3d051209e43504d3d888212dc0e989458b1e19aa483cb510ab22a8c3cf83eb144e0f7c52a8c97126a251c4a289fd130a271414fc7030e0a0a7c3c4479f8ab22a8c5a8827d1bca29a44fe8985138a27fc4c3876b126a24dc4a38939128a21c44ab879f15420c9c25984b9084a10ec220843f087a074c52a8aa500fa0cb41db8de106b61e2c2a282c50cae2c443d38655120d200e401808e8f3f3794534855915462a2c3b5893312a621ec49d8925124624d44a3894516a209f44fe8985138a163c69e8a55065a0edc3cf87370e7a0c3470984b308822a9432a829e8f3f15645518a8b0ed624ec49289230b1e34f452a8937127223dc49a8947128a2d4413e89fd130a27144ff89870df61c143818df7061a0c8c39f86d10d8e0a7c55284410f3e12d40d48553162a18fa14fc65716220a7a6fbcdf7097134f613e89c713fe261c21d84b3096a0c3418e83230e7a1cfc57986fb0da207140ce80a300fa14cc3634b51954e09f43d748c189f2378a3fcc32d144e27f44c2858f0e6e1cf436882c11c260c5443489410ff2384446f8b509143156c340427d9bca29a42ac8aa3151609f455083270f821f1c5538aa511420ec41f583df144e2954402cd5f0ed624d44a3894516220cb449b893912ae195c499895310f623dc49d8925118221c412c89fd130a271469e87a708d21954047880512821fe4420878d086201ac2a4854b0cd6149c09d813f071e0d7c0f282089a7b1dac32b893312a621ec49d8925118224d44a389450caa0cb457586fb0da22c4455089fd130a271404788051016250447887f912321e3435b84310eaa01ac2c0854b0a3a1c2c3d2868b071522866f28a690ab22a8c13e8aa10f822a9c3e38aa50ed624dc49c89570cae23dc49a8947128a0c9c4fe8985138a34f43d384690caa023c40289410ff2228452a8b110f121e34218806b084a15242588df783a619aa6fac2c506b522864e389ff08760cf43e988a115e6106c18181c50e2a028a69ec559154609f455087c7154a1dac49a8947128a0c9c6f081d31a7937863b58935128e251437d8937127223dc3c486d10d6e1d542c0866a9bb7149429384bf09c52c46219878c95d70bd4179838a91430c9c4e389ff130e10ec19e87d30f121b443648df7054e0abc15681dd01463784363427d914209f46fd429f95d62d4213ec8a10ab22a2c13e83eb144e379453483df14aa129414f48df81be10cc1ae429f8f462a8c64b893312a621ec49b893911ee24ec49288c112461cc43e5858f11be0a7a585c21b054e0b7a483c4691611237e2c7832d07621bec37e8a9f0cd6237c350869f044613bc1c7813b0a49237e3568a9e91431564551827d07d6289c6f28a6907be295464b893312a621ec19683b107ea27f44e28aa711be2a6c087838d071e0bc4329864f1141237e545858f04fa0fac2ac86150f762a945518a271bca29a41ef8a55192e24ec4928907124624d44a38871065a0ec412c89fd130a380439e87370f6a0b043908a9f1c2a37fc1198df484fb237c5538dfb11be2a9c13e855915462a2c70d8aa50882163c3b5893b126e249449c892311ee2c2c14fc29f0e6d2c2e4e389ff130e1bec37e8a9f0d3e19ac350850b0a12074c7048ddb01462c44585427d8ab22a8c54588df154e386c55284410b1e1dac49d8925124609f439b8651053e2a6a13ec44104fa37ee3288a9a84fb1bf454f86fb0ab22a8c545876b126e24e447b893b124a248c2c789c713fe261c33581d309620c3418e827d0e7e1a9c368850b0a121b240518b111bf52c2e585841c8fff01ac47887fe9c371cc42ac88df0f0e1f2a6fdc41d055e2c2e0be802691bf15645518de514d22a2c3dd8aa50ed624ec499892512a6241c46f8b0b1536)))) (q (q (ReplayFast.packedGroup 6 0x10a458185d11d4e137c3fb4ea98d5619fa753c59f0b421f3a5e3c60b178d3a963258a429d4704145a54e618b561f52728ce510c963982750c4bf0a053a7e50489d1161139467288ad09d3b16bc3048e9b824617fa74cc5a911293a5e0ec866a9d2b08ac1138aec9d27080433e4e9189b23a3e33f867b1d1b0b6c1104e8b98f6164a744c3d51d0f048c1d44e85884e081c1ad423b84e209bc0f2823a9d070f5c53a4c778dc631dc6df879898ef1be43cd82d9059e1a0436486cd09d215ec63b4e818c96296273ec6fb0dc61b1c3cc879b167e39f273fc6e30f321e6c33d855b1cfb06bc31f4e7b804a07cc5a34cff99fe38ca73ccb8b14d539de3558a909ceb0fbc3c24e7388c60e32738c57d0a1939be355869e8bdb03dc2f64e6d8b6613a426b4e6b912a3082734c5750b25399e2c78e6586221cf2731c3c10edd39864c78a071c9e2aea72fc60d1cbb0f743c04e5b82d62bf272cc7d1102a045272bc60d178d395618681d30971394e2c785249ca3268c50d8e4f9c9e18ec31c8af717961e6a2b2ca07003e006c00e88d08a2b138400988ae8a0313242b285cb0b8e037428a85470a01393e3cc879d08aa2bda280c4e1115222c43e7866f0a01393640b88069c9718443c04e49868a0942723c1d91c8b1f7c41b4e4394b2191c52b4e418c8e2a6a71fc76f1c7b38f41dd83c1149d38f651b83b7147138de71b8e3b8c9638e63288aa89c6f2acc71ac647157938ce19a838a9c630abc5874e2f8b1a161c5844e2d81f638ae22783749c5338a451c83c5144138a61de83bb1439389e1e2804f04e13896629807d1c4713ac3404e2186060c1c0ff4e1f84921a9a70ec2af18a61b226dbcc530d8d360e367893f0561353e02580470c0130d601b8db693c728d45268a9913bf163c027852493b700dc01a837693af0cfc3b347498e861d2436349d38b661d9a02cc0af00b1273e2f485e70ab6190c0d4805902c5272e00a80170699271e515810f14d9270e01281fd0a861b3a4dfc9b70c8617924ddc03909d226aa4dbc5e9035a17924d9c3410b6a1d9a4d7c129075126ae1a6804700920eb24d4c037006a0dea4cfc04b00921a9a2f9c8950d2217cc1c7496b94e6245c0fc83a692c71b244afc681127307d449c49538d9219f40fe8938928f16c427489418a82135a49fc6c705a21b3a49cc2cd044124c657184eb1b0524be3b28d4e804f265c013492d931624b2495c987125524a64bd8928924b267c49249179336245a487c9a3121d23fe4c188fe91fb25dc47e48f192de23c2476c99311d923ae4b988ea91cf25fc47348d1931e2342467c4751869028e4b580a2919b25ac467404592d22332019c033008900ee4b0803a914b00a445240598066016202bc03300ad014e053805280a3029c0284055814e0152029c03d00a5014601e805080ab00f402a40a392c6028a00fc01f0145007600e80a28037006c051402793ae009a496c9cb004d24ae4e38026925326ec013492593be009a48bc9db004d243e4f1802691ff270c01348fd936e009a478c9af004d23b64e9802691d726cc01348e7937e009a468c9cf004d233e4d58026919b26a401340998132009a04bc097004d012e0258026809301240134045808a009a01dc03b004d22964af80268137026c0134047808e009a035c8a500d5004e4528012811f23c404747dd91e21f723fac8f10fe91ff648b87fc8fbf245c3ef47d9922e1f62435c91710d5203e498880e8fab24c43ea488b9262222a421c9311085205e49888168fe724c43f94671928219c22d6c9410b5923264a0890e914f2504464485d92822172420c9411081204e4a0881290b724fc42d4831927220c2405c939101522564a3892a83e3251c0f84891928e23b2432c947112120be4a9882e9013254c40440c192a6030241ec95311d5066e453819a9077229c44a4825914e209241cc8fd11cd1536492854c859324941644763925e1d8a418c92d0ec520be49487628ce323fc33845ad919e16b2407c8d10b591536466854c8593219416441f1907607c2405c83d03e1202641c81f0833720c40cd4801905e066a060c80f0181023e405808e8ffb2024047406b900201aa3fdc7fb00d51f7e3fe806a80271f7c00947dd8fba004a3ecc7d900251f563ea8012969f00e45a74dfd8dfa37f2638c01f18e12ce601f8b3895df01045774c75809631d2637c7c718dd1f3601787cc87370d141cd4dc7868a371a6dcc3d51b71309619e8c24901b0edc4064117807e045a18bc0ab062d0c66055831883b302a40ec40e7805a039a18ac0ab0629082e017820a841300bc1044119807e046208ac03f022908de0208236846b010411a423b808208ea27fc04309fd140e02185028a03010c28044e180621382271c03109c5014e015805280a300ac02840558056015270dc7c51c1d38561f18b749be70f7c6f94b638f8a2d8a6d9c0b51b65344e3058d12962f1aa458b4c5f8096317a639c03918e5333e3598cce9903011c6404595816a1652286c04b0a19144602585108a27012c289450f8096143a02cc04500b1165e05a85968b2702d42c940fd806a03f2080c035020103fe01a80fe820700d4081432981660ca202bc04500ad078605881e08f7b012c3de412d808e04b2097c047025d09560248254849f01241274131808e04c2276c03909d9094e024825284af) (q (ReplayFast.packedGroup 6 0x2dc443287a70cae19547748da910062ba43f7883310ce1fdc1fe81d902de19ac20385890b1a07ac029831704cd3bbe05380ab04e13bb614d84049dd7100414b86c89dd30ba4179826892d3185c0178203040e3b844b48ee91c9b39343d28ee49b531dbc49a8bbb1b513ba64b089a718d93b963b789331756195432b87a7126a2de474188651776080c017832f1dc925a64b480a518d93b9665b8edf0b3e171c771c4c511293b7e3ec87d5105a201c0b78ede9dc3266c5098c6c9dbf0bbc2034e4d8ede24d45bc8e8312662eac5dd87a70cae19542328da99006201c3fb84dd0faa32de2d080dd19e913762cf84dd0b8d31a619789d9142231a44378af916da0e3463580bd080531a61978e8306ba03744ec8a1118d631a443e4c6b871a2bac726811698d321942018bc90801264e2e3896f89b21a02014ced900520ecc1df8c6b0ca21d2c7708af718d11d2e4f989e71a26280a014ced90e96264c32b86550ca21e94371832f0f361e64771842508a60e544378b1515f22db4014896112d2100c20082ef0ffa201c40c8cb712f62d8435586b512dd32de1c6838b017a045c11287d50b3e3ab24c9c2010dc61e6c3cc8453072a2c5401c86831b521aac4b7c9970dfa264a3a5c32f0ca21d2c77287a715e232dc76f83d716c21e044b780e306be21d46b78ee90da231b400a801700321ad47754ee98f361e647748453006e2c52775c997197a23fa773c3ef07ae2882772c957100a3aea3a5c6510cae3b641978201005e081c77387a715e2117465b8edf07ae2d843c08ee90e961e74212896f01c60d7443a88771ade30fc6368015002e006477281d718ce23fa4b7cc6d1316182c4b7474b98d61e5c25a84b305ae1d2c1948b15013a262c30581e09dd31e6c3cc8453162a00e43404ee79db2081c01786510cae0cbc4ab895512b220144328d6f1d063b8c7728c6d072a280c3ce85b7084a189c0b28cb7080531ae31b8c6a9dcb1b444b089690dda3b744cb4ee38f361e642128453072a0d7458a80e31dc3262c5e3896e9dbf25ec6364edd8e721cdc1888e2e9db70a943644ed992e627ac6364e83865e10a4072835c95a731745698e831d9e2b42769c01f00360122767ca4b159a194432a865707821dbc49a8b791d6e24cc57c893b181e2dc4432832f1da61e9476784291da30d740c884029d9f1bec5588b7914962b341e0899d142a27745528ed106be3b3c53a838d07162bac05c8223045a2ba45618813160e1a9c0738a9709de04dc76c4ecf8df62ac455285b10ece0d141a38ecf124a2b0c2a086fd0d8e1b6c56445ad8b5a2252768c6fb14962b341e0899d142a27741008ed114ea0e2c5758223045a096c5748ac3160e1a9c54b84ef1db316242924ed18b623b4276bc04f04dd3b4e5258acd07821dbc49a893317563b4a76ac13f04dd3b4e5588af114ea2a9474e8a33142a27743d3846515d2292c5668b79078216c44ce832f0c2e3b4c1af80d90ece0d141a38925097a150473687d10b5a142444a866f15853b4e5788a750b620804768c767068a0d1c49284e90a8239b433f86810a121b6c35e4ecf952e3a741a2834714662494027850917da09b2746c67f0cf607cc7464ecd87fa217414e84051d9702ec0b74ec98db63afa763c6e70d013b162c48ec3809e149a75fc6a90cf93a0e75f8dc58c621b8c3cc4ad398ba2b4c5528a4b15a237143288ab10c0e2fa45a58781020a3b0c35a86ab15922b0c37e8af11d053b0e197895719fa0f5c7398a749d832b2437e8ac29b8b0ecc1df8a751cbe28ca569cad3143637145534ad395a63afa5e4c2ef17913afe4c389ff18d92b4e1fa85b10c621e743cc82dd1b8a01c475e8d9515a6189a75ec6511405371631887990b62359c6e24c5d98ba39f67408a629ca319b43378aec98bb394471b8e7d149a2b445538abd0b3a317456783c10ede24d45dd8b790b8e3ae475dcc9f084a2e1a75cc4d904023aae371868098bb2a9c2ce8a4d065e2f1c51a83bf01c62f04581820111a6236446e882f1ade303c412887906ba109462e8a99009e319c0a381d30cd20414755867f168e16e475ac4cb0c093aae3bd86ab0d6a149425d8ac515961a1c186873c98bb28d4526877d0d6a2a64565804f13c631740a34e7d9ca238dc7528eab0782192c32b8655153a26344e68a0515761dbc49a8933127a2eec5bc8bab11f639f45748807100620cc75a8eb71606171c2e580e5160e151c74b4eb787823a161978e849d6b2a7450289cd131a0f04197859f0b421f54101835f193e0394071842703b22c1c3358589151d3aae7558eb18c962aea43fc3d710fd3aae1978eab0c96195c32a8a9d131a27345028ab91cfa2ba44038803102e2f1c51583bf01c63ac47568b03040e236446e8c0f10f20d7421487f7151e013c26f85890a4d3ace37e8af09d63195c325859f0b4227344c687d104060ff4502832f0bde0efc071835f10de21dc5b68bc5187e2a3c2e88c67009e137c0eb8147160e05bc08c84271b9139f62328e7d0f4d3abe0a38825121532be1018207195d3ab61df8bc181c62f045814eab98b225646b789570c96195c32a8a9d139a28144c78a071d561aac35a8ab5156e2a3c37e858f0e6e1cf437182c106221e6c4018bcb121a151436c4eab940a27344c6880511ae0cbc3be877f0c160ec45158a8f01c60d7c1ae8203040e) (ReplayFast.packedGroup 6 0x10ac32a8ecd15d13c8e29389f89e3b11942338f1c9e43327c7428f1f84062bf278ec76f126a2de47428c03960e300a78dc4e90bc93c561978e8506ba1f7c05d882d02dd3c4e5b48eb68a37185c19780290856146c4d089e11432293469d89491286253446b87e116da23ec78783b307820efc5678a35178e2acc2cd8cd1198a2c7441884c501ca0454201840103de1f54415865302dd04560e18cc501ca2c742cd832f1e260bb4202816f1056209c40b8833022a07642fb85010cd53c4e23988a30c9e023a787cd3b129230ec40288d7143227844d0832f08561dbc64f8e831d0a0d74567820301ba038c51a8bc71566166c6688831098a1f3c3fb886189be2a6228dc0290a362182786c32f1292250c402883116da100c20081ef053a0194103816f01ba0d82785c42b0ffa20b469d832f1292250c4028b6d1e1e100a430c32f085634ec4a18b6d1756100c20087a705de3c4c69d89431756195432b87a708560cbc5b6840105de100c4a4880511ae185c4258b1d10c227a44d887fd15d220b40b780e506c2172c0f38efe90c3235c58e86550cae1e9c1778651100a185c197886107660efc78589e5135a3c32785cf151e153c6607283609e2b2c7430b8f151e2e2804786c7fd15d220b47864f178b6e182c74d4f15978e2722430c6570f4e0bbc4028617193e3a14787820310c13c4e32a86571a76252440288d70c2e0cbc2158c5d13d226c44018ae9107e0ff458e816f00ca03941b081e70411317630b8c5c9e1f0cbc741835d01ba05ba62ecd3b1292201446b832f0856212c62e83c113b2284457483fd163a3c360b780e51cf30d842e58e5584063bfa58ec5a11639317669d894911ae212c61d8805065e10ac3b78c9f1d063a141ae89d91422080c06e81ec8a3700a462e846508c6119c30b842b1a7625244a58943129a235c40f88051ade2db447d8e551cf204664d8897113d21da4197865510062ba4403888707fa205c1e480e316060d842e88cc50b423bfc08c81e7080a05bc0eb8a3d0cd6146c0a14e7988c628e41eb832f06ba038c73c8a1c9cab3c3c1df83b11a76253447d894b1ade118c22e8f0d14422d8435a86ab144a28bc516858f0dfa3952786c94d11f6252c6b784631cf3194422e8e791e1a182c54686b50f4a2ab42c78e558e7a39543354f0f9a76252440288d708ca119c197842b1726327c7418e8506ba080c06e80e31e1d3c4673c8b8b144139e65e38e789e1f19447878bc7139228040f64f0f93ca26b40f64f0d96c23c2e5e38a6a98bb31745248f099b0234ea62ec46307ea34ec4a48cfb18ba0ec41e083bf14e628c4783c99b08ba19443d28aaf0b6e048c1d483ad0c0a0d141a389ab044613bc28486931581317669d89491876201446b846508ce0cbc2158c9f1d063a145c9835d040603743b789d9142207b632a8f028053317401481ec9c9b297437e8a5a9aef1e743cd86f9162907b60f68a6097c7200c5748be31dfe33d25f1c0e101b61fdc26e87d095a70aec20241ed93de25dc636402998ba2b4c0148a4b15a207b45198e4d159a038c1df899d142a2774197861717c60d74437887716da2eac5e28d770406195c32a8f0515d2119420082ef0f4d3c165818eff8b3e16843e84d7781c60cbc1df86171c9a2b345f1835d10ee30fc4378bab16da21d45b88a1513ba35dc20184010f4e06f4177865515d20ff476c8c67152d3b660de81d702de16847564ddd817a04626bbc45d08c629d41eb83bf152e013c6338e5504e12f8e07183bf084a10a46ee8d771dfe29d41338cff0402267450a89dd0b862a5c5f18ed90f4e255c46b85cd1e03136433f4ed98df63b6456186fd07f62b2276cce6f0a122d1a5f1c32f0b3e16846578ed909be2f8a67fc6b50d562b2456186fd045a33fc3d34eff87ae2d8435a86ab152e2b24561858f0dfa1e9c4ab8959103e35bc6338eff0e7935de22e846314ea0f5c5b084b3096a1ad4355830d03a62a5c5648ac318ce163c37e8d77104137761df80e3065e0d7c43b8c3f178a21bc5d58af910ea2dc42138429084a267450a89dd1bba1e9c32b86551e0229d41c6838b15d6041c1128f039006201c3ea84dd0fed3c061df83d7152e013c63382711dff074c18684ba9bbb11742318a7507ae12cc25a830d03a609a46ee81449c9b038c1df899d142a27741978617192e24d45bc8e851c9a0d7a6d4c1f9056107b652581ed078236a277ecb790ca22ac42db860b0bfe3bec0918a7483db185c52581ed1b5336a45664efb90fa332276fc1050bfd3b6657c8b6d17560e2c3d38657044a195476f4da9978e099e3288ab083db1dbc49a8b79133a28544ee8ef9193e267450a876f126a2de474289dd02663be4778846508ce3a0c32a88030fee1fbc6d4846314ea0f5422e893b16e22eec19784251db2225425981ed061a099c2e384df00a53be63b7893516f23a14726c2031c993b662cd8ab10eba1dbc49a8b791d0a3a0c499899d142a27741978ef108ba119c231846507ee29d432a83d5024636a41d68223101100a65698c5d00523b6277bc6e30cf93bd62cd8ab29dc3236c6624ed99436268c6364969868a0d1c48740299db225a401483c11dc13bce2db86051d77092c2858ed292d300a476c89691dc21dbc49a8b791d753bc6197876f126a2de41af80e301ba3a147418b93127a23ec4998bab1276))) (q (q (ReplayFast.packedGroup 6 0x399c4a489431812235c67e8bab0ca21e9c61b8a570cae3cd450f8f67149e0cd41c68e3315d6041c1128ae9100e3bfc3ea8a5309b6171a7b3cb610d6a1aac7264f358b6e3c5c3058a4f066a3bea76ac9ef0036007c00e88fc9ccf28dc28d8a5f1e6a1e34217842d0f123d944f689b512ea195c32a8919149e0cd44a987a712ae235c67e838d1c66041c11282291e05254e3288a570b6e195432b86d113da26d44ba86fb1daa2ba458386d314ba1ad44a987669233194452b86550cae1e24368878d085e10b44f689b512ea24645838ae91daa1e9c4ac8d6f16c2294c35a8e6714b93b5637d87090e0a296c52e86af1da93d9651b8f0b1292252c4a7881f1ade3cd432a89b508ca119c4f68807102e118c52786510f4a3d8c7a3842f01c2075c0cd8ddd02893d8e5b08a530d6a29742c783130e793d1e4da89ed15d225d4583891916c21ad476e8a5c9e6b287c798cbc71e1f194452b4f0b88c6293c232846713da26d44ba878d0f1210b42178c0312331b4c7a08a5c8a3727b44da89750ede24d449d8933127a2eec6048b35175623ec3c687890caa1094216842f0da2146c32887a714ae1bec32b8f0b12321c243828a5b14ba1aa476ac6c70ea2301c79849198ede24f447d893b16e224d45dd8ae91006023c5f18b0710ce246400680110da615242a583170e1619ac2e88e951da93c2e3b78933175624d45dd893b166a24f447d8c090f1219543c68425085a10bc28d86570f4e1bec57c89ed136a25d440882e10e120bcc3828a5b14ba3c2c7198a4e9e171b441fa86a90d42092c364875305960ac2408c6551006300c41985491d2d146e36889ed136a25d41fa845d08ce11945748b0709ba1b4c2a4854b14ba19ac2e387a503a61d742d08eff096e078c192832105621b243888a5b1d2a1a3a0ddc0290376146c4084e5f8afa1cba408ca4d1cbe2a9c4088a4d1cbe2a9c69d89491876187c3b78acf1c6e16bc5e3860717d217f435a84ef1ec5397e78783b307820efc53b8acf1cbe28d228dc1bb1d4a146c1df83c1076606ec62c864b14da28ac72fc87f1c6d146e0dd8ea5037600a472f864b1e8e1dbc55c864b140a2734768851b1cae3d545154e5f8a363c2c3258463139a28145368f291cbe3cd45154f0b8c963c2a7a8c5af0bd13c2e68d8ab88a370cbc215851b0c9627345028a9d1a76250c5b68bab08021e9c61b82ef0cae3c2a762c94918761dbc62c451b8a362f263258a9c934b2a7c37e8aa08a370cbc2158d3b129220145c98c9f1d063a141ae82030c96146a009c52b119601ac4d280128a37037469d894911ae119423389cd140a07b20ddc51b1792293455381bb10230ecc1e083bf14ee2b3c72f8a348377146c5e48aa70b62293430b80290376204472ec879129e34ea0dcc1b9017a05ba408cd1b159e3b4450c89a1065e10ac64f8e8506ba080c69d8949128633f430f8b6d080610044088ec51ea1204605d8aa7146a039c3068e5d102229dc413838d037205ba0ddc51b17922a9c2d88a4d0c2e0cbc014842b1a362b3c69d89491286201430f8b6d193e0d7472b8a351d8a3d5c1978805149a327c1018e85143226840dd87ff080a218c7a14f6393c62b2a762c0d704022a9c7628c631532013c2c48ea909b2149a754c52509f23aa45624ec58bd213647628a989ebb0b9c1374f158386193c57441bb83763c527a1c2ed05393c465b4835c9793146c30b80291e223d0c51f8f5d17913d8600e88ea9ebb0ec43288a411eb62ffc5244f5b9c7a0f0c7a4cf4914392f2676889b113d20cbc21586570caa34ec4a48943100a2db45d5835d080610043d380bb17913d0e7a18f5b07620ecc1e083bf1eb93d7e00e89169ebb194479b802b0f013cde79b8a729eb73b445cf4f518ffe3d42768c32f08563b427a8cf1510c63d42406c80d12f12e7e30b832f085634ec4a48943100a2db45d58c9f1d0a0d7420184010f4e080c05d82ef0cae2e7a7a8c08b05393d163b789d89e873d447a28f429da32c444a48943100a2db47684f59938a27f430b832f0ca234ec7aa8a9b1812289c2db860b1df53d0e4e289fd0c2e0cbc7a18f551eaf2c4457288de9eab195432b832f085634ec4a48943100a2db45d5835d080610043d380d917913d4e79f89549ea32a8c7a7c3c11a353c4628d802908c63c4451f8a391e1229241eb87810c0e3d363288a409e97079c15b829c9e73182479c4f498ca23a745204f47926a3cfe6048d3a9e23146c0148f111e7e3d1c23183bf1e92395c5104f49971619440154f479e223d161df8f43944e2f1c6fd4f418d6a2d8279fc0290a363c441e08aa308c63cf653983bf1e6f3cdc5184f3b840e0d8279cc12307522fac1d68345068e179426580489e6f194474e8aae9e233c942318f1113fa27c41eb87810c0e19445004f1188c6117430b8f29103e214c7888f35007e00f402089b902920f5c0e984b9061a09ba79ac42b065e20141ae88df193e080c7428d3b12862db47664f3384060a72788c4630ca23cac788802b8c0e18345144001805a00ac00081469e6314e42c94f2f8ea21b1c796c54f0b253cae5348a271e2e2a6a794c9491a753c9669d894918763c943b78a109e4b34ec4a4880512862db461d8cfb065e118c1fa876f14e63c9446f8f2794620f547834f258ede10ac64f8203065e0d74742861713b23b362328467065e) (ReplayFast.packedGroup 6 0x13344954ed9877e0cbc06c813f02de100c2038357053a07ac13649878ca22a6c4e289fd0caa195c22e84650f4a200c4c34c9d865e10a464e4987938a27f44c2898713fe38bc3fb866b0e7a15140e9830d179612c43b383971b9d20061df86550cae185c19780e31bba20043d38087159a26644ec8ead8f8e2b1c3828ead11ae201458e8e851d060d7c1018f029d5b185c1df80e31bba021c4cc899b142627644498651155e16dc32b865515d23ab437d832f0dfa3b640c6842915ee3baa76cc9d9077e038c6ee8ae907fa23dc44989990c2e0cbc717866b1caa3b6420382971ba9395642e83fd065e080c14e8eff1e0a101c469816f105e003c338408781c60efc32a8657065e325c5f18935010e2de4772835e9bbb02b405480a70cd6052c40f88f69003119407183bf0caa195c1978be3133227644a9880111ae20145818e5506bd200632a865708ca2f8c4ec8807102e038c1df865106fa3bb421481d71d06200443b8ddd187e0512776c6570caa11945f1899913b2194455780e3077e355c40e8ef89d5b0cbc1598427040e2c5475686271dfe05947764ef98b6e038c1df81331b9e04140a3804f15293bc612f86929aaf0cbc5dd8b79163a3a141af820303d92f8e07183bf065e325c4058935127a2eec5bc8c3f17320d7c1018be3007e00f40a340638052018c5258a49143a26c44f486570caa194452085b7024618142778a3d1aae1e9c77887c7148d3bc62c787050ed6200c49d87ef181e01442924d578ca229042db81230c0a13bc4b983f508ba1e941ea8069075a1dac522822312a324ec59a869280d316dc09183a91b8e0d1c4a889aa80c70cbc014865100c62a944ff89871546289c54d83c10b6e048c3b78605126a24ec49e84ef16f2303c47d805915160f543e38aa10b1e19ac28e81d309b2056406b8e0d06be189c1008ec71629018e01480630f4e01a45aac0ad015228443f2c66b0fca398a031c3f500c62d5405680a91aad01a6328832f1df2201430f8c3b1cc62b345188aaf0b6e048c30284ef152a3bc421480e51d060d8413280690a493bc677c8c3b1cc619445578a310b6e048c54a860509de27644cc8acd11ae2c7430f86550cae185c1978ef111ea1f1c4328ac70e0a163c574851d07fa137c0b78b07084e100a77cc6fb0ca20cbc4498ef9085225842008403159a2abc14b81650b6e189c3c986c89df3185c77c8a3112da26b40a14ef991ee3bc632886171de22abc4c489c902853bc632a86570c2e16dc091860509de3bc456689d9152a1f1c56387050b1e098640182609de30f04731893512762de46078b99028600f44ee89c10f8e394c4ea414387823be4778406387ea2d540a1806296ab33ec61d8e631e4d050e32889611462050c557496187821dbc59d8e8282870394214845d07ea01641ea85b7024618140c688f707520d141a3810302b2074c335880102ca18b426888ff135624942c787c7132d018e47b81431016276451883d500c5202e1e08f1280c723dc23286550cae200c41981d90cd6018c1e08acd152a01a62c787c7158d018e034806307ea3c747428b551e0d050e23286510caa195c0a18ab1131227243e3880310162ab2497ce2f1d2d050e0a18031005a26642e883c1177e2e620a1c4650caa195c0a183d5135a06ec48cc803101738bc130c8331d2d050e2db87a508ba0fd40a1804312c201044ec89ad0782048c3b783a90c0a24ec1a2834713562cd4284869313a1050e232845d0caa195c4a98803160e20cc0ec866b1c5e16240a181bb94661f1c51741438b6e048c1d48605125e2a5c4c18c6f152500a60dd8a631d0206ec0148a6302862954130880b1232255a785c29d080d0aee216878b05761002739c7051cc9254e233846515d1202e0dd802914c609840a18a551016252448cccfd0ca2295c3038b4b0f0204141d883d7149e204619a8e729017050c52a865112a6295c57886071716293a130c1bb04c2255c61d851a8fb711f476a451b8ed6297a130c1bb14be00a4531814314aa098432a8657146e0f143b7893d11f624ec6078b71126a30244f689b512ea1e343c48425085a10bc28d87a70fb62ba458385490a963b0c52947db85d20bcc137804f14a5146e36886550cae16c44f689b512ea0fd422e846308ca293c5748b070a921b4c3358a5d03a612dc3b38321064a0d141a382b1160223f2130ca5f1b02297c0a18a550f1a1e24216842f143e27b44da89750cae194452b8e9d149e38f419a826115e10ffe11687da84c31dbc499893d15f223ec575881082873a0451b851b1e5e297c79883b9149e050c4aa8c091231050e7978a5f146e146c79883b9149e3c2c4a4894b129e050c7b387a6828719546b7814283370a6c1644143936a119c4f68465100e205c574881f11ae0ee452789750ca21e947b18f47085e03840eb85cb03361d743b08eff07fe37740a1826504c2202a785ca370a363cc41dc8a4f1e5e297c48ccf0b12313cc67978a1f1e62297a4a9c78d0f1210b421789529ed3194478b8a569e5f146c51b8e3d078a3da46268a1f13da26d44ba86510f4e295c37d86570b6e048c302876b126a24f460488fb0f1a1e24216842f0da22044384870514b6297428586a91e5d3da66c0846508ce27b44da89751ecb1e343c4842d085e399e60b88f71021146e4f689b512ea28dc28d8a5f1eca)) (q (ReplayFast.packedGroup 6 0x16fc4c7c3470ecd004600789570c3e0cbc01483f50c9631a45248acd157200442d88631131e189c3e3813300c62b1c2f584d9152a359e2c78ec298d3003c4ab8c3b1ace003c4ab8c3b192e19443258805065e0fd46348f5b143a290c520860903753a862c6873c9acf398c5254c6998d2003a659c6310b6218242f380ed0bca359c0918601099634340254c6992ae30ec7314be3809e148a5ccc4d91d852d562f580d706ba10944004ad3848e0e9a031c19f018a03f2007c0630c96003c5668ab91336284c2d886310c4a14e45e58800931f192c55c85b10ca22abc79b8a31076618240dd87e596f23bea008c64b157218c460a81650ca22abc50889d90caa195c23184650f4a254c79b8a73077e1f1c5638011065e109c1898e8510ea21bc6b78b6d15a61ce2008c63114222764509899b1332004443a88771ade30fc3f280df03ae319c54a47e5960e3b742a28b5480230efc0998631182a16c450889d91426266c4cc8c9d160e38bc2a28a951796013c3d086d11dba248430f87e4801f192c03185c3001e3b3c55d400f801e0f0c3b7893516f232745cc893b1ade219432a86570c96018c1978029002227a44d88a430c6230540b28a3d131e1e9c203840305720bbc2128ae9011e1e84583886d0da21f1c2c483150e7e291a4c7c9b113d2195432b84650f4a023c43687c7148e1bd62c783978e6e1cf416083148023003c1e1876f126a2de464e8b99127a30fc49d8c0f16e2194432a86570c96018c014880b072e1e9c00889cd140a1f1c55b86fd0e0a38bc4038b67151e16b602781ef8a4a3a84293401187862de464e8b9910ca0cbc3188c1502ca101c20184250f42004405480a702960d5c777401185de18c42d88625182a359c32886550cae00444e48a0315d2217414e854115ee078c0bc892c80230bbc32886550cae192c2e186f51ca62ba442e829d001a00440f785ac8deb31a437a87c713a91bd602783c30ca2195432b8ae9100e023c36e8b0716ce21b42c48be3062e14942938a7104de12fc1168502872f202c1e1876f126a2de464e8b99127a23ec49d8c0f16e235bc32a86570c9600a422e84630f4a1bd46598e37139a263c5038a6d0b5e254c3e38b07156e15142c68bcb1dba1cf4335854b061a074c2588767072e1814277851d151d32ce1e18c9d173218c42d88d670f4a194432a8eeb1392280c4a987c7160e2ab42a2858d179632cc39b4eeb8f4a119423186550cae3bac72989531c5e3b747768b070a963b0c5334e53808600f472989c09ddb18c460a85b11ace1e9432a865712a63b7458386d10a8a2f8c3d089fb17953bae3188c150b621194231865518d2013c7568be3160e21a44a98317008209ba756c7c714e131a63e38a9297c704cc02785890fcb149429384ef09b218142f58129033e03f20ddc5b10c62359c2f38c1501ae067c062818506ba02440dd400f801e018a0ddc42515ee1e82007c6510caa195c325832f00521bd40dd8e37139a290c5158e9d0782398c53689351266118c0078af08377194419785b10376292c5198ab10782398c74e8609126629d457c8463199106ee2d886f50c623054312816503751bd605680a90fca27a20ddcd670ca2195432b832f037627ac4b889b11eb6290450e876f1d3a182449a8933127a28e42f385e510ca2be447d8af115d6372407b85510ffa1094214842700fa20dc3d086f5125e291a0ddc651065e0f04731893315f206ec01f8041135a27241c78e9d137106ee1e08e63126a2de45cc893d11f6219440586550cae0cbc0dd87a70806101c212842905de1e8457487fd160e20dc0ec892f0cd6162436e8a928377194432a865708c611944a987fd106e217419787c7037624bc2148c9f1e6610125aacbcb196506ee0dd814394e23a7455640638052018c043c64b0cae19544c689cd140a290c55d8a9d1572021c4058e6312c2050c49e846511f61ff441b87c703b22adc717866a90031b8c3d0467189de149205fc4ef0a4a27e2031c02900c60cbc32b86550ca202fc4f489711362292451f8a391c7a1dbc2318af1196e24d44998bbb16f22be46358e3315d6038c5818ae906be079477f40bf8caa195c30b832f017e0efc33889fd138a2a8c5348c971016118c578893512662de44328af9193a0e347198aeb020e089457483fd10ba05bc7854671877e195432b8617065e038c6ee8087159a26644ec8a7308c63ab457840878caa195c5f18465010d02fe32886550cae0cbc40089fd138a2a8c53483c108c62bc43b789351266003e57c8c6b071a38cc575800d001e02fc1168ae90ce22252400cb550ca2195432b8617065e2004566899913b229cc23183b315e231a421484270f8e2b1c3828ee5900638bc41981d90cd623dc46b8cfd163a31aa400c32f12c2398c4998af91002050c01f80411d2f0e4c4dc41438782398c49a8b791732050a400c3c11cc624d45bc8b99127a23ec32a865708c6119453a89b90f8e200c78e8a711066163474b4063805220040314ed984060d7a400c32f1002292c5248a3f0786325c071893517762de44c3c5d11d720d7a400c6510caa195c0998617065e0efc4008aa5130a27f44e28aa31536325c40585b7126a24ec49e8b7910ca35bc5b888fb0f8e2a8464e89870f4e1bec3828ae91c5e0ff442e866b1db20d7c10086e30ece1a043638345068e) (ReplayFast.packedGroup 6 0x3c014802b0536192c215832f1376195c32a8651140e34ec4a48943181233f45d587a717a22d6450289e5140224bc2db860b07663bea5e8c03f008227344d689c907263c5c4dc4b59865e250c5b6840105de100c4a488051e7a023c3fe8ae910c620b478685a11dfe05bc1018f18940f26ec328864b153a281c1d98ed11eb12b962768680937710ac19789bb1cba265a4ddc3bf13760cbc7ab864b138a3d524cbc3bf19090a6e23187c90c9619444cb8a07125e0a6c4e689ad13723c5c4e4492f940a27944f88f1714010a6e231864b0ca22d64197842b1a7625244028f3d12862db446b865508ca119c4a9880707fa2b9406e80e502de1014497829b1dfe1f5441884c50b8d24be1978d3b0856119c072865508ca1ff441b8949100a3cf44a688fb125d2d665388a2f156e3c5c5564ae59e7a39e2503cf2b1539265e215832f077e26ec4cb89c501c634ec4e7cae506b926ee4fe80e31bb9265e19783bf1eae192c2158d3b1292250c4028b6d16ae0d747428f3092bf13dc34941918b5e050e2d88e368057003c008842b0f0e0cbc01487c90c9600ac71b8a07156e16bc30381431e1628ac74e89cf14da035c23183b30fca0d720a1c64b140a27344c686550cae0cbc1df8f571eaa1e9469d89531292252c4028d6f19fe3a143698edc8057194432b864b0f9210ac19785b1132e257c0158143076634ec76889491286201467e8b6d06ba0e3420180bb022e2f440dc41438ca2195432b864b08560cbc5ac8ecd1a7625244a1880516da2eac20184010f4e1c1404787fd10c620b40a1816f00ca064414e820306c1050e00680bb1df20a72015c65100560cbc5568143076634ec6048efa92bf194401585b10caa195c215832f07ea117423187a51dce050c5ac8ecd1a7625244a5894d100a35bc47d8f3d1e8e3cec0c68f5b0da2257c6b58b4b0f0626ec5108121023a1aac0c28c830c5a150428749bb80561e0c5a58d6b0b62048c0958129030a03f43558c8318be17a24afc5b114d61d9c1a38345125a26ec4af8b009eb7194439b858f144a2a3474e8a669e8f0c4c36a87389e7b00b401783609e77119448c4ecd935a26e474e89c896b327944f88e9d1401050e0a18a2e932f195c32587c908560cbc1df8f57132e3b3469d8949128620145b6835d16ae3a14201840101b2080c0b7882d16b22eac3d3870505393b361df832f1eae10ac69d89491296250c402861f1ade2db45c9835d16ae3a141018e530f4a119432b864b1c5e3b34799c0ab0e793cc61018ecc932f0cbc1df8f57026616c432886550c9627544ca8a0d141e265c5568f550c0e35ac5a5846312a613bc5388129010e18bc3198d3b01fa01f44a485e90566187c26c8b071526162428e4f0b87de3bf63258a2a9c5f02b47174ee592221b5a6abc00311752e7e6078e528023003c01480110f8a292a008c00f005200443e28aa51d621f24564899d142a27746ab895711ae201430f8a970b1e3b945198b9f14ea0ecc7854ee5865e0efc0718c9d1d860d7c26f8caf160539562c786fd0e6d355e30b87c91592267450a89dd065e195c32a86511aae28cc5cf8a7508c60ecc5788efd0e0a3a147418ee49aaf194432a86570f922b244ce8a1513ba355c3d387050dfa2ba41c088b9152e163c79288bd16f2219472a4f25809e3c926abc6550cae1f24564899d142a277423287a512a62a5c2c78d569e5f048c30581609a23048c3058d109e4b3b0c292850389b6140a72ac0e3077e0cbc7418e851caa0d7a783c6c70f2618926abcf250b1e038c1df88f712421cf4189866b03ae355c58388bd1e0d3c96402861f19fe3c1e26f8ec2802300447838eb099ff0efc64e8e85160d0046007802900223c1c79289570c3e1f247978a330c1a0fbc5cf8a75076633fa797cac91e5e181c1334f2f952e013c2c785250ca213bc6b58ab09e4b194455886071e4a28cc74e8a7507660fbc67fccff0f053c963288ab10c0e35ac5a587a7065e0efc79287c915913c9627781050b621bf456185090ece2a5c066804f0b1e149449288bb068a2be41c68a749e0f003c3e28028973f19445cf4ef9865e109c79d4011805200440074c5d8b1e2a5a008c463002219443e28a7514662e7e78b8ab08023118c22e86510f4a04cc2d887c90f8a00445648a751562181c5a58d6b0f0604a427780870c6603f42f484cb124a2a5c1a286ab009e163c29283a7158622ec1118b530d25021e6ca8063182900461eb87c514e9003e0078087149200441d883bf076629cc5cf8aa318b234ec4a18bab16da252467d842b065e3be43d38403080230dc32b82ef18b93be651883f51e0d3bb636d867a973f021c524800f00220ecc79e40119492004462c40879e12003a008cf251da23c945cf400f801e00a41fa8011189a29245668eed07660efc5398a310f8e19440438ef9155d3c9e27c8a949e3b1a04789c9390d993c160728cc49ddb004401480870052003c0088c4d065e29245668aa312ae1f1c7768a310ca22abc50889d913320fd47858a731df33be409183d50b6e284c4cd8f0500d218146dc83ab08fa3aea785c6550cae20147418e8519fa235c1978463071608941148b1d1e053c160918347068a181428489169df316dc3718767068e0d1448b8b0112721af433e4eed92ae201446b898781c6261a775c2010ba23b3e26c8eaa98d3))))) (q (q (q (ReplayFast.packedGroup 6 0x45453189ed136a28dc0148a5f0f961cc428d864b0cae19543288a5914ae16dc529876b126a24ec4998c0910ca2dc457c8bab0f4e01a45278e3d066a0e347198aeb057604141128ae91006219c4b885ff0476287c4b0860914a908ee420820b1c4d01a63b5893b181e2dc449a8c090ca2295c3258a590caa195c4f689b512ea01a43848ae91006232443389711eca0f14027826f0d16148c29285470f1a1e2421686d680d30df42db89ed136a0fd452d823b00d2287a11dc3c5009e08ec17482f304dd08ee401880710ce2d944b8823a8a371cc452f89ed136a28dc233846308ca192c32a86510f4a29644a98803100e295c420886716ca146c49a893b18122dc459a8919143e0f14529804f12e2389c11d84c5041610b4162878a92e30c5c160842d0f151f6e137826d057a0c5a385c91b0e15098608a802914c21f1413042659af21e9a130c11514c2298c01482610fb609924b0c335071a31ac2d088a1817233d23edca5f14aa28dc3b5893317562be449d8b35181e24d45dd83f50f8e297432586570caa194452c8a570b6e228450f89190f4e1f6c37e8e3d14b601a609180690a1618123edc7c714ba1bec50f8a570b6e27b44da83f51762296c783853f00d2293c19a838d18d6168405c85ca80d325dc1ea806908fe1f6a48cc5b712ee0fd422e84630f4a293c1ea812300d218141d68a5b09de2d6a450c58f0266013c30a8861920a1492405c22d1c65131633782270d1d099608a8a5284c3045452f8a3714c6098471e83c5143e194474e8a5684c3045452f8a6313da26d451b802914a61dbc49a8933127a219457c8bab11f619541308a1f0f8e29742c7866b0c96195c328819114b2295c65986310c4e293c0b2833515e22bac6e481971ab509863b7893b181e298c09987c714ba163c761864b0322136452c86310377189c03185ea822b00a400781bb149a3d3c56782610f922b2c1d983bf0762016454c8115154e397413241158b1e29dc51a8f4f159e10ac50c89e113420cbc69d89491296250c4a688d70fc235bc5b688fb0cd6074c0db8f2f1c6e2acc30b859b0c9e331441880e5022a356c5ac8e6484cb1f2456583b314ee0ec41df8a350c1a1e0c3558ac51532163c215832f1a7625240c8861f1d3a202c55980d709f20d841328524853f25a43b342619cba29347a78acf04c22a9c69d894d11f62524197842b149a265c7418b57143227844d084c5053e1f2456544c591ae0cbc1ae80dd1d0628644f089a10b8e20c426288611e410986526805903223d3c5678b57040210ac197835d01ae2a642e187c91596163c405860d18c628d40278d3b1292187c1308ea8901717a469d8949129a187c47d82610cd628d40e98cde8377003c0148ad10f8a06ea2e2c4f90a390bd60db866a8377003c56880290f8e06ea14dc8a1053506ee0078ad1037629345678e63127a23ec499893b181e35bc49a8b7917762a9c4b0880b065e00a417a8793149a2b2c1e08a19134224642e2882f0b8e131426c868112721b2437d896f0ff61ffc456891109c21b6465e496f8b1a152c39b45c581c6166c2ce85c512de163c54c496f8cd606dc0ec88331046199c2b6851d15310a7e1018caf1d4e1634419829e92330d7c2e88473840225ba17acad1149a258437183c1143628644f089a113460cbc400842517960d6c2a28201195e264a14fc66b036e076214dc6810cfa1d0c57184ec84c716742e341bb801e2b4401487c7001e2b440dd8191001e2b3c52683c10eda24cc57c832f053628d41318e370c123a746648a768537003c5678acb00520a6c3188795157a193414f429b801e29341e0876d1276303c1308191126a2de41978b5484c70f043b6893516f2286c4d1832f053618c42d8842517960d7427580d70bd506ee0078acf149a0f04565876d12662be449d8c0f1ade24d45bc802915a228644f0832f038606ec1ad835d0402035c48c84d91532163c293851d04c2098c12d856d0e7a0bd404787fd11462064239838f0bea24be05c8116923306442f587930d01098626c8d67153106ee0078acf1596070c52683c10eda24d45bc8eb7127a23ec49d8d6f15a228644f089a1065e0fd42128429053e28d40dd8e37157a3a743248a7708be24620ddca35038628644f089a10c6206ec3d086090da22acc54c8edd0c9e163c17a8260853f003c5678133149a0f04565876d1276303c5b88a1b143227844d1829b1c6e2af42f7864910021b8c6df8a9913c6163c76184d9097e3b1c33d82010d7a389c342831116dd0a6e3188800823318242f3402b8b6218c42f340118da61cda007c00f065e00443c3842b005627a44d8829b147e34ec4a48943129a235c40f880516da2eac47d81190c96100c2008651186e1e9c0de82ef14822ba41fe8a430b6e059451f86270c5a154c322818d163a05ba08cc32f08ce118c2328a390c9619445218a411e2e2874071811906b90a6e0158011001e00a414d829f0f92291a14fc64b148616c44d8897113d20cbc7a98651186e1e9c32b8a410e0a1bf43038d6b1696201c5228509020a2d943b380cd11d6078c1a2823714720e4c14f8c0910f90a6e015846314723d24015800f00521f24523846508ce26c44b989eb13d20044099864b0caa19443d28a431006290443380870c5e18cc69d807d12960acc6b783150e7a163c51e402b8022) (q (ReplayFast.packedGroup 6 0x3e8632388d09f2b1f143bf4e798d6639e2619c7c118653df62cd85f6986b1c9c3da499b84a20c1c7ca40758f6a1d0c3d7407387aa00de09187d6806b1b6c341401987aa04ba00bc30504a1005600b8015003200dc4cd8f7d006a01cc03a8fa1186a1ae4355802911ce0f5c23a83a704a2028418382ff0ece1b3c21186230a853e867d080371f4e266a7d5c30704a13e9e61a86ab1f4e00d40398fab074e1ddc3d74fab802e09447d4c3070f693e9e01a83db1f4b1efc6224fa1890200d2707c2b10d9d25ce3e08fa080731eec70740378072006400b8015006e1dac49a8c0912e61a047c389249f4716bc3b34fa189021eb27cfc6a90cfd3e7619c85a111293e6e22383789f3316742e54f978b1e1cf27a8c6091ea13e5617f86c89f272d9411b4f91855a12342114f1f840e3c7a4d1c6b30f05236e07188db1921206e0a3881b071d00d600b8015003200d44d18651125a00d44d180730032005c00a8f8f8c9633044684f8d939e1e2a7c5c24f0d4d3e1e36887889ea711ac0e0838c817702ec0b6422588620892679c46b02160e3266cccd90bed2efe3e38cf293b718c44bfc5b10bd525ee0b1815f03ba04c24bbc3b71a35028e442838e806b028c01a897a892f16745df40358f56005c00a8019006a23f43df891713b61db449a8c090f6a006400b80150f76249423d8d3b12fd00d60398035006e0ddc1bc8f87092e1ec2051c0a31ea625dc2428f870f5d3e263ef889908693e1e0398035006e0ddc25283789ea725ec00c8017002a028c7c18917090a00e401b83b70f5e1eec7a989249f0b143c3024f83890a36725dfc0e3177d3df60398035006e3df2051c7290145307611683bb183a1db27c0c47b1eff110420d49db80e60ec41db89db12ed3df61f183769ef710ec20d4f7985fa0ca259dc3c316753dde2c78f759c261cf2039c97300e53dce20682b080e7006400b801500e6249270bc31d061501ce70b8019002e00540398d5f122d3dc6215887a9edf090423e83ac9edb36043c54e17807200dc70b4f6b88d22bac3d34f69855a1b227b3c6d11a393d660eb866a9ea73d4c3b74f558ed63d4e49a8dab98122f5e70b8788939718c432588d086cb2f5c6104073802a005c00c89cb124a01cc7aa8075006e0d924e5c019002e00544e588fe99971bf46ef49cb8032005c00a8c350d6a009c35588ed006e01d40398f5515ca1b442c78ccb0e6e272c37e87bf1345332e00c80731eaa00dc03a8ae50da2343a4e5c019006e01d40398f5515ca1b4439b86fb0dfa3d4a4d4c3ef0f05262e34f89838d4a1c9412743658dc62b92039c98b002a005c00c807306ca2492051c72701450d9632889a30f6e1ebc23d848113960d944d440739996262c3b280730032005c03a80150f0e19146d5860d13063d644784d698df635a27b2c47b1b393d8e24187ac9eb300e400c8017002a00dc33f86810d561ae435a87750da223b4475802709f2013c2c785250c3e248439b86510df63d4e3d589a2999700e401b8ccb06760d0c4bf867f0d7200a46a9c7bf1885332e4c58ccb0f7e3d8a665c98b12f6005400b80191aa624947a984251eb225dc1f1877f13061e344a48ccb1ec719444d14ccb8032005c00a8cfb0d561ae447688eb09f208b466586929eb720bc4a14f59802a005c7a9898b069e0d3420486510f5e268a7a9c017002a26a41a68f5313463d5e23d87ae93530f8c4d44d539aa6268c7a9c6511315354e6a987b71eae1e721b2c9cb06ca3d4a7abc017002a1144220834c9eab1d943038daa9ea7272c22889a89e931b9c372807c9e8308b4336838f02221f5279ec0f906e93cee21283789b0b17dc6c286909aaf13e40278ca51aae149227ec4fb09fa2bb279ac45708b201f25e7c79b0f3219f40d78bce9e6716745814f31883a0b3c2114f2f871606fc6fe4f2b8e6e2e843b64f23843a19f278cc48b08353c5e10e86e70dca0dcc1bb81ab00f93c361e883a69e17010c5838ed09e0f2be4417838d071619b4083810b15dd2efe215835d177e172a77dc3e116e93be639587b49dcf1efc5e34ee5839604b2768c56d1d9b070c5744eb7871a0bc41c74ea98b4a13c42fb4e79848a0f6c1484ddd81b20ccc1ae4dd38f923d0260dc5e70bd206bc60d4b4d9c5a2d326bcc01d003e011a678c4eb19e1337e05680a71e45153606180fc8a5b14b42a64b3b81c6325c59d835c999307a41044cb381c6051a642c66d10612f4616a832896df1ffc7724b5b9076253a073c16b02ce039a3b1cbc50ec52d662688b558af21432569cd6f0e6d281e0568f3293c711944ddc7050f4d25ce01b80391d55014e3f7805292e309c413682e5062d099619784291e31097621284b480d30c342584029805201a43e4806904c2045453189ed136a25d451b802914ba192c32b86550ca2296452b85b714a6163c4b8826510060e044b088b91292252c4a18c0919fa187c6b78bab0f4e1bec37e8a5b0b5a287c7b48f350c16293c2fe85ff066a14242858105024204741c98ed511fa09741558dd30e7d0996382831104c925c62c7865114ae192c52c85b70caa195c4f689b512ea118c23287a5149e200c78b8a1f009e25844a4894b0c3e35bc76185250e6e136427786d10bfa1dd433d49618476246628d87f711931b4c3c4451b885e1e32179c34515a508ee21682258daa1e2a034c2610f0e) (ReplayFast.packedGroup 6 0x1cda56cc9eb1a2a279c4fd8093012202541d88ad90d6a1aac3bb8a0f1416163c1f183d71daa27cc5cc89211b2e1cda5ccc22d065a163c027885319fa187c137826d071e3b0c2928311040612fc27b900295b32b643df877c95b3024c1f183d713d62b645078a1b005227dc6a084a5093e2e6437d86fd141640bc3504b9993f6163c68a89e7072a1cdc32889211406187c5cc8ffa9a832fa475e4d158c1a345450786b51a6f1f2473a4d15812a024c0488d411daa183409989fb016202bc2c790b507de286c0b081050f061aac50586fd0e6e19444908a030e9633f468a83b31a6d42d63df8e56a1670fbc83050b189020e9a857c4d11b0542b63058130a1570abc3645031816602c4037806d206212ea854c23d074d429e38987c1214b11ec3d650a38b7616e446650a1865a0e3a84fc721213b12043da509b8216052284cc48119b9400e4d380a512ce042c0838aec8e1f400c3875097890231e284ac5990ecd424e22087a09a2b0cac68a832d1d1227ca848c42506c9423e24a84b0909f213c1c7508d818e1d9a5a8c32d16a1422e72b8c3d01f9422601180fca10f0efc3a55085816602c425c84bb08ba1094471c8e30f4d42060498091012a192c2b290810c4d420e2a4866aa103150483b507f86763c3283ec343198141ee2df85bd119941e605980af052a07cc1495077812201b483b8021055e061283bc09300de23340c182b0a0eb134428750738b761d9a838c7050e7941be12b828aa0db1b445974d9b8baa13a46cd506b934e02945b950698e5e1b22833c6d11b4141962cd8d50a0c7137c2e35061816202bc036816302c2030c0814e49875239241d6505f8cf61a0414286bca0bb1aac3bf505b8d5e30c282cc5bd0ecd415e38284690f4d372e1e98dca965316fc5945055842e0de2829c7090f4d301626c8c0497e72fcc7cc5051840209b26c4c6250a823622827c5b70c4e18942a0904d8ece369e0688da706922332825c5410c4941263568adaa08f133c3b344d589aa150c2df88cca08b0ddc0618dbaa0870ebc13f83a8a08318c42e9503f8306108281ecc09162140ee05a80b320731c4c3e08756a06f16746a850358f8a1e62819c1830c55324e05980b1192540c625c847b08b53456196832f1a2a27ca817ce09049d40a62f7837d07d602c40578091205140b605980af048a0f641494ed986623b62815c5b31e3540a60b18161018604c26d6c4d91b59409e58b8a0ea04b1b8c50b502381f2179a810c23f051d21363af835e846b023c42682349bb302cc0588dd8a03f1b9427386c70afa135a80ec4752036067c579501b87960dd280cc3270ea5405e22a8af6a02b1aec1ed877ea0270eac00b83a8a02306b4639900f804603fa806c2af0d9940161bb837303564012805c33d06e64026221844500f9401e19f837706e619f433f81ab0aba401616e807ca0070e0448d500186920d2c4944fff8e521ed27fec2e713753fee2d786070bc93fe62df85bd125139862af81af00f916a62d48e609fef0cf479e4ff5833a061a7f9c6b11fe3090c3504fef890a1eba7f6c72d1ec53fae4f9801d0036007c4944fe9867e0d047ee4fe786820cfc4cf833b067a360c26684d10d4e2ee41274fe58a6e1b327cecf9d066e1f525f6c46315e20e2c37d8bec9fc7279c00e801f003623c27d8c7651f61202e555880b14f903261bb80c91b753f6e3238564969b1c8434f4015802a2d3279ac0151e6935e600a8d789e9300547a44d3d802a34f2727c0151c9d3c5e00a8f16979f00545e74c1b802a306a6bbc0151aed3ce600a8f389d77005475d4ed3802a3b4a779c0151de5389600a8e2498ef005463b4e1d802a3872718c0151c61026600a80989b6f00546db4097802a025a023c015008d26ae00a89aa8137005404d4049802a01226a7c0151a9d012e00a804a933f00544cf4dbf802a36fa587c015161d314e00a8c529b7700546dd46f3802a1bca636c01518d92f2e00a8bca98df00546374b15802a2c525a4c01516912c6600a8b1880fb005403e4af7802a2bda589c01516253e860d781a3083d3e3e37180150eca011c0258f8f1fb618c47d04fdd802a1d947ee4fdb8f323f6c3d04fe181721f3a7efc5510a853dce1678f729fbb181c6a74fdb802a114424d84a5088226aa7eac2cf0d99309637d86a69397005402480471396309419d83aa984b00547e887bb0f8a02644948c2511ce1b8c7ea8fd7121e245c36486fb1fb331345784fd7859a0ac27eac0151fa21eec48784511396011c02583730eca3f3e3288f8f8c0a24b2612cfd10f76243c19e86511f1e24b24e5cfd10f76243c3e289171fa6009c22883b107c20f2c24f89290ee624cc5d58fcf11ce200400a833d184a025c46689cb0346061c20d8b15059a0de27e7c0150092012c2318af117621bec7e749cb835a272c07f4fd38f8e3f462288b869d9b0edc19683a48acf159c7664fcf8d4e23b27e6c1eb046d3f2e2b685f69f9308ac774868e821b04340db81449c230f4c23a8e109f8f0054024804706560cb419789291186239a7e2c3d307593f0e35d87849cbb39745ab4fc18e4a3da27dfc1cb025d3ef60e581869f771ac41c24fb999a60d7a7d3c04f1f4d3ede09583ae9f6b08ac5b94fb38f4600a23a7c4b509621d3c3e54fb1874e0eac23f812e9f5f15d42874fad84460a427d3c4f30a45))) (q (q (ReplayFast.packedGroup 6 0xecc84348e5982e31fc36888e50e6202cc058809300de1a046548a1b19721b240fa82b108f6428c3b3840d067a12c4142893899731a041008769016602c4049809100de01b404a87210d7a417c10e82111daa40c485187a90962109422d8ecd1af627ca654c5ef01a6024c04880950c96413c2b248e58e6217bc0698093012a1e1c1ac880111ca1144220872f13ee1ab41304ca18046061263fc9210b1e17bc06980050e6e285c37d88e5812601bc37186c910021a040fa844105610e7e49c86c885d319ec34082850c1e4182002cd5511ca001464c8a0e800b27ec63f8a030b1e001449086510e6e35a450d40058b1e239465089eb18fe280c1f1800513fe166c1cf89a7014a259c46b85cb20c6035c1ba84250f22252c4a68d6f11f632ec39b866b06260ba42b88653032a2c2264cc6b5170131fe00289ff1abe284c47283e3073e1e244a488d70ece166485185cb042e32a2472c8e50f1231fc1d880950126024476a800513fe1e1c64c89f3076a0ecc4f389eb20c2182c6cb8b77140532661d880950126024476a837d1a7e286c64c89eb077e19443a54c999a7e286c6e98a0f06fa250c5d58949100a235c05980b10d72333c65c8a0b04021bf43d3865108ba1d2c25880e3160610943b0836098ff025404980911daa284c6c08d3b0f2227dc2128c9898c302cc05786ad18fd23965738d1d1426025404980911daa0e7c00289ff18c2280c64889e71a821d9c50185bf07de2b6432888e49a83280c0498091012a3f6a630c0950126024476a839f000a27fc63090951605318668e8a13000a279c30590b2932f418c26d8f20873f0e7c6aa478f877a34721d0c42b1f190e7e195800513fe024c0488095073e008401180c7069603341a0834713ee3b544f9842b0f1e252440283a113ce103e07183b506b90e8605880af00de05640ad83f10ef608845a3439f8f12252c6b7839f0d6a1aac50789fb1416163c207439f873e0cf44fb878912862eac19d89f30742024c19f824f1702283c1f1877f0f7e286c57886fb0dfa1a84505439f874227ac00289ff0126024404a8ed519ce0e7c4f380e31cea408433f84d918c20e8467389eb073e279c00289ff012a024c0488ed51cea408433f832b077e038c4d38967132e366c46f842b0862080c4fb83490686233412789f3097a382c46988d911ba2be45b88825099627ec352804f1416051c11681071a820e2c13787dd05ce21b418b50218d6a1aac50789fb1a82282a705c0e3134e02944b38b031c16174273ac3bf01c60cac4d380a512ce235c4028b030ba2366c46f8e0b995e137c4fd439f800a1e1c0368103016602c4057806f07de056456c839f068634b622d84b095b301b408180b1015e024456c43a1800a27fc03680b3016202bc0498091012a1ae46508ed502060fb414a829304021e244a488051b36279c1d08d2c9b370cac0718d0706c20ed421589f3068627da1d0c3a102b1365e65087bf07da40c2696c06d1942040c05880af01220fc456cd061215a0562147c4e90bd500166af8a13072a34b456c80051b2e17ac2f380930d7202cc05787671b360a3c12b83ed05250a3e05980af042207ec1474d978d7216cc2da88cd07da41e2696cd5f14262b646908ca100da03f42da908c9a431ae46cb4ca18d7202cc0578ca0989711741c64b4381f22c5e1f2837695bf03e430947e38f1234b44a4400595b21ab45a18cf915be008c27485b317722c5c5098c4b140600143b38d210bd2184c816834d0e421f8c3d54d218d5a01b407e85df205a40a44f9400594260254049809117723b54356867f040217942f5861301ae40b400289f2989701b462585e50bd6182407e4b17872a3fec73a4adf96862b64356809515be14345a64adf95b22d0c67c88cd15be1ab42f780d31a42284c58b8b4c9a4342346ca4b1795b22d0c6d384ef0bde034c12289f319f2233456f89fb1a421dbc49d8c0f162e283c2c7851d09b242342f54da78d5a382a67cc6ad016602bc108902095bf1ab404a85b50b5e23342868ade96872b6404a8cf90b6616d42d78d5f119a14345a18a1299f3286c56c86ad0126024404a8767204e3b546d38023004a33e44fb834d2006333c81689491426279c696cc3b192d33e650d8767012a024c0488ad9204e3b54356834313e61e244a48c3b1a5a33e45094da79b4e024c04880950c961594328902f81a63052813ccab09d22ee2650c21d1941400e215878a9d7b08741ef8372800b0edc0024e75812a0e5473a85eb09d223342868b429ceb01b473a860d0bc22ee407e4e758d5a01b45fa8bb507e203f26cbc60d07e21e0a6c9c34b0ecd34b61ca86511406365430387831a5a2d2a161c2c3057e09a256ccad91aa934560fd876695b327ac56c8d9714161aac68a84ef0d3e181c6c98a029a2b27ac56c8d971416409c4f58ad91b2e282c355860713f634544f3804f012602542c785250c3e248439b86fb1cde1a84286802509d216cc1278ce31d1d365e3038a0313f634544f3804f09f2365c507858f17be35026cbc9fb0c0e280c27c8d1513ce02d405980930122025435a87c91ba61dfc3ac89f307620f8c37d822d021e3b54349832d19af028c4854ad993d62b645fa8a0b19ae283c35a87c90f09335e4fd8d1513ce013c1ca858f1a82187c761852509b2335c7fd8a029a83163c490840f881e) (ReplayFast.packedGroup 6 0x283c2c7876b1276303c28e8fa3140613e4505872105d31d9c2d8893084c3045450b80050da240ec069425f9426045405784d901260244036809500e227fc2768645099e13346a8859d0c4a159208ac0d304be284a069ca1b193602944f7809301220254328864b140615942db8d88814b284c1a780a5142e097c56c8115141e034c3b54115942e02d405987c70eb61adc13089f708822e1a069ca1704be286c56c80af012601bc03880d30df61bf43648ae3141613b482087a1088227dc1588cf904c1034e4998bab142e097c50d8ad90126024404a864b0aca194450b8a1b0e62280c06985b70f4211044fb8af104c227cc630811484bf02bc26c8b3704be2b641ac425f81a641043b789ff126a2eec66840a5942602d405980050da20ba40529039141d029600286d1015e136404a80710b1e1dac49d8c0f0a3a13bc05286fb0d921b1c57184ed0a8641dc12f8a0b09f240ba12fc09300de1a9c6758da8814b001436a86d30b1e1dac49a893b126630245bc8d6f181e2cd457c873d1622163c05784d90a3a15b42778527134e0294049809112ce02543ff87f7160e211443687f1103e200c76883150c9a194c0e083c11d86097c2b28a030722279c2db89f30246181240fc4ef06220b944f580510786207c50586ad1699207e4d3896709e61a3c3af866f04121f3c3dcc0d906bd13567fe907085d3286c057809301220254328864b1406034c2b285b70c4a189c266904c822b024c04a8a1b0e5e1b2484086c68213025401281f30a1a1a92057c0af15b219ea057c11514060ba45098395015e2b6434082170126024404a86470aca41ec6c440af85d2284c08a8a030f721ae44f586ab141613e44d380a500de259c33a8ce7127208840f99095015e2d4c00185f70c9e194c08286c90df61a34349866d045a3a544f981091a060eaa057c6ab141613e435a8a0f0d7227ac04a80930122339c84a867500de088401089390b1e02c4057806d1176149402789e709aa242441c85f70c8e04142b287670b62040c0ac877b02b5135627c858f1176149448e86c90df63bc439e42e9822a280c17486ad0f7219d45bb809300de025403887210d921b1c49c81f505620cf426a876685d30ba43dccad90d010ba63dc87690d7a0454501821d04ee0a141748b77012a024c0488ed5076e27cc05980b100de01b459b84810ba634b2174c1151406282c27c87b9141e163c04a809301221da435e821d1daa1dac49d8c0f0a4a24d45bc828504ee19d4100865114360ba44f985d313ee2d5c6438a168ba70d0c24583a685d3025404980911daa1dac49e88fb126a2de43b480b301623b34196842506be0ba450b8b5713ee11ec25842e99002174c318866b05d204fc4f347b9822a280c50584f90e621adc36d89eb0f7227cc1dd86510d0208043b9822d134e259c49d893316e22cd457c86910d261d7c33785711dd21c347a089148f731b6c35b81151406024c0488095103e194450d88571daa1dc449a8c0916f21a041008ce712722d8c50b87b918852d8e5ab89f719c23c6242bc11514061b6c0498091012a1a0410b8fdb20f6338a40fc9eb1406024c1d883c113de0cec340821704a20e9c2408b76822b045450786b50d6e1aa450989eb0db6207c1d883c1078a0eec4f789e713e60cec09188e50d0207cc809481f822a283c36d86b514261aa450586b713d6024c40f89ef0d02085c128885711ca27cc11686db0d02085c8518b63020a1dc44998af91b192d8e36d8681042e428c05880af0ece0dac1b3815891cb0cec09183cf0755215e36d8681042e428c1008a1313ce013c45a822d19c627ca40fc115141e1b6c35b881e9043048c1ea8e48903f0d3c037868119ce08843b385b71ae104562f780d30126024404a88e514261ae43558ffb13d6282c4ff881f11ee24844ab88571daa305c08a8a0b045a025404980911daa0cb41be882115b31b4400290249043025404980911daa27fc0378b190d020084100874b13ce0fbc56c474b809e2ff468341158bde27ac04a809301223b542c789f30e9604540278821181e149427b8d3f14361bf400787a70e7a070c173906a90af17bc0698ffb141627ac049885713e60cec1e88ca690af163c4d380a512ce08b45cc89e70772013c5b18a17000a1b4c36a86d10cd61a040db81d704022c1c1368857171a149427b8ae90e0239925ccc3e91dce286c37e87a715e231fa40fc5ef01a623945098ffb13fe1aac50586b913d602c405788d719f62e6440f83b1195208b41dc89e71dce182c50d81630dfa035c347875d0b9532a61d88a0b012627cc19d8ca79a2632e410b8b631a7e09448098a17143633b437e83751b7a421240fc8e514261ae435585ef01a63fec5cc861f19fa214c40f89ff141627ac2c78ca913e61d2c19d83d11a26013c76184df09b632e4100821704e209b48098313044e0414653814699730cec6dd90450042404a654c6ab14161ae44f5822d1952279c027826d04022d8c3408a170da20012654c6b913d61aac505822d016202bc1f4860b02c204141c78391066a31fe22e8dd913ed2e6667e881f13fe282c4f585ef016202bc049809100da025476a8c17022a0cb41168b99071e279c082860b02b6335408186010046143a08ac9eb012a024c0488ed5182e27cc3a580e3009e051c0828d3f07ae1f5c08a89f6982f)) (q (ReplayFast.packedGroup 6 0x1b4452b82170d02176c1bc42ab855600727afc5af0b622aa43258ab31c471eec7274b0f8c962aca2ecc5d908ae116471145d98eca0de47af85d91e912c360c885af0b6a16cc4968765161e2c327afc76501f60de2587c4250b5e2c3c7b78f5f126a30242da85b30b623e04225878d15613e064968c531f653dbe2d785b50b6624b42d8876500f201ec712820103e607d410b8fbf14ae10947668a6b09160ebc7de8422961f16bc7af8935181216d42d9892d0eca2c3c7b78ab11f021b443c58425161b0abc5864fbf8836108424781869f031d942d885b50b5e16cc4968b0f1f021a042758fb3855e1b2480687270a853e7621f843d00f93e0610081f303ea085c52b847b0836108c212843f030e3b340e583af14d53dbe58787651ede3e027b9c44b089201f2711c07d15ee388a587c5af156616c47af8933175624d460485b50b6624b43b282af161e11743d386fb0d921b44371878915612c3e49682af0836108c58784250342061c78b809f013a072c806872f1fbe371c3408a6b0402085c7668a569edf16bc2da85b3055e24b27b0c2af03fd3d7e3b685af1ec229ac1db8f5f14ad3d861d885af0b6a16cc49687651ec2295c1e08a41047a3d8a7b0c3b10b5e16d42d9892d0eca3d847b1c475074d3d861d881f316e93d7e1d883bd145210ec7fb4c518f4e30dc6284f4995ee1e8220bc4171aa93ce638a87170035001600290169cc300147304f35800a4012796c00520153c860029006802b001400a4f19800a3cd278bc0051e9134f60028d3c9c9f00147274ef3800a3c5a5e7c005179d306e0028c1a9aef00146bb4ebb800a3aea778c0051de538960028e2498ef001463b4e1d800a3872718c0051c6136de0028db6803b001400e401b800a006a00fc005003d36fe0028dbe961f00145874c53800a314a379c0050de531b60028c6c98eb001463a4bcb800a2f2a637c00518dd2c560028b14969f00145a74b49800a2d2202bc00500ad1ef600287bc80fb001403e4af7800a2bda589c00516253ba61638f889dcb167c2d08aee9da70014059801b003e007402586a29da30014319862f00f93a7e07c81a703523cf43b285e69d2b001402b828a9ceb06840c34e65800a007c7af4e0b8aba157c2f54dd9800a0874791867f0aba40126decb5315f232c43af838e9b5300148044d9b85ba0b6c1bd4d97800a007c7b04a0f800a0eac3528a0f0d4136362bd85b70c5a31943128d8983462d8a6bcc0c3025935c627b85830a4935b63948f629ad31b3436383030561356e002801d0036007c4734d5586020ac26a0c1ad06e934fe00287c518d934b61f687c91f85344e2bc84d10a85340e35986a099f304a41d74cf184223882677c34b069223f2676c023025d339e39687b496c7072c5b14cd58c5a333e20b86cc995f0c2418086c899571aa43504ca982f61082653c3bd149d326e2c387368177186c0de80ba99271c7c3d54c8d890a120c76a4c87824e025a63fc1cf01a915ce2b98f2c98c3118c19a8392989300a45284c17848231e25feca51066a293a5f6c59b17333d6c3c44b898c5a18940d1818496ef01dc3224b63819606125a6c005003635e259bc61f0a392b662be86c69437068c2ad8644942f09041d34a13800a007400f801b1249283e0e787bc94170c1c059c0050165280e19a8bec8a031d7428049f7869e27da4ffc2591f65003e1a7800e935f0d1c4d74641800a067c03e463d8c7a01e432049fb8ebe3e724fbc259005113f602184fc93e70d3c01449ef805e32ba14dc6db0535003e3d1800e93d7010474a49e78a5e407a24bc32f092d269e0548d5a92cf264474f49318dde33c248ec5af1e71245638e8ff28acf02b42b3490180863b42466c7210d4d215e1e98f6e903f0bfc6d443958af241d2174c1fd1ee509860fa8fd684bf032c7724115800a007400d801f11d904260658fbe81a7001400d801f003a267a05ac005189102ce00e8ed28163209446e40af88821e72002c00513f5029619a838e812b0cec1e590b08127118c71940918042085c6dd407181ae1742037c4cf0b5e13b2036c4251d99001656c8005016a02cc03686b5120101b606980a5012601bc04a806d0e5e01c436481fd119a0d2c1584071815e0294069807109da0254049806d0e5e0254174406d815e01c406984ed014a0014355867d00da16d43b38395206a0242036c6ab072a01b446682170212181c6ca878307de03f2048c0b30162024c048806f00da32ac5c481f7044223341f6834b08b6423a069c0a5000a02bc05980b1012601bc04a8025099a2b6406981150f922b8c366872f05623dcc355833d082619f411083ed0961045682380ae81a700940528005015e024c037809501a62b8c39786ab0efe19f41f18c110441034e05a80b31ad9029600280af014a009426784cd0ece1efc0698ad90d99034e049806f05623dcc64940a5800a1efc5708395015e01b403884ed014a034c3b28ce7022a19cc1ac90310ef6179c063908a822b2b6433e40d3815e01c427680050f7e034c3be85d50ecd034e0028d3f13e602540498091015e01c427680a51daa0cb43df8ae113d642d44f383b909b21ad43558a0f1416163c1168ec311762be41c78fa3191902963df83e3187a32ac3bf85e119dd001605784d9012a284c05289ef01a6045450b80050da2097c2748cab04c2) (ReplayFast.packedGroup 6 0xbaa8bdc029151145e619f83411a9d45de53d8aa7001e29528bac1ad035e0de28b1c09f22c5451e1e69146a2e729f40878a22a2e33fdc871516fa2b200a48b6ca7b2226354288bc33b222d31b63dd8c6c97a72f4c668516b879e451a6f0c2a51bc200728b4cd0d039e073404b834701a9459e60490f514bd45967fb837aa2c7028424a5133868a0d1c04d42eb85d618b287ec7c5178d0bae0d181cd0309005600a82eb0b62305420a876685d700548ab82ea999f36a41bc42eb999e18a200ad16509d243f489984d90cee13ac2d88caf08ba3054312916302ca061429f88e7031a01dc0d08d550f421b2449286fb05d6125448780151daa214443289550f4d0bae37d916311fe011c024804b0076011445286250a7e117463288cd0e2624b408a80270ece13e4195858f0a3a22f445d861f10ca2d4c490840708061a4c32786530e6e0bac15c88030da61fda8b2d0fd209645828b1c5bf15ea006a8b0d15709da01ec6b450338b7e40ca8afcacf228a1db28aecff71a170d04685401586760f2c00a8372a17f0cbc85f515b8c0a17f4305825ea2b32a1456789ff1491455e2a884cd09d945565688ac3159a2b245308a3307862ec2405ca6b101629028a9cff706f145465428a5f065e100a8a7c2df00f9453653e800f14ad452e000896ca187430c54b51499256354448b4c4d989a44aa8a3c33b06ed451653b83b714c5450e2ff8d6b22832d340948505009544fe265850c8aaf155c2c9513d8036009a89dc047202532b65678a770ed60cb46565139867630e289bc625226b16f42df809aa23b031488e51238b7a16fc04c50fda1fa448c8998caf003944ce0e68c14a24743f401291230cee44c400e81810c5214e4276513186920c1415481fea25f1234247801ca24743f4891512d805238fc542512b8f4e440c37e9104a2532a1453d8b3b1445449e5268acf14c60f045268ac5159e0ffc53b5123804a13b433b80790aa2448c892c1cd0c51448e010801d016a0614180862b0eca07fa890c4930922007287ed0fd0b622bd288fc029150d084e1a2911701f6084c03e511d833e0612428c32f10a1446e5638abf15262ab43f3c4f90fcd345668a86a6a1fb14fc87e511182be05840d28102a1fb43f4888511997961e8288bcff7222b0f2c1b9511394fa166c53d5111813e00940108629030a01e4276510f830a18a224ec49f093a1d5a886c3e11e79442e5678d51154d44261f38f80a20f099c56851058ca22aaa881cacb2203194455650ff9566334455350fd8a7e403287dc651155d43e619182dea1ef00942768551201943d643e89350ed629cc5188b51155d43ce225807c9e0f0ec41db83ab1fd53946783882f08d23942878caef071543be03e85391b6d43b60e781cb084543ae03c807b08b5416e27784f920b62b12874c7d121c9439e0b18e1900b1412e2de904aa1cb117c2308ae8a1c708741ef837aa10b00748424f9b867a3e6a870d01f06f1437e66885c70b3a2aa2803c07d1fee401a86ec767067e0d0402550db8d3e1a9c356824e824f16ec0938604a1b31ab486bc211168d43561a0833f214530166b78c0f0e6e301428e50d384320dea868c5fd0bfe142c0908b4ca19f03e47a850cd8d5a1a8272dc1671cb5432e182824e8db301ac48986d8a1930d1c1a28f8ea18f24d449d8c091ade2c441128edca18b31a404b50c39496420651989df1591413e840904f188542060109081218612442499060a18742041a387b50d3a33e2827d04f0f6a42546e390a30c0a40943b28049075d413e24884930f52413c83080d3013642dc860c3a30d4d42fe215900316b6100a1acc345012d00161ac80050f3942f609190bb87aa0eb207ec5e9136e03f285cc241075942c61ec90b0a16f007c2829024a167124c09283aea163124c856c11f0759428e284804aa12b04ac8144fb789263eda847ca0b0d494236095847f075d41e6285847f08fa41e2845c5090d4d421e23a841ca10b006c00f890ea10304a42dd8604a0ef41dc1d5507b88fe02d419d83cb08fa2d341d55079803a418283bc6a720eb1c943918b4ca0e3210c3fd47b18e321f043d8506b8a8235a2830c5090a16006c025504f8496007439588bea09b007c00d801d125941061268ebb0c0940ee22781e0a07306b407f4a1786760f3450b5031878a013c45a502f85a60ca2816c21706ed40a6395872d1699409e02c860f02bd40962dc8604a043122c3da501f86820cfc487501785f20ca2805c55f0f8a402c25b84b303520fbc03e82d11bd6107a805c55f05ae01f47d082f70dba0ca2804c3d50fad33662cd8cd90ed5401e07a8374a00b09141d54ff7889e113403e4ff39b2a3fec0d5855d00f93f0e7e186269faf16c460a8fc38c4a05ec7dfc53900f9358667e88310cda35827dec5bd0b7e23b27d9c6071ad5241e22489069f03083c1b94e718d4239c43524f6f8f8a393a7afcce106e52c3649a893318122eac4f18b0d0cbe119c2edc23b0bb52c364998bab13c624d4604823b186e19842edc80312310e6e2d7839b156616c43258aa8873716bc2da85b3125a1d942ed894918761db41d88b0d14d612041d383a9047a29041e083c514ae28a407c839a961b0ec42d785b50b6624b43b283b7077a0eec52b8a29148203e456b45db8b5e3d7c5588b0d14fa16d42d9892d0eca1e343c48d3b084a)))) (q (q (q (ReplayFast.packedGroup 6 0x24ec499897d137a27d451d8a5115122a0c5328c091ade2eac8638f471622415c3698c02a29f368c60a46c59b4605d4362914ea39b455c8b091bd0d8e46647bc87cb239712dc0e28628a35f01d44b480150d7a36642d884eb235e1f2c1448767182a06746d242898e9e0a2425b51af8b622bd48d78c14a39303dc2f3431b85420c6c16f519d866a0eec8ce51c592d201d400a91c50d7a36641e984eb0f9612cc191807d0f3e30528e3c04700923f128e2c075002a1ab48e085b119c617128e0cde522ae45848de86cd068a465e8cb8628a34b46bc88e4c2386760f341b9496980ea0054212896918461ab46f291a509d63fdc8968bf9223d469621284d922ae13b48de86c700f643ac3128f790b3216dc314910b0f9646360e284b907c246341b290faa2370b5422d4c2380ea36642758c22a21f1e345684c238b621894313853f235e308c3b34f43876e3c426ccd15709da458436391b500f20084887809f0e5d308e0d08da492d301d400a89690d5a308c7fb833b079615441d386990d8d308e87584ed0b6217162e2876692d3005435e896921d613b42d88767177b0d148e449699fee113419d85510d9a35a40fc8c788b8b25a41a2834711ce003c47e40198eca465400c85c4974f29e45958a808fcf294c5958a5a8b8b1d941d780b3238a012203acc6d00e9101639e82c10e6d01d600a91c100ea380c2e285990eca16c42db85bf0fce025a201c4051e86100a3f3c677002a136427686bd22ae01e4366862916c60a5c8cb8165038a1f9c5668ac915862ac46cc8a968fcf183c3f38a9515822abc5518ac70b1e13e46688bbd0a391f9e3b5893512762eec6048865181e1f9c5fe91c710b6467c6688a7a90b734ec53e47e787be46dc04880d702c2308c0268a8b174e2a8228fc51f0d2517168e0862702fe025c0ba86250aa201f400a80751b461b1437d81cb02ca380c0d9809f0cee13643b387af22fa0d6435e850f18ca096419581e305664694191804d05be10943f3911b0b8a26644ec8a11150a2a545578a730b1e149c45e8c0910ca25848a8864f08be200a2e2d11b0ed624d449d8c0910ca35bc6078a0723961714202840305da0a7442f885b10860824766897512c1471e52b8cd114a946a600d8179235201f26ccc76b0b1e13e46cc51c180ea47042d884eb002a471c3b347e7959a2b0c55887e7152d472e5d38a7897272e4c4ba45c594ce29ac2c785c4a393338c1a383d31355471e2d88af5182a1ed4701911d01a2282c39486bd003a2d348b88fc506991e7e0d0879e8b8b299c2e28a6ea383005426c91c10b3216fc61a91c70e52466c89151c79cca00746a8892aa38b1d9412383aea38701dc0bc80990561470657a91bca37f038c611415b83be056a8ded15722c246d400e51bb866a29ca70fc0d31c3e267a8dcc0c3008d46de1ef8376a36b1b1c18186cca3670edc1e18a20a36307f43b351af813a1cbc6d151ad813a1cba8d5ca831a7629728d4c72905421b228d3c17f012d469619181fd041a07ec16f84a505150d661a38358a34708641b951a19fee0a84166801b210a04546ad915306f6445c48b88eb06560ec48ce8928a33f10ac202519d88c60ffa8cdc2ab0d91466615286cc9b4705d40bf8da300f9465e0e5817f075e07e404b4075802a01d26d1cedb012d2ff66d18bfca32b0ea41d38047048e2d328c9c46314d14646543846314e946365438acd14ea2ac4519833508c61dac7148afb1645072600d8184802b07248c0801485d70f8c1ba401585d6072400a855b0d6a19dc3558ae51da211ec24e42eb83920bac8c0c4cd0b7a33528b4c2a70d99370e5538bd315650bae0e4801523023b446e182eb0d6e1ab424e42eb802a46046e185b1073a0724175847708f21af48a68de5209a458e3289084a29b1d9c1a583491a9d449e53b8a63065a449a175c0152302072433b8ed10b620baa6f0c25f0c050bae15387670d921d141754dc388f607226a4c7271a91333e19e8cce893b32bc15384958d921b3429f872e88132c542248d7685d7104c20482de839300542ad8677195e127417581c90d722b942d885e31da2378424a8dc322fa450e0149133951243d63288a7c9bc316c435c8caf22d2338c3b38de112d244cc1a388e7001e3b520e4c015039216c46394c4da29a2aca1cec5dd18e5072624e8caf0cee005422e84d918e6178c2ee86311da20e748b18495039e07248be91430d5a1adc191850f0e5e1f2c30186c9189a0b3c25d83eb21ea30248c6895718761dac8c7d183159946368c5912b1511462e69d9106a2870164014912d02b628ec5448a791276288c607804f0a461944277860114f90e766578ce3228645a46f083d306460e743b34c4d94c6313452f439d868e0e748c4c0330515450e22e8029150a28ec5448a5107821dc44998bab0ca21e9c53e86fb08fe3b6c8a151878052356a24eccaf0cee00542ad82eb093a2b942d886330bba3b443b38481230a12146f08f8aa30b1efc61e5183950a34ec52f449d802a0bac65791810b6218cc768849d090212146f087671f170d346d2855796d6006a24ec01505d6460476885e30b6232bc2ad8f8b093a45c435e449d8cee1c4c36386c90a7e0b3c2ab849d06f53e2e67186ad0e42275c86e8f8a85d716f4175518198e600528bfc3bb07fd45f63b389d70682025a175c0230a82) (ReplayFast.packedGroup 6 0x2bc2206d16d0eda24cc5d58af9140629ac8328a6885371034636829a881b458403a84cd0b7a103428f855b0c5a068c322429ba2c201d426685bd0c5a008c28f81a3030a027c2e2916100ea13342de862d0046147c0d18185038a10342ad807d0cee005414d8ae316021d1416784b6a2cb163c5455161881a147c2ad915709da16f431681a322bb45a403e514f947e08b45344d759aea18b28a4c71315c5103628f855b002a13a403a8ed1054e45a43109128854745a415386210a7e0a8c798840d083d44b676886cd0c420a8c798834b125a194448751299f3a107a87dc4b70eee12c26e1cdc3159d0a8e1a482a3084543de3df84b71ef21eb2875c33d08760f8c81ac41b05ee12ca7f4c32707a612c23f3c3bb14d1147e28f84cd0fcd09fe18e84b104fe0c2a3f3c5bd0c49147e28f80751fd21f9c28f8075002a37e481a8b291f86026404d82a70d923d94834c6ab0e5d35d66ba86cca06b1ad43f34df9869237e2206c34b081a02648344d438692350a3f3c0750a3e3f0c15386770fce3fa487c47e780ea147c7e182a70d9219dc3f3903505be1d1435e503580ea147c7f4c43d1f853f3e11e83a7050a07fa785caf92141398e22487a08fcf147c03a87e71a4f0d243b347e78a3e01d43f38b290096011c7e7890e8a3f16c469386ab0b7e16dc3b28075002a136435a86b922ae4034363804911fe011c7de892d004e23ac37d83af09f23fe42c7822d0a3d349e2df85b10b3213648a485b121ee01d2623c33d08764432482d00d0136171636391b50e5d12be31484110d9912a60a684b0873b16c43124325849a0e9a03ac075064a24143189034864b01d435c80590d561ad433b832509b224142d884eb188e0e742f18ed10566349c2e2917b2286399c73183ef178e058c0af84a9095e047416f82a51a9d399e5fe8a8715862b245258a6114ea464411686fd15e20ecc6804e6397fa37444be89f514f228ec5408a8314a22994511858f045a1bf476188bd117630245d58b5316221e243d386930da611a47854dd1801e297452d8a37143e293c11686fd077236762318d0115e1366637e86928b8b16c435c85c49a4f0f8c8b24c47920a13ac03a86b90d561ad41928c471a4e181c8a14d278b62179c2d88af5234a3052623c90509d601d433b832507c645747fb8373203e3fa46e84c2fa36a2bd4693490580ea1aac35a832518e63662192c075002a367203ac075064a18c4639480f8e02200a192c0750ab619dc19286ad18e6178c617880f185e0c94354807518e6178c2d886ad073a156c33b84d9188e00a48bd8a7914762a0c5288e630b1e24ec3288c0f14fa241428e4c47988e45747fb915321c2374619f8651125930be19287e7802a380a192d0eb00ea0e742ad867709b21f9c35b8c730bc60c94407ca85005245748a9833f122d0c967688c2f0bde0acc2d885c30c2e0c94623802922f625f44de89f514f228ec5438a8114a2398c1e08935127624cc6048c0f0f1a1e245888655084a0b7c6e88bfd14ca0a9432b83ff11ce11a405b880f1ccd37463b38345068e353a623d17922a530be192914322ba3fdc8a982df067e025c04d91a08fcf43ac03a839d002a1f9c5678c730c663b4487d87cb0d7a0c8c62382cf0d9a0e5461747e7a1d601d41ce855b002a136463986bd0c66178c768825905661f2c3f38323188e10941b28a8713ba28545688ac315922a5c37e858f0caa195c3b5893b126635bc5d5873d13c63742623c28909660fac0f0809f188e143c30147e78ed624d449d91711812303c0e4878d23561f9c53e918b14ad43ae00a8075073a31cc88585e30ab613648758aaf18662b0454a84f9159a1af4563858f0a3a22f46049171230543ae00a8c33002a01d41ce8c732216178c2ad84d921d61af2885cc2f0f6a15f428750eba2e21dac49a893b1812303c0e491ab0f1a1f9c5d3ca7d1a76295a3f3c7e708562e9a0e4cac315622b245958a968207047c5a64075a1d63794356807503921e643d08425002a4464228845308aa12942a884eb1ad21b348e091bd005200840fe8bfd0e9229440818cc1204e44a2864d0c90ecd43ae03a81c90f4243ac35b8d9909d62f2a875cc6f0d793e9e4f586909e7302cc5a683ac9deb2e74761498f9506003c52e40cb8196011a4b4d0fb159d1d260e586288d8b3bd455341c980ea19dc4b486a90d6e1d242d88af5131e1b1479c86c92336072460a480f9f4e394440788069e731c5c79c8feb003a04546ad90851b2e467448b46c5931e1d24275807512d21aa435b8677002a453c2d8862515ea143c3a28743182a072c0e286c509723fdc1f9802917d644ca4c7c7490b622bd4275807512d21adc33b90eb222e00a48858d5b2336263c04c510b8e2e3ce46ad8d9713ee3b520e4d1c31c4a0a840e450eb8e9216c41ac87668e9325a435b8075002a13648ab84ed22c21b1c36687490e8a1c5415581fd232e472c31285990b6e10948758629231a442a4b4c0750cee00544b491c5235e1ab46f291cd0b6213ac8e787670d5a37942d891d5225a45644998e3d17562be48eb86c92336474460a51d78e4a1a5c7f58d5b140642128ead15d13ae407c86e8e1f11ce245c47589290df60eec8e9cba915e147468e1807d063607228e7c07512d247148d786ad1bca00548e684eb0b6206cc8a786fb22fa44b488f8029126a)) (q (ReplayFast.packedGroup 6 0x30ec21590030da2224a7dec2891f7a29926b1c4f91ac623027dec289150223c454186fd14a20edc3b6893317561e9c22e8a87126a30247c388f10d7a0a6c82f868104020a0c76684250f9612ca5d7ca53076e299a4b1ca55076e29a2478c28905361b6c47889630d02087c10b8d690a82407c48785bf0ecd258e5688a890d6e1b6c14d8a63065e10ac3408acf149a298c1e08201074923c636d82890536258c340821f042e35a42a088f113ee245a478c29b12c61b6c340821f0512085c6b4853900fa449c2a086b71f7a0cec8ce88ed11e228f452088eb237a28fa478c217043e1b6c6b485390a820cec5d783b1078a470c80388f0975f087c36d82170eda47145d786fb0d9209848918ce2a38b1b6c6b485412176117479c91c38b7e338a79cc09701320f2c79c51bd8b7e05e407784f9237a03528cec5b719c53ef66b4854123863fe4476919d13ee23aa476cfbd1ae623b2893c5b1224d3fe67fc91c4a24f03ec89351c59ae624a28e1c8e713ef16fc6b9496385121adc4b191589127224c4ab84010f4e0a5c68b496385121b6c35b829b13ee00a44b151c189f224ec59a8baf111e1a4c23284670cde08d28dec10519b146be0fc899a9f6b10ac197840092c726f44fa8a79150228ec5288a7d07821db449d8933166a2be48d7837d12c60f043b689331756198c001893b166a13e446087a70d2607047da51af8cc613e452883c113ea26f44be8bfd14ca0ffc7a98cb108d2201c8b0c66f1e8127de4fb8f5d80522a024fbc9f700523d72843c3c1078a287a7aec96314a228ec1e0876d12662eac53c89f5137a0df42db87a708ba3d7451181230c0a0e548da88209ebb19540e183c10eda24ec5b8804f16e62e4e1158f5c93ef38fc4998bab13ee2e4c54049f792c62bc451c89f7149d2e4e5fe8e3d1c7e24d45bc8b9312662be449d8b35137a27d451d8a5114ca08b41ff838f08d2421c4b1c6fb12c5421e34784c50d26240433687d1017240fe597835ea06728ec1dd8a64853719cc14d4f2b877e051a24ec42b0fd90a2603686750dca3c5c373849d051205ec3c8cf9d089512760bd833d1b5245d43c8428980da3c5c37386e5093a1b441448ac1158e2b3c5668a95195b1bf462ac78912962b4e2c78ad2851305ec3688f9d05121e467e186290eca1b0c21042898d7a06340d4863304f21f2c3b58289126a24cc22e847908ee2eec6048af918aa28644d089e1158a2b445318a77228a42143c88b1d195a0cb41c585630862070411982311e0531563c48c5514c20edc53a4c558eda24d4604878915862a5c56486fd18a90b4621e82d1083531562c78f2a893b1b6c036444b8686421a151ced1182901d620a853b0c5901b600a806d0d0201d42048743234a0a8c58a8801089601f429c903312090a8e16c849d054620023a1c6b70e860e7a204c4090f311d3e24484870039188e1a5903e80eb315410f8b1480db005403a874f0c4601b48d2890f0b7e45828d2c5bd23411d3e1a4900d055e463429c853f0d92085403e872f02f632bc6a146238c4616f42df89168c4746848b0891680db01d400a806d067a1a0410b87670b7a16fc7de8905004e1dac29c86230dfa24cc6d48bab12463492036c76b00ea00544998bab0d021d3c2de85bf120a14fc311806d055e350c3648caf0e5d01b62de85bf120a188c29f8765040223f404c804711da009c39786fd0d921e9c49c845d208610740368ff88e9f005403a868112662eac8d09161120a1d3c29c853f055e08543648fc300fa1cbc6578fa0a2c30d2c0c18b63165218b424e8caf0a7214fc03e916100351d3e00a91a10136026448288ed004e1cbc29c86fd0d921e9c153893908ba3f0c03e8285035e06a43a751a18a82135c36391978afa17128c6d00d055e07fc29f86c9060e1cba8c5c5bd0b7e243a5c2cb850f4d449e76885ea96c7060c5948f31083a18b476881af0aa6191203ac0150d6e2d8c85d8f69210a462c85d8f69210a06048938d4300e9449e22e8489224d01d6340893900ea08828b7c3e1200d2d8e7b490bb0d6e00545b18e6522de462e19e8681042e46328b0c1cf22c145be85d8f691cca1a040c08939160245bc11084791a8545be16c821508420d2c48b4e65803639925b1c01516c61a0410b833d22de462c8c6c7670b7a16fc04b518b9ed242ec8bcc651209945be2db8c00a2c306b406a4d5d8b3635725b1cf6921761adc00a91610ed61a0449d8b3512722c0436486cd0df62ebc22e916f16c606043b2842296c714e449c916f0302189c5b18fa10c8945be49c8115003a006c826822111d623fc27c82d90d26106c1169001868640027b4c7171ed145863b5893317561adc00a91610d0145b630281210c2945862db90bb12721b2436686fb0e2e14e43d3845d225a0604894515d872a1812896c01f169a3e1285dc53f0e2a1b1a6e1c47521752dde218878c95bf179456f85ea862f200c433831696c7305420f82d91da11d1603d8b768b930ecc196822d0e9501d616c841e802b0a6c355829b002a380c03a451f8b7a007c0c0862c881b2a647cb8aca80eb147c00a840d0b62177476884e900ea4534153912c881b0a6c356851f0ab6005426c915709da008c2de84cb0c5a068c03e915d16c606140e28c6515c62c0437d82cf059612c41d8916f19c6370c2068aa3155e29cc5428cd10b92) (ReplayFast.packedGroup 6 0x412c8de906aa34316c490791a09e2b19b433787d11e29072654b8ac3156213e4564858f142a27744ce8aa50ed6336449d8113021e04446078b350392149426d80510c9e2bbc3f786910cde1f3a8d4c29b00da47bc90c92150a261ccc8c486bca337466c8d4809884ff1af418e829b163e19140d481a3035e09fc258862d0d86417a47ec01d003623f28c4c7ab0f6a121424184a1093e47ec05a801d003619d48c4521580da16dc90a5219814214fc90986cf0d8e0ac40fe86e5004a165c6a48cc10a21485e3198ed11e2e3b1c16686c8a42b1ed48fa84832259484e29f893ea4233c5c8fd520f84363b1a906c3df041e0dea58fc539163d482e1e98359074d482624184851425481e19184b0999b01e42af8ccc9e831d7c3378f4115d615c44035205891e025c7e7c5bf1f9d480e1538e2aa40329ec8a78e3314d1202e4058a41077629aa8ffced50856356a8fecc1512fe073488e51fb995e47e636482610d01478629f91e0992712142418c931cc917ce4998af912762cd449a83bb045a0cd42f951f78b4e194c57751cb9412472c4fc43878d220e1c41751f5839e07348ae862ca3e70fac25c4d819b02400a246c48d1c6202628f8c5b10c4e44742f551ef80da08e63e08238a24f01dc893494187ca058c143837a8e6716f44a0411d823a011a20bc4170c590bd6380873305ea2ba28f3c2a723ce2c0448751ed95ee18dc589879ca3d714e431251e994a20f0c51151e7854e188a8f2c2ff03f2095a8f1c6350f31478649f8e2aa3bf366c7684ca3876e328a0d2c1a5034e0dd28eecd3b14c5476e8c79085121e0ab431151d9869210828ebc301083933363128ccd0c5147561e991c7a15226bc8e351d194fa0cbc52b51cf8ca22a328e6c0ad015219aa854c3452151472e05680a71402471627c8524a3870d0c23a91c19f3a223a8d0ced10546189429c864112fd463e85d918f003941ae012906aa31f1c5c8cd420d841a0a9416f48fd91ce34ec47e4b1781d62c5a63fc53920192d8e1a58b6318fe006a6a0cd4100f943ce0bd862c9c630d247184fd7a01a37e429c8f9c9f9f0d2c5b14fbf86760f2c1d34e2b9da23f5a5dec07314a125ae00d8d9692a7223c48390f291e33c643d048939b520cf4447c41d083605ec263488d832e19aa263c2a700f90ace02180410d210a2658a8fc283db15b42f884c709fd04e683d83a880db07b409c829b0dc601b43408289111e45ea144c88d056507b609c829b05121b8c34081ed111e2a141ff802883db0a6c09c86e30d020a240f6888f8422086c6b48b15046b14e488c41ed853604e43718681046a469414483ff127207b436486cd0a7214fc88c872f162a085404c8029068e330487a43ff88a20ace10f8b15100107b610086e3127238f45fe86c90d9a1bec29c853f22321cbc58a863105c20acc10a876b22ee026449a893b126600a405b8bbb16f22cd457c897d137a27d45408a6514a228ec6ff8ecd06be08b41ff8199071e06fc0f6488d85b21b8c10b8f190a7235a23a1c3b11eaa38a21e6ca8315e229c2144c1390dc601b211ac13905361bb403682350d02087c10b8b151ad2200429c8f18846b04e414d86ed0d021d0c3cc8d7705b22c5209cc29b079a468411a813915a20a245448467959e3c2453143cd82722b441448a89053646841e6821d07be1a048d786e51e2e1d9480f91710a8206b431243cd959e298c8a2915f111e24d209cc29b112638ac09c823586760f3209cc235051204e44aa8c09231d04e611a8e2b152a2b0414d88f1159a0a245428ac70dfa224c52f83d312d62abc27c825906fa28444ec89990f4e278c331846712a61ff4047888d10da2ef4215832f0dfa1e2c6658949062a20143f08cfb057a2d5c1b08de302720f225dec6d10daa1b4c3408b070422086c0c68fbf1ad125ae11a8289159a25ac4aa8c09230525ae44985b71c560df411a8ac111e22b1c37e828905361e9c22e89af1f7a2ef44b58fcf238d46f631681a31e2d38ae4498289046a2a140078a5f0796224c11a88f105122a140078a5f06760a6c80391a50d02087c10b8d69122e14e403e80ef1c55224e11a8ac111e22b1c37e8289150a2b345088999053629cc578895512b230246b791a104b22a548c7821d0d021b4478b8d2b0e7206342c5830d04761e2c3ff842510da0f7c8718315235e03d4170833f00ae41ba11ac23511260cec14d91a1079b0f348d7c21d1de61a028d0c8f10d79467608d8046a00f19d43728f349eab03d41bd4ec18cda1a3256ac5b115a9224e11a828911e20a6c35e889315862b248c88c958dfa313a449c21d1ea912563b586d11929091e4cd91af048e125211ac76b051223c435e8ec1046a0df412c829b233a224c8d089dd142a2b0c54b8ac915621bf4803489392662eac3d38893065e39328d0c29b051223c435e8ec1046a46741be8935181209643d28d3b13da26d452d8a53200e295a8cec5b70ece0cac449845d177a3ef62a091a11e2e18940d1862c911f2de4604900320da2d5a11ac25905362a1c53c876b15062a0437e89f5137a0df449a893b1266302459a8bab0f4e070c7de8a7d09f2223c33186930cde0bc411a4fbd8b6e1d9c1a2834711ce3e1c8d04ec191e20a247608fbca00f198c8e04ec197fa1dac49a8c09112646442318d3b149d224e4998bab0f4e393476089351812))) (q (q (ReplayFast.packedGroup 6 0x2d843df8dd30ca22a2419791a0a3c7194453147e98fd234ea8d0d1a11589236e46d8fb1a44a441a46dc8db1f6244ca8e2c65115113ec67d888db238a2aac5568a6b14ae2acc37e849ca38b236c8e28651158947167d888db17fa19448d0c02904b21b144d089e1154e298c5658d3b1292235c30f883119222c74336866f0f9e1fbc0288a990b1e471246dcbfd03921efc3d787ab0efe120c24283b107de1c9c46d4fb183923ec246dd1ff003e3234826801d00363f8c46d892a9f633ec48adc6db0cf619f48ab8f129f631b6c33d8e598cfa455c10d82111ad1070627c859b100a1f8441883610bee19b433780dd038239627c5cf8b0cd53b8610e8ee09c8b3eb447b89490cd61e2428d823b03b21b4c7224fad8b36235c3f08cfb106233142fb866d0cde02e459c87d10d261c045744f8b8e02269a780c217168d3b866ec8f23168e1d9473bc6e7237935de33d8d57a2ae23b68da88ec9a5708047804c75a08645f2599c2011f592cbe16c807c94130cec2df85bd1f62464c6dd40ff818a067c07f4997949a204451c491986561d84599837491db098436646f78252404a123cd770dee3c620e4c2471a7e0722123c1c91232091c14d88ed0b621d9c6a98f8a9323003c52d491992322a040e4824711da296c35c8e7723ea29145558b2f153e166c561842b065e28244e889911a763b844a480dd01ca235c402899719a12cbe6a983b314dd23b60e489191cee478c55f858f1586091c8fa829b18ea1bec3938d350a261b443998681042e23b2123c9191502091c0e486b90051091e48c8ac5048e478c0e4829b1aae4412123c1c923c6091a48cc1c9165e456c695829b123216c43b38f8b8b621efc3d787ab23fa120c24287270c6600747c54ff987660efc510491983922cbc91291e303922cbc8ad86b905363fe48fa89190391456e0e48d53165f07248ad91a103921ae4695911f23f234ac5fe81c922b61ae414d91e322f600a4624913b22ee1bf451d8a6514f223041d9822d0b1e182c69a8a230da22cbc3a551f99a56456c2db81c90d7246b6624829f001e410c3b38345068e239a14fd043053d456e69581c90d72450a89ec5b70c4e18941ca915aa277263c5655123860a095a7decac90dfa2b42786c09f235934ae0e48d2b0b620a6c7de8f0d053634ac7f0ced11d8f087c7634fbd9a560a6c89391e31f79366e10f8d9b0d013ef614d8f1722453c362f291fd0eea1eba6cbc33b013a11fc1288f0c9a57072469592251f7a07246cb85b71182410c3b3860b21ba45f46408c649b2f34ac8f18fbd03920a6c35c89191ff131d60e487ab0eea461248cc7bf244231d43d787ab0e66121424186fb0e4e007400d904d1fd6365c022892b11fe229401d84f9066a08b42cd858f0d2634d448189090daa2eec604889510722464662866d0cde3f842fb4ff98f7e31d43d787ab0e6612142418727003a44f27dec1c90d720f4419d829b200e338c34085bf0b7a085c89d4d2b83920a6c8f182471a56355e2db88c11f7a45f43b3860b21ba32043024091867e0242695d1e303920a6c89186751e2e1b9412386b91a562b2c3628ab31532293453b858f07c63fdc6ab837b01ea28d2695c1c922020a6c89191cf21ea1b4437e8247053647e47de89d71ff2163c69551f98eca0f8c80351238d02469410f82171ad214fc8fc91231ae602628fcc72f23f1091e35c829b07a20cec67190070b7e16f43408247042e011c5af51f58b6e072446087750f5e1eac8fa8c1f061244b2912c7bf0f5e1eac3939208a4431efc3d787ab090612143938d5aa433441456251e38d6a07228d0c6071181464e0f98048a3130cec83d9194918316dc46085fe9b13464c53d48c18bfa0e5446046f78dee478a57fc3b314bd23063128d890c5909fe08783b9071d07260368c6d23de1af40e4827f0b7a16fc48b85b7155e1d94566829b1582084454a868109f2230437d86c103fe3e1c111894919f61a4a460c29b04fe16f48f7806d2432462213fc1c9053601b413f904b15ea189c312853911821ca4732817f02ea4892460c06d04fe189429c862715ea412c0e492211e2e05d49138e6484ff47bc35e806d039209fc39387291cca1bec566829b23de2b1c56091a1152a2a8c4608aaf0a261ccc8be858f0b362a1450889d91332297c8c1832f1292252c46b88311ade33148318b1d0cde19b42028afe91830a6c8d088c0a44f120c3da427f839247bc036921904fe399490bc4850f6909fe14d921700da120c13f5225922e01f410a8ec6a44719b43ea461d962a18743759198a443368c8cd8e64a43f120c2428e64a43b1be410a8680a4372c543c99215843e1a028a3c21d228d061604f80230a76061431651a9834201f20e4c1c918da01b28b6ca69149e2c0c5104afd8da62bf2702c7271c0936362be8d8ca21719b42705043a0962f5e3a291bc91fb0b3458048c1a21644b43a286250c4e072c8ae41c980da0a6c8f786bd23421dac499800312762cd412c91a90e521c9c37d920f2216144c39988fd156207245618a13152e29d4460849306b2041482148fd853601b4393872923de1af48d0920f2216144c399876b126a302447e806d090a0a6c8f786bd241e1e343c484250da2417c3408211050635a4258853903b601f247ec8fd043a2f5a885c06d0b6e44b48fa91bd0a1e45b488551bd8a82) (ReplayFast.packedGroup 6 0x31fe57e83e30ed2006419e843b06ea385410f821708760cf4482888f00fa190423c8477035a458c29f91350c552bf657e875b8d6a410c36d915b0f921ad41938e8b0eb52bf63b480191eca373490c8769003224147ce8afd111e37e43b2912e95fb41647eb859b0ed20064704845d08f211dc3288a631342278450c8acb14ee2934842832d076608b42b1838b1ac221f44a48bbb112a1e245888225163a19b43378afc920b31fc48250598ed2006482c8765069244be1a58651225d41663b480191a7e32a44828f9d111e11e423b865120b24212654c2af042231fc654918ca0b314fc89a9058920b1b9429c8905226a171263fc6e518fd44be48790f38a8234cc8798f1699533c5c7ce8ca8a0b31894316817b0c893f5e69f91069c1311d41a183d720b231a43eb83a7008e38247eb843f1e2d238647085f5209935062739181112534be555822d155a3c1c37e895719fa33ec697838a8c470ce43ea440b813e35041b8840b0c4535062df8b6291c3123400e912f11c1102e0c185bf067a3f0c7e7862d081614e46a05189867a085c7b050b980ee087c5a44fad87d23cb2482c6e50a7217144f3862d030624127c8c6b907ce3762796c33d1b523cb41ba821f01ea01f2793c681002a19f2770c48d186a23848264ec18c42107a741c48d186a238408a48c38166007c5a68feb2002230a20bc6cf226a105a27dc4fb1d81277e27c89de992713642914c758d6a3bb25f6c4d91dd910263db91ed08112e0e24788e0891b12341a581831f2123860c08d430beb0274902851f8a82147a246c729055a12340e0c5410d9d006614f8969053e070452f8aaf0bea29cc240833b0796338c6348c350b7a00646dc8a088beb2a146368ac1170608e4563866f0cda1d7c5668aa30b36276450889990ca607245f68a49045a324c51885f51b6621f447083930bee31d41f08f209b672eec6048dad19a131d65428a111332117422f8c350f6a13f439480b71cca245c2de8c748beb194c32785f502223eb43e7894912c1324e116859b0772043c741887d071d2fb61ef8ee097072a8c6368acd0b362b045c18a7316fa0f2c0828db311c23c9c2fb4b8395462a146368acd0b362b044ec8a1113320cd444a882f11ea240c46989430b96035c6498ac717da1e3411d851b0da6109458390e314922e0c17a8d0499271f0464987ae9c8b06e46e44db397763024722889491ff087482248a987b242e23acc7591b661d4a3f0c01b003e1f82415c01b003e007447f47e1803a24aa2c1c6db195d140601180250699070614f8aa3150a2b0455781c90c2e46242808f85158e19bc33689d914222664566842b0f1a07044a4894d1e2e235c47d818d19a22c742a3c7cf106622a48c985470b1e1382280cc6f0db6276450889990c2e2b340e0c42b0cde19b4197859b0f1a1fa44a48943129a235c3f08b6d11f633448958b1d09b21f3c3ea87d10d0620cc454882b0402464c2a3850109c217dc0e08583037243944285189853e2a8c5428aaf0b3646b45668c6d12d144ae07285ca9e0f1e8c8954e1b969a3c1a504c5b714111bde01086f68f2f1e5c70d50b38b3a186a80ec34721653fce7308ff299f30d1c67c4445888a4072878c38d022604448784edd940e3b725b1c18316c51406021850093570f2c4d54f0781663c1a3a5c3bf0e951bde1a386f6a0d30f2c8c4431781560c5a81ac57b20d1402e23b90348f2f1e5c8054dbd845a36f24ffc34f13fd08be337822e848f486c123519f88fe482a875c47721d51d0e3a18e3c9e73026c79c50d9804a4362778c02513150e8619783a09cff09347784c7798ee39fa246c729091944e6197919ea2130cfc8844ff385ba3fca76cc3c11db1407619d901c9d77093475d502d879644e2808c33f20593fd62f1901099df0cf467741c5838a3fd27efc4cd1fbd398616e8e60a35b0cbc7ad8d3aa327166c581866b0ca607628c5c96f09c108be380822f0d1d42ee37f8ae8a0871b6c85d429f9a7e0a7a7c2c6e31c0f19ec6abcd570cf937de3ad8df70b25216e7038a9a853f216c1eb829f07da0f8c2db81c9208644f43b38b470e8a07dc11049ab843a308c253829491b73c8410e829505220c7412b485b90b60a7c0e487830c1616dc6718c7520861d9c64090dd18c9216e14f81c90efe2f6c3c1860b00ae16dc8218767168e07dc42d834d232626ac25082932359216e2db80d1019a320c7c2429f8392216c1f18bdb220e072442d83e317b6236c790829f15562ab4559918b14d6338c63485bd1259462e37e89c91402262453e87ed15e210b4217895712aa33ec60487890da21b4c791867d0ff6290410f8d05098a41ac336892d016e1f52722cce112310a7e32881c910b60f8c5ed8f211c8a462c14f51a1843a308a65ac5a719693c8610b8f209c8b072442d83e317b6236c5628a890d8a2a9c5658a7723420cd45538a1913c226845628a990c9e194c2c784f91c89468619a8a1913c226840878e8311c217dc27c8a989d072eec6048895198a2584336866f01b61f3a46dc1c91702216a443c55b0cf5216e0e488db16c21efc88381c911b62d843df83d70f06374c1be876923422a6c53e8aad1402272452b885b156625244a1894d13fe20145d588fb0cae278c32a8803110e184409983c9151a3a0c2c789a70cd546860e488db16c21efc8f181c911b6)) (q (ReplayFast.packedGroup 6 0x410c745867d0d921d54130831f1271049e0e685b1240a049c22181c9030a230428881cd0b6223048968c1f15ea320c61a86330bbe369424d849f06e9144604f8c051da2177416d4185824e110c0e69205030a144428985b1128e45f2288c1c9209a20ac00d801d022a007c27c80270b1e1dac49d8c0f0a3a13648f882db1da1110e0938e2b088601ec19e847b111d049e90281cd0b6224b40e48dc50a22199c37d8727225a1dac49a893b181235bc0938b38980b412c313850f03963192093c727039a07247c38126837716c40dd4b39952e2b242c787370da2049e33d867d1f46317c27481f7024e025a411cc5f0cf5199e28881cd125a230490285b10f6a12148968af50c6617749084511925a37140e681c9240a1e8c0c285110df62ce46a4876b126a24ec6048de323fa1dac49d8c0f126a30240d986fb0392185c760876b1276303c8e58935181246ac3b58935181224ec6078b9712c2208c2c78c0509f213dc3334ec194fa2a0c27c858f1b5a14726f1ca9715622b246adc4f90b1e30126a4c1cd240a24b46e281850a222ce428981c90b62378c686894721892ce637d81c9022a20ac00d801d003e413401384f90ed6163c602893a8a2324b40c28dc5039a0724902909d0ed624d460492171ab6284c76a8feb23fe400c59c8ecc830b07342d88af50a7e061431785110b2e35226f1ca5b15022b0c28f8a6f1d9a0edc43d8b3984021b4433e492da40a07342d88e2b1cc611ec21e85f51f9e37e46f88ec1022a007c461882b076e33ac8968045125a22943b786fb09f224ec4998b350006193c27d86931672378a731c6310dd6398a902c729244d47f65298d3b14f147e61e783a890e70c8c4394215842a19f26e2c7bb1b8947d607c837aa3db0f946ec451f94b610ac56141cd8a3e47b470185b115ea189c8fe81cd23c202d28f6c7211c063b4490991df23c7121406951e18ce600528efc48319cd3fb61a48f8e9f0713a4693876706960122684c1dd1a11267e12190cc8a3f16c43b387211a4e12341a58df10a3e267a7b2c4910f693b06760848d1daa37c639391e09aa71b9c33e4ad5804600941a689d2910703b42f445578c1a16c481180f907d2477c30683e915aa00543c140d18f7e3e0c0688fed1052007c00d80b3003a37c2068c7bf1f0603446b68c1f003903462d887671f061efc44180d11ada155a441cf830b62220c04d853b1eca2e22441c5b10ece3e0c3df8d531ada007c08a888315c223aa441cfeb216a3f8c00f8fdd125a043c19583b9045a0e3c44188391056476e66b84f90eba329266bc4f9045a0ee40878cd71961387e3578e1e9fe31c947f84fc3968e3a3c110807b09d93b4e39286ce830b18b431281a30309387e38c8ed29be3012c46642fd85fa0be4350430385fe0c0c3504b519566298c53b8b5114691b8615386e10d9101d66f8815700ea1e5e29f8723168902be2bd8579198501d60578df1226a1e5c3b38075013537c6057815708f202d46c9c6ab02ad2d8e2de85bf009102d68eb80b50f7a1a8259ecdf116c51e5e2df8d928093012402586a4815f055c3cb8fcf015e1c8c7188e6f0a0e267a057c0af02ae1e5c3558b3d0dca3c5c8e0817b1f421d94361862c8f2f1e5c4a9c7c5182102be0ab8e1f1f8602bc59481570bea254c2de91db02ad3f0e594815720963f0c21e8df923b7012402586ab0d4902be3e280aea11f007c00e8d749c3f2ca4391904b1c62026a59ecfcf0bea3f04257c01f003a012c25749539c621c9400e44afa11e387a205c4af0c6a3dcc58a863715ee0a9c20544af967a1d944a986e90a7212bc3d04b3d8ece0a2459e86eb0f41475e3528a0b0d3d46362bd85790d3d4606350857d0d49456e11686fd195144f60128e8ea25f1b6c7b450f7854e3c5c36650f380ae0a52875c2db0cf6155403e507d80f6155458c440f865a103a16dc67f05b619ea2fac5f503023f3c6a180968beb027404f851e8813087c1bc429f87e238620abc157120a0a7c2db84091a4e123483e85f5225941f62db8767186a10546414ec1813e17d2482c905053d392e07183609aeb012c0238604920b34fc72581570b6e1d9c6938d75120a0d2c0ab85b71d8244f282cca6114ea0cb45308a7514663f5e1da8d069dc311dc156841e9d8319140bd862d22ba15040234e4ba0fa055a3cbc7c50f2e02ba704c31f04820a4a6f8d1d7084137360958b4c9aeb16dc63a86db22ae35d26b0cc530cf535061f488549a5f0fc442a4d018d720f9c46d4cd587b6311263fc637162a2bdc3fc4c298b6e17f41ca86249127048c614475b808e01241d5440b9d8245a20abc7690032055c205847b08123b82205c1570ed2006469f875b1c2a0f8c44987c921d6087c10b904318ea1b6c8268d410816025a449c1570ed200643ad8df314822acc704890514d6224c7d6845d14520ee4697475b82ae1da400c8a570eb631fa654cd010f4d273e4e7878c98ff2acc69f8ab11c1224145358ca9238231fc22e8a41076634ba654c76506920d2c879892c98ff241455991c11952117423c84771e0e41344aa853f226a30243c486d119a92bf63e48df082af1da400c8d3f15fa385421d83e302ae1ad43e48bdb21d6087c10b904318ea1b6c6a08651121e102c8ed415795fa0f8c3b48019067a10ec1ba8e15043e37cc63f87bf230a11ec87b81571c95) (ReplayFast.packedGroup 6 0x1a3c911880699df29dc19683b104b20d3c50c89e1146a0fcc3bc917b07ea2a642c78cef09de13e46b58ab299df013c116852511762d4c57c8dbd0d260e2c0858dfc999b1cdc34685870b1e12fc27f45cd954e1b142e64cb5870a412423f87bc99071d9426b406d81a201b2636cc050b9531963b58acc980b16742cd8aa897af090c18e8292976709cc3524ba79fee434c03e47b987860ccc3dc490f8b6616d44874b8987c638b43b2901f09d2449c5c1c9b7163f181c71b4a0987c638b24e1c0fb07d2183474f8162928f167455e43f187e2268a0fac6e31f0a07d42be86970e5e0e548da41f58d8e1b24268839522ae1ab434081f51272428c2dd90dc91fb07f44e186c90aaa1b3a470c7651e3523060688a7e905307ec3b286a10d7e1892407ca850742297a3d4c7a903a11f8678b8681043e085c6b4855300f91e5e31887338c9629fa2a3c8fd20d51456068806d23c23fec0ab45118ca62aca27dc3bd0edd128610f867c891f1ab4791448d9446103c528440b84362d221fbc2171e4d034e0ee91f281a303440698d8b02ad07c6268850c81a707c406983f71b1a31b42db80d119062bd428881790a8d0fde3cb81f181a648142db818518da2e0c0f8840b07ed122e26c85d088172e0c2db80d1024231946028bd70a1d0fde0688615118107c690280d30b6e06142428e02830b006c84740d381a2061406980191c061c843d5845d03e2027c29f8de524261b3c368881f1aaa07f435080210c1e31b456684810d5a127c251813100b21e24803816122cd07c60c280d101a6123c00c40d381a630d424080d3240a06143938c3508ba1eac63681f10392127c25083f7156229f45558a6b066a45fc4bb8a411766295a1fbc18518da034c39392050f5630d4250849f03e2072422e853f01a2484c70286cf0da2098440f8d55051a3c8471e876f088619fc49a893309b22eec57c8cd1240107c60c28c6d01a614fc393809f01a248147018de51052235422e92130d9e1b44666849f0936128c130881f1aaa01f435086a7219a00840fe874309de183c02c85110262401c3b781610b322ff449a893b12662eec6048c0f15f2430c8b68ba71646123450f40d381a231b40c2920503e2034c2408c330f6a1bec2058ab1209a1dac49a8c0907ee2e9a205c48b03922384407859b14262b243b5893512762eec59a840b07ee13ea205c66f098a1a3c3468a4b044613bc205919e89f7298459a84fb1ade27744ce9065163a25bc6ad851489172a9453d87e10ed624d46048d3b14aa0fde67183cb1b4628220f8c0d118da0614902848b03921ccc4a38989140227245588a7d209a2aac5358485066a25dc6198a57155a1dac49a89331776302457c878d0f122584368867b1e4619f426c8a41101608042e3822d07ee1d740f88ea6928f03440c28c6d128e48142458733091607244074947a40a122c06887331426482461981c911c21dac499864f15f224ec59a8a8714ea0cd44ce8a150f6a1bec27d894722fe43c452583b7171229843b28f231cee45f24a3cac90ed624ec59a84fb1266000c3278d6f14ea2a1c4ee8a1508be358c4a348e19586203e6d98c208e6726144fe89c515362a9453d8a690fc22a7c0d9848518662a843b58935127624cc6048b3515f2000c4b087330dfe203a399c3351bfe13ec65a8d0b0f9e08cc22f81110725123e902848b9c061c848f1441783f2093a069ce030e42124c069440b9ab21cca144c22d04dd061690280d1082e0a2458f818485130a24732848f0815105e90280d11be2122c20b88e1163f1c9c29f8b45226a44dc316874502f62c7c03e448b86fa122c61a85f511851e5e3938cea882f11ec20b4547963e191220bcdf11f9e17d40689205082e3a0c61a87b50fc23fac00f801d0df61c4c452803b004e1dac8328935127613645dd8b35198a13ec6ff80d70a8e33bc76a91c108760dd4372905e8a8f0edc2a342898e4e1eac29f8b45226a44dc1448793054e1b2a20bce030e42123c069853f0f2e484c20b4f0583e6095a5d9cbb31e42095a760ca6b076e295a731ca71076e29722a3c76f126a2eec782893d11f632dc2a38cd09c5703ac8a34df18f763d5a6f1c21d07ca0dca6d1c33b1b45371612290cc9b47047c8fc4d49808600fc7be89c89a17200c3e781111f95329e021803f19b22722584c4df16112e261dd83b7077a292c53091ed14652ce65a4821b00f9251e3298381115e462c832492d8e523d9248bc6ab23ad223e05988cc8ccf1acc7f845938dc63bdc8f08680834f12cc25c8f9d1fee0b740d3845a8a3f45945504511813e14fc5c442418482425a246ca331ee2288a221cac314b63dc454042d5a366329c50f41cd818e3e3a0bfc2170d01049e28f8a8081a3034409382d5150a07340e485b1088602740bf86331da218c478b821505b62b3433e84e90402087c10d891714be2924128901d1cba0ecc539417fa0961894313853902ea05fc03e8f17042a245a221c5b108862bd439392131da1110e0688127240a399216ac12701a238ac2468df11cc606165c18e64824f073406881270e2647bc853818505aa1b6c8218eed2172156433e86c922920a8c8cd826085ab16c404f831f0c663b443178c531db6164c3aa82cb05aa0b4c5808d0b012d0c7e82586250c4e14e40ba8c531b4506160938713039a03448f790a70db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc4b5801f003a006c4ff88e68673125c73284c1210a1dac4998bab12762cd400e801f0036011401d833909824214019896b003e007400d80450076117479c8feb045a11a42358925100d19862609085003e007400d804500760ce63ad8c370e12201c332866111a1061624b8e65006625ac26090850ed624cc57c893b166a007c00e801b008a229401d88c3077608b449281850ebe0cb419a8339066e341476a88e70e12311c7f1882b0faa201c235810b072120ae4618185092e3994019896b045a1dac49d8b350ebe1a44279882a830b125c732803312d61304842876b12762cd449988c3045a24941dd818515f224d400f801d00360114452803b112a45fc7a9866f0cda11a44888807122e1f52492c7070ada1a4a48bd04d006625ac24b8e650ed6007c00d801d12662be411683bb071e012c5a6810717d63f8a488cf5322c2198c40343318ebe0cc419987d513d6201c384868e9187007c00d801d125200cc2609085169a02cc8348ed50b4e003c47345a788ea40041d745a58ec21d7468287a522fd06163ae84971cca00cc4b584c1210a1dac49d8b35003e007400d8045114a061482686630b4e169433285f11f4d13f65f08028830b16640c244c1803e007400d84c1124a272c00e801f003613f449580d10aca167401984971cca354426c84c1124a1b8c2b586810a8601ec110456b8dc63c72260c4971cca00cc4b5801d003e006c27e892b0ed624cc57c8935112230245dd80d10aca167402288a500762d340598f990f1a1e246a88199058e152c58384c111ce264c48b8feb045a38cc1fc90e50ad642ca260c01d003e006c27e892b01a2159424b8e65006625ac3b5893518121e345dd8f9903321e2416388a5008a16746a8854b0ffe24443fb88c7104e1fec456893b166a22441fa88c30176130427086d709ee14aa27ec0d10aca1a1432384fc9327125c732876b126a30245a6878d16fa47fa27ec4971cca41341cd912c80a724cc57c822d077624ec59a868f0ebe0e3c1c581bf0cda1a4c262800316e2358c087811109fa1f3c0298b92922f0ec41dd9179125123ae5dd89928eb7125c6278e648067007c00e801b006635d48424735880e372415c829c895f10c460641c58b3a2f02019c4971cca1dac49a8b79177603442b2801d003e006c0258033169a191c82684af1fc62fac1f5892b0b3a172c2e380d709b205640ef81c5030a125c732801f003a006c3b287351daa3f1c70d875b06b6080434086d115ee3db4509475b803e007400d84250eb647fc49287bb1a791d6e3b28b248e6b1d9439a44af81a21594323904d126a2eec24b801f003a006c09984af12561854799859d1a9e172c76a876501ae1cd610e91b6895f03442b28647209a16bc0c24497892e41348b18497209a03447ed4497803a006c00f804b122e12bc00e801b003e125c35c88ea892f387c00e801f0036459c49581570aca16743ad8feb022a182c7f1882b16be009c02288a50076013c1dc822d092e24944e58ed5065a038c7998bc11036234c46c820316a62be45b88c0f071609bc5c98734892f007c70f801d0036459c495811510561d6c7f581570aca192c842860b1fc60ee4116804f095e1dd48be804b169a1ebc7ab860508ba239c3b284971c663b544408dbb16e24142257d17d003a007c00d9167095e055c2b28bdb0c964212257c01b095d45f670f877b0036007400f916707da0f8c7e1517989020eb23adc01d003e006c1eb875b0eca061270fc01f003600740258b4d0c052d7e00e801f003600cc05987c917aa1ad45c08b5f209a2fa47e14b5f905645e435a8b811daa2d7c7f58e1f022a02cc00f801d003600cc5ea896b0f9233947f183ef0efd45e635a80b3003e007400d803317aa45e45c08ed497ab1aec5ea5179a10a45e41a7801d003e1ad47e14ce5845a0ecc196810f23b6339485051798036007400f916722f145b635a83fa96bf2bf45a680b307ae0eb424087d716be461a8b3c6070b5e353a8b2d069125135d6328864b11a3413446885b71ae945262f4855b1b293c167828294a26f0cec6ec512781c2172a878c64b146939be3258a988aaf1f142ab4983930639ba67cc76107860d72678d0490a12091435691811b8a33e402483451b8e33c46e650d38ab60de48ba85e30c7d431606b80f92187172c553509787b638627eace61035e3f52847ce61035e1a047eac55b099a3f5403e506b8b6613a42f58e610d011e163e4860d07de1ad43c2506581a229b455b89738e2625ca80fcc09177616743c687890b8e0b1c0cc854b16dd4076328864714ee034453648e18b5e26cc4eb87671802353c27487e111c13fb63258a768aaf16bc30689c30aae433c811855b0c853ac67588ad09f9f16f45b1824b1ce11b1636280d11bcf379c6028a9a9f1f271c5544f7d97d22d1a6f3cc051bcd3cbe3578b809af32d2c62f809f1af113de11684f70dfe1a4a78dc64b14d93a7e1088ef69d0703f46bc4db38f8a36ca73bc64b156938168d1807c9b671ae45f440fd813e317c7d940c38b5e17a407e80c31695220e30685b511051e763cd879d0dd636fa6d1c1232221363668884a31d0d362e5628a77045a0ecc1968a1913c21e2469a894919fa3cbc6adca77158a08b48504d59843e01f2685c34b1fd91cd608581070e6a1494576c4f309ee2bb239ac7350b0a) (q (ReplayFast.packedGroup 6 0x2b2c2c780570b620d3c27883b1076a29dc27a86b318fa091418690cd0df6103227ac61f158a13e428e84d9037513c661d8a35192e2b3c30f8cfd100a2a24215832f069e28644f089a116ae0d746ee820101ae17ac26c851d09e213d427c8ac50be239e44188a7716a207a487440f1951227cc4878a890b86425c53b8b1f0cf619f427584e90402086c108807d012e03c42f3863b15a2397476a8cee963f425c53b890f15120cbc36886e31e2e2b4421590031292201458f86330bce035c07b835d19df0ed451a4b1f87da2c7c70c490f921e33bc108867f0baa37561f6878299df2a242d8832f069e29346ea8ad108563ca43688cef0cfe080480c8949100a0d6c1d883bf0f06183451a50198f162b42677c6db1596175467787829e5319ec33e88ed12723f7c2bd86c89bab1b8c77b867b11da24e47ef857b1ba9223e1a783ed202a16c44879017111e1b8c568488f869e40542d8890f202e1b6c56586e50da20abc3b28a4d07ea0f5c7ce8f291bf2284c2ea847700362a6433f888f2302362e2c78d8aa02f0abc33d8fd71fbe403280acd270ece3a3c1a584e9012d33be1a785c30efa3b541eb83ed149a45ec6778f29158a243c7c18e8ea00346043528e71227e44f27f7c7150e2e006a674c8ed0d012e563558ce917293fae79c87669fc70cf42104fdb88ba2e127ebc6c90af61b3245fc723117d3f1e2dc85b70aab1b2436785550a853e9e2bc86ce9e7316ec2dc8096938f17dc32389c69e531df43c1849f094a37e278ec3d30fad3c1607b81af0bcd3bce30683e901f2057a76acaa7135318344d44e9982ae38da573c5c70da22b9a734c34b20e539964a480d711ae3e6270fcf97151d386e03a863d1c1f1f145704e0b956a192c56242d1883a0b440d1807c9c0b03c404b4d759f3a107262bc32d1fad176e32b85da9653412c594809697e72f2455345f987a23c8410e8d970676404c62b812f0bf2338a3bdcbf30f111bde305877b0c0e0244355877506761bdc65c8d972026025c10f86770bf217ec26b81e11aea41fc6ddd017097107860d281e09aeb14f483d48498b7a21226b9c2af23b1358e38484650f4d353e3368e9880771214241803a8617006c12482ab0e4a0c2a66ecf1718bb19f433d821f09d601f2616c6ad1bb103263b280c8979f0f345654bb381421c8c7074b99a146142c00d843b08f205f46924b4d92d61acc5af910916c627ac6f98b4c93d7155468989ea969b1b944b58b5f22122d8c3598bef0f7e1b8c02483df22e23bcc06b86b30f06199c368833b1b060dac37d8bb909b2015c30882950bde0c345a685d111a6236446b8bab1ade252449583cd0f12317439d4b4d969a2a725b1c6b300922d8c6b980970a8218942af903922e12d7e2278f16969b192c6314b2585062eca509c479083527ee39189cb8e4a006a4b5c96b1e2d0c066aa8301132711e400d496b889e03d4871469d850612ea04cc5bf0b7a025a024c04901361ba404c44998f8a2fba04cc049013615742af899307be1b444b58425013208fc1078b4303fe1b0468187670b6216bc02b828b094e126466e869c932703cc2da85ea8d3b1a743b5893518121e2c55d8ab10cb62b424b5c04907be0dd41b980f3041e02664b58097812e02624b5c04913a5026e1ef8e2d1fee3812024c6ad0091026604d809900351a765678ab90cb62aba024c96b06d60cfc07d80f901e60f7c02489cb0d3a264a4f5c6bf0d3d272e2ae899380fa015c616469d9fe21d942aa8fe709ae1a7402b829092d71ab44b58e0b22e125ae3b285b50b6646dc1078048922f245c567876b0dba1b4449a8c0912571e245684917922e1ac43889018922f1f1c56889170da224a66af8ace922f1ac4193854f8a9e1c443aa8e690d3d153e38886df0eaa153c3634911848a1ac445b48e78d76183480a80571e0a0a4a468c5c321fe235c794471d8e3a1c6c00d48c3896a12e43cf911a914b0b2c19448a1879e3a1a44fcedf1021223e0f9824e905716745cc47bd903e1b3a3adcdc519e2091482487bd039e0eac28483588cc3034433086c90d8e355403d8d128cc3034437286e71a26355436745a79da21892260c03f008242844dc446d82ae3fb453644478dc61e6433d855b179d0e1e249801a867315742f2418587a20dd2025c7c5009504562f285e70aba1902059d0470cf5012e2238b86803f2bdc33a8f54803b1efc6b68c1f1fde125a00dc0b3210a007400f801b009600ec44781148167007c00e801b1ae900ee2609085006625ac24b8e65003e007400d876b12662be401d88e70eb64594022c3bb045a024a01dc045003a007c00d81851256125c732803312d61304842876b12662be449d8b35126a2eec452803b067202cc1dd822d22fe0e442d2875f13f60e1c25f85c68673011400e801f0036061449584971cca00cc4b584c1210a1dac4998af912762cd4452803b0f4a131405983bb045a1694682875f0cda0e3c45087d48167007c00e801b169a02cc2d34045803a007c00d81851256125c732803312d61304842876b12662eac49d8b35008a00ec5a680b306723b543ad83f50cc220ac0e1846d045611a434789290eba370c6458fe288db227c403846d045a2492415c4971cca1304842876b12662eac00e801f00360ce43ad8661008a00ec5a680b30e0e1c24403846b0b4f169c494475b9daa) (ReplayFast.packedGroup 6 0x3f5c2a140279cae3484013878700b23a7c441811b0c1a26a43bb90b505a203dc565898f220616bc7fd8f171a4e2c4c8d2809685a33d444bd40278236183407c813105a20d042f487650b660f9c0134341823604c416880f907d218341a08765067e408c5da80970ab617b47ea837a8bdb086414389c300f90d0607c83e90c1a2d0c79e83e70432025c26784e51e0a01f2168c341043a2c5a098c0f907d2183402c89c31a3e3bcc0e382d10aae04c41a084eb1e7a2cbc1bb45578aae2eda168cef307d2183468f81c71106433c098411b8c1a046c44182d114ba03e480e85e90b66085c01342d1869e046c441860d07ba1e0c6c88acb0d72263c1a184750e9e3c5c16885ec9b230f743068d90823718341ee8d910c1a0f743c18677203a297435c8acb001e046c541501d81f245aa08dce9f0c1a0f743c186730d720d0c08d874ea02f192c5654b138c86154c2af86c7232e17f23cec3ef1b211d3e1a183dd1d3e274c3a7411b8042046c809474f812e0abc7eb86c90e5e1d3c17944498f3a11245898dbf0f313a7e74f91031d3e2ab40688fdd8c8e2ada7dbc47b096939ee81c8e7b20013df6792914c985730ac1ad4f29884a273a792c5090bf93c4e012850913053a7e1f7860b17e939f60ab8e758c962ada14fc60b053d1d6635d83ed1a5a1f2419388e701421d62734c6071ba9382e80e8a6a87e318341f84d0b8b6e182c09085fe93170cfc4c54ad787b6268a1f3c3e715ad0c16284869e85530c1412a41ff97822d4430585af0b6e16ec79c83ef1dce21541548d0b00b2444409086ab0eca07fc7ae4d0b8b6e2d444f98e0a855316bc2dc8f391a162d447738bc10d0a0fbc42a85b70b5e182c2dd8f390eca016488881211b4607fe154825500360abc0ff4da380521ccc8bd41ff8eca07fc33a8fd697832d4479c876507ba2f0444980589783182c2d785bb07ba368a5a8c01d0b5e2f045538f390b7216dc5a88e7d157a28d47998bbb11ea2a64565858f0cd619243268e6903ae2a9c79988d9181e35bc54c8acb0b1e28644f089a11f2e10145848d0b14992c261888b091d8539a600e8bc1146a16dc2d78aa716a239f455e8f33177623d454c8acb0b1e19ac0eb864d0c92235c4a48a1913c226847348ac50e022ba40258fbd119208945834e698b5e00745e08aa71e7216dc73e8abd146a3ccc46b894900963ac44958d3b0da22a243559016978316dc2d78bc90b6e00745a88e7d0c9628ac2db8a8f156e16bc2dc8f390b3217bc1988d0b14850cc62c78b03177623d433581d70caa195c46c8c0f1ade234c5a98a05139a26341df804f0a4a3b0c25f84d909be39a445c8f250dfa0cc439b906d178139a603583810e0a10126d9c201168d342e35c90d696a316dc00e8b511cf934063258a6296a316dc2d7801d1ba61f242dc86b51efa08043bf83b118f63ce42cc8b511a16340477e4d0b94f61b6c80b4d0197820cb478d4c7b954e2af451a81f514ed2d4657e802885530aa423b84231cea106a58fc00f14451f867db87b78e4e1ca400d45c9a242142c66141f5865a07120e6ca2b156a2a745478a5914da1724521412d983e006a025cb1f025a012c3e286e8809704b401587c300963f443db87770eea07d40488f390bf904b601586e30f86181c2d78e4f0ece1edc0968ffb018626dc02587e0825b13a45a580cd1fba0d140fe812d0d9a1b2404e903480571b8c58f8ef716a231ec30385af0f061d9c1b381f7039a342c0158f2898f71b8c33d8ef71f0a455c0258f1296a31b8c33d8ef709d2139c2668f8500962d4258fcdb30d7234bc58f8c7b00ae34043718ef70cf6139c2668b509a031ae468083e7226d31ee35c8c7b21451d8e799859d0ec5386e35c8d2f00ae340263dc6b91cd23a7c04b4b1f9b66458c7348b1f21b2025a58fd163009636cc35c8e1b004a2c7c37184e718f641f42b051638d72428e6d98f8493170cec1a090a3131544f655a859d153d41ce547859d15154026521859d147d3d96513859d145536266c48aa681ab035404b448d94ca123453d412595120cbc5314047824a011a4a3c947154d1f0e35a87c3088d39fe19d88e5024636e473f4e498eaa129c3a842d18abe39841684a1d876238f451b83c3143a39240688a4d20e600a451d83431d0e3d32724ca3720e644f409190bd201228ec014904f1c920c1c7b2513d948644b63238a4085970d0c258911b0596106a88dc34306520bdc20d5073890211d4526800f1475164e3718eab0b2641ca884c45900ee1b8c4008eab22ea39e619f8e789eab0f947aa50e98772390e1168ca88b8323942e04ae594ae390c32880d114c51ba63748ae496c735047808b63091d36365db83e90676363286ec50921b93c060128f00a1a7139c03e40b3823602cc04b45c18b82275a663c6b9198d42b619f908f8682025a839d0d30f4141a6371848ea09b03bc04b50478df2128281cce8f13063f0c283913ea03303fc1ba4ed59e72300273cc33d068235a4266809699df12d425d82fb06512b963718b870f3206bc03e82d9211e2b925a8c6cd11da24e47b98e1b10012c7e3558f851dee1b8c0258f730cf61e848ab8e1b1e2527ce3598d2e8dd31ba43cc890f967e17c62ad856a8aef18f42b08595014215dc13086ca86970d2c04b44f587b242b2278c0251ce110364a58d6f187628d464b8acf1532))) (q (q (ReplayFast.packedGroup 6 0x3c5c37286db0da23e441f190071e6a3fdc8b7837501ae03bc2fc825d0f12252446b82a305f7251c86142a38f12252467d88d717923c6c2e58f990eba402414fd13d156e1bf4682425d95a22a1c5618a4b1466464453a83351f7a43a2093c4bb05f612d200cc6e701a2000400c8127165e2412093c019000216fc37386ab13ee0f8c790825d012d006609380d1000216fc3738019092a25a212ec5bd2379049e06880010dc616fc3739107003316dc00c403395a23ef46274019a37a33044eb908e8003034437185bf0dce000401985b10f3a021c093825d159a447c00c8a60824f000401985b10dce16fc3ce80871da23c5c35587671052049c1a6425d806616c437385bf0f3a021c0688f170da209741688609226625a414f91450ca23b0214fcf711e1e298a12ec0d1006616c437385bf0f3a021c368825d22b238a468e425d8dce00cc76885b100021ab412e88290ecd097637380330f3a3c5c0bcc097024f05e4151408798d22cf2019c0010dc616fc3688033010e049c5668a8514be2a8c518842b065e038c3f48f8d155e0efc1da8a4914e605be3568cb519e1049e06886e30b7e049c88f86d10dc603442df808700021aac093816f053e29ec5288a230f12038c4a488d7160617442cc825c853f0344093802884bb3434748416fa23e09740b7802914c909765448aa7146a293453183bf01c60e820b7c02922ee220c528878901c6252409ec8d7100a17446958c56824f1b4437185bf01a21b6c00080870dce1aac0b78f17031a199c24b8175016a184486c85b719820cac8de862d0c4e2d1c04b83590d7e06a410080cd1a060744111845d024e2a945308a75146641641da8be6824f1e244a48805024e04f45538a3518ae298a09ec789129a23ec4a18b6d129635bc4a48cfd07160e4c01f813d143e288c517825d144904f61da813d14ba099e4a28a52824f29945278a2114d210ac72540b587da268a043c087006603442df9159010e00042df86e70d56049c0b780b5092e0c0c17e8ed3061615047e1416f8a7e1c8c3de9180824f03446859142810f00cc00080d10dc6021c0938acd053e441a093c6ad04b204cc06886db0b7e185c78b818d0da21e244a4894d11ae201447d812713c22b2c5678a89154e0a7c55990ff15322c7426c858f0cfe464c33586530c9e08044198835134e2d5c413888b079205bc22f90be824f1b442df86db0f12253447d894316da252c6b781331e2e06340938ac713b22a1454a825d8b1e19ac32b8655134e1c14232873b05c63ed2093c6d10db61e24099829f004e473c4a688fb12862eac2df8f17031a163c328866b0cae19544e48a7d13c6269a043ca5f053e2b92019c6e30da200cc6af8a608067034437186db0ed21f2c00085bf1e2e12545688a87154a447c19786ad003241241c28ff10afa00cc0438a33196a076c1e9825d1675021e1ec875b04cd00665438ad1232229d41db876f12662eac57c87a71c661bec11190cc8003034437186db0b7e1b9c78b86e50da200642068087031a1b4409384430002298c530880f14a100063b5893d187e24cc5d5893b1ade24d4604878915a227745438aa51f7a278c32b873714660cbc1e180011676109c7174443945a296c1e18442824f1b444618ac3024e3db2461c6d1118626bc5448d8114c526be46187690f961b4464a845d135e0ec468e49af8da2077c0d384b5061a109466548c38ed21f2c3688ad11f7a447c3b5893b126635bc5d587390f4e0c341f5845d034d10363b480d10f9616c47688087118610341688609220d10363b480d1223e2b448aa845d081a4642461c8c314a226bc3f18a22935f16c406882d10c1244ca461c0d11b02298c407c9b512ea27b43f6c76b126a24cc32a8c091756278c2ed41fb992e28b2043cac9162e2a0a00cc0d10db616fc00c8acb158e2a0c52e8905001e1ae473491028033034437185bf0dce3c5c043880f02ae00645668acf150a2b048ac8a5f0b6e1bf421588e30fda0fac22e8a73135e3a1c8de90bd03f6025a407c0d10b620b44306860912d1021e04380d10dc616fc37386d102ae00645518acd159e2a14560915914be28c42db86fd01c610ac47187ed101e117453983b1237a471a043c0d10dc61b6c2df86e71e2e1b44768879d010e1f2c5668acf150a2b048ac8a5f0dfa400c4a18bab15e21e9c539845d081b30541e9819d1185021e04380d1243203445da917b15122b445598a63200610344a44bb581a2441c89986fd176a25544ac8c091ade400c65e8a52976b16c45788c15010e05e47058b3d9a1a025a597c79d163f16c44d989d7012d2c5e6c08a5c938705e404b497b9e4241341ba4883963e287a3cec5b10a82169a078c0f114c51d3e1a587668b7f3c5c0bd86e50b7e3e746b945bf9e2e05ec424834b0dce1b8c594874f012e39840d685bf16791d3e59491350a7e18b40d1818300fa279c04b44098bc61024768434b86920d2a375c3e11e5917b62af84b5096606a416b807c85f70bec8174113877624ec4998053166a2be46de8cb102263d021f3c049091d0d062f78647156e034488140279d3e009c1a0860b155a055c7ee43418f3a2b2c74f80271cf90a6e67e90a10c8e04145a58aac804f009c74f860d07de42d45658783053639d2168c0f70c66179a013c0271ede2b2208dc5b30c7236fc3759199054a) (ReplayFast.packedGroup 6 0x2e0e3258a8896b72d6c0ab8a7f0e662a247738b3c96b70fbc85a8a89226621545a6c1c90e652cf63238a7c8d131d7c344838e967703cc3b34b2f8c62446211acaf704692c5e368815715a71aac6bb8f269183195432488c11511289685683788c330c9c3e0848116fa289430c81c72075289624083d3096528265a4844f1ea917662ec8217031103860708cf493ef1dbc49a8c0917a6152c3c449b39776407c7cc4333866603741af41bd837a070c8a849afa006268e5ad8fb4923301247914905808e05c406a48c3849622ae0c487669143163c56448938ebe4582447c0d123cd222e06891a49107034461745a78b62169a414cf2f1699203e2db8fce868f0d1444942d18b620b4208dc34702351876699834a8b6b0cec45045b38e421b1a1a3c61d013106262d9834681e70d140c4409781e6025a0bbc177012d05c60b8809682fb05f404b41298252025a074c0e9012d03b6076809681d703ac04b41838306025a063c0c7012d03360668096868f16d404b40c5818a025a0c4c347012d033e0678096816f02dc04b4023804606220c3c023030d062e011818a804300840c3412f804204ba3f4c3d70eb51ef680490731d863d923cec5bb19c5124e19d85bb1142048c4728493092242dc82089d704a238ac04b47279e2e3f5a2ddc765171e04ac2dd85b90eca12043da872723291a1e1088e948ccf167426f8d508aff15fc33386db0dc606745648ac30da21a1c6328a970d7f2b4c49d46878b5e1b6c37186fb1f7a3e8c700848119d612143438d6b0c0a1824640468780321b94689866103fa1b3a333c6db0dc60674566857f0bde2b24561801915761b44552876b127635bc59a8eb10cce1174700859d1aa228544ee873905ce1cdc2c38cbd0c9a159c40388ab16ce462c3368ccc8ccf1b8c566876b127a23ec49d8d6f126a2eec55286e300322aec2ce8acd0db62b244ee899d1e2e063437286d10d0e322c3338a6114961afc39c83130c9a3b7235fc6e51fee1b8c37d8acd1c0212043d5849f14ea24648bf4687959227740c686d1152e163c65e85710c9a3e2a333cc8b0b96298406b91708aff1b8c00c82fc833b00640ce857f01df006437180ef0b7d0f261e48abc8bf33bf451a45bf803a3ac2077c19d0da21b6c00c80ef0b2e007435c8d2f0f1225244a588d71ade2fcc2df8a63157a3ccc51a45bf8c960f222cbc19d0d7239a42cb45bd8cb62ab22cbc019033a15fe1f68fa51c6d125671c8abc88db0fb470c40f1911e03c2221ca59001e29fa0cec6db0dca3c5c00e8101004e03bc37383d7033a450c2d78607136e19cc3c1402782021b8c00e80ef0dce3c5c37286db004e447c0cec3d708ea1e447ce819d223612c2013c385003203bc0138e80869b16642ce8d7b14fd009e1c286db0da2009c5508a9f195a2a2a013c6db00b20e140808019003a3c5c36887891292252c46b8d6f004e038c7cc83c8804f1e244a58d6f1dfa009c1a6894911ae0f7422181df02c60e8606b8f98870b04043718019003a03bc3688ad114c62af41c28aa707421e244a488d71f32038c51a84438c1638da1d0cabd15a2298c3c4894911ae38dc7998bc11d3628d21c2c0191e2e0e843398385136e2f04559840d803238d21c2c5c307090e862e1801907ae1e0c1c2ce3518c50a6e521915b15690406080801d0dc603bc36d829b15a229845618a7514963ef41c2429b803a1b8c36d8101003203bc368802905360e821e4cab7069b2ad472a8a8e85373a945c287891c9a252467e8f1b065a0ecc5908e7682030074371801901de1b9c78b86e50db6117414d83c9088618f46d18f9d1bf210347478fc3069a455c01184cb0202125423684b103621de412f86011c6d12562cb819d03b644a415686c10afe125a1d0c3a115a111b637386e50db63e746fc84b71d1e0ca47bc82f722ae1b3a221c3c908ba007407780190dce3c5c37286db0ce6368c7ce840d21f606740ed841d22520d2c15686c3092e320c2828e36881b0ca47bc82f7013a106c36787651902457471b43c98db6117400e80ef00321b9c78b86e503be0f246d183ef1f3a12c4677832905ee1dd420f864121cd0f261f78019003a215471b429b803a1b8c00c80ef1e2e063436d86d1053645ec73387891296250c6b78bab1e36070c3d28ea508c62f3c7a3897d137a3b7214dc6db003a03bc00c86e30da23ac41fa83a11d020a6c52383c914790a6e2068abf004e29c455b822d1ff21e2414d8948881b0f243258a8e8793163c3d28d3487432b2c5318a4d1b162a621c2c32d0766390a1acc67f168e01bc6a3434d9f86133c747430b8eba341217ecabb05f7191c55842a38f7e2e2a096c7af1ada121409640ef803a03ba14fc9490d0e2f7a12ec217231238c48988254826f26cc4e9809681df03bc19e86e51f5a006478b8a0907c602446008f391c6d03be00c8f170dca03bc07d8a0907c63fdc3b2837b0cf22e0a077c6e300323ac43728ff707c603bc19d832b00321b6c36881370d7219d41bd80d70f1225345e282fb0f122524752846d19f6235c5e485cb1f321d7414f41379fee0f8c3c187891292097471b8e1b0c163c6c15180d706f6080477e8ea51cee08b409b425d91ae3fdc1f18947158a29dc55385cb01ae45c41bd8a4d040208b409b8a351a8238da09bccfd10a60ee41368137071d03be37180190dce)) (q (ReplayFast.packedGroup 6 0x12c06180f18b5e338a025c5af0c0e28d454c8a4d14ee0ee47d984ef01e22b14116804b136e216435a8d6090b329340278acb0b1e0e142928681118a080442c404b81e23ecc0258d791b2903c63038bf507c603c2025cfb309de29347fa84e909b216bc3038a99146a013c3a7804b0a46043456888bd181234ec53183e314492dfe3038b7f018503c653186ab01e22fd2648cc910f192ca653b8ab316521d743b08cd696532acc53b810f09f208b46528d8511d21d7c4428b288af71b24366857b0a85121e20d8489090e006a5afc4d903092ca6559827f14ed05b6416816d0c3527be3eb810908951ef618986d51975103e207862f2385084e1e5833b0b620dd431285410a72084c04b45f99f7a2b0a207c5b11a1a2ca2198c6ab1e25066e215840e830b1aac33d41278c0e049c54e819b030a23dc198419b824e181c54e894d11f60cc20c2c127156e2a3c521858f0c1628ac027861f0a4e136430389cd140a2af454e837d0f121b44198867b11f223cc3558d6f17562ad473986fd0caa066c01487a70cae2dca093c60b0bf2405c303860b1cde0d3426c858f0c96061447b89490cd61e343c481d307ae109436886810cf61dd40934185949a013c3038aa70b1e182c46b861f1e663e642928a6301ae13bc1e88091030a3ce4302812909ae1bdc22790ea869b2fcc2ce85c711b2303c2fc864b149a359c56543318c1617e48e68a43156e2af44c689cd151e163c32a83311d8622f430f8bbb181224842e38e730bb60d32198c60b0bf22adc547858f0cd6075c4e68abd148647342f784d909be066c5e08a591af60cc41df89ef1cba04320cdc3d70c0e182c04886f71e7219ec6bd86d10f120434303860b1292252c4a1894d11ae187c5d588fb239a2fcc42585f900522d7c2cf85a12012251c2ce90730cae195455b89cd0b1e278c3de866b0dee200c57484d909be075c33f867b0fee1f4410086d1062610b40cd4b5f8c0e04344a488d717e600a42e585c701ae13640c286f716be19ea64accc11b26262a648c4250309320e38886c89837181c0614a258c76087c60d85e906ea13a4856463b86ee18ec1bd465d8cb21974403472f9a7201d20c2c33b030918ee83590ac8bb3176422bcdbf08ae18ea2ecc5d90e5e2bdc07d84590bd619e42748a248e5f320c397868106e21e82641c5d90bd61cbe27588f08c7718ec6df8af7043e1cbc1bc8c69a15a2da627486808e5f36fc10f863b15ee178c340436396d20d8a12ec33d0ece3ce410b82af04ba3884393872e835706ac20f4c0b8e0242ea374cfd10dd12f6e2658e8e97a728ac0718a9c9347268c69d4bc581d646740af4b8f879e3cf25bfc6071a312b6e1ec812315b6401428480f2964b11f423f801a82730cec09c4a0fa0f616d24c1c7c10e324292065c0cb03960082065c0cb0396061a46eca0f074d21e62188df50f152096356806c901f29440868a8514ca2ff47a147338ed6302c58846a5876e0cb47a94671876e12662198c0c86b31ac419382a38ae61d5212dc03b0f5d043615186ab021a29945c78a7f038b203c043c019010e151c33e410d85461aac086835917dd04365e28a7b16fe288c0e28a7d22e60df488982a30d0a27d44de8a5117fa038c1da8c9111a6237457c8003104a21e48508eb71f96051c0868c5703ca201c12d8f9286b3071453e87bf238907161be87c315060a8c53c858f038a2a1c24c8e0f1e2619c20e2c2a3178a260c1f68fa5151207145b18732838b0a8c0e286a504461a7c37d898307da3e945448b7f0f862a0c53c858f14460df45e28a7b14a22ff407183b51952273c22e8425164a19fc33e855d06b12c961008b2518ae12c443b8b1783a635120e2c2a313062dfc511837d178a29ec2848b47040208745288bfd076a315c0e2880514fe252458b878893071f0c54182a316fe29e42c78bc514460df44be89f514763c4c0278671069e3c044c184ef0a4a22f46078c0911f223243c687890cd6075c774467185462f145a3820116fe288c53c8a3b009e29ec5288fc318ae07cc43a86a5181e19c25bfc3ef17b6215489947c38f860a8c35783ef16fd1f0e5118c6912922f1453d82a30d5e2e0452880e30f862a1c3c486d11906237443c82a30d5e2e045288bc514f6374c5e9867c99072f1453d85d109b219ea634cbc514f60a8c3578b8114a2038c46b88050ba213646e9867f17a72d345324bc59ede0a8c3558bc507da304c6344bc585461aac5e98bc498d32fec8994bc5978a0a8c3558a8718d22a2406887bf14fe2fa459e4c6994f22a0c2c78c69144628ec02782a30d5643d42d786071e2617f42778525117a30243c4864b0da229fc33e8cc1169607dc0664bc585461aac3e48be9178931a6151860d039f0fbc5fa412f839e04ba617d0ad19812f9e8568766976b2c843af8d0496b708048b64b4d8402315a151cbb516b62f9c5e2860705462d345444be796b62f4e1eb8bfb17b644ca5e7c5b119c52d6e5ad8607178b29f45e7913296b72d6c1f19185151244cc5a68bfa96b72a045e98a3b14ca2f145418a51003a2d6c51183b3045a29e48998bdf8b1e181c06184d916963b0c0828f0b11752f165e28c9914a12f1635a8a8117a628ec53287c917d229f45e2860d1a6d2f4e1f686b917f629f47d291c4979f03443238a7e978b288c6728a78976b055c53f8b8f803a) (ReplayFast.packedGroup 6 0x38c412487595fa012a412cad1159e1dbc49a8bbb181236b42e846f185b61aa476886331692086c37842db81a20fc416d86311da21a7402586b907da015c43942db81a2298c53b832d07e228d40d78aa701c621dc58a86370df22bdc2298d3f243a0b6c412887490ef0344568869d00ea0d321f8c0d107e2012c43b869d22f62c5431b86f915ee114c90e888e90ef0fc4378cc6f01a220dc8bd42159da218cc16d86f1087a2d242748215059a060c1a5842087e303443568b1b0c623b4431983f110ed2c6e06886ad18fe2c6c34e8b1b01a2245a58dc6ad01a234bc0e249df8d7201b20d7c01901a2277c5318b1b1e4e086c58a8ed115a22c645678825035e19ea58cc0d1154e3c9c10d82110402298c0ab8b1900ea1364086812508560f744a488d7100a43fc72589f314692c6e0258a4d07822b3a4efc3b101a22ca4593821f043a2c54025869d159e21644ef8b1b1cc2221a593cb2706f52ca60688b29159e012c5ec85df02ae20a42474b29835a03443b484f7043e2c5403e855f0ab61a7442c867a964f39847934b1b81a23fdc4efc3b106ea0dec19d821d125329dc1dd8a4c91a3178c2ee8a24835f47843b483b101a20d3c1e183c1228a28d452681af154e3b44319887784362d2434e41af8ed2170c2ad84d901a22b4434e8645064e06bc0d484b108ea2a2446885b702463ad463946f9a3c20b6658a86f9042a03447938c7f208e0b6443ac88f22f52166354806c909f0d44669483d83022c9a41bd043225e006c23c85f4903b1ac403647c38eca415479c4785820e0e3a375c33b22291a765678a9915961dac49d8c0f0b1e1f2c2ab8ad10d3a1364293851d127a23ec59a893511222de45dd86d50da61b4450c89a113c21bac335856d036e065c3fb87fb0fbe231c4018843106e07640278141027e29342e88aa709d213ac0c88785157a1f0c33e86ad158a08bc27982090b521f3c29587b90c3605ac7c447c396f23024100821d14c60f741af832d1af629da3c2c1791e4d1bae567876b126a3024887469d95a21b5436986d1159e2a643b5893d11f624ec6078b71126a30242c78ad11432268433581d3036e1e3421281970ff61f7c456883703b21bac5538a191342278433d868104021a74526804f1c4e14942b68b088dd726842e18ddb0cf61a040278a4d0d3b0a1434e45778ed62e8439f455792522b4227bc0191e4d103e1958b3082070c9408183a887ef065c0cc814a87bb4774544439f804a15ea0bcc211043605e403e438597fa3742098c01907ee02643b3404b949a012c098838514c60f8c51a8a9907ba1aac5fa839f0c210f765598ac51652191c55e8bcf02ad0e7e5c48cdc870b012c0e283851ede2b421c2ca4d026228d41df834f1532013c0258ab3070a1b441cf88c50fd60f745628647165245ec2078abc87bb1aac800867d044641421cfc131146a2a640258ab3149a0f74565858f13be0e7c76143dd949a2a640988a35009e012c27b8ab2870b293454c8131146a013c0258ab3070a2e341ee84f7a0b6324c63a43dd9596163c71a89df1d8600641cfcb5f15890e161a7804b15662a644938877070a2b2c71a8cbd00321bec1cf8f26870b29340988a35077e0d3c0258a990db645b463a8201127213a42758b570f861b242bd87110b622b146bd8b2882bf13a43a7413182be0f740988a7714c629341d9804b22f60fbc54c832d0c1a2acc5fa8ac5070a08b427c81910e9e13a42f4868101ae080449c835f0d9237a443a43dd8096071674c86ab1c6e01d400c8d570309057e025815f1d321aac71b807503890bae014810c839f35ec8bd415f832218341ee8d7b22f6040607c8a248097012c08090fd15a10406025860b039e01640258101154e155c8bd8787154e16bc30587850b2e1d3c274902b136e222c58941018096040456885c30c162a6402c8a4d143226844f083ef178e2fd43e48ac502ae2b2c55e8947004e0bac6c68a7704ba04340af833511a613dc417415f8b862b441f7860b17ea055c4a386eb178e1f242e390c509b2439c0af8d9b0d02077c08e807d0a6e15da27bc66f0cda234c46c88d716a620f46b7894909ee1ef44b088c91cb6231c29590b28dd70cfc10b901106e643142128b1a84bb2f1c3e4860b07de2fd4375807904b90bae025860b07de2fd42e1802702ae07fc6d1874f1a4e17f41ca84cb22d22c62080d0fd0097012c08087c50dd1040602582eb103a29dc1968aa7146a038c52683b915a20d3403a810116b631ea1a6cc910219040602582eb069e207453b832d16a22a6451a80750e9e2af4198834d09b20402175ca631932012c5318cad157a0f8c40e8a77153228d41a684d901223ce4600810d066a04043558331030a262c3728f171fee41341754101949a29dc1dc804f158a0404116868110b208042778c8f109d20760258ad1154e29341eb881d09b2374c6588a63067632b404881271e721e0c5fa8d7b200e32e46cb90130bfa078409483950a0a15dc00d8b251fee41fc17c84b099632b4451a834f077e038c5a88d7b021a0494648c42b139d20760258ad1154e293454c8a35009e324440e8cc11962298a660c3d7077e038c0a385d1020a235c3eb89491a760432658c04b153232b455e8dd3069932b664a815699232eec60485d101ae038c6488a6280973ecc0258cad099616bc59d4cad8c0e)))) (q (q (ReplayFast.packedGroup 6 0x9cc3558a11078a08644f24273941a284405580a7015a1dc449d8d6f16e2303c7778527040213646eb86808433084c3558a1107620eec4f8833b200e36e483b86990496093410c801b06ee0dd410f843b1fee0ac429986ca84331a64125824d01d6006c29e86c6842727e43558a110d5213bc34d8213054227b418484ef1802086426983c50776033c4f28dc313e1084e34d869709de27e435486ab14220a844f6830904e613bc05380ad067627c41dd82128613284419f8308854313bc50883c105410c2618489ed07820862184c0a7015a085c2928c0f12761dc41d883c50776404480389e513e203e479385c08543283450880ab014e02b43b8893b1ade2dc4607873f1dde1484368847284e71d9c79c84d30a1a15e449f8bb28433029c05682138ee22e7429241c597b63bc20dacffd062906be0da8a890612084c0e281af209606d41ee809904e608644768539064201f2139c78700961a740d781c507ba026457a821307be412c025881d064e245c1468273089a0c6c16f82a104ad09ce0e2821307ba0f7c0d7904b036a35a429c8ff704e610341bd43dd84260f7c0e281af20961e1c025820f063e2074193828d03f21b3429c8ff704e64834106840c863f012c34e42138f0e012c109869c854342b41e5907b17c20dec1d381f92371084e52681b51512012c56782131e9e298a109c213038a1c443648de5035e0f7476d82a101320c7c00d43dd842607140d7904b163e103438890ef0d8e14e48258467231e0264190c9c30c4d084e52681af036a2a240258acf158a3d3c53183dd064216c48f5904b215a29340258acf00fa3fdc8b780fb0426438451a8a77040208b48188a9886430f740e281af2096012c56781b5151229345628f4f14c642b4036876b081a122431285390a7e01f47fb8467210a463c7f7832113860dd43a984ad036112260258acf1342278450c80990b6e463c559846700f214e487791250e921bec0298be114ed119e03e8ff702ea076c0d8440d80962b3c3b5893517762a9c0d780d7081a16642e5440d8c4a14e4320862687bb012c56781b5151229347a78a6300da071425043db8676406a184c04b08cd09ce856809a836b06d40e2c6d10f0e012c2ab41b58c3a1e1c0258acf0d3a1dac49a8c090f1a109441e8fef0d8e14fc7b4801a8297051c0da814a83771ae4734404b838a06ec6ea804a838b1ae402541bb861206ec0e2804b0d66170c6318607081a061433e84e904e639c2184c1bb038a012c1f686b31f2a2b443068057146a170c6318c7d052a0a4c53b820103e6088c08781890612298c19683b5071e21f45bc8f3f06be2a2471a80d7035e3e0c4bf4309843a012a0ddc1c50c1a015c02583ed03761f241938bd50eb20c1c47341bb838a170c631860d00960c240dd8a631c6a06bc2d8904b0c4a42b429c809a8613071402585c318c60c24531833b013601ec71a85390b4d0c260e28f6f15a22b1454c8acb0b1e170c63184f900961ae42cb867b09b2175428e8d7b117a3cfc54441c58612182c0e243098096383c02b804b07da2b4435c83db188a298c123c9ab11b620a479141bb958a28d453b89a11432170c6318a9907ba22ec184820109f20d3c02582471596163c28e84d91c6a06bc0dd430994ee12242e18c6306122a62244ca77146a0ed40ab8c7a861317bc5628a35076a012c1f6832d1342286427c861107ba21bc45d835f06b6109424487c9064e1d6418484b28913035c565858f0a3a136471b81af12fd0f7627c810f076a2be400190a1194a3aa432791f687b70f6c0e28a77065a1e1c55386b91a5e28d407183b515fa21dc55e8c7b1f32080446b867d12921b4449543db954e0d3c35c83db038a21545e0875b146a055c07189470b96235c4a48d7b07b90c2618488e688173bd466d44098d6e0c9c1e9829487e3163c6ed42db858a41c466442d989d637da161cdd314d9091e69686bb07da0c9c30690f2842b130c77140178676239400b8e86839f3b44798825f169506be0688247039e2b4416181af0096425c00c8f230cf6177458c41af842a073c0688acf048e06bc34e80d115a21dbc49a8c0905b20f743c6821d084a308a16cc0d105b5085606881af039e2b44567876f126a302434e82c3048e1e342128215154e0b6416dd12f2086421424485f485b345ec19d83cb06ea035c412421581a2073c56881af159e00643b7893518121e3421282c3048e3b4410a917b06760b6a10ac2c301a2073c10a869c858703440e783f10d561aa434e41cf848e034458a86f9243a026416c83f119c61ab40e7424781a2091c1f882c305b22b421f8c0d100da277c02542db843e102434142c38586091c16d840b02ae0fc4768440b81a21e1c34e43f1843613da16dc0d10f0e012c34e42c381a2091c5628a77035e278439882db159e0fc453190b91da22a9c3b78935127624cc5dd8b71166a2be400c89651e4e19ec526820109b208b41348c0d0b8e0b0c3ae87611f921a3c348917f071e15bc0df831687e3034412382db07e22b3a16dc0d100960b6c0ab43f181a229dc3c38977106e2a2216dced10c66102a123c0d105b6091c1f8804b0d7224645b181c4848f1be412343f181a22b3c0d7869d0d5242e4768876f126a2eec00c867b091e136487f8c7118e50b6e06882db10ea298c63786a907e228d40d786f1154e) (q (ReplayFast.packedGroup 6 0x455c49c86ca82db242c44287eb016a272404280070d0a010401e803f02da26d466389b104e609b4100828d13720e3c19a8e1502190a365db83d117fe32e2139c007016a27240428bb7135a331c4d883b107721dfc3c089b90d6a1bda0b6c90b110a242461f8085000e05b44e28273137213041d883b3188a26c2139c085000e02d44e4803d007e21fc66a89ad1362038c795416d910a021400380b513922ffc1d883d7098102164ec808513c21dac0038041007e010c49d8933166a2be434886930ebe1bec62187ad137211741c941478ed62e747294085810a09cc4ea4085810a26e43428147076e0eec4da80131361051e0b68147136105b6020808513721a1401f87b32142004c4da4085810a1dac49d8c0f1ca6192c4ea9043139902160b689b1028e02141e0833b136905b64e08007008200f4021876b1276303c59a85251ca61a4c2c089d50df61b6c35b875082ab0f641a34085810a02d44e4814707622c947434085935a02144d883c5028f001c020803d00861dc449d8b71181e2cd413784670d260c344ea86fb0db61d5c4e085810a4902164d68147136a00f40218c971276303c59a846713aa1adc04289c0828f1dac342893b166a119c00989d481130f141dd844c800f016c0448007008200fc4ae8043091224d449d89331812224459a8af908ce0acc34989e10eba1d7c37d80d10f7627344ee87890f1a1b4436986c70a52186c0c98ee9213a0fe474b408993aa051c04489c0828f0f744ea87c113c221641bb408987ba276401e80430ed624ec607808597da148a009c21d07be0c9c35b8f21052a0a3400590e31846448c02b81550fa5002e35b821d089e2d22004c0d7028e26b2003c48900b610344f080d1139a1eec4ee87c113aa02240058009010a001c4ae8935127630244488f3f166a1e245bb8b1105661b4c00987df0eba05b2206c40d09130f74239c76b13b1119e02080431b3110361ee89d9081a0edc4dc83b1016a27241e189ad006e26f40208043126a24ec79f8b3513ba1f1c6cc89d4881b02d44e4847313aa1f1c4ee8467126a24cc79f8af9137a13041a1840d0ecd11ce1ee89d90082010c37e89510ed9119e1ee8f44881b16dc1bb43dd88ce10341ee80b513921a143d18029021a192c4e681570c0e35ac61483950c6643dc768440d881a119e3df89e0889b26b42da89b8881b02d44e486850c9627340ab840d0a2a47847f0440d816a27241ffc3e317f50f7605a89c90f7e278434281bb02ae0dde32589cc866f13044da43098c8e2732139c04100861bf45d18692816b191c4e680d10ca22782055c3370c45029e3238a8c81070abc153817d02e614dc03e40818dba1f1c5ae8799170e111c5e586b70aa617c203fcaf11c15017e69d842b12922014725405d8cfe132c5a3405b84e6284405389e907da016c7d28a1880b7029c4f482731422016c57e8a0c80b701fc040805d0106016c02f80b512ce02ac37e89f9239a361c7cb40b5816a28043288308816b0ddc50a80a713d209cc50886b307da1fa45fd89f113fa02d48e6860b11ee23d44f2880518121e243688f230cfa2d344f640b584e6284405380b513d10dde05389e904e628443598f95014e27a413983ed14210c2650c82731422029c60989e8860711045df42cf82ee01f2144c20f1e7109ae10e80a88433015c63e42139a961daa0fcd0af01e502fe5a1820f031102b61a18f6281530cec2289114814f029c1398a10814f02a450680ab015a473447c8d6f0e7a084c30f88530152283403f808100ba020c02d805f017e259c05580a7015a473447c8d6f0e7e1b444fc8cdf0a4a136434581f90d01084e0548a0d00fe020402e808300b6017c05f8967015602b4490873d0dfa007450c40b181c6319a054c7c9017e02a464c89ed13f2084c66f91cb09b22f1c5bf89e513fa055c0718a0518ce02c47cc4213993227b446287eb0426374c4f8421380fe020402e808300b6017c05f89670156029c1d9828883f3080413541af867a32fc83f81f304a2028417f8486817f084c0d781f91422029c056876b127635bc60780bf18621a7c10c8a0c83f302ac0568f2f141a473447b88f90c3e35bc39f86d1030a136466f41af835e084c0fc83090cfa0c0c1678f170d4210fc40f41f983f20c261bb8a0d035e0c2450a8213015602b41ee867d0df61b44687873a87bb06bc109867d003227ac36741f984260c0c0fc86a0860706bc109887083f3084c18181af04b207e412783dd054e112c1ff87230d82282c341817d02e6434a1ffc69f07fe3c5c0bb81730a0e006a1ffc6830d8e132c2a881831a250f760fc8d5305610dde0d78ec886431b6c64141af84b224e44f68213035e0c847768a0c864327b412c8939035e08041848a15042602ac056832114223a3c0c28e8d03ee1b4435091810df61c9424b873b123e302479f878b13ea109450941af8cf20c2450a825907ba03440d78b010d9a0ddc2d8915686ef1d3c1bb43dd8d921b343918fde86ef003c4fa430984263bdc3718447040219ec26c87c514220c244f6832187821db45cd8eee861311441ff8801140a115c81b89fc85433bdc82386e30cf623b42a891571b7e23c2139c76b127a23ec8e642198df6281a109c2130d5228343558a110156029c10c89ed07821dc449d8d6f16e209bc1118c25140d086635589f90d52) (ReplayFast.packedGroup 6 0x16c67f44c3800e3b72260c00700b6300a255c007134d125e003805b1e0512260038e2e88e7001c02d8c6a88cf001c3ee444d800e1f62206c0070fa10fe600387d487bb001c3e743d1800e016c5744381800e016c403437780b6001c4014337800e016c1c04309800e016c3fe408f800e016c04742f780b61f7a159c05b0ffd01ae02d806a852b016c3fd428d80b62c1a140c05b0fed09ce00387cc8443001c02d8dfc83b7016c57741c58876284a0ddd00d0aa60e7a097c3ab025e0e9a0c9d1bb1509061619f82170b2505c645f89ca82db192c78d8af114fd0216856808482bb0774090815c828f032c30040b580b6001c432833515e2118c4088f6b1ea615c4635808f017a218c39a4087823a17fa021c7c101a20f8421d833d17ca11ec021879f03ba061c010808581d60dd2024c2f71149010e21d8fb6808300946b4403f853a00f62008407032606e2015c59d19e90026372853711d9001e01589d900821dc401589d9000e274401f8009007a26d402489b1028e27541d883bb13720cec7168c52808324d4604803f0da202143c489dc807b02144ee800713a200f44d88041010e00ac4ec876f0083051c4ea803d1362001c4e8802b13b20edc1e189b9030a26b201ec02b13b20f043b88043135a00ac4ec83c1028e275401f808513ba002400389d1008200f449a893b12663cfc5b88af9137a09bc260830d1262314c23a83d51f3a077c2584043805627644e0814713aa001c4e880410086336c818893b0402303c0e28be2807f051c01f409f843e23443404087926a24cc79f8af9137a3844260403f93aa001c4e886a91d7e00fc38e8273010e3a2c60380b51391021e004800713a21aa433d84e91d7e24c40b687510eaa021c19384ab00fa0884856897a807f06ec004800713a21aa433d84e91d7e24c404f8e8b02da09cc01f89b502e2317201fc201001209cc01f89b1043601f40b8c1db02e105b600389d10d520024498808513ba00ac4ec8ff71f3a39244da89bd0e323cfc01489350ede325c0b642738402084410b89b1007e26d20b8ce0502e206c201fc02b007e27620ddc009000e2744354867b0bae178c2ee81bb09d23afc1008931138202144ee802b13b2010413989bd1cba26d485c848f215a45bc4d89031135909ce004800713a23afc4c189e1010e3b441bb41bb801200ac4ec83b1144a26d41e083c3136205b60dd89ac810f00ac4ec8201000e274435490b9043626d44d8803f878200fa042c0090de6051c4ea403f80562764020803d1169002600489b1000e274435680091362271400389d1010a24cc57c8003007e05bc6a440858056276404289ad001226c464b876f136a0ec41de8272810b02144e2800713a200244d889330006352457c83eb0eb600fe01f808713c201044dc8c61137a00244d8816d1be60cda139d137137106ee00389d10d6200ac4ec818513720edc4da821d1411061635882451f7632d427a871c82db00244d8808713c200ac4ec8041007e31841db89bd1be626d2004c9c500562764653808713c200ac4ec800713a200241dd83c5078226e44d689b51cfe0dda004c02b13b21db412c89c5127a30fc00489b902da26d40c289ad00e626f4043800f13c1061601e803f196505b600489b9007a010449d8b7104da080449a8c09079602a44ee808986763d7a004c03d008224ec5b8826d127a30fc4998af9010e278401f8c6121420e3c4da832b040226f421d803d007e0de477d8008810f271401589d9008200f401f80d1139a16740b689b1030a26d404389b907761dc445a8935126608045dd8c0915f2171c2e5838f09b2035c1958335137a1a047cd81ba810f021c4e4816d136206144da8089138a03444e6859d0056276400389d1008200f43b888b5126a08040a38bbb13aa171c0e2c4d91f3d022601589d9090202220ddc3790da236844ee418582da26c404389c90056276400389d10782061482784c0830b05b44d8802b13b20f043d9416d830a271406889cd005627640b689b5010e27242ce800713a2322c4d68adb13720edc3b88afb0981051e015814713b1061601589d9000e2744358814713a905b64e280d1139a167401e8043138205b46d785c682db001c4e884d91771021e2f789c51a9220e449e808588e600ae01589c9010a27840688308810b00ac32889c8805702141eb802b139a007432589e0805702141f1800713a21aac01589dd010a0ec44da84c110fa3cfc086872f00ea0d2c1a481bb0389021600389d10d56010401f8bfb010a2734068807513c226f40b689b51e5e275404389b918c22e7c4404087800e27443558bfb010a273403a85b7010d05b600389d10d562fec04289cd00ea26f42db8855135a2714071832f02da021c4dc416d808200f401f83b51035021600389d10d562fec4e2859d10aa26b4020803d010a26e40b688bd118a2eec3f58f330b8e26d426c8bb90cfe26c410083b904d905b600389d113821aac01e80430a46394c26c8eed13a9021600389d113824174355803d00861fa404285231ca613644ea81851e5e1d047468caa810b001c4e887e90d562fec4e28bf50b3a185c42a89ad117a2eec79985cb136a035c7978bf1067630e409389dc800f02d44e48085000e1a14020804301de05b434986fb0f56278437e89d50d6a45b43a9877f050232645f4867b0cfa))) (q (q (ReplayFast.packedGroup 6 0x24f447d866b1276303c49a8b79157a192453181ff026a04ec1af8eb90a4d05b612e876d12662eac0b6829b8dfa39da12ecf6f18b1095e3b58bad02d907fe4d08abd14ee457c56289351266353c3268af903b60e3a0a6cd1315b2143a043c5af1c9e388c30487ed029a36fc31c863103fe021c8bd80290f2d07fe8b48d131ad5053672785af0fda388c3d085e72126109424d84a501ae021c48e8029101d021e2d780870f4217942f38bcb09ca154407691b10d99021e1f585af03fe393c6df8639031e1e5419180870bc603b411a8257003632bc8da92071a26053430142579a1211fc56a42358a0a37b2043c5af1ea2021c2658add15a907fe31882d1046a0e720cec4511001066e3718ef70cf613ac2748bcb165e15ec40082cd1b7d063e31c8dbf0c620a941cf413d84ae479438b86c8824f009c3b58ab8819f1c0c1e840a39ff620dc6ca4027831e009c6f98a590d72028c3e280cf153a1f2455b8abb0f7e012c4c6819d03fe34bc5158bd31af61d9c536832b076a273c2198431027a25244ab865711921954140905706ed009e0c780a3019e1efc0ce812704ba066c013819d024e0cc40c7834b03fe1d9a12ec0270146049c0ce8331031e0f8c3bc81ff2299009e09380a30f7e033c0c78ab504ba0f8c1f7802684bb063c06780a30f8a2aec3e48ab70f7e2a3c55a858f00961bf469a86d1024e06740cd81ff004e1d3c0d7860b0bf906be2688876833709740488ed4824f028c3df87c9033a063c3e28abb07ae11d40938bf51af607fc21d81ae831f028c0cd819d031e091e1f186b91a5e015c123418f81461efc02586570caa033c54e819d151e1f2455b858f021a1f1455d898d148601640e685db06ee0f444a4894b1286253445388d71ade2db447d866b05361ef40e98281085e075c0c78a2b1b923444536429b8b1e1b4c26e84df0a5907367398d2913c5067605187bf1c6d066e05187bf1c6e073452c810d0536066c0ce429b81461efc40d419b81461f1455d80cf1a7625244028a9d1a5e1fa4515819b14d906760e680a30f8a2aec08680cf14b234ec4a488050f7e012c197842b153a067433e800f040234bc7258efc839b028c3df804b0d72110a067c0a30f8a1efc02587c9039a1ae43ba8495035a0434067800f14b106b62d786ab18021d3c81584e9162606b47a88c1a819f028c3e487bf039a1aac24a85af07d228ac02586b9156e04340678ce314d9033e52183b9019d073605187bf039a181c24a41cd81461efc025846d0f060f8c24f84a5088640546fc8188814700740e68ab70d6a1dfc1f78a2b170229641618871156a2b845218769151e028c6728be9155107363b480a3039a0f8c5ff8e36839b1da40518e570e622b843b486e9157607345368b8b024e12520e6c76915c229645218a2b077e21c455a822d092a2a3c5ef80a3814621d455a40a3951e2ae40258ae114861a143eb8a2b039a0f8c5f78c3d1932024455b80a30dee3ce453683b918020434067c33508c60a6a051c3e3012228ac3428a431bce2aa40518a6d0676365c8098ced019e2cea3ebcbc71c6d073652c8a8f15722b84521804b14562f4c1df804f039a2aa427c8ce514da0b0c1eb8ab70dfa206c05687d70446041475786929037110c02541cd95722b841758ab915c21ba455d80271ba6049c5c54027951e290c5368a5907660cb4116868514562f4c0e68ce5009e206c1008aa9020a2d44302915d004e45b43a788778a0a171243acab910e32b843558bef00520434355887117d238da438cae10d562fbc5b0905d07de2e545a883310e9d1ba655c8e4f0dd121be19e8f7a90b31eec5c348558f76353222cc1ad08b20dd234cc81f0d961a647d5483d979643e241cc647145520de7418b4a904b16b45b38380903b3a8c408480780d622ba097c345025d200e079812920250fa630683e902011ffe0c485ea823316bc08c47fd86762e3a3fdc0970bcd040607c8101202206223fbc7230d9d1fb63c991c915ed1fae3d082df1b7d0d061a08aac8fbf2f2c40047dd89d21f660c48be68fab182486840bf8eca02fa3e9c5091cd91f4607c83e5043a18ea278c189047e13c234ecaeb0d3912466ac9116870f12441c347cf81360f7c27591ae8f9b03ec90a807c8f6742b45a74153840e10c4766414f82a6053c2f443a5a3660e923cfc65509551e060c9882e8eb32abc4b4864701a22ae23abce3d14922bfc5394751842e3bea294c75f12662be41dd80530a522bac1c046e998ee1ae4374474b96b61d2a1c2c38502191d265a98af917691d06136826f057a0c5a1c8c3dd05010b6e1bb8280814713e4116810f077232946c288e90ebe028a055c10f07720e42003c0070155016e02d82da8e77016c5b7473580b6391a32ec00700b6197238cc05b13651c3e003805b18151be6003805b0fd91bc602d800716111b76003805b16e5044e003805b0225176e003805b0bb51b6602d80071e3d1aee003805b15d9014e003805b00a51a7602d80070e1d190602d8b048c47016c36c42f5800e016c17a460180b63e222fac05b000e3c5218bc007062d17c602d800718a1177602d800721c9175e003805b218d1756003805b1ca1170602d8007161916a602d8ee88b4f016c7724567800e16a22abc0070acd14a600388928a47016c480452180b6258228ac0071dfd14360038ea689a7) (ReplayFast.packedGroup 6 0xa541408845115e232c1bb8ddb0a5608bc0a0813f0ace0fe4104835f0c3605ac2d441ad818628e404f86130d5a1c8406883050d3e1a847f8850b047e380c00d8555165a355403d8d13127d03f63688f1710f603ec79d40c38472027c53980c30da21b8c6af8a74818729c4533809f14e609642c78e0b0c122884714804f0ee224ec6078ec30a4a1364277867b0d021af410087210d4e088c818409f803a027c051c52d14d5027e27d83830b2e16bc06181ad003a028c53b83e3013e3b4478d40c381fa1ad41c184fb035a0fa400e85af0c0e29dc061815f070903f61c184fb035a0fa400e80a30c0e29dc3be8bfb06de2d2c07e8c8107fe00a424f810d039e3c6a1ffc3ff09f50dbe5fd85af0c0e030c2f4836f0cfd1536244866a8a8f012420f438389f60e0c53385470a9a293c53883e9147206b4510804f0d56163c70586070b5e2fa419885fd0f7e13bc53b8525117a3cfc086864b06961cbc013454d9ede29d22a3ce0b07c62fda1c1c3e9003229a435788b705fe30c41c1860703e22d02296c65114ed0fa670583ed09f61ae45fd41ad8a8e1ae427d83e9149e14b43e490b514ee151c3bb860d1786003c0868651035a29aa1f4c3e909f5151e4d484fa8a5b395c27dc01914d1137e5668a7509f628ca0a5c54b0e7500d65bc898d153a009c55c80e307861d842cf85a111be0d7c0a58ab70a5a137c01a86d90d6e290a296cbbb0a5900d610084d90069052e5bc8a9d01c6009c55c83c30ec20d7c1008cf90862237c2d0859f0eba30245dd898d0ed6232449d893d0a5a1b641468295166a30fc26c8a4307f21e240f286d10d061ab455a86910d1e145c0a5870e8a5b367c54e4291878a3b5a0cecdf3043a3c8c89b8dd90cfe1b442ae8765065642b48b884e9099a132c06b80ff00ae3fd446d82910c56067434f82230df61c8441485470a9a36245518a69144e14b4553454794ea28cc5668a870a8e2b422a6c54d14ee28d43c78ace8a9b1dec5368ab9145629fc2a3c4630a5b0ef4654450f865a3ada27bc315094b023c436446d8fc62b0a210c4b10e9a12d2183c6dd02a608b423641f1a31a07c2154c6ab1cf509566b9841d08420a9c180425384a6095415483071c6111b618b826e88cb19341e84443900e138220bc5c90a163ce48608604881f1c843b38e030b923ce200cc01d00310fbe1f7804a8033170c2078019004d01c626c8070803300640ab440f8c96012a1f7c64b004d0b4600082d1185d006603a801915a50f263f4861115ad091e0be841c83ef185c758414d8e0a08a465440ef8d6639a200acfb1002a1ad4077814d1e5e091c5a88dd307060cc43038b471f8607dc3b34247802a05343058382829b005435a814d0c1634da0a6ca9701de292c56180150d6a28cc6e987c9170229d45f48a61045a2a94196874a81df2bf400ac015029a03bc3f4801d15a216fc03a9191021a1aac697805721b22a94608824707da21cc5eb82b10792255c3d380191a2d0f265198a7514c20ed44028cfd20b22ccc719414d803a055c75840ef802a00747588075003a325488f4015952e181c23685af002a2fec4d483d707c61d9c077834b09d2030a077ca7517f60ec400e8a4b0b5e181c568810d0bfa13bc84088bb15f2207200ac6ab0b5e181c07783c909d213ac00a814d0bf90f26355801d079203bc303846d0b5e2b447fd89b70d02238458985471676399a1e4c01d035b16bc3b3834b09d21aac30381ad0032222a17fc2ff082d0e7e0f9825085fb034417e439d97a212d21c8c5b918010a6e266867a82f30cfc82a41318dde221a000c01d1c6e00042d8801909ee0a6c2a388ed0ece043429c90ad02f200a2000c01d1c6e01d40ab813100021aac7034131803a38dc3c382d1215a04c2168c1571092412c00c86ab143619ea166c0dd01ca0e42161c5730d950a6e03a85b10c3a1d9a029c0530ee109de371806d08a2115c3d041ff87c247d207bc29b1ce903065678a99158a28d45268a77045a40c2036cf6f018201b422080f718b21bcc7b78e4f018201b422080f70ed607fc6df8e75054e1e4c49d8d6f0c962a3c55a858f0dfa1cf418687eb0336086c35e41ff8de601b4220876b127635bc07b8e2321261b440ff83c881ef18c47a4817b182901b637980c100da39d47b780c101ee01b43258a8f156a2ae452c8a2b14fe163c37e8c97078627fc49d89331762195c32a8d6f175611941bb84050e7a219c0da41ff8c96030671186f3159601b406086e31ede1bcc8498dbf0c720a9c0ff86bd0335097614682f483ff086c41e406d9ede01b40cd40f79c463dbc3798087068207fc5678a99158a2acc3b5893b181e2cac32384d9157a276c2d8863101ee2bdc8f58b2e83ff021c88291cf0dfa3dbc3798651155e0e6c3b5864b12762aa46b78631197a1b445978539110505b67278f6f0de61b8c0cd88010d7a109422a849b094a2f2c2758eab040223b410882770a6e06242f580d701da15341d682d506c503067b78e23159e2a643b5893516f2298c55e86471566021c51a83c3073624f447d858f22f6030433581d307a61b8c0cd876701e613a411a8eab081e2c941418d22818305b412e80c11c460b540438e3682db388c7b78acf228a03065fe8e231ede05b455e8a8914c629dc8af89331c6e021c51a81ff01b2041c0b585ab018107fe54c858f22be)) (q (ReplayFast.packedGroup 6 0x4e207eca6d1f7e0f2c47280f7156e2c9419d908d075603f40938fd31576178c01382590112111430a85fc824f29b428281290042024207bc3cb012a2af47df8b2508ba0cec8468731024e24cc5d587a701ee03f62859076813b3ce41578fd680430274711802715722aec038876f15760274010847b14fe1204536893315f224d403880271572008422e81ff156a3cfc19a8a5922fe0e3419f821714863e8c5a18f8e813b0644012874f02da29fa010c1ff156a008404e8a7f0376296419f82171f462aa40c780fd18662ada0c7c6e3031d03f60138ab9157601c407e876f0d0224ec26c8c0f16562a3a0ddc0271572388c55d80711a35027601081ff004a009c55c83491c620abc6fc8d430e521edc21281a121da3c5c26381bb09d60dc43408a59040208441cf8ecd075e29b2010c1ff004a009c55c8abd02da29fc1a48e31055e37e46a184250342008478b84c7013a3c340dd807b06e2389452c820104220e7c7668a6d0ca24234554416d957a07fc1078abb0afe05b40c7c18f042e23c42758eaa82db2af41078abb03fe15fc0c783f5004e2ae40b68a58841f009c55c8071179a01c40138ab903fe2ad44c68c091e7e296410b876d12662eac57c86570caa358c1bb8521156e1b6c34084eb12ca290c022911714d907fe0ff8e0308ba07fc84f8a6d0e42009c55c8d4d041e1d942d7823f09de0d145a285b314fe1b441d38abb00e23dc424f849b07063cf452c43a79c4607fa1a2c02516a908fe0ff909f14da009c55c88cd044608fc52183bb0ee624cc57c8e330dd229fa107c7210ece34540fe8fa711f907fe3428025004e2ae455e820f08ba07fc55d80710ede24cc5d587a70df638dc0c8874f14fe1bcc5369079198507fe0138ab9157a00940ff876f12660d1453683a70e9e29fc37b8712874f19441cd4345804a1c2a0ffc02503fe1c2c53641ff804e07fc55c420f957a009c55c834514da0e9c55d86b903ff0ef41dd83b71456290c52c8451041e07fa35ccabd068a29b41d38abb004e1ae453f8ab90dee1dbc4998713804e2ae457c865101262aa41cd8223117e23f43b346f7804e2ae455e86fb23a51ae61a482af1efd0e9e0138ab90d0a01c43b786f3126a29fc6048ce11bf10d1601283451b8e092c1d3870b15761bdc53f8e31055e1ae2385c19121911bde1d8802715721dbc49a8f3f07962962379c33508c601c40138ab9131a3b143b786570caa24cc5d58af91ed6176c2f846e98e4211ec71846b9a1da41d235acce10676300479c824b055e22fc24345858b0a1bfc39b46b3a1aa17f2357c12b0c0915ee028840d0fe10dc66d484eb0d02085c1b887fe8a670cdc38544c7898e15ea01aca2b00e2009c55c898d153a2f4c64b8cf5126a167c01a8bbb181217445888442859f0cb47b54083855a0a9c041801b0a6614f4167441380e2104a30ec4771325184622e847b1c6629fa160c2c1062d182e6fc8fea8bef03fc22545e38026290a222cf3907960242065cbe1088a032c57945c9804e2ae403880890ede24ec59a833b0b9216643ae8de711ca048c1118db90c0a41042778691156917260138ab900e2022454e876f126a2eec2e485cb01ae0f6a044c33b00e2009c55c8089145634c4886408987960cec7168491004e2ae40388a43151e013c0448201116a088c04a83f7157a1dbc49d8b711c4e0b94099898d0a8a30341868425057e16fc14685630cae0f421fbc76f127a30fc1fb8c0c8113009c55c80710ede24d460483cb011116fe1e5833b164a12c40f081c702710dbe0c4884706dd160e4f183770a4101c62e48583004e2ae40388a43077629b419d83c514560ec41ba8373171e035c10b8a9d0b7e31b45ee81268b7f005c09185b507d341e41f440718b0616fc54e821d024e24d45dd8c090f1a1e2421286d121c601c434045c9884a009c1b28ab88b7f009c2c18ab90b7e29b41de87d1145516fe2c1833b0f9d165e6f58fe88b070ec40138ab914b20f041db83c3148628ac52c8027157229b43b589351e7e29fc01b834308ea12541208db9186a006a2aaca7f1e7e24d409344fb804e357c55c44e1833218021a8c357126a3cfc53f8027157230245888bbb0b8626343c48cb706a2172c2e8859f0a9601cc14a8a2b115a00d4270433394da13ec49a8f3f14fe2de45dd85c306662fe41a8807317a63ee21a8c027157224d46048b11177624cc4c68aa9180a437c4fb8cc5052a0d4441782150a5b19bc1fc44fb926a30245bb4497956a24d45bc8c09065a21e40138ab9157a24cc5d58af9065a3dac352893518122c445dd898d09f608c42968cb7092d14b632a8abc89f726340138ab9157a24cc5d58af9065a3dac352893518122c4449d8b3517764284492837706120a0440c89f70f1232dc2a58d9f022d104e013876f15710ffe1a48f6087d33ce430243838b6216641cd876f1266000c2fb810f107106761ef819c86df06243fd41ad8cae06b20e7c2ad003506b632a86dc8187030c3048e0a8187030c04f8a21035a29bc5338613039e3e8a130cfa30f6a1b2420985af0d921b1c8fd81fd072a13a40668604839f0cac51c81cf14e21c4c35b86db0f6a1b2433e8583082609820e7c0d114da1934324809f14e6170c4bc858f1c4629d43b58935127624f46048b791122353c6078b3511f61e243c6866b0daa1b4c0eb82b300d6) (ReplayFast.packedGroup 6 0x2cfc2ad8ce880db2a3c01d8027157229fc0148259157a00dc0108abb0ed624ec4998f851ade2eac35b8d630cae195455b808f0dfa163c4368396806f008455d8685007601b2002c7bb0009008601d8a590aaa00dc54e81270b5e00846bd8a6c806b0bc436e402181962af432b8027006a2adc01b8a9d082624cc5d58a8f0caa00ec52c893518122c4449e88fb12762cd45b883f500e22ae404481910f4e11740f98a430d6e008436d8eed09d213ac1a584c702ee35d20f9c22d060e1a4c28c804f037712ac335419180762964196802715721bec3d2917f14861b6c19386b7030b0a8c36341278196125207bc1db2141032e01a90a7156d00de0138ab900762964038876f126a302401a8ab70d0a1e342188239092e00dc1a88a6c806f009c55c80710ede1a1401d8a59092e0cca01ac02700e22ae43b68935181223240138ab9007629640658a9d006e01c43b689351776302407b893d11f624ec59a898d006a290c3c4903d05020a3407e8127098a143201bc4310daa3db201ac027157200ec52c80710eda24d45dd8c0901962a7407b903d127a23ec49d8b35131a1e244648225051a0a0401a83eb01fa049c6f3850d006e37fc5364127977622542e5866f0cda0b3207ec6ff05e903de427878c8197032c01d8a59004e2ae4038876d126a3024112893d11f62c4437f898d09f61b4c12e40cb819609640138ab900762964038876d12662be449d8b351ade24d46048e1f0022089458880f68023163400840f7804201c44c682950c820b9411782e70d1e1d7c336838b07f229b405b834313a5032e1fa8a43019629b41a181850ecd032e0138ab900762964038876d12662be449d8b35126a2de44c6832d045a054c1c5838f037e00841108dff183a19b433885d70da21b4c14a83f9016e02e4274903e811311a48294067858e225c486843500ce1b5a01dc0fd01ee2aec0138ab900e21dbc49a8c0901961e24368803b0b321d940c28a9d212233d46a880d709b2417c1ba403b81ee2aec0138ab900e202243b789351812032c55b812714fe03f455a87890da229b44998bab1d662af45dd8767215a00ec54e909103221a0433e84d90ba21af406b90e283231b4401388ed043a1af414d403ba15a03f455a80f71576009c55c807101121dbc49d8b7114da13a47638ce90d0214f429b820106ce0dac1b4821d007601f42f58a43035208b40348268824f300421d80f71576009c55c80710b32061454e812719ea194c06b87c3155106160108188824f166421d833d01fa2ad407b8abb004e2ae403880890ede24f447d893b16e229b44c68a9d19ea035c1bc837504020f841ef8a2b148603841168269116a0c44189813f0a99032e11c8abd1c6e049c53f843b01961c5430e8df91da9032e11c8abd01ee2aec0138ab900e2049c53f8e37030a032c7b3809c819708e455e81270195061621d861d1bf221bc57982ad010615940b98db6824f03f455a80f71576009c55c807101121dbc4998af914da01142f140fd81fa2adc46a8e37011229b407b8abb157a1a143798a7f01fa2adc0138ab900e21dbc49a8c091f0e1c447e086c90d8e0abc1ac824f17321a9a07ec68501ee2aec0138ab900e202243b78935181229b41a7898d01fa2a740938abd1a3a1bcc4648c0d14fe16a419e87670332166467a412781ee2aec0138ab900e202243b7893315f229b40c2808901ee2aec0138ab900e21dbc49a8bbb01fa2a740938c6d01ae379c5548721212224cc00188cd0d4213bc66c89c7020a0f847018d4d0c1e409c2518940824f03dc55d8027157201c4044876f12662be45368e03090a18442418223117e006a07ec0fd004206243b3833d215a03dc55d8027157201c4044876f12662be45368127119a061611186111c05049e39084d10a0e1b3c49f8d830602339a07ec02103121a1407b8abb011229b455e86f30197300453f408981ee032c84f8abd01122adc0138ab9157601c43b689331756195449a8c09131a195c2c18e370d6a29fa044c0cb213e0df407b8abb004e244404485c91c6e03f42228615024e17f2065c1851c6e061455480f71576104c49a8c09156a0cec1be906509022df4065810514fe146c11d81910f9e02220c8cabb082624cc001893518122eec0138ab9131a2a7466888c919b2357425f8442830b061455e818f96fa04ac3db909c830b2ad40c78185156d063e1be80fd079603dc55d818f08fa004c04485c9073e32e20c7c0f715760df407e83cb004e2ae42da8013011232e41cf80a105f242442df418581ee2aec03880271572263437c8bb114fe117406540f79fa62adc0c2833b0152063c07b81f31fd5063e0b68e36830b05b471b816d004e2ae47e98ab7030a1b8c3b5893d11f624cc57c8bab126a21945368abd151e163c32b86550cd6063c53f825713c60cd423186fb07a21b241fe8297080200f40cb8811077a12aa0c7c3df18020a245ba4185831e29b40b68451004e2ae452183bb0ee624cc57c8bab157a061471b8feb1e720cf486e8a0314fd063e536816d157a3f4c55b8451004e2ae44c68ab50dfa063c52183bb045a1dcc49a893b12662eec59a8af90e9220046828dff0d2611a422b875d09921a2454e85cb0a4602e4206418f9fa62adc0b68abd156a1bf40138ab91be6095a0b6c7bb1fa1049e1e5850b0a12092c1269061008e))))) (q (q (q (ReplayFast.packedGroup 6 0xb32224c0f31209005e1e78016888b16e479241fb83f607fa221c02f0db110d623e8c16884716bc278405b805e016a0e2c33d0389107e1a1848682730f2c09c44159cc217b21ecc3df174d01b61ec806c8827203418343f3858a33221f7c6e70941046e08d8188869b08e41a643ed9d820aa21f4d1e9041d0f8e5d782d687af258c14443c9a066083a1d9d14503e50ebe50e8330874f1894010439d8c5200821cbc62d00410e167d7860487070be47cb82d686f3048c45440c7818e035204fc11d013d000600084de86e300043ab435980021e02060c0010181064e000819286a300046e741bd800206f21a6c001122d0d26000921e868f000456f43458002460a19fc00122b10ce60008f3686670004307433180022922183c00113310c0e00083f28603000453942f980022b1a17ac0010f950bae0008acc85af000454a42d18002184a154c001155d0a8e00086148513000455142698002297a127c0011461091e00086bc83ff000456041f190ae11f427e41c983e21a7a0afc44d1031031e063876682af00043ac414f823a18120a1c4cf0d010436071802a81a30d2c12340838d92020c363409f81d20352031d06121b5012e3868337123500760008c648033279c00d40158c8e2aaa000c01500020f8c031815f0c0e16bc5fd8fb3230a012c325802121ba072200ac0190ed20a8c00e80151a7e2f2200ec7a317e61e1c1688001800203440a789530285000600a800100c6043400a801d0032295479f88f510fa0cbc0ab851f029e012c06881ff13e60f24513809f0cd60ed44088135069907fe00e80190512053e00e80d100c6043460981ff013e093c00a801914aa28fc1d98e5d0d56053c154424f90aa03420ffc7bf213203420abc531003a006406887c914aa012c82e8063049e0432077c39d097100760ff801d01a2018c08680ef00510346134815715fa03440a1415784d2018c0af81c902ad057e1348d3f02bd055e13480d10096055c03189a917f639a41eb8384854700740f9428980c645da134c01d07dd097632a85da849f0fb400741c18402327a0a7c3311b65051e06880208287018c17540759e7e21f2031c01d0096006403180751791045617f90cb083d018e7b78062818b03142244063802a018c00040c58f2a36fc153841e80c716bc031874f0b5e181c0e089b680c716bc3a785af00c6031403e824f13a6139429b833d046a46d4844801b02422d2a062c1430b5e181c031843d054e106c20f834b22d22c04268814680c716bc30380c5028609343608ff318021d3c20f811500fa0b5c0e085e900c62d2c0a784a88383181c2d781ab899617f208ac0771f420452062c1431c620624062920303560d2c0ff8607038109362af833883ff3dbc0af41c19ede13a42f289bf0abe07fa0d5c1431c6222aa0afc001002903160a18e31018a057c0e0834a82bf274c0c18422818b050c718815f0356274c0628422835709340af81431c62062419e834b0d9e13342f2860d2112018c0d5424d82863e8412d86c915ee190a0afc15f049a096e2af85530d9509360a1815f1f423dbc321415f828638c40c4815f0bd5050e12684151156349c2d7847b0285095e32d8a56849b11ec025824d0c960082127c607229109362d88b6b0c3908fe0c48d7a841f043454241f380962b3a038c6ff193500ee8418788806f30dc19a80b5001a11ca013c11d17d500861078021156a00ec52c80371576009c55c80710ede24d479f8a7f02e207cc55b871118122c4455e893315f22eac4c686570f121e3432a86d1058e109436386c9051a0abc1e8808308960b3c536420f80422ad401d8a59006e2aec0138ab900e21dbc49a8f3f14fe05c40f98ab70e2230242a287890da21aa43638d130d3d07ce01b8abb004e2ae4038876f126a30244648021156a38dc55e8657006e2aec01d8a59004e2ae4038876f126a30241128933175619545888f3f14fe24ec5b8898d051a0f4438290571ffa1e9c53682f11c2201cc5218a2b05222a3a0b8c47b1c05049e0ca835c81ef12d425887c7009100de0108ab510aa38dc01b8021156a00ec52c802715720ec41db83c1078629b45218a2b00db0914091834707d242f201bc021156a215471b8abd007600dc53680f7005201b453f40f7804205bc55a4037804e2ae401d8a5900422ad43b7893315f22eac49a886510aa2af432a8657065a00dc53f800f08c6024c4088f6b04b20f441c083fd16ca3f3401e403780422ad442a80371c6d01b671d8441006e29b423a83430c1500de2208021156a009c55c803b14b20cb41db803701ee142c284806c81ef37e479c83b70bfa1814082876f12662be485082230d4e05c40e58121083e0a9c36090931b7e1852036cdf90696107420d817d055a159201bc45d0c3a24dc45f4021804e2ae401d8a59131a01b401b8a9d03e617bc010845d08f611d430e8abd14da158c19683b70ede24d44998bbb15f2328c1c582330cae169c1c08817163a322c08b4021806e083c0108abb03e601b4220803b14b2049c6fc8f39157a2a740138ab90ed624cc57c893517761a144c686570caa1d3c37184bd035e35ec58e860514da04141db80f6841f008455d830300d907fe2a986c683e701b40108abb1be238da0c8c68f0d2619b427f41278f76307c12d406d80422aec03687bb000a1b8c5c380cb9796) (q (ReplayFast.packedGroup 6 0x12e225dc4a1212512e60e98e63128a0f8a22dc45508b617bc245c46f1cc60dc41db816514c624cc5d5905712762cd46b782590caa195c1c0808f16ce21b42458a5b1c9a1e9c37a837f0321122e356837088b711bc1db8ae488ab11bc1db811d076a10861b28a60876b059453187c709150c76234846b09810b7623782d50b6209a2155c01b05563b4a15fc651055103a626380e8834f1674644876a81d305ec6b981b1013203a424a802083430afc3c5411d8da2047436d8f170dc611bc1db816505aa077c73183b10b420f8a0bacc5303be10fc210411d8db611bc13483b5049e04740ef8f16823b1b8c0d382f505d609a408e86d1076205d44aa8c091e7e1e2c10784250b7105d637181a705ea0bac17c83b308de09a4196811d06e20ec432b81a1063a006c16e841502ae192c78b848502ea13ea16ec6d108ba18743d38c37041e192c382830907a210ac80190bf135e3c5c416885d12923d2c0c688051d960d820d0c4bb0972398416e861d08b6055c32581a1090a13ea0d3c455023a0d241b883b10ac60c9c37787c1034d158e368811d06920bac3c4894b1ade158c18687b50df60e0a2b1c371023a11bc13483b5049e0d2418786e506aa3ffc00d435583ba342409082dd235207421a9c72d133d0c3e0a382c98c8e0aa208ec6d10db6184422a846f02ca0edc17583b5049e0be418381470ac6028416b864705520a6414485af0c1217f486885ff072a15f4282811d0d9e07f47d142998b1e1e244a688fb1292235c4a5859d22563e642e38b1d20c619ac326835506a6136c25581d90e6a20cc18783dd05320b2222acaf708aa2162308c61107663c5c0ab864b090a125c1cb81a3074d184636d86d108de0ec416a83b71cc63c5c0ef83e30dc616862c78a6105ea1dac2bb8935061a30246d084ba8b371afc3b5446f88de29c42d0861506e211bc53886b7064e166c37d81848b370c04308837108de29c41d886210b36117462746218602313c18082d503ba184453a8a4f0c42006c170876b126a3cfc0d646218c2a11bc538864b0e2a182a2cdc3270b3612c230ac46f0db629c2308c46f14e23ab4376848b8c9614fa237ca4f06020f0c1f1846f0c220ecc3098a750ed624cc5d5864b127a23ec49a8bbb0b1e0b541b88e0b090a021c1eb8617098e1284335861500fa0654245920e8c2f20041d384871795185632b8b910b1e19ac4dd84aa8c270c043b5893317562e4449e88fb126a30242c78b110f4e195c38281ba8c230c041f18a4f0ed624f447d89351812163c1e18979028e184453a8b11044a1e24335864d0da61cd2308c14706020f8c527876b127a23ec49d8d6f126a2eec2c783c312f2388c3dd83d70cd6199c2ce864d22561eac39a86fb080911be23783e306020dc412c876b0b1e24ec4998d6f175611742528d7d14ed11be1f18301149e25e41b8825914ea1dac2c78935127624cc6048f3f1ade2eac588822503861294237889d0c1f1e24369828c8423084434040e781ce0d82306c58f094b195c32a87a50e7a10147fe84a50369168611c8a768b3f121c1d3459b94ea10941b283008adb1bf43b58ba51cd624ec2cf859b0b4215b432b8b3505cd182e24b86c68c0f05ec01043c1869e0f041d745ed8bca0f0c2f4c6511469179615483c31451178e82486ad227e19ea2edc3251b9a0ea22ebc0250a123ce426b45c980ae0a4a2dfc2451f8916e630e84b48b6f013c1dc826e8b630ed412742d98d6e0c9c16c867a802f0f3c790801684ff08b413f458389d219ea2b2c6ad0ff1150e26385428abf12143b3455596d2025a2a6c3cb1c5a124427585e501e20b422a1c4a100f9150615185fc8a7f1e6c3cc84a11795105e1df824e870f0e1c39584168a7b191c51442e789fe22cc45c840d045e0cda133cf3908f637e20b2c2690ed608e452e853d14c224d460481470f121b4c3c682c7127a23ec4ba864d02ca0b9c39a826685cf297429e8a61126a30243c6893d11f614fa0b2ca5d0a7a298449a8c0904d21e3449e88fb02ca293c1de82e70a7f065c13342e7828e193452e853d0c92298449a8c090f121b4c3c682c712662be40b28a4f12ea16a414685dd07a238cc11182330452296c6d38a3682cb059411c8a5c82cb294c134848112ea051c3b5858f126a24ec49e853d181221946b78b3511f6298433587890f1a19240e982c70da619345728197125a380c3da8c35050216a400d8a5b0df60ddc0958f9705ca0b9c0e882e30d1e05943af84068a7b1eec3d78c8d0f76307a29dc76f04d114e61a783c307d23cfc51945358b3a3d6c3c644f98496237218cc497074d0c4e18986f0836b06d418c41af8a1206ba089c4f902250b2e23a82ca810742ac041453180ee43da291c6170c85146630b863e8047185c01141878c2e061a0c5c6170315141e30b863c89fb185c2a140218c56008227dc627004113c68d380208307060c01044e59386008226fc53b004113363178020899318cc01044c78c6e008225fc621004105d60ba802082f705ec010418183020082254c6310041128e29a8020894318d401044978a7e008224ac5410041121e29c80208133026401044858b6e008223ec5b1004100ce01982ea859f0edc167414d88d20532029c3bb00a50b2e1ea82ca88e71d942fe405f865e017a22bc80b0551027e79c809e889b1adc59c42cd805a) (ReplayFast.packedGroup 6 0xbac37d8fef0e2a12740ee8121041e18740e8864b0301034e04082eb064e09a42b982ed00f21644069820f093a1bec6db40d3864e18746db8fef0e8e034a176c5731bee1d1c36342e3890e171214cc8d71062442c2e742659fae0ad201cc4850b3d003600680b704ca0a2401c83b305ba021c15f426580720ecc132800d0c960a641b8864b098e128403e811d0ac90ad615391690c3a12fc894429984ca003408e83710b86424c3d08bcb08a6121c86c8d6884cb00e41d9800d016e0b5c17c81ff04ee09941eb4297892e1872132c58f0dfa1e1c05b8269060e0b74099846f06e209640f1821112ae12943d342118dfa163c0f184050422235c30f8cfb02ce2c746ff80e50c4625bc26e857b0a4d078e2c786fd03c508462c786fd197a078e49089270cae235c67d816711f62c74072866b02d605f641a81d882cf33ec46b86fd163a172c3ae865702cd032e4b785d08073003408e8039001a04743dd800501962162013c2eb05ae0be47008c54801b003401380b7023a0b741b880e908f6051c32382a91eae1ed461a87b70b2a077409087a902e601f40f181e70a6e08440be41e7828e1b342b084191f46141a0f1c55109ce40340be40e7855a1ca43644027816e0be4175800d004e06f407386d506e21ab41a98269028e0b5c18382dd0266055c0f183d70c920a620dec34505d5039e07383710d5a0d4c05b814705ae0b7409983710c8e0aa40f183d70b3a06f20f1c4230fa906f62c7894316da252440288d704d2083c79f88f508560c1c13290630cd606f439a40e786e21ab408e8e92804f02dc1758269041e3cfc481800d028e0b5c17c846f060e04740ff80270da61b5407381e70df61b2414b81e32271079e1078f3f120610ac1968dff03c644e4428840305da0dfc230885d12be0f420f1c20f085620ec4a7878c82d737fc0b3866d07f1059e6ff868f0d1a08cc35d40e782d2059c0b5828d052a1c3c6ff83f90cda13cc3464027816e0be416b81ff05d609a41078f3f123e10ac006814708de0cb418382dd0266400c2c28949004e26bc85f80e705de0b8c6ef40e782d605a4402842b07a20e0440983b70cde079c29a80e6804f02dc134820f05d6400c4a18b6d12920be479f891f05ae07fc2c28903085600340a3846f065a0c1c08e82dd06e209641bf845f08c20ddc1c08867056a44e40b583150df61b1c1ca83b703c619bc29a880906b20a2410085a316d2009c15443b78ace32141fc43159bfe1aec34942b5852e1b2437d8ddf056a0c521dad0570aae1e9a1c9c0bd0c3503a6191843d161500361d980b705ae0be4237826905ba0dc42c78651001a195c32a80e907a2415c6a2895a81d3047405b826905d60ecc1b880e905f20b5c2c7830704b234d436986d5051a10cc58888e31296250c1b0cd6f1756129216fcfc103aa1c8c30e801b03ba04840c081d083ab3f0485586c7092e1254243861d00363e7406840e98c961bec3d286c70d92125c24a8487052e268c10780830c3a0d2c6ba40cf8e0a033a006c2eb065a04cc12c80e900ca10cc58881d5032a25244a58943100a33f46b7836105f20b5c2c78bab20ae19541c08843102e082400681e5022e12941c940e985d60be418381330cae1954255870508d22e1436986d50e6902de23783b7076a2944074861d02ca298c05b811d0c96084e391860a81d311bc1db837102ca0b7c05b80e9084a047416e83b107c612cc2588d0905ea074c38e86b10eaa160410943e387c611bc1db837102ca0b7c074842507620c9c73182f50ed6163c25a8b1712790ed61da8e6308de0edc16f8a6102ca298c4ba876b126a24cc6048bab20ae09721dac0b706e20c9c08e86b10a9d0b7e23783b702ca298c16e82df0ca2021c1f642df88de0edc16f816514c61dac1f18651076a0fd42458f84876b0dc423783b702ca298c16f8e6304b20b7409980e9016e1a143c3876b127635bc607893317560f5c2c78651076a1c0c38284210612226421b80650871108623783b702ca195c53143b595e2101439e8437112e226c44c88b10fea21ac02883150a4e1494046850285bf11bc1db811d076902de23783b702ca298c2108e4d01d2109416e83b105be02dc03e81df08aa1dac4998bab0f4e117417a84b488ab0b7c05b807d08de0edc0b28a6301d2109440082578c96131a05bc46f076e059453184211cc6393452d80e9084a25d43b5893b12662cd45d58dff1d6602243d38a5108ba0dfc2358df90d1e1a4c49283810cda13bc1fc80b709ce14dc26b8f3904ae026216fc37108de0edc0b28a63084239340748425023a0c8c10d82df054e3f64528442188de0edc52d846f076e059453180e905ba1cc408e8133076a29843b58935126624f46048bab11f6195432b8089066e244c1bb8789058e019c36b851b0956420a0cdc6c70dc2121c03e40e981d20dc423783b702ca298c0cd86b70d5a39320cdc45501d211bc1db897506e20594531811d05ba0ec42108e631c9a1c140cd856514c219ec1f184eb00fa06340ef85a10da61b5432b84c0884304741b880e90df611bc1db83270ea61f1c21040e981d21daa22ac76b023a116c07486fb0d8e455c33d40e988aa11bc1db836514c224cc5d5816514c62bc45288441023a0b7432584bb01d201f423783b706e205945318af114a211041d88923240d115622a893d11f6))) (q (q (ReplayFast.packedGroup 6 0xe5a01bc3870c9602c41438387006e097e325820d8dc61734297853f04be150c2638795241e0c8c106915718e60264253425f8dc614fc29785cd10022f2c229849b090e35a42e28419063106b649e88fb127635bc49a8b791ce619ac0d684ab065a03940cb835c806f003432580b10266173412f8a83068229c423185ef0ede24d4499865717562be401b83cc84bf192c00683870162097c143c0290b9a155c7c28651048e29f434b89fb090a158a12fc3eb0b9a1b8c29f8f850ede1ab449d8933181e2eac12f858f009a0a2c400854304360c8c106831b20dd013602682871d9e149a1c3c64b04d712a413b8801179613ac243856a84af18241a040b184ae0e1c22880a9043e02c4065c543100102c60588a2f04ae0e1c1358a47078a40b406b802b01950e1e0588257070e0f5c2b0898e87af0f5c1c384a104ad0e1e0588a2f14ba325c49a8bbb1e66032e1c38aa08163095c1eb80b1205a02a407f8217043e032c04c85788197095c1eb80b1205a03fc46780a9043e085c1e5833b08a21b8c4008d6908b2154c28c40b187ae095c325856109420ebc01491770ede288c49a893b127a2eec6b78c3f14762944071897d0f0e155c53c86fb0162163c65e80cb03ae101431144a18ac21b8c1e9852f0dc614fc02b8143851620042a184c70942483c10d915709da050c253c6c71e1a32841cb428b9796114c2538373090e207c476828a8a5f37140b787230bc5140e16887d30a5e123659285da87af095c37182770bb2046c49c864b06e612a43ef411b8dc63aac5b484eb01e62f2c3b3811b1001095e1eb825714e228bc1de876f1266440c57c893516f22eec550844514ba0f8c523864b0a060ad45418045157d11160718eeb18ad0f5e12b838784ee1764305898e856b121486e854084af0ad422883d704ae38a43b7893317561b8c400864b0a06150c150821f0b2642b417786fb0546091c222807f21e90ad61eb8257005238a43b7893516f21b8c32583870a86128413290f504ae0f5c01486e30c9638a43b7893516f20e1c2a184a104ca28ec5118a5114ca24ec59a8bbb056a45dc25f86fd045a1a3c3ae8b02870f20041c3842509190ad6014855f06560ad48bb8a51130e288a15ac387098e0ad21ebc64b09520f5c3ef425784ae0f8e2d890ad08a2438c10e82772212403a12bc257001a1dbc4998bab07c6192c2e685e121e90f8e13b86ad0c9617347c242778dc60f8c13b425f9522299c7598a7884af095c006876f0c4a097c100821b0c4d18964998bab149e393457886248c4f00343138bfd065a3fb42e646278ede24d45bc835b084a180e400864b0a85097e13b86e31d560a8c8ab85c50d8e15f43258603090a097a12bc6e30d5a35942b283e31dee36c41008feb1e720cac12b800d0ede24cc57c8a4f143e189467983508c4b192c2e68a5084af0e9421288010ab6095c03e4103964a040a310c4751efd15862208475119e0d0c6fc890702f602642b0807c8c2b192c24285fc8c23184451b42b595ee424c10984a1056a01f20c0c4850301182e325860a8a07110419e8503070e131c250807d054e241c7f1849f203118467268c1d14b5182e25483868c0f12541cb4181863213ec0c0801a8bc301fc3d28f06835f121424a81af09ad097e12f83968a03140406685fe86a317bc4998bab15e2118c1a845cf890a0e9c27d83951bc117362e78387888217347a483870131173e26384a115ee01f4132c2a704c9173622087a11e92181c24a84970d860d2c30e8f7e8b7312147be43afa10e0eba2d8c4511d7909f62ce827c8b4319bc2c8c40d0b0b20541e881170a1d14b66a7852d112916064c5869f0d421d9c28582ff1f8d119632484648af7091c15044d1843a091a245c7210b66123c36482ff119a13448ab848b16b115c63888caa809715c402545798ac213ec263807c8ae7195c4978cf48ac7048430244f989f202621a8c93512662eac57c8811006e041409983508ac312842cf45578dc61b24363893922ae3aaa209c41312e9154660c89888a07310426384a11e3234f2279c4851af513762ce912a897f264454044bb81ae173225cc7650d65122e856817f1fd511be27284fa870f05ec6b941c9855e0342031c0e70e42072459690ab0b5e0e1c0314127865e10a4093445b828e0cac7d1864723a1072639086c90b6607245ac86ad119a24e417f8b6901e6230a22ac24720290d8e37187a1084a3dcc27585eb01ae0d8a06cc0d9020e051221ec6471565103e2bc84fc870f103c1c380f30f6a142484a860483f334340fc87668873121c01080d381a606047f7443789561cd4575840487af18e41eb40af815e1fda210c647161d07262d9872103910ea605f833b0752285c095801b21520dbc04b85e10bf6309a097c2d10bcd02fe2d78189017e08f409744198eca08f463c43ed849604ba1f1cd650aca13ac6df911886c71a04100836287af11f42cf42dd8c9607ca0fac24f06020b740fa82688767069c175437fa15a3e0404b4373890e1b321acc21d18d21f3a147c17906ea062414790ac86a70dcc3b2868122ae0e9a176c08315e5047621d82131f82187400d81811a49034e0bd82ef1c3a060a05bc6fb05f21bf40ea81fe801b02dc0ab800d047202dc1b882dd023a00341d9826908de0bb435b80d285df125436340d3864e034c3aa42ed8102) (ReplayFast.packedGroup 6 0xb6636d8184852716bc19386b707a60b6427491d51d3a015c5928409052619e41d18605070a370220ec46d09420b64274834b0d6e1b6c3b38db103110b6635b8eec82ef1324266807c827b0c9c35b86db1dda0b646d8858309d604f41a58f9d089a05dc04f841d00ae127c14944a19a362a2487a86b70db63bb416c867d1b62160c2758201089a346c702832715122994766864b084a132427281b1027a046425685c882eb0d0c23a83d30d6e05d46d885830312467407680d50cf605dc275844c89370d0c7d1446d864e1adc36d8eed1b62160c2758189089a38142248fef03090b6636d82d888b32c44146441b88ea0d0c039844b083637ac02484b68487090c3928477055a385a0f3c3431e3a10d46e641158896045435388bf2116418430e80d0800b00140f343b3800a0eca013c005004d06f600281bc88a700142914451800a141a223c0050a710006002800083ef00140fb4445800a11b218fc005063d110600285f8806700140194419800a22821f1c00512550f5e0029208879b00143a2401d800a00721dac00523210e1e002911e86f700144ce42f5800a0bd21b1c00514e90bae00282ea86bb0014530435b800a28ca191c00515490c6e0028ac88627001456142fd800a2b4217dc00515610b4e00286448597001452542b5800a2a1a153c64b050f16bc1538087050d037e215832f01be273a0e7cb2d039e1b2214bc2951ffa0bc45b3812c804311f404382a7052e0082153c28b010e3e74894841d054e0d2c03e849509920082150c28b010e1e42145c4cd0dbe10e2143c61d04ef125c1cb403f846200fa138c32d18b606641ad426b9b6a233212fc00505f9086600282fa8423001454b420d876a1cf20e6ca7d1c2229aa0bec6d31a3905b657c889e82c71b442a7415181a2006a0a1c65507a104b67cb81908237165c22540e5800a441a069c7350cd5032e197832d041e01cc18040a9886603944e7408782f6314c069404d809a1daa040c76f0826013638c8934806f12542eb401f887e032a002c0370bb200dc2288005010e007c1808331051205b40f980810dc6200417c804d0b9a150c150820f1d8e087c26c8593215a0bbc37d82d7048e2bc42c789fb12ae256c0e681b311ae187c47d85d11d8619ac0ca879e809b00dc0b682dd003f00dc7e9801e806f00dc0548081009902a6054801e81ef17745904005800a3f4c00280a98f8e021c5c3811b11dd001600f800502da07cc054821f08a2180a002c08701ee1eec00288590237243c5e540f7803e013607b804d055103de2f7811a810f03dc043411b803e055a043c01f02ae021c07bc7c70d6e111a065c61d096d03161e9806d0431021e043845110b20a1c1f14087806e013202ec289065a093c15185fd0a1201748a68201041e341c23187e4809b007c02681f3067e192c2e6404d803e07cc13b825f003e09dc144825903e609a417c8301009a07fc32585cd041e3acc4ab88d7100a021c09982d7003e0be418387870421021e1448445049d013600f81f30dc61ab42b28db11e72192c2a18616803f007c01bc7bb0259007e01b808708a20314553801f205a02a406b821f034e032a00fc04d010e03dc00f85cd0af5007e07b8037018a01343b589351776021c00f811a824b0f840ef80f502c5007e1f084511002150c763821f09b20dec00f84ba823703dc01b804d149a29dc1dd80c515961dac49a8bbb154e021c4d08a35056a2acc3628511224e193c54c876b1276303c5b8858f009e102c18984d90aee41b413840f7806e01340628acb010e11445538a4d034e035c3b5893d11f6192453b83bb12662be449d8c0f1ade26843238ab30f86300454c8a890b1e199c19a866b0c9a065407b8133086d03de54c8a350546013c430404d806e0314553808708a2438c1ef80d70ed6069c49d8c0f009903162ec8087806e021c062917b0ac20314043803722f60d0c310893914c60f043b689351776110407b8aa70b3a3ccc6a88a3509b20b2c34081df15ed03de0628087006e45ec1a186211272046a062c087018a09ac10640c5806e2a6401b8acb14c6021c0628ac513421dac2c78935127a2eec47d8647156603dc51a8073024a09dc553859d09ba2c74335852d0c9a05f207bcf3304ee2a9a062c3d31b8a41243ad86fb0afa2a642cd86d10bc5021e00680370dc603dc8bd876d0b9a424c49a8bbb010e2a9c2ce85c709b23aac2b589390aa63f5c28c861d1f41021e01b80f722f6173404380c481ef031409986e3006e298c53b800d04ee0fac553876f1276303c07b804d8dc614fc2e6803704ee2b2c54c8f850b1e1ab4026814281ef1dbc49e88fb12662be449d8b35126a2eec56589a109ba167401585c701ba192432684d91aca2b1454c858f09b6191c3358591045e12aa062c6e3001a00dc53b8a63146a325c49a8bbb16f21114553826b04ee191c8bd8303073611041b18dbf0c720a9c2988fd70c3a13f40628b691bd60b4c25840b1820a3ada043c0870841007e24283e108a21d9c86e84b91316181400f81510f420dec10f8542806f02c401b83e108a21b8c40085d9050e1dac49a8bbb0c9617342a182a11d8e087c12384d922ae31cc2658ae306f61b3426789fb01ae07742e880f71b1e37ea143c5d908a220043718ebd20d208746f98765215a3d54755915709ce2b8c28c8f0d1b4a)) (q (ReplayFast.packedGroup 6 0x8320c2c057001e0c7c006841304b204cc0c2876f126a3024588893d11f624cc5d582250caa066c53790570cae12ac01d896683371dbc4998bab127635bc37e8bb10022183418e8a66830b0034007876f126a3024588893d11f624cc5d5841302662afc53886550cae0224255803b095e13020bac00f063e00340c28175076a0c4c5d8831a830b00340078a5b149e29745288463176105d6007831f001a0a1c68d84130ede2a04541893512761bf45d88161981235bc24c8011044a0c7202bc057028e05942408023023e0d0c6dc81318f6e1ed208fc21902370b643b540238902051c1f5812300e642f41bc91d5216e3a7481284cb03ba07441ca8e0d004633a40ac807904f60d5202bc00f063e046c02b8ae5001e29744ba80730df2294202bc11b00ae01cc007831f04b200fe01f876a82370964076c211013f0c4c007831b063e1dac20c803312760d844994057801e0c7c02b876b00bf24d479f90f480af048c0aa88571e72003c091831f0c96003c20e8e5f03f100fe4998bab1e0e24ec6b783410c1a473a010d087082e09a2007c00f00420764006400f8472003c0ab800f15ca003c01083c3007e17a4514403f80420ec400683c1001e00fc19980570db61adc1938475030a3fbc08f81dd09ea058413a867c80af008400683c104ca00fe0ba86b7064e1b6c77685830cfa066c275919d01da086c0c4844d10ae0ac42248fef05860f8a007c021001a015c134800f049e0efc198811b00ae07cc007805f05d609a4010824f077e0cc41a2894911ae3ccc01f828880bf00841d8800d04d2093c1df8331064e1adc175840907d200fc144805f040243ca007c05703e609a4010800d0c9607cc0398131041e027c0074131824601cc0f8820e80af015c6808057004204c41e190f080af00841d8800d02620ebc193823d0d6e12141498057054638242fe85ff0256450211ec23d0d0d107624286048527121401083af0d6e0a4c006440988ea10221f1c6db1fde1d52098c021001a048c03983e30262298c624864b013d04c6010800d00e6048c1f183c1013e07dc7848b82813f055479c83270d6e048c3028131164a15f4282857501e61d5462984e5013d04c60aa8f39024618141ca83270d6e475428283a70036208c098835487f7111c61043e3801a215c0f883c114a1008611c802086af076c348410d94f6043451142d9926a3cfc59e427d84fa0aa452b8a2919ee2a6a0ecc91103b10a2e4028c3b06be14ea143ca651a36293a13fc201185509be196827e83371adc6d84021833600840ecc32112723b220cdc32700421aa438882d88043066c014802103e6083c32582a102ad054624383968043066c0108151154e0bf44d08a6322f61dbc39989351a3a30345dd841c82a300840cd802903b209bc1c3835d06260b2c3b78933175619541bd8af912762cd45b887310db60a9c3258363065a08b48bf86a51ed6428422e837707a20cdc184815110ce22e440c86fb0fb6014c26286930322145428b91bf0ae509be010819b005207643b7893518121cc468e86510f1a1094137828714ae192c1454287926a30243c68425058e2eec4258b11050d09be3b7893518121e3468e82c7127a23ec32a86571776212c49d8b3516e200a451d8f5d14a22c4439d854b2106171c2e8875d01c60d5c7e484aa83b31cc452a8323130a2a7c53d8a3f0eda24d449d8933127a30245b88bab15f223ec5888655054e29a48a780890d4a054c850837705020c5c419826f1a3a420c09d81d88337066c0f9826907c60bac35b83fb06020cb432581570db6121414584251f3a30ac21c82010ab61a0a145c48505150fee08d815687c70bac13486b7041e397410083fa833700840cd8aa705fa26845318d1b0ede2a2449a8bbb181240f41f1878d083b0b1c21282878e621cec2a585c70b321674145419b83360a1c3b789351812192c07280870f1a10946b9809905150a9e23a864b010e1e446a1848701320e5a0cdc2a7050d05460438d430d921b1c0cd82ef055a125c21f815082371b6c23a81e70236475404e89e71f39102624281e7023647547ce84df0a0a139c26b42a78c960a862428087051613ec1cb85531f39046e23a807302350a2e0438255872e125424b834b04a90a1e01082658db61adc72c8eec80430084132802903e6055c153820e84cb07cc15f803f8b5e1adc36d8eed1b62160c275844d0c9613242374021807e0a1c3b78021158a2acc526917b13422a64323811308fa0a8453b4021807e00a414390f50db6192c23e8021051609941c2c4c900f90a1e01f8029050e298c1538a50850f00fc1438a4d22f62a6417e876d126a3024588893315f224ec60789a10b5e1cc43c48b771af61cec6ad85490a960414205851d146a13bc5f54287807e00a414382a7070d0a1e153873112fa2a0451d876d126a24ec499893d18122dc45d588fb1622195453c813d14ca08b432b808902a60f4414683170b1216dc0dd413d8db616bc09e8b69167504f6325876711da1254079403f827a298c787813d14b6298c1c28a4f0ed6192c49a8933181221945d58af90caa022432b808f0612218c4168287149e296c1ae8a5117fa118c0498811057600fa1d1c23105390e162d786b705271b6c2c18b3a827b1074072841d05fa0c9c35b8293070a04f41da43858ed624cc5d587a70df6) (ReplayFast.packedGroup 6 0x5940a3801502be1dbc49a8c090f1a109408d8f1d021201820afc0a7090247540af81bf03a330d40f341bf8eda24f447d893b181e24d45bc8165028e303421584331a3a1b54368817d002a0434511897d0b862da40358a7908b60804457858f1bb60d7c09f866a82bf029c24083d32152051c00789950ede24d46048719235608fc13c40a7802a003c18f82f5014e25d452e864b0df22b94528805708360ebc69840a7801e0c7c053802902be06fc00a837d220a05ce3288172837f17bc053815f002a0ebc014800f05ea0c7c1be8173097e06ee698841a82e70ebc3b686fd176224d449d8933127a30246b78b35175630fc32b8655044a2c44008914b052e1b720afc00f063e192c8808121801e0c7c279898e814f003c18f8015014e17b41e18a2f12da02e437c83e88173192c02b40a784b2003c18f80a701720054007876f127a30fc8a5893317563c1c49a8c09044a346c1be8b11220a03463b789331756195449d8b351ade1bf400886510cae183414686dd11660bc40c840b9801e0c7c05380150172346c3258057150102e612c876d176224d449d89330c963cfc6b78bab00ae183453c40a7802a003c68d864b15060d0402bc47503ce12148ea84df0a0a39b42a0401580ae00541bd835d06260b2c1e0876d126a24cc57c80a706c60cb4116917f071e06fc068814701720bec2d186590a52225205cc01506ba029c1b1832d001e015c1e083130eda24d406881471a9e0b2c49d8b35063615fc4998af9045a0e3c8bf81bf127a23ec5bc837b026617bc09083f5000a08842128dff1e2202e40af892e824317bc0a381bf06ba0d8c196800f06360dec09982b51d0a048413884290c92080c78880b90b21048622f837b091219240dd40d186ba0f04165800f06261db449d8b35063615fc196893315f208b41c7917f037e2eac49a8b7906f60c7c220865520ae37fc68283d10cda103405c8c5b048e3a4a053c057002a029c0a3848104320f5441090bd05e615fc4cd40a780ae00541c3807301c900560998057014e06140b2814706e2003c0ec8a451e9e34746068a810da2109400a800588f637e43da8c350f6e077409080d103a240941ca859518be00140b9853100f9076602b80a7026606140b281d9028e1e8c1b8876d1a3a30340be893b126624f436a8433085635bc59a8af911f608cc20982b300d60a3445188b901fa191c046c64914d62904196822d22fe19340c88f7708e1014e2098a651476014c046423380ae029c1b8876d127a23ec4998af912762cd449a8891026606140b2814703b230342158433084a347436a817d0f4617bc04684130c9201ac17b8295051a232c41680fd042a086c1968dff1a9e19342b38591017b14ac1e8861b017a3ada10dc00f14d2099c22a408d86e21db44998af912762cd46b7893517fa29944be8a3b1a9e0acc035822d22fe228c45c838f037e08842388693011a384c7cb84fe83b304cc0c28371001e2afc5388a470eda0cb4116893315f20e3c0828341132a051c2f7804d15420e6c30485fe830b003c18f8371001e06144ba8e4d14b6293c52e8a370ca238fc5d8822d0cae195449a893b127a11a41c083d1181235bc59a88fb16ce3d1c0088191051a163c446878c830b0dc40c281f90ca207620fcca6f148a0cb40a6849902a6195c32a817d12cd07661b8876d0dfa2ec449a893b126630246b78b351756195c32a8b11044a00442098297098106161b8800f157e26545388a470eda0cb4116917f126a24ec49e8153093211ac2348c09166a23ec49284ab07a200ec14640a780ae029c0c2848107aa0d0c2e9892d1b7209443db8e30830b015c05381650782051c0c282d90edd0616240812790423ea485e411f95063d3c52340a780ae00a405383c114a201cc57240a7801e0c7c053807315ca01cc3b7893518122c4402b80b1044a44143b7865512762cd46b786fd0ca2004432b8989148213040358e73045622e42c781908163003c1a040a7801e0c7c02b802906fa263c7ae8bb10ca2117462688c10cae208417086dc80af04cc02b800d030a051c0b280a706f60c4c1b1876d065a24d44998d4f15f202c423d811f04f2167465b88950c92193432385a0823f051c10c85af0c1217fc3da81210f6d02c6189876d127a23ec4998af9126a2de40a3832d1a9e0dec099811f056a17bc05883230b3a32dc44a86490c9a1682058c00f065a051c09985af0c12084420c86490cd6193409385ff016212aa053c1d907ea06140b2814700ae003412c813303f2104c3b78935127624f46048c0f166a23ec588878916ee1e3432486d300d60bdc14a828d050222bc45c88cb105a1fcc028821504f2086c1f880a6842b1dbc49a889117761674015884f0b8e02ec10a852a843717bc32485c307e22a4407e820d94ce0644326823306ed07e60c2814703b2059402b800d0266003c4ca8a71065a1dbc0408935126624f413c8c0915f223ec12b8b110f122ddc3268647155a0e6c0f88edf1d6d07c632484650956420c14641d9830a05940a380570266047c2f78bfd02ca051c006800f08261dbc68e8935126630244488f3f15f22c445bb91ab14ca2a0432686490da6353c035828d11960f442c2852b1d6e16ac1c9418584b203b402b800f063e003412c818514b629743b68bb1127624cc6b78bab0c1a294a0cdc28d0c82)))) (q (q (q (ReplayFast.packedGroup 6 0x89458880d881d31d9c1a584950fa5036632a860f07a1034649a8c09044a24cc5d5893b1ade3cfc00a816f14ca2c4432a864b090a299c2c784d50cae0f44053828c819f00540b7893516f200b479f8c09001e29c45418b110c960cb424280e90f12029c39d409f801e0c7c3b7801502de24d449d8933127a30245bc8d6f17562be447d809f005a04cc12c80bb0d4a0b3c3388225026602f202ac22500a902f632a84c1095600ea05dca670b1e1294309409f802a24d479f8c09001e2a0c3258789011b1b4416f4071820e1752030c405036a1cf2017c6d503421ce2016c02d005e316c4bc40559192014c067819a80a708944648458802b003c00a805306f60d74189835b06361dac1e1893512662eec5bc8af900c20d8c1968055059608b413790a10216041c03882fd028e3ccc191839b013e0ad4742808c813f003c22a408d865a1dac49a837b078624cc57c822d2142042c083807105fa051c6a7917f127a23ec5bc8c9d08be122432485dd0cd6103409a8ed880e31dac499893b166a19542d285d480ab014c1ae806106c60cb40078313063600543b5893d11f630fc4998af912762cd46b7893510ca2de45dd835b06f6096402a81471e66191c6a78323011a01c415a847b1c0210142c7821080e30cb41e184271d9a37741628205056e01c420685dd0801023617d814704b20f0c18d831306f602347ac81d704e21934324858f01b209cc1738356811b051c12c832d07860c6c189837b0c9a02346ff809f0c923a8470984f6813f0acc14a884501a1023637d857f04c10156007831306361dac49e8c3f12662eac49d8b351ade0d741e1831f088200cc04f846b08d219542528651070219a43f98b6700aa047c0c8406180a60d7400a835b001e0c4c18d8061059602340a3848104321dac49a8bbb028e3ccc1918b79078616bc6bd82b51d0a1dac49a81471276303c6b78b790c9a02ec2c68e0112de3b0c10840bb878632741bd84d30e1e188c261408d80c2003c029831f05ea0e1c32580e5090a106c7ce857f090e0dcc208839680c3014c03081470432014c1ae801506b60f0c007831306361dac49a8bbb00c2051c799832307a6120412c893d11f624ec6b78b79238e046c25e84e9056a327405d808d084e327c100857f0d0102ee2c6866b03a638047508737061a1b442588b69084a0702046c35b0ed624d4326893b166a2de41bd828d05660a54422864907a208bc068406184b203b4029c0bb002a018416a800f00a625d40b28a5b149e287c5318a371c7e184411689330cae19543ae875f15f21e142ea40538176005403082d5001e057c0a38053148a28b40fd8f4f126a30345408bbb084a11ec79986471bf22a7c5558f3908a9014e00a80610176057c0a387a302920b543b6817d1a3a303449a893b126624f436a8425086610ac4488d6f166a2be447d84130c920acc03582f7052a0a3445188b9119620b407e8647042a014c046821b065a37fc6a7864d0ace02f41fc415f82920b54007831f030a00a40fc8c9702e61bf45d88413126a058449d414985aa003c4ca8a71148e28bc3b68153126a24ec24c8c09181e1e2439d854b0a923b0c54940d184121ee41fc40bb81a205940a38259002a018416a814902be104c3b78935127624f46048b7911223cfc59a88fb162208943c486490da60acc03582f7052a0a3442288cb105a191c5558a6b01fa0cb46ff8d4f0ace082429580bb06bd057e0a480d1028e05943d1801500c20b540af876f14de28b42228935127624cc19686d50da630246b78af916221924326869d12ce384c7cb8a9082bf018420985ef029203440a3816504b2005416a876d02fa34746068935127624f436a843308562de46b78c0f166a23ec324828d05020acc03587f110d222cc07e8827118e21144578215041a163c7cb86f507e219ac172822f00a21a3c104813f10990526068814702ca005403082d5001e26545388a2f065a1dbc49a893b127a30245bc8719181e23ec5888b770f1246ac55086470da20e6c549873b0e9e420c2a4854b16d2149c100813f06bd034612c801500c20b54007831f01a2393452d8a4f143e2974328876d176211ac2348655127624cc49e8377070235bc59a8bab187e1fbc5b3860d094a01540c88669023f0e240a440d1801e0c7c12c801500c2047c16a876f126a302468d8413162202c411280d12209047e007831f04b2005403082d502ea0fd4209876f126a24cc6048bab1622047c112865501a229bc82b86571192259a068c76f12662eac49d8d6f0dfa2ec4068801108d2066a08fc00f002a018416a876f126a302458889331756104c55f8a7101121954196865707a203a4146864b090a029a074c4310f160b141d240a78a8a3e743c486d101d201f40bd825480c300540538165090201841d78147023e1dbc49a8f3f0c8e29f413e834307361d9a08fc147023e291451681fb1e9e24d45408bbb06863ccc7d18a9e823f047c1d78d1d181a1b44212815f068637e4810899b0fc1057e1d7876d127a23ec49d8b35126a2de40a38c0d085610cc68e86d50da205f40868a2312fa28ec2d7828d05021d9c07e832b01e613146a78b6907ba08043dc411f875e051c0078995023e1db41a189351f461c645504061814e05940a3801500c2057c32385e482bf059400a83fb023712040e84061814e) (ReplayFast.packedGroup 6 0x96400081f304d20bac028828900be093c0718061041e005405c8300802b000413480e305d607cc00782f903fe1bf4183832d015202040b3803b0cae24844a4801481030bac134800f01c60cb44e78431015207cc17c81ff0dfa0c1c04086d311922e144a486570caa11a446b8cfb05160cdc5818b1d04e622e40f685a70d29027e37e80810da6163469a40818dfa0a04146829500aa22b44ab8cfb053237fc2864061865e324202fc00105d60144144825903e6003c17c81ff0dfa09a41838133019602a416b858f1a6a195c36986d50e6a0a34335886911f223cc6b78bab00c1015632b90570285014600081f30c9600040ff800f05f20b5c2c7825903e61bf4134830705d601441278055041e037c79f891f12aa0e0c202801113c6190202ac00100a2093c175800f05f207fc16b858f0b5e09640f986fd04d20c1c02b8301065a00ec32b90570caa1e9c1bb84a51242247c4028c0911be0894053828080a300040f9800f05f207fc37e826905d604cc028820f093a0ce2028c00104d2032c09982eb001e0be40ff82d70b1e16bc2e1825903e61bf4183849b060200ec32b90570caa1e9c19b8377094a22bc3f78921123e014430f8c09014e0fc201dc2f905ae163c18382eb12ae25544ac8cfd181235bc0458b11044a0e0c0088640805b06dc84d4015a0ae0152000c02d00be051c10c805f028e005401d800d005a0d741b1832d001e0c6c34285ef01020d6c0008935127624cc49e8d6f181e2be447d864d04221064045809f059602b63248824813f0cb40a38211011619345bc85ef0d0a0964324838116ca2d9c0f7866b027604fc8508c5b03ca08da045caeb1ee9020602f8147005a0d7401d8363065a0054006800f06360dec09982110ed6106449a893b126624f45dd8d6f15f223ec03183230cce1374324866b0c9a10da031c5af0c12477c868405f805a0394007831f005a0d7401d8363065a0054006831b0d0a17bc02f835b000224ec4998d6f181e2eac57c865520ae195c1c0837716ce219c10884190b5a0b2c03086fb219a088c306838a80bf17bc007831f002a00ec006802d06c60c6c1ae8685026608443b58419127624cc6078bab0caa415c32b83810fe62d9c0f780510c9624cc5d586570caa415c1c0881715f224d45dd81330bde121402f832306a22c740d681171945017e242860902da3df415a403b805a005402f802d01ca003c016831b06ba00ec1ad8c9712662eac18f86551276303c6b780150d0a17bc0b782cb0422106426a85ad1172195c19b403b802a00b401d805f828e413c10c403b805a0054072806d00e60e1a016c015005a0594040800d00760204006805f002a00b40b2876f126a3cfc60481470f121b44031810d08f63be439081ce80c71e2436885af00c61c8456a86c90ece07f40668e030cc21812040c05f005a059400a808100760f0470883fa810300b4827801480bf00b40b2801500be003401d801500be04cc0168165010200343b78935181205941128147162224f447d8f3f082600543c486d3051a119404587350cd6163c0b88a788103003c0a3800d0ede24d46048b11127a23ec209813301022ddc3c48aa10c9a18242d781f105c2434202fc015005a0594240805f078209142df90b12052427202fc015005a413c0b2803b801e0d040a3876f126a302479f8bbb0f121b4401d864700c629f201dcb1116ee1e243c686490da600ec4258984807701ac14088cb104e0854720402d80762b943b58015005a00341e08e11001e00ec02f831e805b00ec572802d001e0c7c01d876f126a24f461f914b12662eac49d8d6f18120d0432b80ed09aa163c8e7402d801e0c7c099809f015a1dbc49a8b79005a24f447d893315f22eac49d8d6f181202f2056c00f063e00ec3b789351e7e43d4007831f0c960f5400a80ad049602646bd409f8076003c3b7893516f2005418f8f3f013e00b4099825912662be45d58c090162047c4998bab127635bc05d40b1807602c204fc37d0ca2073201dc09f005200ec00683c1177a0eba01dc09f0052003c18f803b12ea29745288a370eda24d449d8c091ade033c50f8a530b1e013c3de8e7307ee195c06c40cf801e29743b6893d11f624cc5d5893b1ade24d4604897500e6293c52990570cae163c3de80d9111a303201dc76f0292027c007831f126a24ec499893d181235bc5d58af9187e452c06880cf007503a624280e8819f047c51c80cf14cd00ee0a4809f01a20c0c49e8c3f12662eac8a5800f11f62be449a8c09002a0bd418f8685227629c45238b11065a3dac35281530be211743c486d10e763f0401d81d301dd03460a48121127a30fc8a5800f013e24ec6b78935181200a417a831f0376034451d4121813e003c18f864b0241052604f8029001e0c7c3b78133126a24ec499893d18122de46b78bab15f223ec0a4802d017b02f408f8a3914ce163c3098e73038603b205ec00f14e2291c588832d02a6195c7b580bc829324ec6b789351812003c039898f147625f4068ca79019f163c739865701d9027e00a809f02de003204fc259002a003c18f816f013e25d452e8a4f0ede24d449d8933181235bc5d586570caa415c1bb88670a422944529858f0c96018437d8f8703a9027e007831f013e1dbc00a816f126a24cc6048b7917562be401680cf01a2047e82b86a501db)) (q (ReplayFast.packedGroup 6 0xddc1fe884110ba219c02b804f0fb6089c02d842d1819016e002820b12e1015e4998af9126a21946048997147206e419a84630126101c15d83a280ab28f40228a6680a7000401685af06760f2c7168491099a1532013c02721e900d61d083da804f1db401380348077338c0004035800a29ec49e88fb12662eac49a8c09177625f45408d1d181a195c163864b006a2a0c46486010332065c2e58cd30cd61d742c7856c806b0014000848515021954398806706ee02246718a64805f091c66e4029a15a025c8a9402780022a043b68933175619540168a2312762dc453c802717621e9c54187090cae004c1bb8a3b01e2219c0278a65045a1f6a013c02d14461db44998bab127635bc49a8c0912fa2a040138a830b1e18340148e730cae013c1fb80d8805b00041f08609020100a637e802e804f0004540876d0caa24f461f893b16e21cc40098a3b027a013c532802d172608b43a0402388fa13342cf4021944202d41188092802300143c684e11f31003e7b58532801b133401c4005869e000600780010022055c002904f0019004600081570002003c002800d0022008401a4011801e0014006800100da01cc19f400f8002009c0a382c9000a00340138001001e0a24008800105d6051c002800d04d2093c0108f330662235c08d89490689003e002800d004e0ec42dd800105d6003c17c82691af6083c79f88bd11ea0b5c2c787671a1a03cc27480290046093c3358141213a14943db84ef0d5d00a600782471d1d009e00081ff02ae0004175800f05f207cc37e82690c96009c002800d000201cc01080570661009e1078f3f13fe247c4aa82d70c1a1e9a00ac4811b95001600a800502e200540a38001004e0a242ce800505d609a4183820f037a3cfc21591ad1cba01844a4887d007607a406e88d70c8e0aa482782d70602192432685c709b61642013c015000a05c4000800f05f2001416b858f002a051c1758269041e0cbc79f806110fa23d432382a9209e0c04031824f0cd604d46258e02802312040118126800b00040ab80150bde004423d8147000200a4144859d05d6003c0ff82f904d20c1c0028331004e093c58188d311b22eec46b8b531ade23d44a486490f12014c45980fd0f6a1edc0d983d1062208ac09640278002005423d82eb04d2032c039825300ba00040a3859d1e72003c12382eb0e9e1d9c747805509b22b9a002c011002a051c00080290512167417581ff04d2096408d8301065a001412781f50ec600ec581866f0862234c139820915f2041c41f864d0c92143c1bb400580020bac0078029051209a4008801502360c0419680a904b211ec0a382f907d60b5c0348005004e10943698c2b00b614d2034c6d10dca3c5c3c48f9d03be252c2588d6f00bf0c3465d4055800a039c7ce82e91fc9004600a8147000200a4144859d05d6003c0ff82f904d20c1c1078345065e3cfc2158e5d00c246b44a489430152247c01d80dd0cda19bc5b68647049e0edc20682a910be015419882070886100c00881690e1d0156000830703fe19bc3368467108a103417582691e7e247c00782f904b2008c1f9827306020af415b873f1f6a161c2ee4029800200540a3805500520b2202ecdf907fe109413f4029800209a400a85af001e0be422a85af0e9e13a425e8d7b06020cb423d85c305d60c1c16b858f0f6a1bec3db8c5500521b4436a8b690cf6080414182851856109421984b100d6074c0e388af0cd6181427188f709de2cda02ac015028e0004164800105d6003c00a8147068a25244028269041e018406b8e5d04023cfc48f887d03fe0be42d782d70ece0154180805f0c123d4408c805d09d6114c198805902b608b408280a480bf0b5c2c7832f05d63cfc43e891f0116240c47a88bd00c210ac183824f1bba1924335864d027e04d41c08525014a1a2c0b5405d8b5e1d9c1f5860902ba14043db81fd08e60e543674055890203cc2748b6920d617ac33f86d11e2e091c65d81a907a601a201ac16f066100a6369858b1a6900560008157000200a419f8035002a07cc02a805d0546192c2dc405d80020bac00781f305f20b5c2c7864b011a34d202ac00f00021bec32580b71e2e10fc0bd8d7300a33b8408a403b81c61e344e789490ec2235c58140298002055c00a86ad000200d400782f503e609a40b78301005200ec325848500b900ee00082eb04d207cc24e820f0c960fac121818105be1b447ed841480531ab413486fb1afe3ce401440358002055c000801500760cfc01a81f28077000400a826902ae1ab421181f305d605bc1808029093a083c01ac64b01d100a635682eb0df60c14866874f0446083c03a8092802b00040f982bf001e000400a833f00520cc40f982f903fe1bf417a826905d60144127803b0512038c01a837d065a08b418189cf1952109422e84b5096637ac2a3403581c60bac17c81f30dfa0bd418080351e52106a01ac75f0ec22c0c4698bab16a619543d3868f0cae00d201dc00f0002005401d833e80a317bc0078001002a0cfc17c81ff066207cc37e8269060e0bac09980cb00e60c04116814d195211ac0288289015201540f186551e8e004416d4055845a1bf402a895712aa33ec60484c51a0a0894464866d059a027a02ac6fd0caa01541c0805316ce252467d819080a3003c01dc5af08a9005600081f3057e) (ReplayFast.packedGroup 6 0x3c042c78647019a3ce42fe84ef072a147426c8ce88057000405e876d126a302401081471776021407487890f1a0b1c068851b127a30fc8a58933006a039c0be828d084a1b4457c893b1ade438c10e8ebd01ae032c195802b0b1e11940458a6881db01743b382470b0642b2074c001010a02f43b6893d187e452c4998af9126a302401081470f121e343688425058e03a407686490da603bc1238583215a33747d1818d167a0a3432380cc81df0004871821d07be2da41bf40ed817a1db449a8c090f121e341638085127a30fc8a58a83152628bc28d873b00ba15242a5840b148d03a600091a10dd60f6c12382170b06025a073cbbb154216740a585c6806b00040a383cb0f3a00d2066ca6b0bba115a042c085017a0c6c15a81330042051c0668323003a0ecc49d8933127a35bc57c88fb0c92039c1b183350422193420c866b0116065425540e7828e012e0258218819b00040428313017a0dec3e8802d0596091c17d8211019e1dcc0898362810b033409980bd0042051c123876d126a24ec499893d177630246078af911f602143c480b301ba05f436a80d10a36192406f8b970b1e038e335864d0e69037e5488a67130228f419a828d01ed03764ca804d154103464be8a8314f6232400840b380021e2436883e11e420cec0598b7c810b000405e876d126a3024066824707c2000479087890f1a1b4421285830109033e00083e11e42062401d403580021e343238425006a2a6a066c0010eda24d460483e50266008410e87d10f121b4434084d9019a12045be91172152139c8ce40cd8042051c3b68935177602940008021028e02f43b6893518121e2449e88fb12662be449d8d6f0f1a146c212842d1d7a438c19580d7005626145508a690a3e193404581f081972a2c2ce88ea817b08e401040b7866a38cc1c6810b03b502961318a7a809700041e78492808b000436d82ef0d8e42b43b3809922ae05fa010c02103ee008417e8313008a0c6c0258bb108ba0ed4012c2f5004a0392025c0210626011418d82fd176200bc1da404580420ad4000831300260b2c17e801d12662be4022836300c60392010c021063e00040108a89158a1cc40098a4d014a02dc0258a76816f00840528731016e2a22052c021017a2a24065843d00022b140098a4d14ee08b419a8731005a1db48bf893b1266117c2308b71181e2cd457c80cd0149032e05e805b084102f605e8021063d02f6000802115122b143988013149a02f453b80cb0095033654c8ac5149a29dc11689a1146a03041488107009e0af418b83150ade15a4292404b954e0cd44d0876d22fe303468e893b08be1184217842d166a1cec2a58d5100960c2a065c00100261cc45628a4d14ee08b419a89a10eda45fc499845f08c22be405280cb156604442fa85f281972b14526876d1276303c5b88a77045a00b451a8a9901820a4402782bd1ae20c5a05ec0210e622a2402980b780022a9c4d0876d181a347449a8425085e10b45dd83db01ae052c2e8405380a60202013c00118ba13443404021816e0084013876f12662eac78384631c16192c00080b705ea0f2c03a84911e2e015424386c702fe4044786855b223a0e7205bc64b016d02ee2a889848053000427584e90cee00a205cc00118a6317205bc001004202dc3b689331756009c03f86fb0db60bbc36386c9215a121c3b3809908fa05fc1528040816f00041e580130042020402c83330db602d4048806900ee113c6b483db092a413205ac001024a00042488c530676121c3638db91fdd02c600083cb1e42049462984910cf6139c5e240a98132338a040c00107960cec23e8e2d092213ac02bc4cd068d0096000833b079601d4248807b1f7e3a245f0812b208a078410e8dba8043192c000848500ae0084031809f0102113c0128d1d0da202a2012c001004a085c0bc90ad22ea03fc27d40a9800201dc2428d69014f12545f340819e2e01b41518080813f000417a83e1011a01dc22780f503be438c677408d811a3c5c036408d80d61b9c03e407580020f2c19d8077089e06948d08cee80d30004248805580f63c5c2438d6880431db44998af91756009c398806300d2000402b802700c6004c39884850eda24cc57c8bab12762dc449a85ef1ac6015403a8021011a1b6c0368077008205fc3408d6904021254856904d09ca035408289971c4e195c32a82c11a3901068ab804109d902361518c5300da020616985ce80eb000402b83e10db601b4035807701ea45bc80890ad00e712546b4406d800201ec24284871ad200940bf8c73074d01ae0008ff700fa0b4c10f8353000101a6537800f8cae003a031c001090a338a02bc64b00ad00be000833b079638b402e802e80b7000400985af06760f2c716849118a601ec275817f1006160c29b82350d322c947df4057805a1db449e8c3f12662eac49a8c09004e015c8a5805b157e01864f1825c80b71db44998bab004e015c32b8af90e62014c537800f8caa0cd40078af080af00b43b6893d187e24cc57c8bab126a17bc013914b00b6017412380610042015437c805680c3000419d83cb1c5a3c8424888032026133481584a30bf639b202ec00107be087431d80fb1e2e0d6202dc001005a1db44998af9175624d42f787310026014c010805500af1db44998bab1ac624ec5b889351812146c32b865507a2))) (q (q (ReplayFast.packedGroup 6 0x400783b1005e00a4714833b1c5a12442758081007a192c23e8056807b00f47144029805a0394000800f076200bc00980f90c76087c0169011063e1dac49a893b1266011c6048c0f175600fc01483c90cae0d0428d89e304762dec06c402980020cec01484eb22dd00fe0008013005e00b43b58933175624d460482f5063e091c78390f508c6382c3fe807520ce317201cc039000100be000802f00730184247402f80260c7c0078039005e194401f8a6b077a28a201fc00100260c7c0078039005e0ec4054876b0c9624d4604821d00ba1e2404686d100f201dc0208680805f004c18f8259005e00fa013c001017e13ac1268026805f000410e80390676003c1d8802f0546032482285fe805f004c017403980260c7c01c805b0ed624cc0518bab1e0e118c87a405b800225ac00080130fa2011c242821d0d02455c363806d1e1a0e5c88e91708073000401c91a1084a1dac5fc80e48073004c02380388027004c02d800f011e022e49480a307763d32009c013011e022c072408f8002003c02d8093002624a432584850e22029c04740b185960eec1b140a986c60ef41ad409380260d3432580c681170c9c35881631abd016e009800f1222016c17e80810ed624d460480b1000233843fe405b80b60394009876b126a192c6048f870069016e009800f0762024c045871b0a16330c79c805b0102048c068408b80020cec246405b8026003c02d83b1012e0a8c325808b20f21852045c0010676176c7df8be10116092c094409780020cec6dc88e50246092c79c904081271ac419380c480b716bc01d40138002016c007809306b60f1400940938002016c007809306c60eec009c0130595024e000805b05fa007407289330b6a283c5d5845d0c961e9c37d8092810329341e28a3480ff29a41de8a2680b7003c040806f1252192c02d808100de003c714876b12520f244998bab00fe1bec1d88045000211f407c863b043e05dc00080ed051e113c05c40818102016c21040818002016c00783b10102025c04880a90001025e02d806f01020ccc02c80b480b7003c02d806f1252192c037805b001e38a40168096815b00048b7807700d5025e000800f1c520ec436d806d00d63fdc3a1821711da121424a8395029d023e1cb808f074d024e2428497072e0c64047c1a31b6d016e000806300b61dac49a8c090f1a10941ed80d7034e0332045c4851bdd01be00980008073000419d8435090a0194472812302aa1814282857d01d6035427283d900f6207c12d803880cb00046e68138807b000419d864b0abd008600083df1859003e007803d04be00f400782b50042023c03282110636413c1b183350ee624cc57c893b1ade0d8c0a387a30d0a01543688cbd0c9a192434e4065801e0194165808f004200f415a904f06c60cd4108831b0ee624cc57c893b181e35bc2f781470d0a00b420c835b0116193405640658002003c010803d0ee624cc57c82b5209e0d8c19a848f177215740378064811f0084007803d0d52301c1eb87b080cb000486e826a807b003c15a802105fa036c18d8065076a07dc1b182fd012e0bec3b98935126621945d58af90cc6278c332809310220c24047882d10c600f204bcba9000212141b182fd21ba1dcc57d8a0280cb003c0fb8001067600841e58035200e02da01ec335007a07ac14e82b900ca3912030c0010d5a25ac0ce400f812e00840078d1d0da2427c02ac48b0001003e3b7893518123e1c00080db012e1dbc49e8c3f00aa452c15180ef008e0c7c4998af917560084007806121ea121486e861480c31dbc4998bab126a3024030405581b6025c3b78047126a3024010800107c2123c17a878d084a015403b81df19dd0156000821307c2123c035807b00aa121c67781dd055503be06d8021008e00d2076c0010bd6179c33b84e90f65025e3b6893518123e1c000809700420f9c84f80cb8b661c8436480cb05fe2d644664097812e036c0234097812e3472073c00108fa3c5c07d87dd0bd5025e3688022805300040a382f508fa0cec1e58075092213341b785eb01f2140c04b4023800211f401180e701d2275c01440e9800211f476387cd070a17aa073c00108fa19f433d858318ba0fbc10b8e79012e13247f5916f025d036e06d8020816300041e5833b0016016435480b10206301c19940df800a1db449a8bbb181a13842e8400b80021aa4247819d043a002c7aa8c5281b71aa40158321103e15c2068c00107960cec1d58be10c0a11fc75d400f80421a14565800f150503363258aa6819700042d789d719c61b243ec82ff2115003e0078a70806b00041e5833b006a084c08140c78002121438886b1122a35fc618830520c242b464384f1018d02f600084850e2200ec4eb87d921160c1424a86b105fe2d0205bc001079613e467140858b7a2b2a023c64b063d00d600083cb0676084c59281391f7e0c942ed81090496006c04c8607008d00ae85c8000802f091c00b4021817a0084042802b056a0d6c189877312662be449a837b028e00d4191859d0766192432380db05f6032c1b183351a9e14b432680b708be0e02065c18f000100d60a38647073600042bf80ec8057000405e876d126a3024010814701d21e243688085054624f461f914b12662be449d8c0f17761e3401a82c701a2146c073864902fa0a34015824701be) (ReplayFast.packedGroup 6 0x2494349875f00e21a2200bc003002d0036032800d000607da006c0c3001d000e006800300370054007806100ca38a2006c003076200540078043001a02d401a8e28801b000c00a800f00c238a401d8056800f01345504003804a0034009806d002a28d4007876d127a30fc8a5893300062be449a8c0907ea020c00d808502fa001c553878d1abe02bc002400780262acc00a8a35001e020c53b810f0086008452680311532117475480ab164608a4003865c804b0094006406d801a192c01240318082010c6fc88aa804b003c7b380be8037010c01083210d521b6c38882ff1dda02fc36386a30ab22b8c2074013801e010c7f58087055e092404f801b00821c9c6b9819f01490036009831f001e01b4021800d0ece0264009876d010a05f449a8c0917760fd40308025006202ec3c68789058e004204cc099010e018412940318eda24cc5d58aa1153e261453489a50cbe2ec482b846b00620e02006c64b0019007624386e505c640341cb89e703050036009806d001a170c242800f0eda24f461f8935181200541fa806100fe094c0c08087079a452c68e8c0d0da20b1c00e88c9000a037c0c684d9035e01f40c18150803b24cc5d58a710cae0072006c00f0eda24f461f893317560054030807f229600345508a69134a415c32a865707022a7c018ca3f14d20054513876d12662be449d8b35229e30746ff86930cda0fe40838688801b003c0c08d1d0da2005400680311fea03a2036c03b001e018402b403b802a003c021849b00761d9c3728f391f3a01b404383991bf101ee5f6826280cb003c02080150bee029a009c013001e1cc400c804d802a1db449e8c3f22960132009c013154e003c3258018807701fc01d809d00c9004e0098025801e01840128057801e01fc02080150142015c23a844b073e04241d640138db6005400780610082126c1298087018a03041008b69002601ea062c00f00c20a9c01240af8b3a038200bc2fd0c96005a041c00f0082005402b89ee806b003c0218fa3002a22ac157824b07da02bc1ff8035083d0146020808321560142058c041013e11e40e4407f88ee0ab40584031899a132403f803100f9030e021847d0ecd00062c08000817f047400040b985da000205bc28f000102d6616800081670e4400040b190de0002053c3db000102960bc800081471f0c00040a18dd6000204fc1c50001026e1f78000812f2f94000409593160002049ccdd000102468568000811f39e4000408d81920002045cf01000102266008000810f46240004081a2e2000203fcccf000101ee870800080f3404400040759fee0002036c0910001001600285a880d33f9c00040679e6a0002030cdf30001016e5be800080af0f2c000404b81f60002024c0f50001011e1b5800080870cf400040418876000201fc369000100f61b38000806b0db40004031843e0002017c21d000100a61ef8000804f0f84000402580020cf41299189026d006600080190132300200cc001010e0abc6b98da90dbe0dca00ac001001e0cf421d83e11e5a1d446f1837500f203ac00a814700862f9423d818710de077402484b0802b000400a800f188e0c8c1f0833d08760dd406b83b30049005600a804700020f84007833d08760dd43a880eb1e5a378c03d809905ea33bc80581dd0031005600083e1001e0cf421d837501ae311c39880250ed624d45dd80151f322612012c001001e0cf43a880990ecd00760028655001e0fd455f806701120dda00bc00f0542039200ac04d0199004e2aa8000801f000400783b10026005400b8e290f3a003c00a80170026051c323853d078a290200bc0150026051c0078017009602c200bc00f002a005c00e8035007e004c0a3859d079204cc01380250ed635442c78d5f06ca199c49e80310c9a1b5421788fb01a5009e0a3859d0e623544018804c803b0054009801d0ed6427c49a8247181202ca00ec9730025005e00080150026051c00783b101f204040169011002e030c1dd912c802f00040c4802d01f22df404a803d019e467427580ed0aa6135c34d82510142144a00ac0010026051c007801500ba005c054807f0b3a08743b58d51126a13646d5401780ba004c0a3801700020c8c2ce821d0766007406b893522e21b9447540178002004c0a3805d002e08740998d5f01ba1dac36886d30daa24d449e86811776302447d84d9014a1e34212842f21c6035c7cc89850a3e038a00bc239002500560008013001e0ec419d8b7d002e23fc0008013002e186400783b109020cec00a8e2d0136451c01385df07520b4200bc001000a004c0078b7d06fa09640a3813302460f1c444801700521dac49a8bbb181202ec59e821901ba1e2411d878d0da610bc14640298fa2000200bc001067609046dc801b09021f0438f87ac8027000400783b1002600bc01480171c52024417a8075008e01a201fca3d0776299a01ac7e7147d009653883bb148d005e0178013002e003c49480290116192c04f4017802e009404b80e4804b004c00b8029062600cc22e8024802f005c01e8013008e1b9401a403d80020cec248807722dd005e0008029005e004c18f82f500ea124403d801722021dac49a8bbb017600f487a8f170b820b8a01ec02f00260284194801305ea0c7c00783b10ed624d44998c0917563c1c22e8ce10965005e00b80008053)) (q (ReplayFast.packedGroup 5 0x440a382c90016000c002800f03fe005419880130022051c00b8289000e064c16b8059048e022c2c7809b1e721d9c0488009049e013c00686d10f1220ac14f8c54801b026c14d8d688013000c048820f028e11440998027001a0024023803f00fa077c0d881590396062a003c04108f637e400340178016000c007801103fe004c1808015066208b401685af1f46093c04883b909d208d416b82470cf60d24027867f01261b44100803d008e00fc13680b710a606a4490805f09610056001801103fe0c3c001800505ae01741448061041e00bc0148147001a04cc04682a3002a1b4437287891cca020200ac767012206ac340400d8006003c00282890b1e00343c48c551292253437f870111ae23ec7cc866b032a1934255400d801e0034002859d0da21b5436988eb0d0223d426c866b04c6193446b87351292146a009c0030022120402d8157025604c2008c00305ba000c0f982bf001e000c00581ff002a0cc40098301045a091c04d81f30dfa1214008801700fe0bd40c08329003a0b4c0d481a304ee007a00bc00b0006003c002800d03fe0c040f986fd041e3acc4aa8959181235bc1c1831104b900460018301005a024c12784c90772004403f8180802b0014006800f000601840f9802f00ba0a2400981ff041e0c0475989550dfa255c67d8dff18121484286800518121e2436888ea8027000c0f98063057d00460018301041e064c6ce400f8016000c17c400b8006055c001800500220a2400786a90026002c3c4894911ae01ea005c00f00161aa401586d106421c442b88051103d004e007800b0d5202542af40118472000c0f9864b057e02f4007c239000607cc325800f0006055a007c2a100060014006820f001e01bc19881f303fe1cc436d80630602064c116846300262bc4654895507620ee46048865049e146c15d87890e761514035801100ee0124048807900e5004e00786fb0089004601380ac801f000c016824f00a60064002800300de0cc418083b903fe08b40f98731041e064c2318e33195221f444087070e1230244328b710576195c18b85b705ad00360018306800b0bac001c0050026000c00780430ece051c00a8041012e03fc0518218800f3ce404440058026006c3b6893d187e24d46048bbb0006051c006800702fa003c032847b002a0fd46af914b0da21b546068005017200440cb81990f6e289c5348145016202cc42d4013801e000c23d8030801b08e4001c00305fa003400b865b00260bea00bc00f0006010c2af80e4801b0054001835b05fa0dec0078313001a0d8c0548771127624cc59a8af9002e1104019846b00c20b2c11685a5183a) (ReplayFast.packedGroup 2 0x18157000a00246a680070e42413c000800b0dca19d47018483093e01a4033400b800a002400380cb00a9002600181f30c96000c0048157000a001c242855f0122025401b84950ce6023c1e683a68013008c3728f1700ea012c26480a501cd001e01c80058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470644 : (runProg 6 (evenMask 217) (s2470644,get4 s2470644 0) p2470644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h47 h48 h52 h58 h59 h61 h64 h96 h100 h114 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u114 Z2519 114) 117) 121)
  have good : Claims4 f s2470644 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3995,Z845,Z845⟩,(R Z1450 u61 61),(R Z2220 u123 123)⟩,⟨⟨(R u7 Z286 7),Z3577,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z4084,Z988,Z988⟩,(R u96 Z1567 96),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z471,Z3784,Z471,Z471⟩,(R u71 Z1150 71),Z1769,Z2813⟩,⟨⟨Z622,(R Z3915 u100 100),Z622,Z622⟩,Z1328,Z2011,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z4017,Z892,Z892⟩,(R Z1479 u125 125),Z2311⟩,⟨⟨(R u71 Z313 71),Z3610,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),Z4119,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1622 96),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z507,Z3828,Z507,Z507⟩,(R u96 Z1198 96),(R Z1822 u52 52),(R u117 Z2843 117)⟩,⟨⟨(R u70 Z667 70),Z3937,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1362,(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3489,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z4038,Z929,Z929⟩,(R u96 Z1511 96),(R Z2378 u112 112)⟩,⟨⟨Z391,Z3656,Z391,Z391⟩,⟨(R u6 Z1073 6),Z4155,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),(R u117 Z2730 117)⟩,⟨⟨Z544,Z3868,Z544,Z544⟩,(R u121 Z1252 121),(R u117 Z1895 117),Z2887⟩,⟨⟨(R u47 (R u7 Z704 7) 47),(R Z3955 u100 100),(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1390,Z2112,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3522,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z959,Z4061,Z959,Z959⟩,Z1546,(R u47 Z2398 47)⟩,⟨⟨Z434,Z3718,Z434,Z434⟩,Z1110,(R Z1716 u50 50),(R u117 Z2783 117)⟩,⟨⟨Z578,Z3897,Z578,Z578⟩,(R Z1294 u58 58),Z1952,(R u57 Z2928 57)⟩,⟨⟨(R Z787 u112 112),Z3977,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1413 96),Z2158,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z868 u50 50),Z4003,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1455,Z2253⟩,⟨⟨(R u7 Z294 7),Z3582,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z995,Z4089,Z995,Z995⟩,Z1572,Z2610⟩,⟨⟨Z478,Z3791,Z478,Z478⟩,(R u71 Z1156 71),Z1786,Z2824⟩,⟨⟨(R Z631 u69 69),Z3919,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1339,(R u48 Z2022 48),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨Z903,Z4022,Z903,Z903⟩,Z1487,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3632,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z4123,Z1041,Z1041⟩,(R u96 Z1629 96),(R u114 Z2674 114)⟩,⟨⟨Z516,Z3833,Z516,Z516⟩,Z1212,Z1852,(R u117 Z2847 117)⟩,⟨⟨(R u70 Z674 70),Z3941,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4045,Z937,Z937⟩,Z1516,(R u48 (R u47 Z2384 47) 48)⟩,⟨⟨(R u65 Z403 65),Z3663,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1079,Z4163,Z1079,Z1079⟩,(R u1 Z1656 1),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3876,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1260 121),(R u6 Z1921 6),Z2896⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1400 u32 32),(R (R Z2139 u44 44) u46 46),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3546,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u52 52),Z4066,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1552,(R u48 (R u47 Z2444 47) 48)⟩,⟨⟨Z448,Z3724,Z448,Z448⟩,(R u7 Z1120 7),(R u114 Z1727 114),(R u117 Z2787 117)⟩,⟨⟨Z596,Z3901,Z596,Z596⟩,Z1300,(R u7 Z1968 7),Z3052⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1417,(R Z2167 u122 122),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z875 114),Z4009,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1462,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u71 Z301 71),Z3591,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,(R Z4107 u100 100),Z1001,Z1001⟩,Z1578,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z490,Z3816,Z490,Z490⟩,Z1170,(R Z1796 u100 100),(R u117 Z2833 117)⟩,⟨⟨(R u6 Z638 6),Z3927,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1347 u59 59),Z2040,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3458,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z4029,Z913,Z913⟩,Z1499,Z2361⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3642,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1634 96),Z2680⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,(R u57 Z1225 57),Z1880,Z2859⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1375,(R u121 Z2096 121),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨Z162,Z3509,Z162,Z162⟩,⟨Z947,Z4049,Z947,Z947⟩,(R u96 Z1520 96),(R u48 (R u47 Z2388 47) 48)⟩,⟨⟨(R u65 Z411 65),Z3701,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4167,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2753⟩,⟨⟨Z557,Z3880,Z557,Z557⟩,Z1275,(R u70 Z1938 70),Z2906⟩,⟨⟨(R Z735 u111 111),Z3967,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1405,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3319⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3564,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z977 u52 52),Z4073,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1558 u32 32),(R (R Z2511 u50 50) u53 53)⟩,⟨⟨Z454,Z3756,Z454,Z454⟩,(R u7 Z1127 7),Z1748,(R u114 Z2792 114)⟩,⟨⟨Z607,Z3905,Z607,Z607⟩,Z1312,(R u47 (R u7 Z1978 7) 47),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z814,Z3985,Z814,Z814⟩,Z1421,(R u47 Z2181 47),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4013,Z882,Z882⟩,Z1471,(R u47 Z2289 47)⟩,⟨⟨(R u71 Z309 71),Z3602,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1005,(R Z4112 u100 100),Z1005,Z1005⟩,(R u96 Z1615 96),Z2627⟩,⟨⟨Z500,Z3824,Z500,Z500⟩,(R Z1189 u32 32),Z1806,Z2837⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1353,Z2064,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3477,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z922,Z4033,Z922,Z922⟩,(R Z1504 u32 32),Z2372⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4137,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1638 96),(R u114 Z2688 114)⟩,⟨⟨Z530,Z3861,Z530,Z530⟩,(R u57 Z1232 57),(R u117 Z1886 117),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3949,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1383,(R u121 Z2104 121),Z3292⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3515,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,Z4054,Z951,Z951⟩,Z1526,(R u47 Z2393 47)⟩,⟨⟨Z424,Z3712,Z424,Z424⟩,(R u70 Z1100 70),Z1693,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z574,Z3884,Z574,Z574⟩,Z1290,(R u70 Z1947 70),Z2910⟩,⟨⟨(R Z760 u32 32),Z3973,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1409,Z2150,Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3570,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,(R Z4078 u100 100),Z982,Z982⟩,(R u96 Z1563 96),(R u114 Z2586 114)⟩,⟨⟨Z463,Z3761,Z463,Z463⟩,(R u71 Z1142 71),Z1754,(R u114 Z2797 114)⟩,⟨⟨Z613,Z3909,Z613,Z613⟩,(R Z1320 u122 122),(R u71 Z1997 71),Z3097⟩,⟨⟨(R u65 Z830 65),(R Z3991 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1431,Z2200,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3996,Z847,Z847⟩,(R Z1451 u61 61),(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u7 Z287 7),Z3578,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4086,Z990,Z990⟩,(R u96 Z1569 96),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,(R u71 Z1152 71),Z1772,Z2814⟩,⟨⟨Z625,(R Z3916 u100 100),Z625,Z625⟩,Z1330,(R u48 Z2016 48),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4018,Z898,Z898⟩,(R Z1480 u125 125),Z2320⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3611,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4120,Z1035,Z1035⟩,(R u96 Z1623 96),(R Z2643 u113 113)⟩,⟨⟨Z510,Z3829,Z510,Z510⟩,(R u96 Z1200 96),(R (R Z1823 u44 44) u52 52),(R u117 Z2844 117)⟩,⟨⟨(R u70 Z668 70),Z3938,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R u57 Z2076 57),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4039,Z931,Z931⟩,Z1512,(R Z2379 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3658,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4156,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1649 1),(R u117 Z2736 117)⟩,⟨⟨(R Z549 u44 44),Z3873,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u121 Z1255 121),(R Z1900 u69 69),Z2890⟩,⟨⟨(R u47 (R u7 Z706 7) 47),(R Z3956 u100 100),(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1391,Z2117,Z3301⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3524,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z963,Z4062,Z963,Z963⟩,Z1547,(R u47 Z2399 47)⟩,⟨⟨Z437,Z3719,Z437,Z437⟩,(R u7 Z1113 7),(R Z1718 u50 50),(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨Z579,Z3898,Z579,Z579⟩,(R Z1295 u58 58),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z792,Z3978,Z792,Z792⟩,(R u96 Z1414 96),Z2161,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z870 u50 50),Z4004,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1456,Z2259⟩,⟨⟨(R u7 Z295 7),Z3583,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,(R Z4102 u100 100),Z998,Z998⟩,Z1573,Z2613⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,Z1158,Z1789,(R Z2829 u53 53)⟩,⟨⟨(R Z632 u69 69),Z3920,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1344 u59 59),Z2023,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3445,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4023,Z905,Z905⟩,Z1488,(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3633,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1043 117),Z4126,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u96 Z1631 96),(R u114 Z2675 114)⟩,⟨⟨Z519,Z3835,Z519,Z519⟩,Z1216,(R (R Z1875 u5 5) u53 53),Z2849⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1372 u123 123),(R u57 Z2083 57),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3503,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z4046,Z939,Z939⟩,Z1517,(R u48 (R u47 Z2385 47) 48)⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4164,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3877,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1261 121),(R u6 Z1924 6),Z2898⟩,⟨⟨(R u71 Z723 71),Z3960,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1402 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3548,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z974 u52 52),Z4067,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1553,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z450,Z3733,Z450,Z450⟩,(R u7 Z1122 7),(R u114 Z1736 114),(R u117 Z2788 117)⟩,⟨⟨Z599,Z3902,Z599,Z599⟩,Z1303,(R u47 (R u7 Z1973 7) 47),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1418 96),(R Z2168 u122 122),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3413,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z4010,Z876,Z876⟩,Z1465,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u71 Z302 71),Z3593,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,(R Z4109 u100 100),Z1002,Z1002⟩,Z1579,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z493,Z3817,Z493,Z493⟩,Z1176,(R Z1797 u100 100),(R u117 Z2834 117)⟩,⟨⟨(R u6 Z641 6),Z3928,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1348 u59 59),(R (R Z2059 u100 100) u112 112),Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3469,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z4030,Z916,Z916⟩,Z1500,Z2362⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3644,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,(R u96 Z1635 96),Z2682⟩,⟨⟨Z527,Z3858,Z527,Z527⟩,(R u57 Z1226 57),(R u117 Z1881 117),Z2862⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,Z1377,(R u121 Z2098 121),(R (R Z3262 u111 111) u123 123)⟩⟩,⟨⟨⟨Z163,Z3510,Z163,Z163⟩,⟨Z948,(R Z4051 u100 100),Z948,Z948⟩,(R u96 Z1522 96),(R u48 (R u47 Z2389 47) 48)⟩,⟨⟨(R u65 Z412 65),Z3707,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1095 70),(R u65 Z1681 65),Z2767⟩,⟨⟨Z563,Z3881,Z563,Z563⟩,Z1281,(R u70 Z1940 70),Z2907⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,(R u96 Z1406 96),Z2144,Z3320⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3566,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z4074,Z978,Z978⟩,(R Z1559 u32 32),(R u114 Z2579 114)⟩,⟨⟨Z457,Z3758,Z457,Z457⟩,(R u7 Z1129 7),Z1749,Z2793⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,(R Z1317 u122 122),(R u71 Z1988 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3986,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1425,Z2185,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z884 114),Z4014,(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1476 u125 125),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u71 Z310 71),Z3603,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z4113,Z1009,Z1009⟩,(R u96 Z1617 96),Z2630⟩,⟨⟨Z503,Z3825,Z503,Z503⟩,(R u96 Z1191 96),Z1812,Z2838⟩,⟨⟨(R Z656 u46 46),Z3934,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1356,(R u57 Z2067 57),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3479,Z88,Z88⟩,⟨Z924,Z4034,Z924,Z924⟩,(R u96 Z1508 96),Z2374⟩,⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4138,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1639 96),Z2691⟩,⟨⟨Z532,Z3862,Z532,Z532⟩,(R u121 Z1246 121),Z1889,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3950,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1384,(R u121 Z2106 121),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z4057,Z954,Z954⟩,Z1532,(R u47 Z2394 47)⟩,⟨⟨Z425,Z3713,Z425,Z425⟩,(R u70 Z1102 70),Z1695,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨Z575,Z3885,Z575,Z575⟩,(R Z1291 u58 58),(R u70 Z1949 70),Z2911⟩,⟨⟨(R u96 Z768 96),Z3974,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1410,Z2152,Z3324⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3572,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z4079,Z983,Z983⟩,(R u96 Z1564 96),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z466,Z3762,Z466,Z466⟩,(R u71 Z1144 71),Z1760,Z2806⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z3098⟩,⟨⟨(R u65 Z832 65),(R Z3992 u100 100),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1434,Z2205,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z850,Z3997,Z850,Z850⟩,(R Z1453 u61 61),(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R u7 Z292 7),Z3579,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z992,Z4087,Z992,Z992⟩,(R u96 Z1570 96),Z2594⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,(R u71 Z1153 71),Z1783,Z2815⟩,⟨⟨(R Z627 u69 69),Z3917,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1334,Z2017,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,(R Z4020 u100 100),Z900,Z900⟩,Z1481,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨(R u117 Z1037 117),Z4121,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u96 Z1626 96),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,(R u96 Z1204 96),(R (R Z1824 u44 44) u52 52),(R u117 Z2845 117)⟩,⟨⟨(R u70 Z670 70),Z3939,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1369,(R u57 Z2078 57),(R u47 Z3231 47)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3495,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z4042,Z933,Z933⟩,Z1513,(R Z2381 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3660,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4157,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1650 1),(R u117 Z2742 117)⟩,⟨⟨(R Z550 u44 44),Z3874,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1257 121),Z1905,Z2892⟩,⟨⟨(R u71 Z714 71),Z3957,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,Z2126,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3531,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z965,Z4063,Z965,Z965⟩,Z1549,(R u47 Z2401 47)⟩,⟨⟨Z440,Z3721,Z440,Z440⟩,(R u7 Z1116 7),Z1724,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨Z580,Z3899,Z580,Z580⟩,Z1296,(R u7 Z1965 7),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1415,(R Z2164 u122 122),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z4007,Z872,Z872⟩,Z1459,Z2265⟩,⟨⟨(R u7 Z297 7),Z3585,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,(R Z4103 u100 100),Z999,Z999⟩,Z1575,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,Z1163,(R Z1794 u100 100),(R Z2830 u53 53)⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,(R Z1345 u59 59),(R u48 Z2025 48),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z4026,Z907,Z907⟩,Z1490,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3635,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1045 117),Z4128,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1632 96),(R u114 Z2677 114)⟩,⟨⟨Z521,Z3837,Z521,Z521⟩,(R u57 Z1220 57),(R (R Z1878 u5 5) u53 53),Z2850⟩,⟨⟨(R u70 Z677 70),Z3943,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1373 u123 123),Z2086,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨Z942,Z4047,Z942,Z942⟩,(R u96 Z1518 96),(R u48 (R u47 Z2386 47) 48)⟩,⟨⟨(R u65 Z408 65),Z3675,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z554,Z3878,Z554,Z554⟩,Z1263,(R Z1926 u46 46),Z2900⟩,⟨⟨(R u71 Z726 71),Z3961,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,(R (R Z2141 u44 44) u58 58),Z3317⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3550,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z975 u52 52),Z4068,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1555 u32 32),(R u57 Z2502 57)⟩,⟨⟨Z451,Z3735,Z451,Z451⟩,(R u7 Z1124 7),(R Z1741 u100 100),(R u114 Z2790 114)⟩,⟨⟨(R Z601 u5 5),Z3903,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1306,(R u47 (R u7 Z1976 7) 47),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3983,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1419 96),(R Z2169 u122 122),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z878 114),Z4011,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1466,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u71 Z303 71),Z3596,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,(R Z4110 u100 100),Z1003,Z1003⟩,Z1586,(R Z2620 u59 59)⟩,⟨⟨Z495,Z3821,Z495,Z495⟩,(R Z1184 u32 32),Z1800,(R u117 Z2835 117)⟩,⟨⟨(R u6 Z644 6),Z3931,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1349,(R (R Z2062 u100 100) u112 112),Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3471,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z4031,Z919,Z919⟩,(R Z1502 u32 32),Z2363⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3645,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4134,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u96 Z1636 96),(R u114 Z2684 114)⟩,⟨⟨Z528,Z3859,Z528,Z528⟩,(R u57 Z1229 57),Z1883,Z2869⟩,⟨⟨(R u7 Z691 7),Z3947,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1378,(R u121 Z2100 121),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3512,Z164,Z164⟩,⟨Z949,Z4052,Z949,Z949⟩,(R u96 Z1523 96),(R u48 (R u47 Z2390 47) 48)⟩,⟨⟨Z417,Z3708,Z417,Z417⟩,(R u70 Z1097 70),(R u65 Z1684 65),Z2768⟩,⟨⟨Z564,Z3882,Z564,Z564⟩,Z1283,(R u70 Z1941 70),Z2908⟩,⟨⟨(R u48 Z743 48),Z3971,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1407 96),Z2145,Z3321⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3568,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z4075,Z980,Z980⟩,(R u96 Z1561 96),(R u114 Z2580 114)⟩,⟨⟨Z459,Z3759,Z459,Z459⟩,(R u7 Z1130 7),Z1751,Z2794⟩,⟨⟨Z610,Z3907,Z610,Z610⟩,(R Z1318 u122 122),(R u71 Z1991 71),Z3095⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1428,(R u47 Z2188 47),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z886 114),Z4015,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1477 u125 125),Z2307⟩,⟨⟨(R u71 Z311 71),Z3608,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4114,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1618 96),Z2639⟩,⟨⟨Z504,Z3826,Z504,Z504⟩,(R u96 Z1194 96),(R (R Z1820 u44 44) u52 52),Z2839⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1359,(R u57 Z2070 57),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3481,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R Z4036 u100 100),Z926,Z926⟩,(R u96 Z1509 96),(R Z2376 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3653,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4139,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,(R Z2698 u100 100)⟩,⟨⟨Z533,Z3863,Z533,Z533⟩,(R u121 Z1249 121),(R u117 Z1890 117),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3951,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1385,(R u121 Z2107 121),Z3295⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3519,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z956,Z4059,Z956,Z956⟩,Z1534,(R u47 Z2395 47)⟩,⟨⟨Z431,Z3715,Z431,Z431⟩,(R u70 Z1103 70),Z1698,(R u117 Z2781 117)⟩,⟨⟨Z576,Z3895,Z576,Z576⟩,(R Z1292 u58 58),(R u70 Z1950 70),(R u57 Z2926 57)⟩,⟨⟨(R u96 Z771 96),Z3975,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1411,Z2154,Z3325⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3574,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z4080,Z984,Z984⟩,(R u96 Z1565 96),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z468,Z3763,Z468,Z468⟩,(R u71 Z1146 71),Z1763,Z2811⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1322,(R u71 Z2003 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z835 65),Z3993,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1440,(R (R Z2217 u111 111) u123 123),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z3998,Z856,Z856⟩,(R Z1454 u61 61),Z2252⟩,⟨⟨(R u7 Z293 7),Z3581,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z993,Z4088,Z993,Z993⟩,Z1571,Z2606⟩,⟨⟨Z477,Z3789,Z477,Z477⟩,(R u71 Z1155 71),Z1784,Z2823⟩,⟨⟨(R Z628 u69 69),Z3918,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1336,(R u48 Z2019 48),Z3158⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4021,Z902,Z902⟩,Z1486,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3620,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1039 117),Z4122,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1628 96),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z513,Z3831,Z513,Z513⟩,(R u96 Z1207 96),(R (R Z1825 u44 44) u52 52),(R u117 Z2846 117)⟩,⟨⟨(R u70 Z673 70),Z3940,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1370 u123 123),(R u57 Z2080 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4044,Z935,Z935⟩,Z1514,(R u48 (R u47 Z2383 47) 48)⟩,⟨⟨(R u65 Z402 65),Z3661,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z4162,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R Z551 u44 44),Z3875,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1258 121),(R u6 Z1918 6),Z2893⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1396 u32 32),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3545,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,(R Z4065 u100 100),Z972,Z972⟩,Z1550,(R u47 Z2408 47)⟩,⟨⟨Z443,Z3722,Z443,Z443⟩,(R u7 Z1118 7),(R u114 Z1725 114),(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨Z590,Z3900,Z590,Z590⟩,Z1297,(R u47 (R u7 Z1967 7) 47),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1416,(R Z2166 u122 122),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3401,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4008,Z873,Z873⟩,Z1460,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3589,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,(R Z4104 u100 100),Z1000,Z1000⟩,Z1576,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z484,Z3811,Z484,Z484⟩,Z1167,(R Z1795 u100 100),(R Z2832 u53 53)⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1346 u59 59),(R u48 Z2028 48),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3454,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z4028,Z911,Z911⟩,Z1491,Z2360⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3641,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1048 117),Z4129,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u96 Z1633 96),Z2678⟩,⟨⟨Z522,Z3840,Z522,Z522⟩,(R u57 Z1223 57),Z1879,Z2857⟩,⟨⟨(R u70 Z679 70),Z3944,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1374 u123 123),(R u121 Z2093 121),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3508,Z161,Z161⟩,⟨Z945,Z4048,Z945,Z945⟩,(R u96 Z1519 96),(R u48 (R u47 Z2387 47) 48)⟩,⟨⟨(R u65 Z409 65),Z3699,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z4166,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1675 65),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z556,Z3879,Z556,Z556⟩,Z1269,(R u70 Z1935 70),Z2903⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1404,(R (R Z2142 u46 46) u58 58),Z3318⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3563,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z976 u52 52),Z4071,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1557 u32 32),(R u57 Z2503 57)⟩,⟨⟨Z453,Z3750,Z453,Z453⟩,(R u7 Z1126 7),Z1746,(R u114 Z2791 114)⟩,⟨⟨(R Z602 u5 5),Z3904,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,(R u7 Z1977 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3984,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1420 96),Z2170,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z880 114),Z4012,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1468,Z2276⟩,⟨⟨(R u71 Z308 71),Z3598,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,(R Z4111 u100 100),Z1004,Z1004⟩,(R u96 Z1614 96),Z2626⟩,⟨⟨Z496,Z3823,Z496,Z496⟩,(R Z1187 u32 32),Z1803,(R u117 Z2836 117)⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1351,(R (R Z2063 u100 100) u112 112),Z3204⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3472,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z4032,Z921,Z921⟩,(R Z1503 u32 32),Z2365⟩,⟨⟨Z368,Z3647,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4136,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1637 96),(R u114 Z2686 114)⟩,⟨⟨Z529,Z3860,Z529,Z529⟩,(R u57 Z1231 57),(R u117 Z1884 117),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3948,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1379,(R u121 Z2102 121),Z3291⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3514,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z950,Z4053,Z950,Z950⟩,Z1525,(R u48 (R u47 Z2392 47) 48)⟩,⟨⟨Z421,Z3710,Z421,Z421⟩,(R u70 Z1099 70),(R Z1687 u113 113),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z566,Z3883,Z566,Z566⟩,Z1286,(R u70 Z1944 70),Z2909⟩,⟨⟨(R u48 Z752 48),Z3972,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1408 96),Z2148,Z3322⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3569,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4076,Z981,Z981⟩,(R u96 Z1562 96),(R u114 Z2583 114)⟩,⟨⟨Z460,Z3760,Z460,Z460⟩,(R u71 Z1139 71),Z1752,(R u114 Z2796 114)⟩,⟨⟨Z612,Z3908,Z612,Z612⟩,(R Z1319 u122 122),(R u71 Z1994 71),Z3096⟩,⟨⟨(R u65 Z826 65),Z3988,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1430,(R (R Z2194 u44 44) u59 59),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z889 114),Z4016,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1478 u125 125),Z2309⟩,⟨⟨(R u71 Z312 71),Z3609,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4117,Z1032,Z1032⟩,(R u96 Z1620 96),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z506,Z3827,Z506,Z506⟩,Z1196,(R Z1821 u44 44),Z2840⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1360,(R u57 Z2072 57),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4037,Z928,Z928⟩,(R u96 Z1510 96),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3654,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4154,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),(R u117 Z2729 117)⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,(R u121 Z1251 121),(R u117 Z1892 117),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1389,(R u121 Z2109 121),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3521,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z4060,Z957,Z957⟩,Z1545,(R u47 Z2396 47)⟩,⟨⟨Z433,Z3716,Z433,Z433⟩,Z1105,Z1704,(R u117 Z2782 117)⟩,⟨⟨Z577,Z3896,Z577,Z577⟩,(R Z1293 u58 58),(R u70 Z1951 70),(R u57 Z2927 57)⟩,⟨⟨(R u96 Z777 96),Z3976,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1412 96),Z2156,Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3575,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4081,Z986,Z986⟩,(R u96 Z1566 96),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z469,Z3767,Z469,Z469⟩,(R u71 Z1148 71),Z1768,Z2812⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,Z1327,(R Z2005 u111 111),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z840 u113 113),Z3994,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1442,(R (R Z2219 u111 111) u123 123),Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470644 ok2470644)
