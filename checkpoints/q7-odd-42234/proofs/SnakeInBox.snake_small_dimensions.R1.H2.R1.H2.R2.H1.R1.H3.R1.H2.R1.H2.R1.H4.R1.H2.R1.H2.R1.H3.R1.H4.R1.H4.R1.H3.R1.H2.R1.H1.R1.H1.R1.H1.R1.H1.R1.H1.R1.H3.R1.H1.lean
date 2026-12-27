import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 208915598770236) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 139648178307096) (lf 100616656707747) (lf 100616656707747)) (lf 1597507) (lf 1810525)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234859) (lf 2064508) (lf 7315234859) (lf 7315234859)) (lf 1646665) (lf 123710025162911)) (node (node (lf 32437673615379) (lf 3178821) (lf 32437673615379) (lf 32437673615379)) (lf 33538661834773) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 186922681532436) (lf 130307900350669))) (node (node (node (lf 13423149193) (lf 17114718431) (lf 13423149193) (lf 13423149193)) (node (lf 31338833174565) (lf 100067638165556) (lf 31338833174565) (lf 31338833174565)) (lf 55530236715075) (lf 68725718556701)) (node (node (lf 10256632915856673923090) (lf 3178785) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15906218149) (lf 126458065109076) (lf 15906218149) (lf 15906218149)) (lf 128106595147913) (lf 53332690051153)) (node (node (lf 837756402579759250) (lf 3342667) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 6375989323) (lf 136904835915945)) (node (node (lf 3422855203) (lf 3457393) (lf 3422855203) (lf 3422855203)) (lf 104466222637210) (lf 1540282755446259734) (lf 8523735143))) (node (node (node (lf 13825851550) (lf 3219847) (lf 13825851550) (lf 13825851550)) (node (lf 128105521160357) (lf 109963377180726) (lf 128105521160357) (lf 128105521160357)) (lf 125908377215173) (lf 139103053717661)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 7181475939)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (lf 104465954168982) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 29140078370853) (lf 3539321) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 136903762043033) (lf 140203773485263))) (node (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994520702001000833058) (lf 123157785346106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027736546106405347394) (lf 69825498701855)) (node (node (lf 88520954912905) (lf 3473719) (lf 88520954912905) (lf 88520954912905)) (node (lf 11879694504) (lf 136354877866086) (lf 11879694504) (lf 11879694504)) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 4228112411) (lf 3440993) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 123159329751240) (lf 8389501035)) (node (node (lf 810742502202319010) (lf 3539327) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823216672815) (lf 1794139) (lf 811059)))) (node (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1376296) (lf 127005875314855) (lf 127005875314855)) (lf 5033746499) (lf 53332555816989)) (node (node (lf 810733705035423890) (lf 3227927) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094009381) (lf 119860189937736) (lf 4094009381) (lf 4094009381)) (lf 1477224663142154308) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 3162439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608782356) (lf 14832771277) (lf 131407277777063)) (node (node (lf 1297089471455674396) (lf 3359083) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 34638576115739) (lf 14564368533) (lf 139104127590605))) (node (node (node (lf 147339658756124) (lf 17114833145) (lf 147339658756124) (lf 147339658756124)) (node (lf 10920724719606218145828) (lf 116560312827956) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55530505183301) (lf 123709890977997)) (node (node (lf 100615582834835) (lf 3195173) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 119310502109321) (lf 12986944728738600452128)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (lf 30239992635415) (lf 7449862223) (lf 128108474212521)) (node (node (lf 6644097059) (lf 3391859) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 122610110881991) (lf 8523735087))) (node (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123428) (lf 123157516910646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026937276696404162) (lf 9298167940976811278492)) (node (node (lf 10330428900450345598996) (lf 3309873) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 12684894365) (lf 3490139) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 6510223439) (lf 13355938164155175485482)) (node (node (lf 10773132750418941878306) (lf 3391869) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100905971869) (lf 136903762026697) (lf 1144045712696983758))) (node (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 119309428007061) (lf 3391803) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 138554169589866) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 130307497435301)) (node (node (lf 6375858207) (lf 3162467) (lf 6375858207) (lf 6375858207)) (lf 136901614297241) (lf 1745091) (lf 59930565189709)) (node (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 12765570287955624935450) (lf 25233924152)))) (node (node (node (node (lf 1122313) (lf 139104060407996) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 119858042454056) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 68725718605901)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 128656283091016) (lf 11879686315) (lf 11879686315)) (lf 114912455614661) (lf 140202699579551)) (node (node (lf 120407194837147) (lf 3375433) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 15906611405) (lf 130857454854310)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051482) (lf 119311307415701) (lf 1067481769849749676))) (node (node (node (lf 13691617436) (lf 139654890193120) (lf 13691617436) (lf 13691617436)) (node (lf 10920724719606218129416) (lf 125356405981236) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11953940561512800755778) (lf 139103053766861)) (node (node (lf 118209782161559) (lf 3309863) (lf 118209782161559) (lf 118209782161559)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769540) (lf 15101321425)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (lf 11437233557518980268054) (lf 14966989007) (lf 1049465172316979368)) (node (node (lf 11476983971) (lf 3539315) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 122609976533143) (lf 69826438324303))) (node (node (node (lf 10109040946669330530323) (lf 3482023) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 8560118009301034107016) (lf 136351656640566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 53332690034775)) (node (node (lf 88520954929301) (lf 3391797) (lf 88520954929301) (lf 88520954929301)) (node (lf 8781505959783715651750) (lf 138553498501216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (lf 31339772715033) (lf 6510223433) (lf 131407411765419)) (node (node (lf 125905424130211) (lf 3506557) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 123709622395033) (lf 1144045712428351662))) (node (node (node (lf 46732801187861) (lf 3244303) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167022243) (lf 1736788) (lf 129205167022243) (lf 129205167022243)) (lf 127008023060679) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 3277117) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405331) (lf 139654889193596) (lf 3691405331) (lf 3691405331)) (lf 7315497035) (lf 127558718357668)) (node (node (lf 14966595743) (lf 3342691) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 1761427) (lf 8389501029)) (node (node (lf 56628003282983) (lf 117657945423896) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 1558297154224209946) (lf 16712016089)))) (node (node (node (node (lf 145140367032329) (lf 210015244632126) (lf 145140367032329) (lf 145140367032329)) (node (lf 1035927981531660455) (lf 128654135607336) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1630403) (lf 53332555767837)) (node (node (lf 47832447000599) (lf 3195163) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 117661971955796) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 9371954918371161129118)) (node (node (lf 102815008776339) (lf 3490121) (lf 102815008776339) (lf 102815008776339)) (lf 103366442524836) (lf 5436465223) (lf 136904835916005)) (node (node (lf 123156108116120) (lf 3342703) (lf 123156108116120) (lf 123156108116120)) (lf 105016045559963) (lf 52232641372183) (lf 7449960551))) (node (node (node (lf 148439304618014) (lf 16913465568) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160359) (lf 138550545711156) (lf 128105521160359) (lf 128105521160359)) (lf 125907840311491) (lf 123709890928797)) (node (node (lf 819742003801809042) (lf 3522857) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 15101272225)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (lf 105015777091735) (lf 16040714443) (lf 59930565173323)) (node (node (lf 55528088969251) (lf 3424633) (lf 55528088969251) (lf 55528088969251)) (lf 11658617006051033448476) (lf 136904298930391) (lf 110621361574202983892762670))) (node (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (lf 56630687899719) (lf 53332690001999)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (node (lf 3288703017) (lf 136354743648356) (lf 3288703017) (lf 3288703017)) (lf 120410416439491) (lf 55531981545509)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 123709085573321) (lf 129758144315562)) (node (node (lf 99517413531813) (lf 3408255) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 8265118743802991411352) (lf 202317522370640))) (node (node (node (lf 86321931657363) (lf 3391763) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417261) (lf 1867876) (lf 1417261) (lf 1417261)) (lf 963883583378350274) (lf 140202833862875)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 6241755205) (lf 61029808365639)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 1744981) (lf 8389500973)) (node (node (lf 56628540203047) (lf 126454038577176) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196298414) (lf 14967070923) (lf 136904768684216))))) (node (node (node (node (node (lf 548883) (lf 208915598639164) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 98967321215016) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 53332555817045)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703013) (lf 2080894) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 140202833862863)) (node (node (lf 50031738740763) (lf 3195205) (lf 50031738740763) (lf 50031738740763)) (lf 29140480991253) (lf 14832738507) (lf 1612345298024710182)) (node (node (lf 53328528793625) (lf 3424615) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487979) (lf 1531274456545656852) (lf 130307900350637))) (node (node (node (lf 368669) (lf 17114718399) (lf 368669) (lf 368669)) (node (lf 31339370061863) (lf 102266661453876) (lf 31339370061863) (lf 31339370061863)) (lf 46734412128323) (lf 105180088500219139439820828)) (node (node (lf 10256777031044749778962) (lf 3211553) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15906349229) (lf 128657088397396) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 53332555735073)) (node (node (lf 981871590655615122) (lf 3457359) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 7449731147) (lf 128108608430249)) (node (node (lf 6644080675) (lf 3482023) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 1540282755446259734) (lf 7449927759))) (node (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 128104447385737) (lf 116560447045686) (lf 128104447385737) (lf 128104447385737)) (lf 125908377247941) (lf 9298167940976811344076)) (node (node (lf 18143619768341) (lf 3522861) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 6778806339)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (lf 101167352037526) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 55528357437477) (lf 3187075) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 123709622493385) (lf 140203773485231))) (node (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994736874783114616866) (lf 125356808634426) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027736550504854519879) (lf 52232909938767)) (node (node (lf 101715631349909) (lf 3506487) (lf 101715631349909) (lf 101715631349909)) (node (lf 11879678120) (lf 138553901154406) (lf 11879678120) (lf 11879678120)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 6375596059) (lf 3473761) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 123159329734856) (lf 7315742797)) (node (node (lf 1026915284316102818) (lf 92369177608216) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216672799) (lf 52233044189259) (lf 24831082546)))) (node (node (node (node (lf 1597587) (lf 16980484317) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 109962437656616) (lf 100617059360931) (lf 100617059360931)) (lf 6644359235) (lf 51133398294605)) (node (node (lf 954848893111279762) (lf 3277079) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (lf 1477220814650114056) (lf 140202699612367)) (node (node (lf 10404369013426501156891) (lf 3211591) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363446580124630417428) (lf 15906513101) (lf 128108608413863)) (node (node (lf 88521357631641) (lf 3391851) (lf 88521357631641) (lf 88521357631641)) (lf 32439015923739) (lf 14832804037) (lf 139104127590573))) (node (node (node (lf 1417373) (lf 17114833121) (lf 1417373) (lf 1417373)) (node (lf 10920688686960707141640) (lf 117659824472116) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042054213) (lf 139103322218715)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 128106595131529) (lf 1585320401457250336)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (lf 34638307581975) (lf 100949364644900102929465414) (lf 136904835670185)) (node (node (lf 6644129827) (lf 3424627) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 14967038151) (lf 69826438324327))) (node (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276964839618) (lf 9298154428528259072156)) (node (node (lf 10330428896601853558792) (lf 3326257) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 14832378013) (lf 3539291) (lf 14832378013) (lf 14832378013)) (lf 31339772813353) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 10773348923201055662114) (lf 3416479) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 851282596235411612) (lf 119311307448473) (lf 1144045712696983726))) (node (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082649251) (lf 138550948364346) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 69825364451359)) (node (node (lf 101715631349897) (lf 3440955) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 139653681234026) (lf 3557187603) (lf 3557187603)) (lf 5436448843) (lf 129757943210180)) (node (node (lf 10805829787) (lf 3195235) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 1745043) (lf 59930565189677)) (node (node (lf 30239321546787) (lf 1245208) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 1558297154291458074) (lf 25233924152)))) (node (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800968704162) (lf 123156577386536) (lf 819750800968704162) (lf 819750800968704162)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 3490073) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 136352864600136) (lf 11611234469) (lf 11611234469)) (lf 119310502125765) (lf 9371954918371161194702)) (node (node (lf 102814874558611) (lf 3408201) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 88521290514584) (lf 3162479) (lf 88521290514584) (lf 88521290514584)) (lf 11584825526706189451290) (lf 121510330671253) (lf 1135037413930401964))) (node (node (node (lf 385055) (lf 17047716088) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 126455917625396) (lf 101716168335525) (lf 101716168335525)) (lf 11953940565911115702338) (lf 139103053766813)) (node (node (lf 100615985488019) (lf 3408169) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (lf 7969930299079227113608) (lf 15101321377)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (lf 11437260579666835849238) (lf 16040730831) (lf 1117020816129196200)) (node (node (lf 93469629776035) (lf 3252619) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 999917878962077846) (lf 69826438324271))) (node (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 53332690034767)) (node (node (lf 84122774184073) (lf 3424565) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 1876069)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136297) (lf 12396644407632502292552) (lf 130857723322570)) (node (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 136904298930329) (lf 7449976913))) (node (node (node (lf 10182836931263069331474) (lf 3260687) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 837765199746654370) (lf 1753174) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 105785658228184424664121374)) (node (node (lf 7969822186296669536392) (lf 3162431) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840803) (lf 5436448837) (lf 129757741613220)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (lf 833265998702641304) (lf 1794243) (lf 7315693645)) (node (node (lf 56628540153895) (lf 119856968712216) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 14832853195) (lf 16712016057)))) (node (node (node (node (lf 110512261243017) (lf 210015244501054) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035927981531652258) (lf 136350717116456) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1663171) (lf 68725987057741)) (node (node (lf 47830836371475) (lf 3244315) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685025453) (lf 119860995244116) (lf 12685025453) (lf 12685025453)) (lf 114912455614601) (lf 9371954918370892693662)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (lf 103366442524820) (lf 6376005711) (lf 128108608659657)) (node (node (lf 1335331) (lf 3375473) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 188022797295686) (lf 8523735147))) (node (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 139650057355316) (lf 128104447402121) (lf 128104447402121)) (lf 125908377182403) (lf 139103322218701)) (node (node (lf 963857191877664914) (lf 3162411) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 15101206689)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (lf 101717107859607) (lf 14966972615) (lf 59930565173291)) (node (node (lf 29140078338083) (lf 3449251) (lf 29140078338083) (lf 29140078338083)) (lf 11658900734477227884572) (lf 123709622509721) (lf 140203773485287))) (node (node (node (lf 1237139) (lf 3211529) (lf 1237139) (lf 1237139)) (node (lf 32438747488291) (lf 116560715481146) (lf 32438747488291) (lf 32438747488291)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 101715094462601) (lf 3359031) (lf 101715094462601) (lf 101715094462601)) (node (lf 1369121227842879528) (lf 138553766936676) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 129206509461699) (lf 1603340847750594628)) (node (node (lf 4228128799) (lf 3342687) (lf 4228128799) (lf 4228128799)) (lf 66524279119897) (lf 123709085556937) (lf 130857655943338)) (node (node (lf 125905692598437) (lf 3441023) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 9150593986187843240088) (lf 202317522370608))) (node (node (node (lf 99516071190675) (lf 3522835) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 1884262) (lf 3288703019) (lf 3288703019)) (lf 1035941177416278210) (lf 123710025195679)) (node (node (lf 50029859676187) (lf 3547567) (lf 50029859676187) (lf 50029859676187)) (lf 31339638579237) (lf 7315497029) (lf 56631493189671)) (node (node (lf 14966579351) (lf 3506533) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 51132995510293) (lf 68726792429613)) (node (node (lf 10846928735012546469922) (lf 128653061865496) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1144019321196298398) (lf 14967070875) (lf 2072701))))) (node (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (lf 5033730115) (lf 53332555817037)) (node (node (lf 117110136316053) (lf 3162391) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094042157) (lf 116561655005256) (lf 4094042157) (lf 4094042157)) (lf 40136939708425) (lf 140202833862815)) (node (node (lf 50031738707987) (lf 3227973) (lf 50031738707987) (lf 50031738707987)) (lf 33538661720085) (lf 15906480331) (lf 1612349146650951718)) (node (node (lf 53328528777241) (lf 3457383) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487963) (lf 1531274456545656852) (lf 139104127639757))) (node (node (node (lf 630813) (lf 17114587327) (lf 630813) (lf 630813)) (node (lf 31339370061861) (lf 1474612) (lf 31339370061861) (lf 31339370061861)) (lf 55531042021443) (lf 105181121531399715726917660)) (node (node (lf 10256777044239291965458) (lf 3277089) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035269) (lf 1585320401457348688)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680295) (lf 6375989319) (lf 136904835899593)) (node (node (lf 2886000675) (lf 3506545) (lf 2886000675) (lf 2886000675)) (lf 103366643761306) (lf 14564384967) (lf 7449927727))) (node (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 128105521225897) (lf 117659958689846) (lf 128105521225897) (lf 128105521225897)) (lf 954875284611965122) (lf 8265136760400524181660)) (node (node (lf 13745439023113) (lf 3178801) (lf 13745439023113) (lf 13745439023113)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 6778806307)) (node (node (lf 14832345243) (lf 3391835) (lf 14832345243) (lf 14832345243)) (lf 855785096552431766) (lf 53331750412361) (lf 13355938164705535279146)) (node (node (lf 55528894308389) (lf 3219847) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 136904298930389) (lf 140203773452495))) (node (node (node (lf 29139004465171) (lf 3244301) (lf 29139004465171) (lf 29139004465171)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 12027736550504854511682) (lf 69825364451415)) (node (node (lf 101715094446217) (lf 3522871) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (lf 1053962173263995074) (lf 130307766132901)) (node (node (lf 4228112407) (lf 3490145) (lf 4228112407) (lf 4228112407)) (lf 101717107875993) (lf 1761493) (lf 7315742765)) (node (node (lf 1026919682631049378) (lf 98966247473176) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11732412989545260630046) (lf 52233044189211) (lf 2039929)))) (node (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 116559507521576) (lf 127005338427555) (lf 127005338427555)) (lf 6644392003) (lf 68725718605909)) (node (node (lf 954862087250813074) (lf 3326231) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7315365933) (lf 125357748158536) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154248) (lf 140202699612319)) (node (node (lf 87421711769747) (lf 3227975) (lf 87421711769747) (lf 87421711769747)) (lf 11363464594523139899412) (lf 14832738501) (lf 131407143297191)) (node (node (lf 123705863954589) (lf 3441003) (lf 123705863954589) (lf 123705863954589)) (lf 94902964506261946789871642) (lf 14832803989) (lf 1135037413930598604))) (node (node (node (lf 1679517) (lf 17114800353) (lf 1679517) (lf 1679517)) (node (lf 10920724715757726105608) (lf 119858847760436) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 123709890977949)) (node (node (lf 100615985504407) (lf 3309861) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228259887) (lf 123159664394326) (lf 4228259887) (lf 4228259887)) (lf 119311039013001) (lf 1585320401323032608)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835947558) (lf 14027448523) (lf 1117020816129425608)) (node (node (lf 11208532131) (lf 3473779) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 14967038103) (lf 61030076833871))) (node (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276964864197) (lf 9298167940976408625308)) (node (node (lf 10330428900450345598984) (lf 3277107) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 12684861589) (lf 3178845) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 5436448841) (lf 131407546245291)) (node (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 136903762026649) (lf 1076488969238724782))) (node (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204361715875) (lf 139650460008506) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 69825364418639)) (node (node (lf 6789122479188201341064) (lf 3522875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (lf 5167996997) (lf 129757943210148)) (node (node (lf 10805829783) (lf 3228003) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 1794263) (lf 68726792478797)) (node (node (lf 56627600613411) (lf 109961363914776) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 12765570287955624935450) (lf 25233924152)))) (node (node (node (node (lf 145138219417609) (lf 69826438225983) (lf 145138219417609) (lf 145138219417609)) (node (lf 1035923583082487970) (lf 125355600674856) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1614019) (lf 53332555767885)) (node (node (lf 30238650343447) (lf 3522841) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 138551887888456) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 8265145767599913156766)) (node (node (lf 120407060603027) (lf 3424585) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 1695823) (lf 127558852591782)) (node (node (lf 123156108132508) (lf 3285391) (lf 123156108132508) (lf 123156108132508)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 1135037413527748780))) (node (node (node (lf 647199) (lf 17047716064) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 128654940913716) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342723) (lf 123709890928845)) (node (node (lf 118209782145171) (lf 3424553) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468971) (lf 136353804124246) (lf 7449468971) (lf 7449468971)) (lf 8560226109437932765320) (lf 123709890961569)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (lf 11437260579116744491030) (lf 13893198023) (lf 1117020815994978472)) (node (node (lf 1351717) (lf 3375481) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 136903762043093) (lf 69826438291535))) (node (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 32438747504683) (lf 139650191573046) (lf 32438747504683) (lf 32438747504683)) (lf 47834058006599) (lf 69825498701915)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 26941189365801) (lf 126459138850916) (lf 26941189365801) (lf 26941189365801)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 1302559) (lf 3162463) (lf 1302559) (lf 1302559)) (lf 66524279136281) (lf 114912858317001) (lf 130857723322538)) (node (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 136903761928345) (lf 7449976881))) (node (node (node (lf 10182981046451145187346) (lf 3293455) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053937981860438178) (lf 1785946) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 7969822190145161576584) (lf 3277119) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840787) (lf 6241787981) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (lf 1116994424628740264) (lf 1794195) (lf 7315693613)) (node (node (lf 56628003266595) (lf 123155503644696) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 14832853147) (lf 16711884985)))) (node (node (node (node (lf 11275534473) (lf 1720444884026638398) (lf 11275534473) (lf 11275534473)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 68725987057693)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906250925) (lf 123159530176596) (lf 15906250925) (lf 15906250925)) (lf 128107668906183) (lf 9371950412022486253726)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (lf 101167217803412) (lf 7449747535) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 188022797295638) (lf 7449960527))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 102266795671606) (lf 128104984289445) (lf 128104984289445)) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 963870386017198226) (lf 3195179) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 8302034753247350751392)) (node (node (lf 85837127663781805736280084) (lf 3473751) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015642742935) (lf 16040714439) (lf 61030076801099)) (node (node (lf 55528357404707) (lf 3473785) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665325) (lf 136903762043081) (lf 131407411994831))) (node (node (node (lf 1269907) (lf 3227913) (lf 1269907) (lf 1269907)) (node (lf 58827831894059) (lf 117660227125306) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 119307280507017) (lf 3408183) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318457409704) (lf 139653278580836) (lf 97318457409704) (lf 97318457409704)) (lf 129207314800843) (lf 1603340847750594596)) (node (node (lf 6375612447) (lf 3375457) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 114912791199944) (lf 1941613)) (node (node (lf 125906229469349) (lf 3473791) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 9150562459341049888920) (lf 202317522141232))) (node (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 3020251173) (lf 1917034) (lf 3020251173) (lf 3020251173)) (lf 1035945575462789314) (lf 123710025162959)) (node (node (lf 32437539397651) (lf 3391811) (lf 32437539397651) (lf 32437539397651)) (lf 31339638579221) (lf 7315628109) (lf 1612349146651181126)) (node (node (lf 14966841503) (lf 3539301) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 186923151433796) (lf 110016824868412175078228012)) (node (node (lf 10847144912193109418018) (lf 136349643374616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1144019321196232862) (lf 14698504347) (lf 68726792364093))))) (node (node (node (node (node (lf 141841429446674) (lf 1711436585126035516) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 68725987057755)) (node (node (lf 117110136348821) (lf 3211543) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315267629) (lf 117661166649416) (lf 7315267629) (lf 7315267629)) (lf 44535120437257) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608782372) (lf 14027432133) (lf 131407277777095)) (node (node (lf 1297054836638056472) (lf 3506535) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 34638576115755) (lf 14564368581) (lf 139104127639725))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 31339370061833) (lf 109963242962996) (lf 31339370061833) (lf 31339370061833)) (lf 46734412161093) (lf 123709890978005)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 1585320401457348640)) (node (node (lf 981886983952621714) (lf 3211601) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680279) (lf 7449731143) (lf 136904835899561)) (node (node (lf 3422871587) (lf 3359091) (lf 3422871587) (lf 3422871587)) (lf 104466155389082) (lf 14564384919) (lf 8523735119))) (node (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 119858981978166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026932878649893058) (lf 9298167940976811344028)) (node (node (lf 31337759301653) (lf 3211569) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 10805813397) (lf 3440987) (lf 10805813397) (lf 10805813397)) (lf 104465886920854) (lf 5436465225) (lf 13355929156955920744490)) (node (node (lf 55528894341157) (lf 3375485) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 123709622493337) (lf 140203773452463))) (node (node (node (lf 46731190509587) (lf 3260685) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 52232909938719)) (node (node (lf 119307280490633) (lf 3359035) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (lf 1053962173398212802) (lf 128108474179749)) (node (node (lf 6375596055) (lf 3514795) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 1794261) (lf 68726792478821)) (node (node (lf 1026919682631073957) (lf 100065759117336) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11732696719070564040734) (lf 1558297154291458122) (lf 3080313)))) (node (node (node (node (lf 13020446866) (lf 16980353213) (lf 13020446866) (lf 13020446866)) (node (lf 127005875298467) (lf 117659019165736) (lf 127005875298467) (lf 127005875298467)) (lf 11880144576919061954627) (lf 51133398294557)) (node (node (lf 954862087519248530) (lf 3408153) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 90673421238059478307651620) (lf 126457259802696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142137864) (lf 140202699579599)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608667668) (lf 15906480325) (lf 130857454854342)) (node (node (lf 123705863954585) (lf 3457387) (lf 123705863954585) (lf 123705863954585)) (lf 11584834534455804051498) (lf 14295802005) (lf 1135037413930598572))) (node (node (node (lf 1679533) (lf 16980582625) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145800) (lf 123157382692916) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11953868503918762827842) (lf 139103053766869)) (node (node (lf 118208171548823) (lf 3227943) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449485359) (lf 125358687682646) (lf 7449485359) (lf 7449485359)) (lf 128107132035209) (lf 15101321437)) (node (node (lf 6241361947) (lf 3424597) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835947542) (lf 14027448519) (lf 1117020816129425576)) (node (node (lf 11476967587) (lf 3506547) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 14430036119) (lf 61030076833839))) (node (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 1826911)) (node (node (lf 10330428900450345582600) (lf 3375413) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040583343) (lf 136354475212896) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 14832345237) (lf 3195229) (lf 14832345237) (lf 14832345237)) (lf 66524279136309) (lf 6510223437) (lf 130307900137643)) (node (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 136904298930377) (lf 1144045712696787118))) (node (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167055019) (lf 1638472) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3178813) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405347) (lf 139654620758136) (lf 3691405347) (lf 3691405347)) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 3309923) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 1761475) (lf 68726792478765)) (node (node (lf 30239724216359) (lf 116558433779736) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 1558296054712582170) (lf 25233924152)))) (node (node (node (node (lf 145140366901257) (lf 210015244632158) (lf 145140366901257) (lf 145140366901257)) (node (lf 1035927981128999074) (lf 126455112319016) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 13624729795) (lf 68725987057749)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 139651399532616) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 9371954918371161194654)) (node (node (lf 120409073885339) (lf 3457353) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 5436465227) (lf 130857387475110)) (node (node (lf 123156108132504) (lf 3309935) (lf 123156108132504) (lf 123156108132504)) (lf 105016045559979) (lf 1761367) (lf 1957999))) (node (node (node (lf 647215) (lf 17047683296) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 125907571876035) (lf 139103322218709)) (node (node (lf 118209782210711) (lf 3457321) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243495) (lf 138552827412566) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 15101305041)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (lf 105015777091751) (lf 14966972619) (lf 1925227)) (node (node (lf 29139809902627) (lf 3408249) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 123709622509769) (lf 69826438291503))) (node (node (node (lf 1220755) (lf 3383707) (lf 1220755) (lf 1220755)) (node (lf 58827026571307) (lf 1523770) (lf 58827026571307) (lf 58827026571307)) (lf 56630151028807) (lf 53332690034719)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 3288719401) (lf 128658162139236) (lf 3288719401) (lf 3288719401)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 2214846491) (lf 3277151) (lf 2214846491) (lf 2214846491)) (lf 31339638497305) (lf 123709085573325) (lf 1071986469458493610)) (node (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 9150593986187843240136) (lf 7315529777))) (node (node (node (lf 10182981059645553156114) (lf 3326223) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1053944579064430763) (lf 1835104) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 7969822190145161560200) (lf 3309887) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 92484965266054652776169490) (lf 7315529805) (lf 1892455)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (lf 1116994424628641944) (lf 981902380739608722) (lf 8389501005)) (node (node (lf 56628540137507) (lf 125354526933016) (lf 56628540137507) (lf 56628540137507)) (lf 860289795624386718) (lf 121510733373595) (lf 136904835801273)))) (node (node (node (node (lf 13423018121) (lf 1720444884026638398) (lf 13423018121) (lf 13423018121)) (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (lf 46734143692867) (lf 68725718556749)) (node (node (lf 47832447049751) (lf 3490077) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 1843297)) (node (node (lf 120409073868947) (lf 3244363) (lf 120409073868947) (lf 120409073868947)) (lf 103366241058964) (lf 5302214727) (lf 136904835915977)) (node (node (lf 2885984291) (lf 3441009) (lf 2885984291) (lf 2885984291)) (lf 104466222637226) (lf 188022327394326) (lf 7449960495))) (node (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 1490998) (lf 101716168319113) (lf 101716168319113)) (lf 125907840344261) (lf 139103053717709)) (node (node (lf 963870386419851410) (lf 3244331) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 50032947060803) (lf 6913040483)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (lf 104465954168998) (lf 16040845519) (lf 61030076801067)) (node (node (lf 55528894275619) (lf 3506553) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 119311441666201) (lf 131407411994799))) (node (node (node (lf 1220629) (lf 3326217) (lf 1220629) (lf 1220629)) (node (lf 58827831861283) (lf 119859250413626) (lf 58827831861283) (lf 58827831861283)) (lf 12027664488512367419458) (lf 69825498701903)) (node (node (lf 119309428007063) (lf 3424567) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879694508) (lf 128658296356966) (lf 11879694508) (lf 11879694508)) (lf 129207314768067) (lf 1603336999258325028)) (node (node (lf 2080595991) (lf 3408225) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 123159329751244) (lf 7315742821)) (node (node (lf 125906229502117) (lf 3506559) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 9150593986187843141784) (lf 202317387923504))) (node (node (node (lf 117110136283283) (lf 3195157) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009387) (lf 2031736) (lf 4094009387) (lf 4094009387)) (lf 1035945575865442498) (lf 140202833862871)) (node (node (lf 50031738724379) (lf 3490115) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 14027432139) (lf 1612349146651181094)) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 186923151433748) (lf 139104127639781)) (node (node (lf 96218610196643) (lf 138548666662936) (lf 96218610196643) (lf 96218610196643)) (lf 1144019320927797406) (lf 999920078253801626) (lf 208915598770268))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26e65fd89b899ef20ac3224cf5987e26d2679c0990b3924de495809910af215c49b859c99e30c2461f88ce99df1e6c40b4ced889e12d2675c3d5103533a66388b6c99cf0ea44084ce598e21b72671c7ef169e1b72670c20f0e2d337e107871499bb275442b89730db9336e36086dc99b332542158bb499af1eac37e4cd58f363342669c9cd109e25dc36e4cd18cb6205a667c80716072c0c4bb4ccd86c60c62665c5510fb133262a887de998f11643814cc58f561bfa661c75d102133063b38800997f07cc38147698d821da421686da997b017c18e4cbb85da1f8a65cc3a9063132de3cb870e996b1b04659c75f0db5121624280ca907f271441f4b29965200e2658c0990b3d32be6178488995b0b941974cab8e921d0c27884c8995301ac1844ca780de1602652c1e90dfd328e0da875d16d53286391870e993f08241a3486190c200a264ec80319372f6c3f54c99960a26e264bc06f0afd325621586da992731c436d4c9186b61faa41ecbb50db520ee41e883a991f11642cd4c8b991626fa646c9d11917214c2bf4c8980de0c22643c42b0db625e42be4c8584b2097c2f585e701fe041426384c11641246e4e1891a879f104c280844a879b0f3c01583cc867706b419d831c9907200c4e3885713aa2c3a640c209049d31fe28585070dd531f6106871498f714342224c7998f22a2c2dc8a8698f316f42e78aac98ef14342254c7586ae004c0674b338c662cca468c46f0e1d22ce45988d098e7020c31c859498e32d3c3f34c6f84020d0a636c581125b24b44268c6b936e1f9a634cb171035319e5f887e6922f268c48b4c65937a1f9a631c67d08da16ca630c75d0dd5317e0f4871698bb083c1a14c5b8ca21a9a62cc44f0e2d315e1ed8c0698ab2eac4db4c5383d21c42628c857126e166a627c7ff189b2e744e34c4b8b821fe2459c9cb1165312622c8c478cb6301c622cb830b35310e4dd893a98832ce42cd4c3f93ae24da61ecb6f12e530ee01c83e510e6265447a4c398aae144a61bc6c7186b116437e4bf7910a270c450495b8a362fda4aac9c312a921de4ad884b8072212c43b4c33875e0e42618c5510d5530be4bf89d7122130b632885ea98570f541a04c29925a272c4af4c278f6a205a612c551091d22e61b187f890ab215445c48b5937622d2611cb9d12e530860be82cb07f9307e60b8802983b2ed45b64c1b8eba200260cc4410dd5305e58188d2982b2c0c4974c138f42304635f86fc981f1afc3814c0d8d7e1e8437f4c0b84121c42604c3ed0741301e32d881a980b11c43874c0390322c5e58b89d49803205c5ffcb9d12b9223e5fa888e97fb0b2c0204bfb909e258259bcb3713a92fe632f86ab17ef147440b48ef91de0eea5fac9cb11a125d64e589749127259c4494bf38fd22fc642789b8912f270c44b4bef8e562e9a5f6c17d07fd2fae40d8529103121be01c810910de22664e2889897d31dc45b54be78b36149c40b4be58f4e205a5f1c66510ae275440d4be187820e825efc9bd130a1bfa45bc3630681214642888b697bb1e2c0184bdb936e2f664e589c897af234442688b304592f56104834297a71c643fc4bd191b6233a5e7c92b0b012f3642689809797195440d4b89971208b25e4c7970e212f1e5bb8306978b0d9c1a148d990aa23625e0cbc112592f0e4ed89ab8fc6213c4d54bc1909a26dc3f54bbf973e1faa5dec7ed177726dc4e588d106152ee61af834290a7214c4994bb792e6269e42b89a6976b16044bcc979134624c25d9c30b176324cc5d7c96711ad2eb64898bab939624b25d4cb9d12212e9e1b687f8974b2d0c46a4ba38f422e863f78819173f26d45cec9d713a92e6e0ee831897331bf45cbcb6f13692e565a787ec972726e44dd899e9723181c4014b8f88ae1bf25c5cb8b0d8e269e4d387e2915f26cc4574b8d871e239e42b88e69717215c4da87ee97132e2445b491990a624625c4c851170f26f43f74b8588ba166c29486fc970724ec4dd89da970311c438a4b7f90e224364d9890c96fb198c22e859a96f7166c227871496f3113c37e4b778fda2d365a688d096eb0d8c1a14b7388e21c7c38a4b7185ce0ebc1834b6f93ae25fa5b6c42b0dbd2dae35f86dc96d30aa41304b678de21bb4287844496cb14f45ab4b638f8e14f40204b6184e21d6a5afc6c10ebe1d0a5aec2030e421c525adc6c10ece1d025acc9c71313275c4c44b57859e01025aac1e903652d4e3cc8aca96a310742be4b4f92ea2d364e589b69697027c04e8b0a969327d40378a2e91c323844c2c9a313092d1e02f857e968b109436d4b4390a225e25a0c099065d2cfe215857c967b07cc1964b3b8b3a15fc59cc937166f215c4954b358de61bac39381e0963f001c0e38b1e966718c40184b31878a2c42597c7550eb60a8c596c50500612cae0da81b2965321bc431c029108321044314b278f321bfa41dc83b000d2c9626f8758964701a40388b21800e2c7e014883b1386218258ec7ed065a2c6e4da88db93ae236a58cc937162f215c4da87e6962b246c4e189249627113c2cd4b118f0e1e140184b0f87b62062586c42b15152c2e0fb81f91613001c01c883f138a21ba583c86f00712c163ff8b03909e2732580c4130ea52bfe101871495fb082438a4afb839e0c7257ccaf5147e2bdc1a981dd14112bde1a4831915eb28fc579c34f1449) (q (ReplayFast.packedGroup 6 0x22ae4d988aa911326cc44448819366220242ec9b310b91b464e286d0928727144a7491d938a247245ec9c5117922a64e288a890ff271443f489f9386227a479c9c311e522ee4e188ba910b270c442493f939626a2207c9cb081d01464e580509247272c4a248e9939623a247dc9d712850a3e47d828e90d723ec43548ed91f623b244ac8fb112921ce4b38872827b259c09e48ff92ce252247ec967127d14ae4d1852a8fc726c43f148cd935e1f8a461c9ad0fc51b464b586d0913f25a4368487b92e21b4243cc96d0da121d64b786d08a57248c295440f91fa103a439c8ff081d0bde46682f6851f230c147413d913e04f2028c87900a121ae43d8050807321d401c486790e600e2014c86b0051219643280289093219c01440079092001a423c847000d211642280069087210c0034cd38ee2334a61ec6bf187933fe1ad8cfe9cc31e6461b43fb8e360fea6ffc3711bfd38163928d0c96d30a4c702427b84f62da26cec5011b39397e0e781d904e9397614882de9cb705443268e59805e0f4a72bc9db180d395623b87169ca713743a94e5189061f62727c71503d239361968d051031392e26e87bd0ea5392626e85409c8f09a43ac498f9346263a722c3e11031390e00d80f6937710fc37848d39376234a720c665153538fe0ed86ec9317272c4c54e3d8f021d4c28086ea93931fac4e489b69c7705dc1d04e3984d20e7a436c86d007138de26887529c6b0a5c13a4e338a021bca219c48d091e100c2194e318c3a38be1db88029c5b0aec15c832c9c57196c679406b80d60edc1844e2982720c22434c02912b221a2713c6650b353896633899e9c471d743794e218ec2200270fc607153534be2a88d2f19a126864d089a312c538761728099069a0cc447185a09c372f6449c4dd79bae1f6270ccc4d1a79385e04883309c2b1c9c3fc4e138d7e2a7a41fc83f000d38463038d3c90830b6c0148841118d24164d989049c1f0ab4155832c9c1b09bc1cf4903938a240a705c75f1545382622785a09c0f01540a0808e9c0b06bc0f2451d8a3a1f7a701c1b1073d38063cb844f0e1d27564ea87da9bff006c2ea80f49bfb181c3ff4dfb970633ca6fccc4d100127264e589c9100137de2ea87f89beb0a4c1cf4df38f76209a6f8c1f70d961bfa377c43f0ddd37be2ad86bc9bdb19546f5c7ab102d37a6138839e9bcf1cac3fc4de5886e1baa6f1c1810d5537865cb87e69bbf10742a184b29bbb1dc4400493b937624ec2ce4d2d8fb225fe696897e9bb71cac6864dd98fb6375e4008bd91339375621f86ea9ba70e9c1cf8143165d1e3e3bf87548f1b1e34017878e9213270c4844dd184120cfa6e7c2ed07b60e426e6cb0f147d372e10783469b9300b4015879087f711bc38a43f987f600ec1fc4d7b939a258430e8d7b1005371e1f1866f103537166978b0e9aef1f846bb88189b870fac5b24dc1859209d26dfc6410c7e00c26dec63b0c7a00c26ddc241047e12ea6dcc6590d5636de28c859a9b6b00b401783ca9b670da40588db301ea12846d84db3828e06540b783409b6316cc1a08343104a30826d7c17d07f936b62a887990ec21f626d5c31d063205340454da98d7e321a4d4c9a90fc5369e0e886ec9b4b0b9c1728a3c9b4710ac6d0c7e30db62d0c4d64d9f8bfe106c2714cfb8d7e1b0456f4cbb997633ec679486d938621b26cec41309c530f637e8c3d0db5366e3f18cfb0b35264e4e189929b33202c2f987529b2f00e40508873132a222a6cac2e7060d25e62be89790dbd364e6b4859a9b230b945a04d8f8ece1ffa582c75d0ffd25de36d8b0512ed363618a86f09b131dc46c44d8b982a15f2497c9bb125d36262158d878afa3616582892e909b1f64426899c9b0716642464cd399a61ffa6c0c9bb12ed22464dd88909aef35dc4ee4d7f86e61fe26bec771182634cc3ff4915937624526bdc1330d4d35e636387ab1a11239647d88e49aef261437e4d758d7e1dc464a4d738ee21ffa6b8c42b0b0935be1ea88189adb11646b5c59b0dfa35a64c2893c973f2e7c40b4d639ac627326b3c2030e21359638c87109ac726ec49d859a9ac327743ee8d5f934626826aec4591ab715442444c558fce31542be4d598ca2355e22c8d071a6e166a5d7c1dd0e3a1bc2499c933175e0c226aac75f19b5354e3d084591aa3311440b4d4f801200342bb4d4d8e3a1baa195c32b0e09352e1978b4b065921c643880389a9302646a3c4590b3d351669e8d4397b61f9a6a0c03910e6265445281869a7f2ffc353496592ce259269ec7610ffd2d665ac8742909b21344e487fe983f307c1834d3b875e200a69cc3a9100534de61f895c99331fa43b88c989a6b340c3824d3396de271a698c9d311b20c1a697c7d913ab2754696c9d7133534ae04280f69a5331344014d27989a205a692cc990fd1348e3d08b17102d348635388031a3f2f644af4d1d86d203d268dc7990d8e1bf268cc0f90bd5345e1ba808506ed260e0e28b6a909f260c4278d1593b6205a689c21f0fb534463ae86da96ff2dfc01c49b99a0e26e43f34d0f88e21c7c2de84b89a1b16f43fc4d0b80de0c2a684c1f30dfd341e2a886a4979b07cc3f186ff179a26a2682c9db11bf26ec46f4d0393b634064dd898299ff01bc5fd4cfd80be160a471c93f12ce238a67dc939139626a267cc59b167215f25fdcc8b0fd5) (ReplayFast.packedGroup 6 0x3dee2b68a0e9ecb212c438890f111202840348461085616025fccf65030e2fe27bcc2e70fd626dc5fa830b00de2ecc7a389bf12ca26d45ce89bd10a2206440d86610cbe3dd44368b071142218479281870a9e1ab27bbc85d002d3dd615782b9045121d649f8581080e21d27b6c7eb136e2eac7b647b38fd626d45ce881b0cbe198440c89b717ea3d1c4748bab036e0b9c7ba88e9175607040db81c505ce18547928869160e24fc3d987b7056a21d4203838f060a16027bacf6b1ee215f47b9c407127d3dc64228843113a21c408482b5072916164368b0710c23c9421685849edf1fac4db8bf51e8e26d45ce8bab102e2064330865f07ba3db64368871160e2184792842310863dae0348bfa8847108c2be4f6997e223aa761c32f1c5a3b0c0514f678afa10743794f659142228c4368f251ec7256c3524f6193b62fc47afc7eb14fd3d7621586e09eb72c447a94f598f4229ea7abc7a11e453d563cd8ad69ea71e6c53e4f518d822aca7a7c1e919893d363ed87d905ae3a427a5c6cd13553d2604c89e29e8f0b9c1d68071061113c63a184f10e913d1662f822c9e87226445e826307263d0602381089e7f22f45834f3d8f061bca79dc013091d3ce63b9854f0fb13cde0c386a89e6b07145bb8d949e670714370486f856a21ba798cf2907213cbe3658b089e5b182c7584f2b8f362c3a794c8ed13c13c9e497841d0b013ad60e28eb49e4b186430a88629e230d645d9c2e71e211ce63d08b0e8703180c173835700de325c495893511f623642f583810611145e0378bb3192d0b560d786f2851f10344ec892313c2321436784c1098a1ce441f883b10c22c1c1d581c105aa0a3a275c40d0d821b1441f8007114624840c386a909d6145c2654f2394f21c6453d4f218806119278fc5510f361f6278ec6cd127d3c6e363893e9e3307c40f68b08973f2e7c3f4454b8c0a152c3524f1786b21faa78ac6f10dd60a840f04f1381620d02788c3ab03820c1a787c6a50c0a10ca786c90912013c2e2a88a909e13246c4304ed793b6277c4978c431dae26aa783cc51136930063d08c011a0d3c1620e81b50de13c0e109800d035a2d9a780cb83102d3bfe73483db069607cc77ecd051d3535b63638d6c9df70f6c1974ef98d8e1eac49f8ef793b2205a77ac53d08f13bce38c870e9de3172c2584ee186b2206c1ee83df102e1fac4da89bf187e25942cd859d08161be42938ee310e206dc77088789ddf0b5c3ee4ee190861cf47704eed87be0f745944eeb85ce24fc4ec881b119a23fc47e89a7119e25746cd8ee30b393ba61768bc29dcf04145904ec98d821b1436186bf13b627646c08c431246166c2f585e7020a3abc7644ee5910e0282771c16507ba205c293886710da220c4528ee50bd61a9c07f8ee29dcb0b9c304860510c20eac1868d95008a0d5c03a4ee38702061c1ab8d949dc3012c2f84edf87ba205c2938b7f08c13b7649185eb1d9e179a76dc6bf0d8229943dd8a669db32b24557865115793b5e4b2859b1d8e1a9276ac431000e241a763c40b0a3215fc2be8069090613cc763457b8af60c32769c2e7127d3b4647d8989190a1d0a753cea7020d3b3e2cd859d1d96057c49f81071d9b0ba4421889a9d971afc3628eba9d93147c75d84cb085213c43704ec788622404484883b0d961182762c3dd1b2d3b0e44488709d832f0c7344bf782b203fc082818717ee028275cc6c50d861afc2be857f085601a475c4ebf830e3af642488a49d77147c75cc4611d6f001c4874eb585ce2eac5fa893f0616365436186c500e201a41d5883b10c23ace30a8eb1885a15f2757c843123d3ab6516865114553aae54e8a9b0ca22a62752c6c31d493aa630186a50d4e256c43388a5030e04ac09885eb0afe24bc4a34ea791322c1a752c6c516113a8e48e84ca97f31a9c5fc861516513a86504835914493a7e74f835306b2288274fca03069e281274ece9d1d3e2aec3328aac9d3f195432d8aaa9d3b2b4c55c8651158d3a6e176832c9d331a3c74bc69100813a56298853b09713a4e1388dd29d23153c2a48b289d1f02642d04e8d9d1a28141ae89e69d1b0d541a989e29d17293c3b38a4a9d130d7400982309d0f110c3794e8585920b340d94e83841a1c5a740c03f0a6e1d6c4a782729cff14c42b04e7d8a7611fa662c6c7198939ee73b8a569cf30f6c51f4e779cd228fa737ce6f15d61d9c56e4e759cd233bc5274e7395d62b94738c7990e8139be5758e6b15b939b667d87670db539ae36086da9cd30f6c40d4e678aa2004c2464e658a7e1f4434bc03b0d351a4e34b803d0d25398e0bd80ba9cbb238c1984b53887a12ca4ebc17b017d272e5a98acc938b1d843b88ad693872b243038abc936727cc04c8a46928b25143ff8801075e28bc3038a2c92df00244b749b19a761ffc3b88a30935f1c4438b849d0e6926561d78771132a26b660b880093531afc49f49a38ea6253c3ca4949835e25224cac1c516e125c66218c8e92df01fc4b6c31d06360a7c0f14945928a1ffa4b5c5c912d31c7c3fc49678b92256639287f8929f1d4c14b875a92930a4c0f0494594c2181c52f48f983862daa15ec2bd1cb900a647c8028800f23e400348cb91f2232a446c8f91119217e47c885e8073256401c484792b2211a433c99510cd21264ca8848908b26544224879936621e2421c9b31085))) (q (q (ReplayFast.packedGroup 6 0x20442b2860114e63b2477550198caa1e5c3d387a90f4229ec80c896b14de1544355854b03062ca27a2c52f0abd3c3e7a28f0f1cf13d1643a881a9e1f0d5c2bc83df07ba29d432a88170f2e1e9c3d08fdf14f6240c80c896b14de004c80d855111aa235c428891712ca1234787844f038a3d1280dc0130f4229ec3cb865506ae32a45d988631d22152c4b089151e761234214844f1eae1c3a80cc7f30e22405e10790158ad215ac0075013808e0e52808cf3314f1403e3ae8f4c9f930b9c1d58fc8a01b15b455b500b962e29fa804c6f3200f25243ac500592921bb2801c6191f4d36e64ed8c4313b2166c76b893f1e4a102c451890b1b7211823d8c7b114fd3b7e3048ede9b73277c4b289db188600d46dc4ebd8d4e1a940ac81870a9e3af23d8cb170f6104d62a88d07026a1aaa3d8c7b114ed40062a687630fb13ffe129838e814b004c63a80cd00c2029276fc0ff0bd51ec63d88a7e9297252c76f4ffd841e003a7b7c4cb0be13b7e40d83df07ba205c3d38867114a061c7ef891d10fe33bc73482e71ede3b7c01383ab03820c3403a8003020a3f3426589391ff7248c2f8494b85ce04a430483ad01fe2c442f587551296094c47683929edf0f7c1ee8867114a3f7c7b7886312c2257c3028c43124617ac2ce81051d893fe60f48c589fef004c24547b18f62282279bce911e6d3fd635584f50d4d3fce10887169f37107479d4ee38122032a770c093107e24fc205859a8f630d647cd881b0f6215e417385671ef229d43f589b7136a26fc49f8bf5124630fc4b28ee10b3616740e28ee29fdf082c19f4fc3828201540444fb78ace2b0a790c013091a3c842474b1b83e61fa458d8e9a9f373e4c3d84e2985ce38a27c9c5670aca3a727bcc56514e51ec63d88a769d531c6c602486f85ce0c241c8838f00d2058c43747b39fbe3f0c27a8862800b0f741ed83df17563f7c762842310e2219c4318005121a255c338859f127e15f4365842708c11ec63d9887514123de4538881b07023fbc56186190c2a1ec25fcc91d1d5225844af892f1356248c2be85e7080e13b426548758caa29d23d9cf9b0f6628245fc887514e13dee3bf881090eb186430a8a7f0f6301bc1ab881b07ba0f7c40b82e719223edc4db8bab17ea0c2c0e281b71f2621a461387b110e92fe65fc8a709c530eb47144f6f830e3a443554bf98c322fe453f4edf902e1e8440d83df119e235c61f89a712ca166c355840b0aa23b7a5fcc81b07ba0f7c7db8bf88f67196c7bd865b0f663dba7e1c8151fbe1f6427e88629edf196c7b78fc29fe32c1c7ccc8bd04c53dbe32d8f990cbe17847db8f251fbe3dba7f3c26307293e6e7f38f9b141229c47f7c81b07ba0f7c53f8c911f2626fc4b28f629f373e6c5044fe98efe1bca7cdc65b0f671ecc7e14ca985ce0eb465447b39fd217843d98f9a9fdb22f444c82e7038a06dc1318f87072a24ac08489a700061b423d9c06f06ae0b9c64889b717ea1ecc1854feb925e325a7f4c6610cbe0f747c98f9a9f2f0b9c5d58bf51f4a2ecc18581b71f2d3e4e037835705ce32447db89b717562fd418581b71f253f9e5048fe31ef329c47bc8a7e9fcb0e4c12987549ef3206c1ee83df1f6e3f945fccf17137e25945fc4f6f86b23dbc7bc4fe586b21fac5a68f469f6f0d647db4fe38cb63eba7f0c3b110020a041c74fdf87be0f745834fdd8ef623e277dc2ed1df53a964e689c711f617ac2f381050712148c75289aa9fb7030c35344bf897e179a70fc6171c3d254647489509fb31e845504fd782be012c0844fd582ca056c0664b8d82c23ee24a8c047072624fc1598fc4911f0b9c1d78d3b100213f45c68623025e04e41c8830911a623aa035c2e7075e34ec40084fd1166188c09a813900d6223c06746238c4621244a848b383822ecc14388b304613f4e09c8b7796ee0c227e8cfbb0212057c2ce4b8d85ce2e327e7cb0310013f36022859c9f83219c7e08883000201d27e5c7ab15c13f260e0830c9f8f228c58381870a8b15143554fc58e76098a7e1c56d15313f064338b0711063d0c03a804713561cfc1c94fbf9b2a2ecc7dec1b716413eee025859c9f730b9c5d983091092011c44e81089f6f2ddc7884db9830e36e27dac2e7139a271c46989ab11ce0e441c781ab0e7e098c01181c102123ece034830c9f530b9c1d78fb117d6276c4ec88d317b223a47a38bb31a760e4430f8fa9112e21827d8c2e7075e219c436889d1f6234ec400861f0c4221845c6cbb305022e344674fb185ce27344e388d311ce3ea41c84faf8ada29ca7d6c73f04c53eae038830c9f530b9c7a3830900d204227d3c0710afd3e96034857e9f4726144614be78cda2f9a7d0c5270b353e7e3368c45184d3e7613183929f37196c7ccc56d15693e5e2118f638cbe3d8a211c86d08462c1a7cac79b14693e4e4368b071e4a2fec036806308472184211883e9f231b14361883e9f1f1b140fe4f8d8cb616727c5c57f09f216027b8c5290cde269c36286c31ee13e263cd8acc9f0f3c9464b46a391ae224c42988d5122e01bc009842b167e31d4351848e9f0b3bcc23a8b669dfb07cc77e88189f0706c41394ec587be3b1275acc071d6a27627b7c7eb136e2fd45d98f47137e25944da8b9d036e1ecc7b783df07ba20545fc4f8180e201a44308865107621747bfc1ed002e08b27bec9330afd) (ReplayFast.packedGroup 6 0x21761ee83db07be120417388170f2e2a0453f8ea119de1e843d387e914fa29ec7ef8871136e26f4808885d115e25d45fa885114f23c440e28f35075a3bb48148773002e1b747c7822ca05307143b9830b0dba01847c84d618f520b5c6b0461ba0461874430861b0eee1ffa30ec61d204f0ecc4015025920a2192811c3b120431de4400501f988624bc2ce80c30afd344e60687711a262daa80ec92f188625942bf8fdb0b39406e68f87fe9ac3358440c501983e63a6a0f6c6cb03da1bfa808c77f0e3640143aa500f882614042234223844628927f6c45909113f1e27584889f8b153c27d87d89f6b1b34421422384462a0a7d9c4510b353ebe156822e8447088c53b4f9983563f127cbc61f0c4222247764f87838a3ecc7c84f818baa2562232c86911820ebc17384649ecb0ebc46788d9173a274c40b8d3b10021e9c30f86210ef23bb279bcb070f363e62589cb130e1d3c3e4e38b9d10323bfe17389c711ce0e3c15a803910ce230444e8fb49d931bb4379872508893ad660b8d3a9bc73ebc53a4c8986ae32225c6c4070af911965b88b8d08c9088e1118db98ff620d25fcc56714e926a653d8deb14f925a600080471f92098a475c2250fb9222616c87790fb51ec669d8d1f0d491aa63d482630af721a446044eb987e2442095c02305ce04c4095830d08cb0e4c0db8262870326ac4e6422384462822147c0f301ea051c0ca42238f621aa41118a80844f1c7c602422384460b9c5388a750caa180c11389db13b2277c49789ab1246259464b8edf0bce17ac68384bd020a040c537828f09d629f453c877f0e4a40143ac42278c061954173881b102e33bc1ef83dd07021e9c5fc8b06844711944448a711fc627ac4ef896513ba357c4ed8d011886245446988b51b022764173822311d60d241a58a3f12d226a453785511a0e1f743ec8601044e08943ae8811091e0ea42bd49a9869226a24b4c9eb0f4e1ea43d08a7b1226008453785511a0e1aac30c81811a8205642ce8a730162170407a49138baa25a2475c9df12ca27746af89d911d2276c62188df11a60b9c5d98f4711d6244c53785511a0e1aac3ee87d90c023c9416b875d1f8e20440ab83a90721244e4ed88d31e8e2ecc4ee8d5f1a02237c45a8d8105ce12044898a3f1dfe0cb453d81e916e629cc75a8db891d727ac3d387a911d6378c0108a6f0aa21aac0c081590b3a0cbc5398a3f1a3b02c42e08d1c9bc71e8453d85d50e3e2f243fc81e906d222ce74d8a3e844727ac17383df07ba39e41b48ec91166088c2a88a6f135317544d487f8844727ac1118a6f1a0e1f7430c82d91bc5088e2ea87f90e4a1c7c3ee8a7914f6088c60648b38f4e1e84433884b114a243c2b68a730b3622cc49f8eeb88161182764ce7907ba0f7c1738bb31e8e23ac3d3891314de341c6f1cf251f8d244e4f58369090217543fc87250e3e29e453d81c50d7e3ce4609830b0dbe100c7c048eb960e219c79288a51e6d22267f182e71cd2206c40b8cef07be0f746f187a70f4229c4537886d10e215b4450888914e622cc4b0892f188626ac2ce859b0142102c0008f6510f122ce2a886ab026a061a232c2e706ae11944ed89dd125e234c6af8bb3195229c4037830b036a07142c08f8714f2107445986610cbe2c1c3d482d711d629bc2a887dc91d71c9480786f4916701bc1ab88d3125e0c2c2c0841d038a29e40da83090752325c30086f11ef63c8c77c8a7c88cb0d5c2f08ec91166206c603881917d619843d4879b0f4211944698915176632a45388a6f10da21847488eea88cb23ac5388a6f10962c1c0098551121e244c46a89171e76123420f8464922701bc1ab82e71e8e2ecc7f6830a91670f7c1ee8a7114de1544459865f102a3f7c787855100de0d5c4b0899f0fba0b6479286ad030a3e5c43189131dd522ce2a8801306ae205c3d38fdf11663c3e469891512963bae2138f3a916715444b0899f1a0e3c9416c88b30fbd3b266f18c071f5d378e73c8fe3102e1e5c3d08a7b0e3e1c44387820f08d636c62ba800e8d53159c3548a8096f723ec4ae494b86ae32a45d988628d531ec4764894b0af2276c46989df12ca27746af88df05ce0dec53a89eb0caa17346d88e79147e0d2c197832d1dfe2ecc0f48a7b16f6008453785510d52071410f8f2317921f72354c09105ce0c2c6ca805f008a0eb407780750302220c354860510912dee32a89db18861c7c2b28b7b14e536c62e686551a02234c1b487f91e1e40440108a6f0aa21f743ec8de30eba017c6d88eeb061936c61b481c5043e3c8c3828459089e29cc0588db0a02317341b487f912d61c9453d8a790d7e26aa787c5cd06d21fe43d08f5714f607144b5802114de15446f1805f01060c347ad8eeb875220443008d069bc7378c07b494b9d9215e453a8655102e33bc3cb8a7d0aca252c5394ec98f620b9c06083571e1e276c4ef88d311be25946548bb314ea007476487a70f521e8480c8a7b1cf228fc1b9832f12d60254537901b160d3b2653a865506ae276c4698bb31952277c4b289dd1abe24547648a6f00261544355854b091a1f742b2818310c60b5c5398455160d3b264ec82e70b923b244d4c71f0e4a26a453d4ec993ba357c4ed8d811dd61d7476449a9935229e2775c7d90a8612ec20e844120213b2653a865506ae276c4698579183229e40e28d950752)) (q (ReplayFast.packedGroup 6 0x34ec40090230eee1dc43b0852b0c2640b443488610f4e230440b84c313b6276468088e903da098c1c987d7820a20ec36489aa8a570ebc40087710ec21ddc8118d3b097e0f741ef852b0c4240bc7b2884910d2227446087a7102e27746af89d911d2276c68082e7098607b41318393021201a41868221044a1c1428c87dc8a570b9c34f8623027204bc26187a1102e276c4ec88d31a0223a418681ed072614ac7f844c38692130a295c22504420d243d3881713b627746808d5f0fba146438284c39e461fe225fc3dd07be0ebc17384c3139a271c46988e711f62e745b883091766205c67781b70f4e2c1c45e8263072604b402388631e8612fc41f44c3875e20043b087771a76408c1ed83dd05ce1f54776884910ca21a43d38883115e230440b89db13b2277445a88d3188623a45b8830908ca06dc4a8860d108601d426189ab08161b2429581fd0fae08bc062859f1ef229c246ac3af1a76200481187610faa1ddc1ee902f1eca1e9c2328f29102d1f561ee83df05ce38a409788d5119e21444738b9d0726205c3d387d51fe206dc0d282288d5300143548fe490f33c3c1d782e71a76200481186210c3e1dc43b0884910ca218c44e8b071952276c4ec8c43135623a41c7839104b604247eb80030b3e116443c50378cd619a41d782e71a76408c2f286110c260e4443188ed160e27846544f31875e0b9c7d48fb91e6232a27d8c3af05ce239c5ce839119522fac0b18fb091d73bb44758304a06b3e9c776489991320b9c01284f30b0601a47a1810903560e4a819c7710fb11aa63548a7e9f3b15343ec46a9875e0b9c1ac87e9136e26d45ec8bf511d22e7469d880120460c1c6548e290eee1d840db8f9d071e1aa440c4f9d9c520b9c1d7886108ca22ec2f28f9c9fcb3f940024fc99d8a276c4ec8c4317b2166c22a90309d8b3d941ed881719de1e843d38fc9206201a44e68ec512753f963d98fe514fe1fa44da8b9d1036205c3d38bb3075e1fa44db8bd91a76200471487771dd940c669d9023205d3f267ef83af05ce3f2418681b7038a40bc69d89cd125e26ac2c184070da140be310861f1dd940b630886131dd940a64e388fb0bcd404647689d29fcb0ebc17388cf11b2239c5ce89d31382206c40b8cef1a76200481187e90f2e1e9c573875d0eee3bb40978fe49fcf041407f8074897f184425f4fab90a623327bbc6c9127d35865838fdf1ac121de7bb8b068ce321dc3384f779f22269a002c00504463dc64178a809ec3105c29a84789aab07146aa4bb197621602002c00514113d7e65a8f3b984633ba770c37f103132a61ee8c758f5220625eec78917b9235e48c88d69603109c244494b9f2224fa437c859002d21762a9802912510eb62f885e7020a03fc3058b20860b0b9c1d68faa814b10b43b98f32800b088c18288330f66029442e8a7f0d3e1fa44db89bd136a2eac5fa88e91abe261461f8b9d176600145f5881914de1e6c3d48a7d10de29cc2b28a711e8e252c33589578ada29d24a5c867160e255c3388863084e182c2be486f85ce19bc3328b0714ea18ac2b38a711e8e21bc43183a9084e3dec2c08a7900d23dc2002c64f07aa205473c89eb000a29cc2dd80b10b6615c42b7844f068e003c0f4820f1fcd21763d98a7f0d3e1fa44db89bd136a26fc5fa8d5f122e2e744498bb3195221745f588190f5229bc4598a730aca31d4538485d94de004c4a5885c814b1ecc34f837b14fe1fa405289b513d630fc5ce881b102e33bc73d83d50f2e1e8453e8a7b1602113c2cd8a73016211d46e58d838ae2003a580c7170e1e084410787350efe1d544a482730de600bc14a8b011ef618dc22240a58fd226dc4de89b5137e29bc4288c3f173a224c40d8e69102e0f7c1ee87a71fbe219c44588a50149330e26b855c98eb01bc63a815d10ce22940c4494b92b6149424648b39952004c5d9866f0cda217440c87a910ce2c1c452894b031215346c180cc90bb2054776854d0fb213ec79d40a597ea0d6417380131952062406680a51dc206dc49f81a904590c16111885d10661ecc18288d913823d7a3d9c35914fd0c163d98cc30c9e0c147b087970f423d7c4da88db13d629ec53985d108e21c5c2d981e9016222ca182c7b319860c147b0cf6110310c16332866d0cde1ecc66184810f361ea453a85671ebe26dc4de89b5175623a44288a7f14e221c47bb83049987193c1ea88151cf229fc4f583590fd217444db89bd17ea26147888cc314e602c41a385b303d2113c2388fe78e0a29ea661c7e9136a30fc4de8d5f136e001634f8665000a3e2c53a47b386ae1ecc7af835705ce26dc4da897517ea2e745f588190f2e1e6c3d087a9198619ac7f38a79160e40a44a54fe794fa404453d4cc386ae0b9c6618a750ace29c4037830b038a29e2661c2e7198618ac2b38fe719120ea47bd8a7c9fcf2a8c8088aa099872b048088abe8f670d5c173881514fe1fa44db89bd136a2eac5fa8d5f173a3c446548fe714e615945388c890752330c3d98cfe998719a44ad8a750fb218ac6614fe7995219b433287b314ea325c7c5c56714e10c1658388bd11323c441ac82e71e8e21bc4d388631f160b9c1828069045a04240d48fe6800b19943368bf517560b9c7a387b31f4a0012815cc97154d217642e881b13b62fc478b8a7e90bb21744ed8bf11f1f29fc79acea10fd1) (ReplayFast.packedGroup 6 0x35525c6c7e1060d2c9e1b18b75067e014c1f580ba963f0fb41cf49e189da10ba4b4c7830f020c6418e8951829a00c2492c6c505d226aa46bc1bf163d23561da877b1001233e36282e9127d15363b886bf0f42235c40c881702d2233c2a686fd187a35f44c08d0109f225d45ec899f16d620043ec813b051221844ad886c8a9b1e8446b8819119e205c35f87710a9a267c4ce8d8117b22dac36d87ff100213e409d828911a923ae1b1833e8a9b1e8446b88170a4a153440c88cf02d21afc3b887d910da212c492890f11d61b6c5a189cf0ffe13d4350855291d7149420184f308be196c2a948d78f421afc3b889db13b227746c08d0117b2357c5b586db181a344c3ff88010fb60a2427c82ab027621022a6c7a10d7e1dc42a6881713b627746c08d5f1ca21b6a2a6c54d0f421afc3b8899f133a266c6c08bd9173a2dac36d87ff1002206414484290276233c46ac863111d15363d086bf0ee21f643ed854d09061b6c4b98b43173a273c40c87ff1002233c447813b050a218a467c7a10ee20adc1568c0d12fe1f6a459c3af0c1a3df244fc68f11331f14413489182e602e2447c52510f305a458347d7865e0adc19847d588a2167a368c20906ce0932354c06105d60c22295c729003612da261c6c7164d12fe37286e70a2511963348c26884719945574305800a2822112c719200906ae0378c91169a0c2209ec19f04fa098a095c7a708aa3542035cd43100101960d181ca800b0014111869f0d52019409581ab0ba617142dc85cf05ce0ebc035835713de27c44f6813d0cde199443c406b85ce0ebc035813d044a27344e388d311ce2e746448391103227c40b186651dfd08961d782e71a7612fc306861f0c42233c64489f10cde3cc20d5c22506920c141d782e7035607143b88801139a271c6c088d311ce2e7436e839119522fac0b18f87160d06ae1128349060a0ebc1738423139a271c49788e7173a0e3c1c88ca910322fac0b1879b0f423bfc58385e5135606ac5c686d0884708941a48305075e0b9c34f8d3b1002408c81b861f0c421d84424802910c6218444e89291bc619bc3368b070f520b5c65489db13b2277468089ab11d2357c1c7839109860ac40848003113e1f7438284590aa50c161d782e70d3e108c4ec8ca910322fac18281c50ee220044e689c71b02234c47386dd061a0e3c1c881ab0d86058c0238b0888470ebc1738bd911d234ec4009023206e0e443bb812f0c450c167ab87f8844b08941d782e7060a108c11284bf119e119225fcd3b0c1a3ec2232c2251a7618844ca861f075e20043ae860d05ce2dc40da84651e61121e621859e88cb058c1c888ed13c2206453c8f570dd90c1601a80370cd23ea2112c3af05ce1a7c1128305084727344e388d311ce2e745b88bb3071e0e446548819036e058c79b4305a06e223a112c66917d63134447413d8cda149428d8c7913e2004c64488d7091901ae4f78a99150a1994009806b139a273c4e3889111a624546af8b9d116504ae0328487075e14ac4e688d3138e2e7447389cf1abe274421183dd044a1ddc3bc8761060a11943348fdf1dda22f4038812b01fe04f2232c4230a5627344e78d5f138e239c5ce82250ef21ddc46988151bc619b423288ea860b205430684bf1f2d08961d788d3125e20543ec895b1fbe3e5c3ea8dd91112089418288628fab13cc2be446587be0f7443882e7075e20547cb8fdf125e26ac3ea84f308ca160c7a586cf00d2210a3eacf97111240d2232c0271131108e40a83dd075e0b9c29589cd139e271c4698d5f11ce2e747a38b7106122ecc0db80690faa108c3ec87770ec23bb43348464884724bc1ee83df12b6108a3eac2e7075e234c184806917663d1c306861f08ca3d2c7df452b9a7640c430684bf8cda378a243c06514e2159c53a822b8cca3de2032c3af05ce01942e985c50b72173c115881b13b627644698c4317b223a469d880120460e3c1c887770ec204bc424889d090e0d5c4f789f10c1a3f42243c2e7075e04bc43488c110ca2dc418481b7008e098c0198fb91086183454c8fb3150908ae115835713de27c47e489ec84570b9c1d7822b139a271c4698b9d14e2322476289f084570ebc40087610eee408c69d89950faa08ac69d860d11a910ce44a8940845727bc54288651dda004c48287a70a8e205c5d4843280cb0ebc173869f00ca206c4ed89d913ba24bc4698d0117b223a46af8d3b1002408c1c783910eee1dc43b0812f109221a44318861045622744608927090e183425f84c304c600cc3d482b1135604240018069113e1c146b0855309061602261c1ab135512fe01a803712d20422243c12f10c23404173869f0986188c3d081ed0fad08ae46982e7075e0c245b881b7025e22d434f884910d2218c44188c1124e098c01980370f520b5c1588fb90c1a3f9c3ee822f0026154a032c52b00ca271c5ce88170f4e0b9c1d789cd11a636041ee83df160e08ac0e287711f0e1b72115c52b138e2e7440b87a1098612fa032c9c7173a205c3d387a119de12fc1ab83dd07b60f7c1d784c30ee227346c081c50dba1b0c79988d305ce0c344e388fb11ce273c6af8b0700ca21fc48e8ea51fce13e47b740659b02071436e86c30d8a3ccc46982e7061a22d4583887112063e44457806503fa3f0401382d9085e1f7c243822a8a5712fc1ee83af05ce)))) (q (q (ReplayFast.packedGroup 6 0x2de4259519384e21d528c8c085063d463e5d5857ca31b080419f518b8012023a8c4c72b0975461e20c847e9197232c16d5185801206b46d5518385ca0cc28c0c42b0c2e25da8bfc6c5033a1b728bec00d08f145ee49f8938a27f1b0489f51798f6e206415b9168a2ef071c1428306a2eb350c4015173836a33928b8c9b70d7e25d436d516f9a0620728b6cd29103145ae3fa83409c37386c3ff51698d7e1bfa8b3c1e7036545961b480baa2c71d9c3608cc10dba0ea40da8318a2c306b40f1515f8eea21820f2c251049e06b40f2515d882e11ea8adc81b02ca16728acc6211005455e30f84270af945561b487f8a2a71bac37982410e6545461ff81b1074d39163d48e44a29f1de440082850fb53e862948fa097cf30fc5ce8be6a29b075c18f514b93b627644978bd9222e15f2630c41d18c1452660a9082a25b44b44db51478ae2022c18f51458a3614a43ec514384e61d6a57ec71d15f9450618886f1082a2d9a89fc75f19c944f618e80531b5544ee1a38239068144e63af8c3c969f1f9c5a786dea26f37847305135823e0e92899c7670db944c630887fe92ef1dc44bb512f8c2e361e3b08d86a25b2f64895c60d0ffd44a630b8d3ca24f36b430b899d17b234f25dbc55108561f645db86daa24b10ac4bb512392ca341a890c2ed1f452f0e5e190a485ef211417b4b138f2e2c4a88fc4790e1d447620e86eaa23707a438a511981ee03d402980bea22f107463087fe90af215c4da51158972394425d5113807222c40fd511187820e7a887c75f0e81443651e8a6d1af2299a885c343212a0d02884c00b0115441e1388758a1ff0c7418c814d21fd441618c9103877a0efc0185101863a0c6437686f1029a143c87fc2a3006131d6137839f059e1d52156c2ad18e943f63908ba6a1f71ffc40187770766218287cc36d06de007287bc75f192943d62ba90f38ae6003a878c51102a200c2877c13f024543b649185e70bd6206c2918161008e04b415d886710e22c1c44e88431f22041c179893e9d4f17c42f38161025e3a9a875c2070e2123ce1d783b507ca23cc4304ffd8e221c3c2358ffca1d31fa45a78cb498bf0f6c587832d0f2e317a873c05b1cc5431e2a78615218d439619f834302f202ea77fc4bb1dfe12da871c057011943863cc8a34a0334064196832f03e602644fc50199562406452e50df863a015c6d550dd8806166a7c3cf870afd436e28784469adb1e646b650d98cca205a86bc6c121ab41043f350d38a021382868c29b05bd433e0a18120a19b0a4c13950cb828a048a5e3c34f05ca2f1a43cc51b10f1432618d831f06da078a863c65b0d49235e216842511ad418615b90609eeb167c292859c82bb07c47ba86fe8193025c2ce815d019143160e181b91641430e04c80c8a17301bc85c50c1816e0d0275aceb516e140be3df902ea17f05cc05d50bd82e6048a85dc66519dd42e62158bb5176142de22c90b58ca2166a859c091068d42c604b86670b3942be05b8346a15b19b46135075842a0b3483a4bb1838a2ec43f08b6ca1571eac40c50a98a8612d2853c6650b3930ae0488c2aa14b199440d50a38ca21672850c5cf096d1b4639086d0a13f1b2484ec6cb1085426e3e0868b104d42660ad815d1035425e16082dea12b0b2c10a50938fe60cfa848c35f0639423e175893ea11b069c0ce8306a1170bc449f5089883e2c82843c3c1063d42163068802a10718342bf50818fea03b283fc3ef073d41f6034886aa0f709bc1d350799156072a83bc5250df941d61628754a0e709bc3ad5071859e0ffa837c26f07de0e9a836c275074941ae04f832e9f7b07047de5069830203ba833c79b1031419639087f8a0c710944215061907e223a82fc65119e5151632c8544926f325c33289368d4701bc3514cd3838a334a82dd05b12c1417630b857c976307145d8505b925e15fa82cc79b16bd415e1098716a0ab14d438b505387c60cbc0b3881aa0a3011c0835021876a4082827c7eb19eb33d42cf48f18caa206c2f583d501f20e821ddc3bb109223c24a5c94b160d413630f87fe97a32f44184504b880a1322824c09f0b39411e3ae88088773212447883b8a08b01bc4594b87930a2e1a821c7e92083269c4da4bdf83e60d4c5ef87e8a07f1e643638bcc85bb0b0c16e503d89e613d42be503b827604dc2bf465f8f4e197c40b5039884a2c2281bc797103904ae336812aa06b1944683503187c238b440c502f84de1d5236acbd90ffe2eac49f86d50af940b60e28ce2a03702440c080eca00b1b0c362883a8d470714351830a9fe3093412882bf05bd2ec62158bb1061510ce36186c51641032e21980ca9fcf1fc435e49ad935a0c227f2c9cd10013f4630f8b2099e301bc6788cf29f9303dc0798fc182da06525ffcbff1a0d3ee625b8f4509753ec60e289789f531c4438b871f08f13e5e80d8d069f0f3e940e381bf00e23dbe216842516412ce66798b39192d3d960e38cda9eaf1e0c3c080309e8f07cc36483311e8702744214f3786de3cc6042831a9e530ea418f4f0f8b3e35a43814eff883214bc23f4ec588b611745844ea5878e0f2401847e391ca1f8a6bec29f1af924ce03789330b013946208847e9afb050c1e94d6187420a541d34d518fb22e4c3f44d13856206941304c9187420e941638e3498f307743764bb792ea26725d4c6c1176e) (q (ReplayFast.packedGroup 6 0x3a5c108834725be16c474152fd8ae24bf441392e91b964bea97ec3f307ea4b2c97dc56f001d40461d7919f20220e4297cc603192d4bde1d78e20a5eb0fcc979c3f500814bc61028344a5df0d9497552ed87ea02cc1a352538f8a494a975c3f5015a0d12459c06f14ae22cc54052e9816e4aa296fd0af24464aa496f800ea15f0fd485752e788ee4b961f483eb00814b8e8a38714a5c31c7438a52df88ea1c5a96ec36517a94b6e29f817d16ad2cae1298b2aa5b31efc3de8040a5af22ac43252d5816e0fd4969cdcb25a315bc6c152cf89be48c2900d201073d4b361af8dd0a597083c02087c51ca94b260a48192a58f0d7c5ea52c5829e022a961c24f049a0a6416f52c18f82209a95fc35f23ad4aee016814725754af60a481512577157435e52b99b56022c95bc02b03c54ad65ec8dfca5670d740098b88a56314bc23c52af83ae0c72956c21125570fcc19f52a98f8a1f1c02052a78042175c07952a5804203d2951c1df21fe1bca950c02101e603b435c85d6a07b0fb44134b01a07a2c0267accf50fcd4a7e040831aa53b18342f7529b8c062fea94cc0830061352e46f89ab0d92352a94bc75b129e3e0a94ac36906ce007271cc3c31c714a4e39585c906ce1fe2948c35f21fd0d564f58355147d4a3e8728201001d4a360d9831925170a5413b528987e64872943c1d10de1213e3d5884f19894a163c087191de61c4491381b10eb54a0e0e783189deb1c4477a8714a503341c543527f83ae1bca93ec9db13b2262c4d583830e8549ee2c7831ea4f30074259527784da010293ac1d3078e0c7a939c1b104ee00fc74292718e2e1c4438d8478a4df083c10087329d0f49bc1e383c91d0d49be18f926b0b1a2f74408526d874a05d4091526b810e0c7a934c71b11a1499e37984430b1649964089263878a0f0c018526189822ca2743c03117ba3a1a92fcb610eaa2cc415185050f29345e18c8d17063d49763608cc10ece2d6292dc7c5104e14ec38b48998d06226292cc123006205d41e18265073d495e14683b8a4ab0e941cf90cb82ea432a58ec1f31639494e2378712a4a3052479851338d8244ca927c3a7249b050c091524b85420c7a924c68b248f1a3402051258ece4492922cdbf0f25490e0ee8c790de2143c87f524196de236c65f87e1066148fe52481f3159548f62b880b8a4772efc8525239853e42660a883d09ec71f9c4df8965136a2e744db8bd90cb6185c6688e310d4e33fc7b1881b21320aec6a051c98c2e363a71dc71f096a12c42ea801c92fb2c443aa48ef878a0f0c1cc80311666135c2ff48d986861c548e4871090ab0fbc1cf82c9104d149e0be8e3a82bb0d2c0f986bf038a1b7c4b9897d16de236c42a88d922d21c0c196833102ba08a4183830b0a4e0594142813710da23ba91bc2cd04253f1e7e3859ea46b18d431c8030a4671e848b7d16f181948c63ac8753059209ca917c2c704e548b64c289dd0f423342915c65b1aa548a66b485a0a44f14d420b84e0a44b003426d827490d71c8438840fd90c620fc03380fd10d52e063918b80a44702d41a3522183a23a1290fc00b017548763e38826a3cf05cc8f3521b828e064a90cc7611469485e2158488a42b1c6c3885213822e0e92908c2690ea9483e2a487d8a41b07cc0fb81c88af715ec689520b8036176a828c5ef0bce058c82852098d82410a820c2ed2081481e1ed82ed0669029e053800ea40b349c3ff5203809e041a900c2530e8547fe101824ca3fb084438851fb927e276440f51f9885630f622c8c3ca3ef288c1768a20a3eb194435251f394f629dc53c8a7123e31afc8f7c6170ee247b61c087fea3d705e41fb51e9805619328f3c059024147963ff91e38ee229e26adc42b1ab535d65148a331aea289a8f0c6bf0db543868708a329c3f387c54e860d1575477e0da81e905a609228eec65d1e31476e29684ff0abd47667d18d1aa3af081419f51d5832a065c0a3801b01e5474e1b383a7036208528e8c2cf0f992f465e88b40a39f12dc25c8507089547363ae87531389472e160824ea39305e45b251c78036093a8a3c2cd0081443e70f87fe98bf0bb462f430585f20c12002c21d00091a8e1ab86a283570d6c0d54f859026443a7b2c565228d33c61728cf09cdb1c647c24d918e6e39b23e5c34d1b211dae3b58f648f93050401846478f9200fc3e546438c8600b43234ecf9f763b3a479c3b711e50c1610e8304a24b1afc892400590260012459c2e71165443e17c8304a08b0b9c822502d86b240b2678c34d19e13e167548f849d971b048874ebb88123aea206c40d1d953a0629f8e8099af1b1c66b50f78d8243da8e2c7bb0e2d278620289e09f330a047cc4f83858a3e0a8aec53522b943360d790cc9123016444848d191a2010285fc059217d470e0f086f2a383225449a51bf86d23e025e0cbc10af946f61768f1aa3770ea402f831aa37300240eb8daa98a3196c22c848918a22442030c061061546de71287d89a5b15443cc8d2d1cc146d620d84e0a3670fb419f51b181620d841a14089801202225ebc01317ae342a8d7cdab227a002488551ad835a1bc280ec9cd203a27428d5c3af135946a6037834d06114676393919ca34f15ac04451a5810a468e1b5831ca34319442f3519f875e20028cec5cd23370dc43fc519983d22f228cbc1af03c546561e0881096f3) (ReplayFast.packedGroup 6 0x9ac5fe864f220e00241ea8d91232a023c0d981b503ce090433a80bf01e62a0c9a08a7f26d30d543f4534199f626dc4da8975173a1b7c9b4881c8ceb19d441b4d91a20e193c1ea8d9118d22a0a805c26b0c9e1c7c0d981b52682402c40d53498fce29fa9a0cadd15d64d245774fcba20e0f549a085ff023a0e740208bfd059e0fbc1f481b31d0606d47e5872b266e33ec9c686df270e25cc574937515c54e3650a8ad515ae292c9c5d0ab1a0635e29c3c54d14f54cde50f8af115ca2bac52a8e6f03e625cc5b784c2a64f3e3c9c584a5092a12ac253841d271a1b9c38d8729087e1c949c38d9d271e0104993817d271e01040bc85b3266e20da9c9c81b10321e8499c5337a71e01040b7817907aa4bd410c81b304ce00c441c88111d4a0ea40a68a2501de4cdc5d58bf527262a9465389fca7273694750830914f64e4c0378a43163a28329c9c9e3163a279a9c8ca6914b606ac4f4538f859e0b1c3aa538d9f1e4e2c24a800d083a112c1e79389005a4e1c0da80090082048416785ff0ea6193c9c68e8319f60f549c74fcb99f636445a78fca9b233644577538fa71e1b7c53c538f92e62e7440d8a829f973f2c56e538d8012048441285fea717003422484450dce14049c3d387271305f40ba85fea70f01045fe82c703654e0e0a08120a6bf1c9c1118a5914da29745328a6726be29829c0ca33145628bc51d922d21854dd65ce90aa998f2ae45728cc7152d3e3e2b38f8ea6e34dc456d4c3385ce30ca9b8ccb515d1486e4e2919f140e3ccc531497f9cc225fc6d650c3946628ac51a8e61144d3e3e861803f007a003420e93710dce4dd426784dd0a5a14dc7648445094e12ac38d872907fa3e3c35e882b07ee4e0490d938314fe4e163f389b717b2295c97bca7d25ee28929c1caed14d62ba451c8ae31d420b9c5c5521b86320c7c1b0921aa7030fdc94581490366064c19e833701e6017c5388c6d14fd3e3e41c88111d4a4a2c0d981e91f1d4dfe07980f5028e023a7c7cf8f137a261453d84c314f94df636386fea6f72d242c0537995461b1c5504bdf8d8e2f7a91fd23f14254dd6861803f007a4dd41fe53779546213c5505375a6e21b9c861803f007a0034004841d0d164dbc090802d005605040a1813f10223b24222831f094e1254252871b0e521af42a087970f8209dc0d981e9150244bc79a89bd130a29ec37f93738d8e29f29b8d0c3007e00f4006800908960f3c016812126de0ff29a6d34d153d4dbe34585fea6db276c40d536b95ae2abc56a8a8d08b2335a9b2ce9f0fd136465738ad915c22bb48558c231b213f2e67d936526d22d3c7e58ae6a6d32b5c3d58ad4a6cf1f9c57053659032276c6c08bf10dbe4d863f38ad8a187159c861528386da4a0a9aed36115294d561b6831882bb0b940ae534f83e645ba9a1d34f155d4ce6565865b1561430e9a190c3001a0f5420e93550e4a1b9c38c84452672140432786870cee441c9ae8811072e06cc0f48a7b26b21e8440e89db1a0233143828a9126c711645595359a6b22ae29aec64f0e4a1c649ae536195e22adc5748ad115c64d7e9168e60a6bb4d7454a8ab715d235b4571535d87aa4d149ac881b13b6310c2cd8a7b26b711645375359952e2bac6b68ae4a6af08640d95355a686430c00683d5083a112c1e78449005e141c88384950e3e1cac9a9864f0d0e19dc67d8db926aa465440881e7072e06cc0f48a8326ae2b5c4278ad4a6af48cc53d535595e22adc5748adb15a21d7c36d8c2319a933ee67d8ad70d8e2b52897cae7154a44bc5675353a20e191c2a053398ada1b9c861800d088a4ce428091070bfe191c1ce870903654d0e86193430cee20da9a8c7e123e54d0e861934310654d3e32d8ac8a69b185c564534b86320c7c1b5808aa68f16042be805f0c2e0c6c1a49346a6931b045a7534795922b348748acea65f2abc65a8ab2a18700fc00683ed0d164d0c861932f0e4a1b9c38c87270432159c0d98445073a14042ff5345955a2a648978ab2a6874d042679264a68317fc1cc8810a187159c861932ea67f0b94196533d9482293c5268dad1491430e373868b07da00fc41188390ada4ce42538495094a1c6c394843f0d7a150410c818109ba06cc1cb82650062051c0c8831f144a430c5288ae115ce286c99dc2e5207d430e75087e9137e224c5388a7313d628fc03790c2a6731b9c00684450a02141c2ff8541073a11f438581b2a66f23744db87e714a227f43e58ab4a66b1ffc999ca712663185c53b532da65a28da997c68b001a208c99785670896112428384950a814cbe2b383cea65b288451a8a3115e643a2995c56708961c949328832a6530f1401853278cf605bc35e44a389464c96283844489eb13d431153238a221d4a909d10324254c860bc8173074d4c7e16583fea63b05cc02c80bea6371d7c3608da0a6332b8c3068abea62f1164244891911994c5607b8e1500412e1e5c39168a6270f5c1ec8b06a6231d0c4c589808f5f07c43d786fea3b31b1c8ec530f8eba2b741e787530ebe2baa8ffc1cf23fd4c3617a89a6a6171c3c38b871d04254c263068d86a60f1eec60253058e3a31860e88b6691ef357c48b87d918c212221f3c169228a00e447b83e6a6071c743884ee781fe3b9a980c2cb04254bfe1e784b4a5fb0fd43428826a5bf02b41bc4e97a5fa16c634788251042))) (q (q (ReplayFast.packedGroup 6 0xf3ca1e8575089600b409085ff0c9e112425584a7271a204433a841d257e19e435986771b6a4cbc3978cfb18e251ee1af944ea65f15b4327857528f201048a390f51d0a5144188911928e54afe41b8c230ace0f3ca1e8575089600b409085ff0c9e112425584a710224e342b68675083a1a2c41081951b6a51e43978cfb257e4cbc0458313289e446295fca6915b22b9c924875f257e36841768a50a65f1cbc3f389b7136a25d461f932f0b3a0244077913b277a33eca208a3ea8f30104741800ea8ef0274762547394fe51cca3ac9b526d151ce5ce8c3f277a39dc55c8a5519e628029ded3bd147951c6029800e99670bb451f4c7198e232cca3883db14c63d7c533547194963d7c5274c239846159c2ba8c770896112422683cf005a00bc25387530eb248c4a35883928df19ec9a3546d8c2e2b2aa35c12124ee14fc2ff54698ea60b243ac546783fe06caa32caa71472329c4ff5463839a06ca9cdc03b0fa14dc63b8919ea6c337cc725868d104247143aa82c50081308e33a841d1b22159c2ba8c770896112422683cf271a00b401784a718461c8c67d921b268e193c33c9360a68f17fc35e816b0241486e6c8939a984715d42b685670e5e4d1c327921b0cf219ec33b804121ea3a0c1068c710f2e3a1440b81e713b651445f887e71845486e6c8921aa68f36442ff812102d61af490dd12f27e61f9c4db897517562f649b88801269a486c1d48e6b15464d1c51a53a98082081419f834706ca4ea2a30c1d90631517e2a68a4aa8bb29ec9f5ca790a9a2a029b0cc71286e205c4ed8d8117e21b6c9b0539ba25e4fac3f389b712ea4e6c36d934ca8b714e46ce5459875e0e4a58ec3db1639515e93b8754a8ab099c3ac411b82e6046c1a381b1001d4e0e9c1831ea8a7323c54a51f787264fec5404da59b4a47daa28c347067e0d84873544f867e003c1058040a89b0f6c521544b838a2812a24c45b0b352fce1a48bf2984729a456c8ae715da29443b38e69184639aaa23c211068d51161ed8a50a88729ac1ed8a52a8830bb449f4e8b9496293c7458e6aa87f071451c543d8c5e31da7b4c7e71ed20e4aa1dcad9153e4d3462a543994f2363c53e54378f421e6c56f54359a0e29baa19c6770a8150c62b3844aa7eb1d8453e506d87d241b29f9d3f327ea2a7c65a8aa2a7eb4fcc9fa8c55196a2b9a7a8cf51155d50be55b8a3914a61f2c4ff4e498d161f04724542da71e09a4a15c7550eb250a626e87d0a84f441c007542582f201029c5caef15ce286c570938b14a1508e3b08a4ea84309a42f98758a7974f2c55c541f85ce0e52a0eca691a7628daa0dc353163950665428d071539505e3168030a82b50549e187fe8ceb15cc33a54159a7634f451a5413863e0c641b0808aa8233154553540f829e054418f46758ace19d2a02ca5d013227a29f7cae9152a2adc7308ae28ceb4fbc37394050ce950363158836a817315452d54098366003aa03ca5b15523e1451454058a1a3b24a01c601083a29fca00cc5514e14ffe497858314e14ff61b0831ca7f70ebc51253f98d7e25da9f7c56727dd4dd66c887ff26ea27329fbc71719f54fae9fb8c6b1b224faa9fbcad912ee2bb29f7d3ef0ce94fd654f8c5515b14fce4bd8b4310a626f43f3857d15494fc61768da0a7df15cc63b53ed85da410a9f5c97517b21ffc9cd43979ef60f0c1e28397006214043ac53e9886e003a9f3d103063d4f9638f87d0a7c74f4c222802f24614f8668190aaa7bf2bac54b8ae5226e2ae29e3ca9114322b7c55993c713f54f76401861727b7388455153d995d62bc45548a9715ca449c56953d7a7ae36947c28a67147a299481f8a06a7af288c5108a3514064e7c519501185ce40429e4caa515ce4f24576510d94ca443450353d58ac615027cacf9514754f4e280841308892e5e5748ae315da1f9c5cb84c2a7a329a45778f85146d4f3e5658acd14924e8c50953cd94d62bc47c28a38a79729747c28a2aa7932a4c567912715c14f1e22c8ff6a78b2bbc5738a93156a2b8485584591a06335a9e1c76114cd4f063b08aeaa77f449c53b53bd94ba33cc4f453bb94fa29cc5378e6114f54ee65198a27145e28d48938a28a76f088c53653b5936a2e749d9ca7d215629ea9d8c03f07ed4ebe209800e9e3f2a3456b8f1f15914eb652a834f1475125624a93ab882211e29d4c05901754d264de9348a74f299c53190e914d14e961b5831aa0af1c8482b53a383e6130a9d0caf514fd39be5758e6f15722b9454b897316de39828c0cadd15522bac54b8af115a61b048c04cb398e2206c4ed8d8117e21f9c56c8cb315cd31c65778c7115ba32d457546758cea43d29c1c05527054e7e176903ea25f44bc576539d80b202ec9c180f6a7372b6c6598ae8a733271440053978446295a737ce6f15e11136252850708994e56016802f07a14e3624a841108914dd66c086db14f14c9e3708a788ceb159c33a4f8f8b5211e26c8c9c51b222b6a33acf8f001a4c9c33a86e720164d04020811d02fa17fc6ce84d704e211143aa871b0fa14d06165933784d606ca805c3ef1f970fc40204675a64e3e3c00683d5083a112c1e78449005a00bc88384a7095612547e5817d00822ff413583ef07d2402c33a872b266e46548b353378c9e33ec99b938d1036276c6c086db138a36463af8ae88ceb05f402083e907de) (ReplayFast.packedGroup 6 0x19369d3802f0aea19340da81e3035e1d6467d937515b625e4553548b94ee51b630b8a80a823107408d882d0e4a1b9c764856d0aea1934a0893bd126224bc48b89cd28163572a0ec73b1541504608d93a7905a2532999d3a7156d25369998a808e7751b4571464d805a4e54313c31f06320dbc045411b8236189c20e864d14fd062e1e3818a8c9b18bc4a6462782361cec31385670c99502ea4c88029abb2b8c55b8ad11aba2a52326c50d0c021b9c20e864d28162bb4552857d125e2734a07941ca8171804a0587e7282226dc5d58bd91a76503ca4d4627823629fc20e862712994dee9fa87fe929b1804a00418b8aea504a08dc18b106e1cec0c5811b26f62044a5a87fb0ace107422284e914fe295c2f0869f0ada2a0c3f389b5173a29f45398a6f14e233bc62a812b0cde32a443692bf129a189208dca7f29161cec0c5937b102252d433a856727a6046c3a9879715061f9ca5ec9b529772e74a5ccdcd14ad522e39d818b26f62044a5a948aa96f3d6440b54b58e5210fc75294b3950652c652b94af9f0a2892a56c0991df52c765338a19163a293a663ca6d15d62b9450f8a5505da07cc3638cc7118552ae78991aea9530cfc06a8346a94f17fc2ba8120a94b2ba4566905d154551163b087da9ceb39d46778a66a71729a4a22938aa94715d48fb4d2f9a5e2982a49ca671f0a28d202cc059001d331e4c28cc6a6c750dca4987e7137a26d44c28b9d161e299c52c936314c931c60bd8c70a7c7334453053dfa7be2bba638c1730bfd2c7617683531639046e72593d327c631c43ac8dcb023605ec2ff54a18cb62972a4fc35f0631522e2b3947ba7a611149f187530eb251a4016800928d600f43e853bd94e22a0482e8a76a6f7062c41953639cc22972244cadf15223c2c9b18488984b0e3c0b0810885c32b2c61a8a8a83171cec17088110dce19d420e85670ada15d40c58c25219e3b94327868b10421254a3c937b088a1ccc6da947b277a2b9c5498ae11ada2ad29dec7e7136e26d461f948118da524c02f91a3277a0bb4a45893f0d8e52765588cf313f1522e5598cf313f54dee1d484a709561ca421f8ea514fe3cd44da8c3f26f602fc5128da506ea4dfc53881ab13f627e44f3903f13c54dee8fb809124e7167453951f78082521c0074ee5904e516c2ff4c258e761b9c33a909b0efa1d4c2fc88268efb51f4020418b8e760b84415856d0ace15d440886e70da619d420e803b0d1a49cc00790d1104e1cdc6f987970316111439993d309d236d43ac85ff0362046c53f87e7137a26d46af8917187e29dc3be91a306d6017c1238c6d00223094542477d85f21fec5398fed0efa2a145508d4913dd1df662a877d132215443508cf313d91df663692bf10921df44418cf31f9a01ca0c5c56d0f2e1cdc01d856710221fec37386d30cea1074394843f1d4a1d443ac81b30bfa086453f832302aa47dc06080ad02fe062c539803104f229dc79a89b5187e26f46af8a7118da31543be8f250b3a3f3477251f79e6a26dc5d58379068202447a08a731e6a26d461f89bd1abe16745388c550efa1a844c8c7dd050e1f623bed2bf18aa185435080290fb226443be4f41a6f62a72170c73b0dce19d420e85e1291600ec0aa868d24e61cdc6f985670ada15d4413800f0f2e066c41c869f23ee129c2528729087e1af41708751031a05b40d9803103d2086413c82a506820ea41a48a8114fe29cc52b87e7137a26144db88e917b2272440184fd1e8229ec37f87050fc211741c9839104c60acc79f426387260e4415982629e8304bc311886118da225c7a051f78e761b9c33a84450e664f4c01693950eb217fc9a5825301f2046c53f87e7136e23a46d291f714ad1d463a882670bfe04440184caf95262b3c5708ab50aa211646578704a93728a482e8a2ea4e71a3401d803d0dce159c2b68575104e003c3e6871b0e1211140d9802f24e5522e2b3948aa9334fec52b54978fce52564de89852775524e5208a4d149e44dc5224fed9482292452285511fd952464109478a91f116465f425f87220e4c1eb83d904be2c22a46ca41191e29327f6ca411fda2932a45c73b0dce19d441c86790aea209ca3e948b0bfe14e4020548b824200b409f8445094e129435e5489a8ae43d2a43c20b068d521622c86c705da366aa41c09913e952065508a99191e2a12a3fcacd09862b2aa3ece8521e94fc60378c6ca74f2ab430b8a9898e34f4c611d46900811cee611943d0ace15d42258449089a0f3c01684a718e251bc39d8836a7234e44511473b98e2308c2b383cf0e761d642ba800f04a61d4ca1e844d089600b422484a728de066c274881107524e3433a841d0d1a4d842ff872f1b6a03e408d821d05f229fc3f389b712ea4fc47b487e105da290c52592bf274d4fc63f389b712ea298c5308a5b1db6502c30c93a7969e1b6c3ba9327a5ae072295fcc6d0272315239dcc23287a15d42b3844d079e112c0168449094e31c4a37800f106e00ec0178277007a12ac253881107520f3c33a841d0d1a17fc4138db501f205ac0b987cd0e12372c0d981b506220c5c07b93f10fce0d544db93a712ea4afc39d9326a7e329a456c8ae714a24cbe360875f27e14afe3f082ed169e292a39dc8e9127e0e4c39d8a7c98e3159c225802f005a0f3c2ba8c23287a31c43a9875928d648c2638cc230ace)) (q (ReplayFast.packedGroup 6 0xf4c1cf825326562bb45498ab515c22b9c3638e610ec24c42995c7e7136e26f44c5898527de29f453d86c70ec21d0a861c575001e15b42b38489172e4f4c08d841d220e4f243f389b7137a2eac48b94a51aba4d148618aa1226e2a12861c7e7136e2eac62a905d0e7644dc54544898ace2e5c22285070ada11f49e986e70aea046c244882b286232be39994270c8e50cc9b3800e891315d40078b970dce159c9e9811b220e15b4408864d0aea1114016808f0cea107439988371dca491c0ca83a7036617ec0f482390476209c07b8797195e1f9c4db89bd1756245c4c28f41218612249be8aa1194e27e25cbc11b087e49945cb88389ceb17fc9a9811d29912e5e2ba800f087e1ca4373864d023619d45cb932b02352e5e33c88271cea441c2ff8117006209941cf81b3075207a45cb8a7f1d421fa44db8bd91c4229f273ad45b0bfa399613883a69beb440c6fa93e68c9b159c3264c23938a272244cc1cf04064cda326c11b0cea19342868c7722061b9c1cf83a1063e047c732464d8cea046c32691951846129c224856d1cea1c6444c85d69ceb046c33a864d1846129c224856d0aea111401686e70da6465420e8e750bae176439387f70c4e52fc18e83a901ae43d445b94b5248e531c0d94e759846129c22486e70aea39d49bbc7f70ba636aa73ac6750236193461184a70892111401686e70946107473a5347863e03a418c4e758ada17748ca847d0aea1ccc9a591a300be509c007943129820ea433c85ff07364d1c0d981e926ed308e08d86750c9a15d48ca841d1cea112c224802d18461c7c0079107299a0ea467d8d9114f21b6c5a189cf27322a02a66c39f035e189a90dc61715453b9608e868d1dc9308e08d9195299a308c418512fa25e486c3f386c1136e2eaca5254ab83621c5a611cc230236465433a864d29555336611811b232a19d43268899913220caa65d02f00815326020820b266d50eea1d8ada9847308c08d91951071308e08d86750c9a50c473a84490956112c017802d271a11342ba841d0e5e308c0079107039e5306323943326cd50c608e867b0bfd4d9e99b81ff0081308e8ca86790bfe1af408e88270326308c9b381cf21e94d9e67d8d9106d61e5ca3e91a305be017c12381e928621b6c4b98b4316de26f48b49366a8632b646368a9e984739246114e75823619d43268575232a1b4c3738e750e321c9c3928ec9005a141c3139431298220d2a5ac56d26ba4d149ae93d9286e52d491f8cd1189a4f72a60d195083a15b4a5f90f5248e06cca6094c6a48f0e6c1358ee526de491aa63c21903623a141d385fb104d530645b836311d6024418e81e900be5302a62caa115be530e39d8d86a98353045718ab7152a530c56854c1a68a53045508a9d150a530e2a884591f8d53062c0892b12622dbc48b947f0c2e361c24454bf8aea509aa18c575232a509c2b6847d105a191ca1983a9286219eca5a81e9266e43d2a18c3a90aea17fc1cd9431296b29f45408e211e46273468084c29ceb046c33a864d232a39d4a558832892b15b437384950ef94cde99b80408efb1df4a3c54ab9072226633c88990bfe4874a1ec11d008150c60f494089ceb046c8ca8e7510654ebe3a994690fa139d608d86750c9a15d48ca8e750e661b9c222802d26960ea4283802f083a15b49d7942727921f9c4db89bd17562f6448b94a51c4235729d7c6750c9a15d439986e726960ea48ca841d0cf217fc35e811d0736064c413875906d6468ca3e805f01c20b7c12381e9268e4dde9bb8aed18da2a9a9bbce21139a34049afc4c314f54d1e5738c6d154539d6373843f22064f9c1cf83a11ccb1f24132800e8c9b14041e791030dce0e7c1d093e7023e1f2413293ae82374d7c9a3943d1022046c6da94308237159c9a3935f287a046c40883c91d4a14041e3882f0fe6193433a84490e561c7c732871f0e562a0c2b6937719f64c3c73a89db1a0226ac659910ca61f4f9453b4e65916e23ac04891e703d245842ff94ab063a193c732805f252e33ec98794371352276c6218d010dfe51fca3dcf8d15614c3e20e8add15524c3c41e546b98e202ea9f2c65b14e51a5e01f8696a68f159c9a353d784220cfa9bbd4690ea648c43ac857527ca00f4a355347a68e046c9af84490e564f5a9a3c64d106a046c9af84490e3e1cac253844d0c9a19d463b83cf089600bc016939505c64dd40f181af035a00243ac946f268e191c33b82d100814d7e2b3935f02361c9439387190dce193433a841d1d9231ec9e9802d005e51ec40887f3105e0f2c2b6831d00be4ddc54194b514c22994886922d14b952d6a1b8dcd13b629eca4dc9151a024f3c2448cd7198a340448a8fed1b1607cc22c8a0ea6ef22dc47591e703d217fc3279359286e4ddc40b89db125e16029afc56726bd50464ec93f997b24dea9ebc64d29654e9e9d38a7ca6bf046c39287190dce193433a8ec918f651ec9af53a7909e29ea9afc5070e4a4f4c63d86e7005a4e549ba87190c8e1c94393856d0aea4d7c23e943327ae1fc49a3946f274d4f5e9eb8cc6a74f513c8fb836921cd4dd62ba86268c9b046c9ba864d0e321c7c2b38448a6eb20a408d4fb18fe6442a6c5ca912746282a326c56702361074a08844b08920f3c39593a70c9a362c54f8aa727f22a826c5c97915b62b8c50e8a390d7e3ec24bccd8b2815) (ReplayFast.packedGroup 6 0x1f9c5758ae50f321b1c9e089b7137a2f644c58d5f130a34f47108e730e86222437f813b09de15ea464caeb15ca1e6436393c118d62f644c58d3d1c4240847398743027613bc43488c11192344c26189851a0226f44cf87e90fb60d6415482da989f313c40c53b5a76a046ca6353c58ada4f129dad3b5299253460e890f4a99f045ca1f53b5a99e4ed453f54cfa99225241cf8d7d9afa0e9aa66c8bd111d532608d86f2a76b0f549da54c78de653160eb90f4a98719d402054178c52505a783c4591e0e1f9aa60c3b51005136626c8040a3d300bc8f453b5a76a3cd2a5ac3a1074a0b1c13a54a5908622fa5ebc34b05ca07cc5eb549b83ae003aa2dcbe7165150fe14f83d2a877077c379540394fa4fbe3608a789e3f27344e78d811abe3b9478f5361a7f226da08dc11b0a1a159c9b0857308954f96a2e8a82a79339e454153c79d4a4d1a9b3ca0f15622acc52281f326f94d863738567023614349b09366a71b2ccc9c1c5f51ac14e0654e855115094d9e2b3940302354d862b98ec8a6bb440c3135353939a4cb668093baa65728340f98a42a6231afc61a52479c8e17dc6b052298cb62aca61bcc3708b248a208dc573023548fe1b4946aa4574f747108acc995f3644657521b8a7e1f3a897ca490c2e290a657cae9152a2a9c56d8caf15a1430e90d8acc9f6b36444ed8d8114f23b967728e6b14693b967358f3314313a2e86793829ceb0ea49cc4d5d8ebe32be360879b176d314660a905c985f33bc53e4bad99e627aa5acca3f130f0d4c504497b98462a02499caaf15ba4dac9168ac890a72b7c5758a9115662b34a1b922d1869213e1cd87588efb080419f8241036519d608e83a68c9b2b9c56b8a351432293c0e28bc6892b33bc3cd89d4889b14ec29f8716847b4cdc106804082bb09940d9411b8236159c2ba8495079e509c24a8567089600bc326823d08921cac0f384ab094e00b41e784890aea15b408d837b0cea10743be844d0ff61fcc4178db1109e31c41a0937f02b9213e047819501ee02ec1a0815d94f6214c53c884f146a28640ae8a4e909f29e4a1b8a7b19f6213c0f4923f03664f94129881713b224664c58b5e909f213c37f93e513022eac7a0485395ba287c51d815d14a911363be88350efa15d424a8567047a1224224800f089600bc326872b03ce00b49c683cf089a046c33a943107a62d623bec23d0ace1254225802f005a122408d864d0cea1074414882d19f6159c6c883d314f20e7c1d086db04a617ec4b9897b104e2624429879716be529224ac567047a15d408d872527a6509c11e85670dce3b24283802d0ada1224392847d27a61c9c2ba811b0c9a19d420e849510521fc43f9882f1b621df45488adf15662bac5668f0b18a11df69c0808f0efa047463885ff0682193c5418a7b19de526c4ed477d832a4c5405d8341150650dc53d86c72936276c40b864f26a64cdc0f484c3130e261448c8fed05ca230a24ac23d0ace1b9c7648507005e00b42b684890e4a11f49e987270236193433a841d1b621df4323856d0ace24cc9ec935d265650dca628c93092a2eb408e83a1074e0ea46174c93952248ac5664bad96b20ea42b3856d26ba53149ec9437092a2eb42fd83a7185f094c4fe4bad9cea526c4e68e2096b30e8470185fb26a64cda499d43128664cdc1e98e028efb159c2ba808f0e4a1c9c2b6841d105a3b943f887f3032a4c54499877d278e2eb4a5249fd8ec22d6471049339aba30bc9f7477d8e4a1b4c7918a6f277e29c224ad3790d8e530c57144898e321c7c224423d8236159c24483cf0aea509c24a84890e5e046c2b3938d079e11342ba864d0cea003c3be88370c8e50c4a19936700822da411e823705a11df620e864d0aea122424a811b0efa003c67d872f10220ea42b3844b005a023c22484a7079e19d441592471dca06541d385fb104e1e5c4fe81b3036a09048d98e43265a4e844998b4f178e292a4fec72f03d208e41008e43265a4e846498933954a27f452882e51265324e67d87e7137a261437f8ad521d22b7a5cbd43f14391df624a85670912112425584a7271a0f3c22685750c9a046c33a841d0e5e1df400794270c8e32bca18943300824d9c13581ff047a0b423bec567079e15d4a138567089600bc016841d1dca36c467d85670efa4d9c01f868b14fe36445cb8c9328752e5e35e819307a60b7c701824706920d943f4932d136e2a044ba893f05ca3a2a3becb6907a60e7a24ac5670912112c017938d079e1134224811b0c9a1c8c0f38b971022125441b94310aea003c861877c972f2e5c4194cafa25e50ea5cbc489092b19342b3844b005e112439181e7271a0f3c2ba811b0cea4d845cb800e891315d400784950911128e7da8870891315d4007811b0dce1224253856709464f4c2b685d7195e50c42b393d30236441c326856d08fa1114017802d262132be2b6847d286215d44158cae891315d40078489092b12542b3871b27a61b9c08d8675220e2e5c4195345994e27ea995d345156d2e5e7728b971c06496c99b44958aea003c08d88110ace1c6c222850727a61b9c2ba8675220e2e5c41b9431092a430e33b85ff073606cc385870928652e5e92383a7036617ec384882689131b9c2ba8b970912430c007856727a6046c88394310c9a1114283802f005a15b423e93118cea1ccc9b394330f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x20441d4954d136e26f44da8bab17ea26145ce8c13181a27ac1ad908d0d5229c46538425135241849d9554d8fd20d6c4f5554b946a1d7c67287e7036a26dc4de898b130a15cc2ba8b5f181a003c5aac25316a955264f58cff14e154e60d2872d106645cc5bc811b281a5524a9c8836aa93159c40883a924c627ac5128a5705ce06ac5385547a3b6157c2998752aa8b09a489a410b858a06c410d4051885a0b9435f8ef712ea2dac0e388d710920274028889d1f1a042c621816113b6207277bced31ded550e1298b5ea9eb37846094b7994fe2de441b4d118402091a5bcca7b1a222de4a79c75f14f9344653f88371a22069439685d129ea5034397801b22e620cc08d953924c629ec3d09543079606440a680f706920d94a7955438fce1e8414d829f137a26d44c28b9d181a07a41238365297153d6a7a8836aa771afc67254f5a81a20cc4088d118eba29ec5bcc1a50e5a1744397801b0fce1e844db89bd12ea357c4c287d90a861afc3d08d1116f152865888810a2e745cc53f540da81a20ca8b9d173106d51cea508a76a2e7159c419862b0ada0694396872f22e61f9c4da8b9d28e650dca7a83c129720d7c94754f5a86e33ec3f389b5173a20443ae8dc919ca06d4a4f94b92696002408f8c90a8e706942b6872f0e5a20cc8b987e7136e25d4315953b005a54143ae94f528e606d45b58a7aa8e70f24a4f94730c9e55062b9802d2a0a0f2418c831f047201f40a0953d801e17fc3a781b2a9eb18ac0169505079200ac08b87b7242652fc16386770cf601028b9c36b1c8654ec67d91731d4a53d4752855b0036174431584b32a7a54fe4068512aa7b133c269847ea2e718ac408875d22e554ee3158b11023654ec4084e438ba20dac04081911c8554ee3158ea5101a54e62ad94fcaa6f20449d2808116214e2e4ba8be917b24e2c400552797b220043ff82890c420ee4a938860aa6b0c0c36f55338a861af24a9c02912a61892947c5730aea4a3a656c34f195954c613881b2aa5f051c0a4831aaa5b1534553552b8a9a2ada986d30d107545ce8b98318aa53078c0d7950caa4f109449f82f505e620eaa92c05f27f9548e16383a0aa43046c28948e591ca0cca3a4c2530e91547e004808aaa3b0c0c636551b950e196c545551984c213243a3551785ce269aa8ac6bf14f54b3e00692ceaa2710ac538551188563152a87c4d7220d543690984d70eb1484e9098030aa1709c400755098f6a117437e550783d20cfa994c5190df91ede3db8e39265154167528810aa070ecc77650278c42409aa80d1030f6f0e841cf81172a0107c60f887b722d154061348030a9ff18a428954fd89ae144aa7dc4fb0ffd45661db91589a231074688811aa32f0a4c8cb54f98c4240ec40154f79e12412a8b1c97517b2458aa7ac50f023553360b5813f032552f6660938b85fe24fa951c1c52265319601792a289df4a449ca949e860b28948cf8a80834b06945414281850231920d2c7ab106606943bf86f30ae653643d58833034a1dfc37984ef060931960ef8b331ef50c163bf94f729620a0614f877f03ae3a9426b9230834b29fc18288330f5631940d281dd293e0f245ee86f2834b2c5c6329437106626a43278a7b14fa1b1c0d2875d17ba1e243728633079243fc18f8349028217fc3f784bd287a26da0d2d3b314fa26a43998c65286e20cc3d594f71d4a18c441b855b0a2612f453d87e70d8e26dc4de898b130a1d043a48cd7198a0a0415981a5127e0e1ca6682609e172b3478587d898cb319c4ed938b276629f453d86c70e5229bc4d49437106e178434f8c6502d2261461a86fd0dfe115c9e2c2b70ce14e2e27794b0860b13bc1828a69271629441ed872927890c1627788330f560c14a5e81dd29f253d45ee54f983ba1bcaa7bd40d102152f627794bca9eb0f24a1b94b913b62fc43f4936906925382a5ed437297a4d8e51f89870fd10c1627783050e524d8aa79cbbf297153be01e867b1b3d13be41984ef17ba0f1408b877f14fe2c5ca7754f1931e2772a77d3b307aa0e82a76d30f13513f8e7f18a76a9d725a4a6354e98c42187c43054e787be19c293ec9d917b249f4710437f97b2262c1bf8e20a85350a43aa54e58152003aa71c6f303ae36c24b4c6e512d153860408320a9bf1b2437e54d5a28a14944cf8d0119ad4d8e2b69362a85741d4a6a820b285553761538c3aa9b7467c512432b88b20cac6a354d983a236c2a6bc6cb222553560d89074a9a70ebc173838ea21b1b2c7a34faf83e23eba58ec66f103d0dfe1d883b306fe13c477647ab8dc6046a182d365137a26d44c28b9d221a0c1451a8a33144235e450143058f560c1450b47ab963a1eac5878305140953464008a80a97f17fc3a783a4a87b262c3a053c185ca2e2a9dac98509854cb699689daa48f2a546b7ca850c2e2a2a277c11b09de35bc3798573248e2ccc7bd83c50062135ca5f5247853e50b49238f7a9ce725243aa4d6f950629fc08d86f329a213bc08d86f31a2650dc323873312924ed40ea81ad166620dc40883c51d420b8c01887e90ab626d42898b9d099e35bc73953b58de6344c4a481e1053e44d48794e73874e0b44a1e4d13a32a077c5994c6b83c20a7c464c949073d13be27785730aea509c26e85fd21ea09c47328755271e1f42277d3b515e20dec57788c91476046c37981dd143e) (q (ReplayFast.packedGroup 6 0x3da25c6c79714c6299476d804114ba003c51e91690dfa05540cd81f921163b123bec56d06be555c947475180a208e40d287c10f8615b48e885750ae61df49d08041001e1d44408940916211d466d287e7136e2fd43cb83a91b6a1d4449f900d171a06d40d981e914f22e1c53d477d8f821df4588874b0bfe044441193a88efb1f0c3e08811104636d4020800f0ea21df28e8c5750ae62ccc2f9878728aa003a7ffc823068d388ea8a8a789163290c5108c9713cd069602882390ace15cc2ba88271b3206944588b11001e073caa048b1aa0a135c3a941a59b321f9c4db88e907aa388c6d293a111620694408875507523ffa711cd9907e60fd471181a58eba2c440948a79034a29ea806ca310d7e28ca0d2ca71034a2892711c8110eaa394c93b829504e52fce5188a3303922daa458ca6314ca1afc821437d9666203c0ec949e84732a04a938bf30472388c8068a5723a21f9c4db88b117b229f471083a906fa29ec57c8b8aa3a315d42b68573282a1f9c4db8bd926f6180497b91d1289e528c9abc36101754bde2ba853921ea17fc0eb8e8aa01b2fcc11c8a571e6a26dc5ec92f69c47549c41c8bf30e6608e4028882707aa388c3f388b1936e2f6453e8e21075229ec57c88b09c47209c97e87e707e626dc5ec898b26f6180453e876114f6010473884bd2a952fcea9382390e522fcc5718a9515d244dc8064bf384724d5ca0a95270e5220e43d585751c4607745f991739d1651f42ff85390f99388e2b691730ae636c4ab481d11c45505601e803b0f994d5e9ab8a8098cb52543f44bf38c02505ca0a8c6517e627329abd5270e5208e441c87ab00a2209c2b393572a7a05d42b9856d0aea45cc00781d10de61d74ab4956b271214146cf556ba82e18b4151934aaad3319c4e694daaa7b549c9ab8bfd00820b1c87a81d103654d5ea9387ab047200f401f83f721ea074410086f303660a5c13b517394ca296452e913714cd08e602893570f8620e4a9382390e6655a42b387ab008215cc2ba800f25221bcc0eb9172a5233d5c3a5862d252145ce2b98575001e1f0c37981b5219a07540d68759282e135c2fe8031031a208c7508f35079a26dc0a98bf500be438ca548da522e54d5e02888392a4e08e49ab953d15014d5e3d5803b211e1b947ab862d022215cc2ff85750e9e4bf49ab800eaa7b014441c952704721cccab487ab104e430caaf8bfd0eba1b943168573163615d4745953c96372c6c79a55698f821374ab094172a95394e3e08e5284732a0402888392a4e1eacab294170ae655a42ba82390f86010400781d10de63d5ca04c74b252304442ff42398aea014441c95270f565594a0b85732ad2209c1ea90c30eba1b943f389b7136a2f6446d929125fa4e24007874f036607a411c896929b636949d0832d14794a46861878117fa55ac94883f7058e5022ab5c7e7136e2f64861875d125155a63d5803d007e1f0426e908f0aea17fc3ae86e51d162a0458d87e6a4f3176c93c55678eba3d5c3a587ff022218042ff556583b63cf2a0ec6cb1075491e9239333283a398484654158ffe1d7437981dd2829558e01f84dd2ac21d6c3a982730f0200342b18e490ada11f2738c6c71ce1558626e894eaabf3d5c861555d89ba268aaadc45d2ab3116c5a555279502159c3f3952714f5555e02080ad227555567ba8672aaa72cbc14a83d0aaa305bc0bc80f4aa4f26dc53c8bd912ea1afc6b98a570ee22fa48f0919f09f2549c538554f81fa1dd467282830fb5553614483b8a647135c991554b8ab200f42a0936f294e127409f86bcaa9300b428894a6aa732a9c64b8a389e8f11640f98353137a26d467a898511b630fc6478167197e1c143f086cb1e8e38b42948870a81b29cc6478a7aa3930d1c020918f841643d28b9c30b1449430e9c7908f8eaa433437950418fce299c8208a4ea0c3418454643298e060ca44d3508da1862ba2830cad5191e2aba75ed517144d3ade5508a9926222a12757d439269a430c53891c914ed37ae1f78b799d26003a58dc9b717b224a6a6d8a56919729bc2158a78815702ac00748b1947e295c58d8a08834b1afc3f389b712ea0692447c9851abe1e948b482ab0fb51cb675e859c8cc301a446b405180a22a0a0d2d08f03f501460d2805114f1197e75b845e8a373fac4ed41fb8d7e2dac46b86da80a329fc53d81a50e5e1cb4240917316f2146c3ae85e103f650dc33088b10ace1f9ca1b821d137a26d4028888f1abe2e743ec865f0c321a846f58aa291630694396917316f21cbc240851b03f650dc330875d043a1a7caa6888f937a223c6af8985004600943ed87d91826303415585190aa6232c49446618d7e552a0fdc1a50e5e1cb4240883322e6146c3ae821d0bc22c440948a250fce01463d089b7137a223c4ba8d5f130a2dac8f087db0fb23f146098c0d037e071c1558549005221a443284031d22241c48788b110861984217845f03f601a4028488f8f4226dc4de89751abe26145b591e10fb2304c0e384f30a32217232fd549286e28bc51a8a290fce26dc4de89b512ea262c8c78d5f130a2e743b48ecb0fb6304c4d490ab0cbe412c156891d111d146e5bc9173106606942f0953919f650dca069061146627e456f835b0ebe1fa48748d5119c62e7c4db84f30a3606fc4c58ecb127e412c20282eb1d5d4186a1b85672a96) (ReplayFast.packedGroup 6 0x1f0c41187c1068201040aa80b30ae6439400781ad0de61d747ab95671bb204a44e78a7705b2357c7a650ab82420da478787c310461f047a7c341015a0102787c1210e4a209cab192f49dc30dfc0908e6f144a295c3938f85150539be1bf8a8114f2295c3b894db139a1afc87089aa9b8b0d2c4ca4d799cde2b724a9cadb152a2adc4a987a115e135d601e939a9adf35d45184d69aa7227fa663c5110f290dfe2b3837e997f34049d89366987b50544134c37a86e1e64575497f842a23aa1bfca8106fe048461e897f0ada20b409087251281151e5518547150925fe1bf8121105a25fa580c45903e623924bfc37f187a25fc3cb81210f561c945388a77160229ba4bfc1210fe625fa580c5730aa2185c426875d29c525fe3d5882712d2430a4a0ca7d14de4efc2a3ca9d12fe2a621bfc56d1502151c0908c3d0e4e1c943d585e106fe25046638b0115221b1c6bc4b0194ae50dc34f93f516022acc9b38d031ad12c066e28a7c92834f64a1b8c490d8e1d846b793e3197e37148938a9886ff2a0ca1b894114b22a1c54886c70ec249f440c90ad07aa0dfc47589811e9d250661b943706c6250434f8b0114ba2acc363927d1ad3205c40c8ca929aa539a580c36308b22c0453386c723b23c3c1ea8d76960311646b48091160237163638e61130226145ec898b13ba3884770874296032a8c095859f127224f46218bab17b2245c4ed8b0120462004a8188189ad3352c53e4941a86e1d743bc87610eee1bcc5338a1915462acc0eb84590256442c048859f127a2504621898513b607b461a88190fc21b2407e8fde986f4f64a1b8c490ec2352c0488d6f0d8e50dc61b93e29a972dd445b81e907aa4f842614c378ec250dc61b8d3d109a27342a88c431a8e2ab261bc6c7286e4ccc9238c3713022614336837f13ba42aa624cc931565151e0908c3d0e4e1c943d594eb0ada151ca638ab7152a28745788a531eae1e8422c81f328861c14472922d13fe34bc5684547987a312454181210e4a53ac3d594c71eae1d7453787a10e4a34bc393854714ba281c51e89e908b207cc6588d690e09151e3d087251a5e1c9c51f83db05da3714587854713b629cc50489eb06a2352a697c36f0ba602040c89314989330f454181210e4a1e843d594c70eba35bc6248d2f14b935bea8d8d6f24093126a758a731cf2312453b54eb8f560d8ca7555659552549e2158a96987b549c540495388564c4461e89810eea1dcc4a94e6f95522a5c2158e6eaa4f549c53c4f0f916e02447875527aa4e0484aabc82d0a9a2a0aa15d42b16ea23ac0bc954ba71e0ff2a93d527150155061b192f5116e23aca2781ad015a46baa93ca5714f2549ca9eccb323e5549e090836314e229dc30b8d73139a360449794a397d215fc65ec1b51979386656b8ac9269a2abc70c8cd4a8ab204c41a48e5996202641a888e512815136316808e983b10ac18d831900be06d460e543b835a003a65fca13155a292422c8cbea7c7297461a898513ba4f8a4a9cbab12a615f2787d5071e1d4486a268a5a92a7254c2c04d7994162a4452c8a41224235e29d8cd01186a29ba4a9c13912a53e8e1a58a36997f0bb47d18cbea6471d8c43052f79a021c12592cb330be61e1ca2a466180e219824cdc989133504860908a7e834b0bb40d242398be64c8c4d141a58c2e47b2090c239034a04843d58b25282a43d4a048b3327624bdc0eb947d0f9950263c581d50de52c962b68567047201440d2882b02421eac9d89409164a1ccca638bdd0dca1e244068edb063e17fc6cf808123b614d493c4b25a812209c2ba8573164a07747c386f30f12203476d8d9ea8132ccc405943aa76306943f389b514ae29ec53e86c72753545c51252cf8d8e29ea946ca71144a342c4f551738a72138a76dc81117ba1b9476d50e185ce289276dc141063d2fce5598b4113f52e360ee909096ab01ec0074b2b94f61df65048a3f274629f2090c72f034a08e402885750ace15cc3be81210f2e505459590f5039e45ca595c7e7136e33ec5958da5127d2cae3f389b7131626d467d8a5714fa545c518800f16be44fc1008b2a8243159c2ba877d0fce26f44c289b7131615cc67d8121164a295c5c6893f05da293452590f50f32130c5af81cf16a92c967b4800f06be073c100928c824333ec0908da52742410a090c7e7136e262c0908a570bfe12f476d87e7136a33eca8b477d843a1804599863304f21df40ec83c726951df69f987e7136e2eac4da8cfb164a1df4a8b90e0914f262c53e8ecb14f11df63f389bd130a26dc4ba89b519f6295c53e877d146228cc5149169084a44fc3af819d17e64c34453477d8fce26dc5d5877ca19f44fc53c50418f322ac25c6ccfb208104865c6805d219e04846e488109f0f00f49d8477d94f229c43be8a7c9ed30fcc4134edb946228d48708eca971b0fd44134b2594c6296c5338a230efb3e1c89f41a5847201444158239034a1cbc3bf80510f561bcc14089490eb2135c3aa87c3164a3a840da8e530e66476c2b3856d0bfa17cc23f8f7b1e6a49e41d4829f104626dc0188bf5008205240bf80ad1b4a1d461838a24834b08e40d287ab0efe559437992cf29b1069602881a50f861f0411c85730ace15b42ba87e7136e26f44c291d10ea2208c3be8b8d001e073caa08b11269654141d484d70bfe1d6407c82531966))) (q (q (ReplayFast.packedGroup 6 0x27e2a9cc0991f1a29da377c80d0dde3a92715ca2f13ca38ac5104a6794c229744f48a3d14ce196c6fd8cd4aa5b52745264c8394ca29846418a5caa070dbc6fb8852a9cf077c37654e3956242b455754d594ee29f45378bb78ebe2edaa63cecb14f9528e414837d8ada0df2a39c8e10e0950ae6828efaa7b3141437548e595422a6455489ef148644845428a0d265611644724d399a7235c298ac1dd293d44060eb91008c37185c5d58bd9127e15fc30d86c90d96018c41d484793ea211c4fd4bd180de0d345e84c8394ce211e32d8ef886fb2a04423812119060df41b18e791fd90df652b812106fa211c641882d0d3e29ec5388a73147e2a0c7ac82ed161e276c4ee88df1a0226ac6af86c90d964a3c50481f3240e1c1404f809d08b21174762883f22960b5c493861f0aa61f72947c36d24852c0653d8a73147e27ac5378b011411320e6418a56861f01bc49788d3194e3c141874c83a7b204844238c831cf228945418f8506ce4a3a73cc5d322a9320e9ec8a570bc24fec53d8a71147e28945418f591cf2373464189db13b2188430f8bd911d240848cf8861112e22ec98a53d9905a211a75ed3d3200d211e4238a8091db3c142be484794f623b41be8121108e32262ba857329362d9a423ca5714ee0df44768a710c2e4f640608617281627444b289cd188624bc4e389cf27f604842f08c8914e61cdc30b86d320ba10743758f570252211c22c942b191d211e4738617144e3af41738fa50d921b2c4228007108e227448388c10862009c27982630f62058c0844c898c2e32229ecc12106fa23b453885d90ff20d249ec8a24a8d329dca21ca7d224e29baa15c5510cb2197435688f70f4a35029f1c1d716cd4efe9e993b1a8d243343ac522b8baa0dbc3fc4c3d86c63fb2476c8ed106925e61b78f8091db295c1be812111da4ec49fd8a71237e15d42b98c3d12f250ec87292950fea3bfc21f86e92a8e394c23f84b892f31bc4376841d0eba25e44008617139a24bc7a04c3d824248ac4e6892f277e107437886eb05421e4c28285112a924e2461e53bfa0ba3d029d8c3631f023fb2476c37d024229c4476895906924efc9d890f9144a4cc49ecceb51e0a25e29dfcc7f0abe14cc9a853b1897212ec728853d26a33e1c41348ed86fa29c42ea87f511da25062ba85732372003a476c12127f615d42b980bd26a223b41ea89eb104e426c3e18041001e25043768f570e9604442ff814b02fd25066d281b503a2289453b86170a2e250450448eda7f64d44871857511da36941e6838f0722094c07c93b1104e426c3e180411b4a23b49fd839101f202f4090817f0332052c2ff874b0dd6107453b861720ba3054a0553b190461d6c3aa85f31eae4e6e0a9816f032d4d466d2922b139a274e9b989aa91db23b44e9934fa662502a999cc9713d54c5e1b88f8086fb2a041be8a78a62b237c1768dcf13560e3c7eb8f9903f2481a1beca7b2aae0df293ec44f0a8612c285cc357217143861a689ea9ae72a7c514899514190df6540837d1ae60d8ca9e8a569ae729e453b8a7b14e2185c6b989cd125e3604a51837d94ee29ec9a88a710c2e502c4e6892f1b020df48708a6314462fa4181857e86fb185c1be5125aa5a2a7a769ced313b142ae537912514f9406e14f80309fdb15d42b990e5287636aa75bc0550282022a6b8cb4706350dfe53789eb00de35c21bec381281504862b3812106fe20a41be47f78fee12ca65fca310ebe28d21bec12106fe20bc1bf812106fa15b460e40b5816a442a60ec727272e1c9439387ab180e30745418a7b189350dc62486c7197e276c6178dcd28e530763bf94c6980f1eac1b185750ae6003c0eb91b9255e24ee379808117b90df6090837f105e15b453c812112761cac1be8a7b0d7e42b45368a3b15722a5c5548ad305ce10ac2a8931692770df4090837f126720bc9cb437d86fe0484417837d12661cac1b6856d10a629945508ae515aa2b2c5268a8f15624ce41ed842b0aa2301c4ed89df125e245462189650b02123ca4e8f8d0d56017c008901a926724ec53d437d86fa29ea429c82f10a62a3456e93431aa62aba429ca830f42214c52e8a5921562982429c7a10d7e37344ed8c431a023adc37e86ff10a6546c5438a412ab61672429c91508563fb417689aa86fb048449d872b06fe15b41be882f186e33ec49988530ebe42b454b8aa9176e2b4a1bec93b0ada29e41bf812106fa0db4395927d0d7e20bc55c8a9715522b4c21584590aa23f1c60e80911d4a0f2445b84d71e1d49f641790aca48f53f4a8250ad8f4229bc5398a77215748b49884f0fa712529a49dc12106fe24ec417856d1e1d39be1508318927739bc090837f105e15b449d4fe395663e34566493b950629cc53e8fe329da352c4ed8091127539be090837f0ada1fcc4178e6f1e1f295c53b8ee1950629e45398a3f14123d6473c865b269d39be2ba85732856003c3c28b11101a43fc18d81ad01024392219c06908650dfe53d856706fd32269a9940a86ff0484770882d06fd25061a5835713cd0dfe54081211cde1c944a0837f1b4a1c9c5128a57075e048453b8a710c2e34ec4e689d1125e234c4b28a6f0aa21ab40c08a09191227ac01087f30fe22d1c07b49419502295c0908e6f0e4a1c9c2b68941141204841bf8e6f1dc215b451283af0f5642ac3f98f0f0f2e) (ReplayFast.packedGroup 6 0x538a8f9c82923e62892837c3f12a55137e26f811f20dd54ae08e8e6521e9542e2ea919b8e56466a26fc7c304de37ac26f875aa9db13743e08b6121e947ce5408a7914f629c453b91f305d61dc499a89cd1b0224bc80181fa87030b941c04cc7a3d2331a8e9c34123a60d1aa75c81b102e0f543cb8e92a8ef1984183545f85ca47b2897c4df2a154496a958aae9fc3517c5294ef7813e51da769d12515510df652b8a25225e20bc53d837d0c9e3b4c77b86c7296e276c6218fe106c6514c5378c8f29d62aca7f0cef706fa3b4c5388a730cf22a049e4864f296e27644748bd913b6310c46f87e11fc21b2c3648a3f29da027441d884321f6187c3108864a9db168c37d92069def3b4c1be864f296e276c6218ef706c6514c5378c8f14e53bde1be864f1dee3b4aa75d4eb1cf23fb2a29c5cf12b144be53d882f27d63b4a88bc54d14f13b4e1be867915053b0630b8bab17b2445c82e4e5d8e52490a30dc61b14fd36be0ee91011839366e3bf82812992312260ec251049a0afc10d49d383e60d4404c8e5c90a70bb4760461b94f6295c42986c70d7e1f841be864f0d5e186c512883514f230746248aeb1352274c4ed461b944a20a41be868d0d16193c53987e11da629c4a298a77150228fc30b8d5714de25e44f58cf30c3624e2429ca7b14ae1abc538885314e6366c1be86971b5e289445b80910c9e167462189db1bef52dc541485394ee214c357837d14e2366c512912f0c9e37dc60e8c49150652dc3bec9db1a021df2770ca09274628fa6fbc8530d5e29c46cd8ee090a71abc5388d9b144a44bc429836d06fa1a5c60e81dd2202086c12490d10631214e357837d14e2366c89788532ad237dc541512f906a366e414837d0d1a1a2c3278d9b225e28e4a29c04106c60fcc7f790f4a25f0df43278d9b14e60df4346868b0c9e289453b83630c2e01041f988b70122167449c8d3997562f6469c4d9b9502514c6cd8a729a3f347c6834d9b9b360bb4524912f1aae29026cdd35b1b35514e5128a7328a60dbc7c0953ca8a728fc65d89eaa457447456e4ef79cee276c65989aa99274cc43ff4c839d961da426446b386ca4bc2357ca7f022b48ac6418c9314ae20bc53d864f0cf219dc35f86c7022a2a0ca5b8f8514f2276c3938c430d5e514c55b46afa96e27645ec82f929b61d7437593d3275e2acc6a98a90822b193c33c82f9079a1f8454194b71f0a276c4ec872b11a62f6435986af1da62a0417c83af29b61d7437586ed087e10dc0da81db03a20c34018800f00be04540a94ed38d7e29e2649ca572456320c33c864f1da5320e9158c8314f6295c6498a729c571dfc91690cd0ea9324ea7682f904461b1c35f864f106a38acab48ef70e4e30f46498aea9def3bdc56e4e2b85f2088c5418a790e4e354c5378e2b14f953b64148a710c9e295c5398a810d7e29dc17c861728161ec44e6892f18863b1c2cd4c8394f6295ca768c829da73b4c54155698baa006c3958e950d3605ec0b88dfe9da73b4ca5b4c8395061e8464154eda9da558e4148a80aab71e6455155579f4a07eaaa3c50b0abd54e602092f5290d53b652b8a71277e29daa71ceb32946218c7928fa6a9471dd40e38b6aa1f7408c87d43978efe0e5a92cc00924b12f461728bd09fdb15b47f640b5801202d283ec2eb20f9097e176825e831700ac0c5546fa86251ba6d9c5d51b65496692c81249f3f11747cf539d82e64e7292fc27124bd4aee0a792baa48307cc920400585f200120fac6cb03e94a4633d92909beb00bc6fa5305801a4c123d7c6c70f5d47d630191f4a3570b9c8d54deb8f8637aa61bc6f7186d51661739458a48b165c7bc52258a2249127c7c53b1f1d43be01f9224a09713b482550e782d643ba2d6c5ad21cd434e20990d2a1e30a8c878544990c6218458381f510754efe1738617070234ea9b9cc970d4a1ab432e8186a68721847b6883b0cba512299ccfc5086148b63bf86eca4570df453f41f58f4a07d437f50ad8f462c1a439c8fd10e6166c32c84cc976f1afc86a4a67808e098a423d04314fd0df61be882f0ada0df44238a67176e048461e8a7b1def538c85693431aa62a3261ec77f0dd64efc3764bb782422edc9158bb714ce528c61e8a57279237dc9c99339149a276c621949c9bef29cc3d08dcd13b6310c4f59539147d2ede53394a306fa211c0908df7176e38ae3bf86eb087e551c52b8f590efe1bac3768437083a38ac2ba943b21ca4a541b387f5129212e43c7853d1ca138ae5388dcd13b629cc4978c431c56329c4f54bb7976e4e5a6fbca6714f629e452b87a10d7e2894641ca7714e6196c77b4c498efe0a043764bb786e237da423d4a306fa04844178847176e312c1b8836f272d2ede423837d105e528c0908c4906d21fe42ea8a83286e4dcc9168cfb19062b545508acb15be2edc547522da202540c0ee910b015243ca641ca7714e648b49dd4c4994f6211c641836f29da3e04a76812106fa528c4178c831506540c0ee8c48aa0715cc5b354ed82420df4a5188472a06320e1be882f294636945418c8314f6528c54194371b9a276c6d289d2908f15b44238c3d26e74dcc52b50a9889e42a29b9c37d105e299ca76937314f553b6a768ed31449299ea518a82908f0df441794a3108e299c536484794e6528c1be882f27922a0c9c989db188628fc1769539108e)) (q (ReplayFast.packedGroup 6 0x254c35a8239138a33ec6bc943726a64e643ff83a90c0215d4a1894ef09a600b400783a1074a06bc1ea86271032276c6c089ab05ca35ba7f0c11d2b2a50c211cc2d5007a00ec3e880a5105e54ac11c8573023a15d49c48db1225e497c1d24cc382de00f49c48cc30d7938ce5378d8914f1254e52a8fe114991ad64a98ae285ab0294417946b2b3238cca6c82d507aa564458042d5823a15d405e817f0d6a50c4a7793d309a6141400782d5074d5366052882f28d65664908959b2a5548462b9872729b22d9a719c0a5105e51acacc92112b2238ccacdc3d5160138ce417946b023a15d405e817f031a15cc1d38d61001e505c01881af2862141471955918e4e5644a0b81db2a05564608e943129de4f4c9ec5211807a00ec3e8873b2b2206347ab92110061566601e80a50ba6063cac8959300425664aa8817906de03bc95d8575011d566605285d32b2f063c08e817f1ac2505c63895958d7a13fca77559386e23852ac8c03d00761f4439d855d0d7a18b4a0b8f57242151ae08e803b07d6474c1d38d610aea0e8405694170ae651ac007912f036253bc475802d07a5563e5198a3b14721534518558d805a00ac3ca558b859a1d6a66bcd3319ad56262888792ab0f0d3468555859a0a39eaac1cae315b61afc5b65523aa460e92351ca77147e29bc4f58a0914f2289417286a2ab032a9c4ff8a3915b6287485c8a94aaff02dc020557d90062004846876726990dfe1bf8a788a0f12e425b85070abd55be8908a9f265648caaa0c36f1895548677d8a56aa1f1caca6ac37118955296393836d1b5d522e5648a8b21ee2b32a36c3671bcd48063ae880d2401475e1f491d6a7c34f8466b53b59022144c9315355a9aa29e28f9ca4b0ebe293a8efc2e5144945be37588110872498a71fc63316662f7471f50ab853e079a831c2a103cd34a669494b69f570b0c1274e5f85460f4a637c0b118dd02962b680a49bb317dc7234d2d9f56325a66ece5f232d301e1ea916e96772cdc2bf473b8e7643d2404c1171ead1cee3c0950e814b0294539454783ba4d5219dc92f135615f417882ef20c5029653880a51012301c66e882914f629dc540946d01af29f469e89cd1a023b82052c809180e151c3f2861b014a3374414878d06c60fb48d988b70e76002400681b1035a0cecaa083a7220a46bc34584cf0bea035c81e87f90a66548239dc0a50fca186c66e83ed116e02441b191b303d220246038547105225b410a805f059a40f43278b3b0e76167459d893d276a4232404ccdd014a1f9430d836d14e243d494188091a2b0fb48c64809980e151c3f2861b19ba20a46c88cfb06f60ea453c948b1012272c5668a4915a247b44bb925d1bb20bc41778425294a09ea404c0a5180e151c66e88291b220ea453c948b14f60db4696872b1a2a2a0440489cd139e36046808d5f17d245a48ef87da9a5b42ac6964cdd906a43d43f2861b014a0f048f98cdd150547ce00486331666074c3134cdd8a8e43d405287e50c360f0453b8c0714f2002467d91950eba372431381b5035e44441ea8cdd0cb650dc40e4c078fca186c8f98c06a0df137c8374c078a8e1f9430d80a521ea301c41a4ed39da62a82603c27100120f048889283074a045c5888627285a54a22a3c7e50c360294ab791f3180e15d487a81d72af61c943d586f30eba151cabc862714ee55f46968ae2aaf300b4abc557d8c2e0ea49a988089a5b2a546968ae8aaf71bb4378850f26ba55e601587928a8f2a842a38aa6aaef34b4537557583ae54c2ab9d10121e955c6a6286ecaadf02943f2861b180e20d2ab6c36f1a254dd6393928e9a27440c882831b03be02040184c07878220a4a718c072ada202c3198d1326e955b61e0919517ba1e243c5811724262f84648826b07fe05f401e8d9e980f538c1e08363180e440418c8d1317ba045c64854e38efe344c08dc6f302361bb2052c0a514e517de2fb83a2814b029453d54dfa1ba4ef61748ed4814b1f9430d80a519a247cc68ac79914f933467ac8a82814b29c43f2861b014a27344ed8a771a2a2a0430b8cd115064dec8f9d1dd29da402a8eec4df1ad7426ca9580409a2b29dc4148cd1150526966b08274814b29c405287e50c3624bc46f8c431a0229dc51286d304622694541865b1f1a323c2cd8a6f089e35ac50481ed1a2a27ac8df8a3f05ca0d2c04f81f3013a0cb41f08ec49a2b325c65380931a2935ae5378725012229dc3698d6b23e627aa6b5c0910462325c65380990126185451f8ed5178a1b2c65249a5846229dc512882915024ef430b8c971f4a27aca6f8a0903da20ec4508901134a116464787050cb247724d2cfa50462400c3698d6b2672153c4d2896526e5537e118931706e229bc22c8c8f1a8e1c1432c81e9169646cc51f51f386e2006c2ea8dff0a5612e48ea843f007a157a118c45b29bd070642c8861002e07041184e6788b2399a837d06f008135ae3698ed503da37c450591bf1409345630a8ed483e3045c1d340a5944a29e453891f314f629cc5418a771eb2196cab68a091a2a196c35f8d6b08b611746c0892f18863404a5180a529c6400c7c681f103da2194583809b108555b65398a7b14ee47cc5418f590cb61afc6b5845b08ba55b468a4185830a1a9aab6cc431a023e346068091169607a45e28a3eaad7100c36f556988b2356aa9ec9751756) (ReplayFast.packedGroup 6 0x4f6235ac77f245a3af437540d1a60a43d2052c0d1105a029221ac72b06e2471a11cc1150081086e85f8340822b0d9c8eb40d18ada02943f280d1022907c640489fe81a30294a19823903e2034410d8435014a20bc39d86b50e9e440c3ca802b2a8a4d723a7c62909ae50c483883ff058e1d6a39dc73b0d6a1e0ca0b921304de1d3ca1883fe8d6b4e3ca16950d07fe505c2ba912f2861086e35a81f10436533c1e093e4843707c411c821b08693d0e7a188649fcf29f46b7c6c70e8510d63928575014a20bc87a81d72af5086e39d950081a31ad40f880a50472173c417836328d6256410d83d507d24b9433b8559086a191c6c891c915022a0c1b193b313b22f649cc87ff0752180418c831b0aea1af4a1d8b2701a22dd221ac0a50cee0d8c2b984dd0aea3fb487a942704e2536418c83a5063606b42fa8b7501a21af210dc0a50472173c1b187f912b220bc19f8341299e440c1de86290ab6458489e831d015203447f386770082513c10d843509a61e34a7f46b583e2029411c85cf17dd07c6a7786b503e20f5405282390b9e1c944178d6f15022a0c8b2931f276618044ec8fe117b20ffc01f82c727ea20041d4913527d200349a0847f2a46075408b80310ab610fc258516587aa4d149c7875d1eae045c8b29522a68b1cec1ea83ff007a19ec08e87d1268a1d743c19417297e45961d491649adf029441782390d6a07c41ea85cf150235bc541931f0c023f840ff83fe9fc319ec0b78fe0a63f50449d94d6f83fe1cec05281f107aa1ad44178239263e2a041ff803d0cf604743e893450eba1e0ca0b94bf075235bc8b2d16510014d16a16941726b54c7e2e7801b06e255441ff803f263d1ad6052882f27ca029411c959b105e173ca36801d03e20fa41f583d50e4a1ad49f08a83003a4ecc4ec8bd9268a1ffc30080410cee156425c86bd0a6a53342ff534593b624bc90c80410ab212ec20e8761268a2a8a9f0cae315e22ba402085590972113c9f046b58ae615d4a148783282e010433b84dd0d6950a63769427129250a2acdc239014a46fca1941f183e253be0529433905e4f9298fc5cf0e56006c1b891150d7644628e4c55908ce1364a1948c9a22e2a0a10dc03b007e09bc2b983a7023e4c7a0f8c0a504721c94417959b03e2566c10d80a5105e08e439294ef239208642ba88c8a39315d4417946b0b9e02ec8e991c9299a17d42fd95a58ab21af2a77d4ef0149566eacd81ff8aea00ec01f8573001e07fc0e89336ab4752dcad0c9db2b3f310caceca73175a28faacdc239014a20bc39294ef21ea56640e895792b2a1bc4701843f02ba00c2acccda721e95656abc8e5ea9df54ac02086772b29086e052882f04721c9410d94ef03e307c408f932c83e34fa4135839f074e07c408b8e5f0dd94fa69f48f14ab2f09bc6e954efa37e086439285cf105e53bc02086770aea2324acac4dd0d6a18b46bc94169193565cacc88c9086e10fc3749595001d232646486f0ab3323243765597ab2e1bc43759579287d565e21b843f001e07c4376959582ba1e4a0f8c94903e250faac8c7a11c9953be33d952b2b2d086e8df8725014a173c00d8371043600ec2ba80bf26fd086e961821b03a2380c8688250a91f2abc5468ad51496523c50a54d9a2060e6487885050bfd533e1d0839f022e047c8cb8626a84337e440d535d85424d729adc11d0aea50c4a77912f0ea94d4e04c89eaa65b0df41d351f9807600fc1649147074e0e7ca67824a9adf2aa455c8a551ade28ea8d4c00d1e290df62ba826b21e508e605287e50472045608a837c9af309a47ab87589adf2f445004239814a08e433d864f1ade35e48924d6f847235bc3279125a6b24cb44d44d798ae615d42fd85f9001e2d848388e649adf029411c86770aea15cc2fd8d6e965b0b5459686ea91e73ebc4794cd7a24a2ac2580c2e5235120264fc854d13ed1ad62b98575284e20242ff423984720294417869f0bc22c0476986b519ae47e488b8d78a3f3178434f8ed30d6a15cc2ba800f04e247e483883ff0eb6497c2fe9522a3f315d42b98e651d2617f43cb94270eba47e28b2c9c7173a3d6440c4cd78bc2029434f882f16023b4c35a823919ae191c6c88d790ae615d400793530aea45942fe85f526b545961d3826b0362474c8b2833ea6b715cc23e8575286e17fc08b931f2866150c2ab803104ca0e7c1d49399139e357c3ec535387aa508266bc5e1014a1a7c4178b011da61ad42b98575001e09c466b92e509ba509c3ad875d0f2e47e688b8ae515722a5c8fc8adca22f445c53d4cd78aea003c0528e651bd2045c2fe94271cbe23ac1b182011fda1cc473c4b01814a4d4c3008b01105e2a0c5408a7b19ae4d6c5394cd794f629f466b8d3ca6a72c049a983d515065086a1b932d10314d4e2b9847d0aea2c043238239014a20bc0079421022e17f49a9839f04ca09ac01880410aae50ca9a9c3a9150229f49a98e20a84317fc6b083a727a609ac0d780410de6133c3c9531fa89e47dc1b490be96030294580862d282e3d5ca104b018aea15cc58081170bfa3d5ca134b01814a1cec2b984450aea08e42ff84dd0aba35bca6c83d5263e0ffc137938f21ea548c0d98f5703a2052435e85d31601536673295011ac20e9c3a78b349adf4b94732800e85ab1bc415086ea84730294417946b023a1a7c2f082d51da6)))) (q (q (q (ReplayFast.packedGroup 6 0x6b414f8717282e1e5c63b901b0a86375c540423fa1ea2f44052823f1fc608f401d811d0f9e0e940d887109fc706b40d787111f1331dc1cf423f814a07fc2b690f5001a2f449ae84790b9e1fe4004882f1f1208fc88183bf062243e4314855b047a51bc6ce84ba847f0ea411f90ab047a00ec3e7916f07aa2a046618f959ea62a0a11fc20310d61f3c1618e8518ee08fc8fc4f8983fe173c0068009105e029489795950dda1bac0ea943f0922505c0a486bc9eab44cc9ec4f1f94f22d6c53e4e59902a30ba6eccf5515b92f4605290f50012003472c871f0ada11e49ad80a503fe43d472c856d0e3e1c64390882f1bb24b94138800d001204741d283a924be1e5c3848bd1036653641de95289cb302940ff882f21ea37641388b65023a0e941d48e590f2e3c7c1ea8a81198729e4541881913b22f646ee4bd182de05e41ea80a5226a00845e885d3198651340774bd1ab022a0c40c89d917b220043b88a9f155e28c45258bd113ed3c7e0528dd916ca05bc2b6800d00121ad494885cf220e1bb437585f3035a1af424887149cb309c46ec8b65023a0e940b7856d001a2d84387871124be17cc23c81ad0de2173c70cc4910d793766a958f88995f22241dc4b799cb6367c477c02d1cb113ae5418a81261e508221ac4dd11dd07fe27590f516f200fc01e81ff014a0ffc1078da10bee1c6438f856d11de36448c08a71195e386499887ff139a271c4978b9d0afa10ac21a48ef8f7a2d82275c1ff21ea0294477856d00122de401f803d07fe083c2fb87210e321c7c0108da10c62045c1ce83990bea06540d988110fe21fcc3ae82a1068643943c8809101ee142c02f92110f2e15042278a7109d62a5c5758add08561b0441e44eb8f36112c2758fe28c6318c42ff4da18a7214d467046318c622ccc9318cf184ca0e925bccb7910692d968b28bfd16ca1c425bcc1ff014a15d487a800d25ca15b44778c7716f21c8438f802108f251e438b811d02f205bc0d883a507520f141e08cf096f307fc05290f511de31dc3888bfd023a2de263bc2cf0f9d2de60ff90f511de0f540d883a524c618c439d85ff097a2a0c53c87b714fa1b043cd874129e22062477c8ef164a09c440883a5022e2c42319c0bd033205fa225cacd238e2b5a21aca871516335454841ff8ada10d401f803d03fe0294319871f08de2344299844b21ea00345ae8c771c75112e21a80a5007e00f4319871f11a214cc3de846f03fe15d42b9800f247e2d7471d841d0896143c5bc919510692de63db8a79147e29f436091df1b411edea798a788c6710d40ff80a50f6e1804319938d1b22460465787ff1c32273c4e3898f173a17d41d38253185e546c6c49059154518ce7258633198d1ede21a81ff014a15d45bc8573001e11246ec878d1e3e1edc95885350a26440ca0847b7a30232bc3c68d91014a2d74a6783a9220655f42678513139e271c2a18d5f173a30bc3ec87b70f3648a278fc1ff014a10d45bc9181195e38643c68d910ae611242ba800f1f2a4ac429a85130bfe045c0188265073e0ea4a1f957d02ba271c1018b9d1e3e30bca89951a9f2b46046578e191b2202945ae923f147e48447ca82e5266a273478f8d8113561b0436c8aa327b33d745484dd9814a10d45bc857503fe003c2248dd9256214d49da85ff27b20f04a08d283299d4f6601e8dc9032a381c9ec87210e1600843f887f301ee0cfc44c53e985ca28fa9f0ca3105ca292a9ecc5f7101a380a6ecc575001e07fc0528b5d1bb20f04a674dd9886a00f42ba80a5001e48fc05f93d916ba00840ff93e10a7217fc08b8e071bb14f8621a803d0aea0294007923f017e4f645ae80210e2e380c1d483c5032a33c604787f101de33c291fc20f19c2372c19f8539247d4f660528575086a003c0ff84490bee3af43878e030a6620349da4b798aea1ef42b98b78886b10d441a535d8e2a1c3c16687cea037029400784490cea1f3c996837d28fa045c2fe839f0a26406a7c4cf891d254d6ea3c8f898f7e010221ad38d086937660ca87f101de22623dbcf8915a510d621a81ff014a15d43db8dd90e3e15cc007916f0f9e0df4a3e839f078644440f3516f8e2208340d894c29bb302943db8575086a07fc2b0857308f2112400786750f9e4cb41be947d0bfa4ed488890628ceb1c5ca3c81b10ce922663518a70886b4e3421a46338c62498c5998633162209a46ec4435814a4d148b787210aea1edc2b9800f04061c443e7803b06fa0b0c44c839f086a0ea4678ca7114e629dc5418a25147e27ac32d8cf0909f1fe424f824e8f6f1edc3c284d71022213c2ff53558f0e20429a2c3671ba145be8b780a4a63f1e5c908ca71239329e453e86c126a9471e6ad8a90a2df15d42b99134a2cb1c548a3870ea26b11e45ae800e83ff15b40ff8834a25f1c64a4d957a8d6b11e43a78b6683ff029438c81ff007a00fc2fb86b508de49a4299912f1c7610fc87a92631c0544be10190f49d7b14e429a870e8d6b15d42b9943b2a0517de388853d0e2907fe05287190d6a07fc75e94e30bed3af638c8809a71a1cec08b8bdd0dd61f9440845f78efe48b4404880f129217dc3ac41ff9c7e202439d811d03fe0102404c77f1ef61bac3f2c43f24c51ad6052871924224e343f294e30d691f962ba873b022e2f7437686eb22de4eac3a7d43b0e291cee2ff8d9f0a02) (ReplayFast.packedGroup 6 0x10c2a6cd2290c9e4d7c96794d8a6bf1f9c4da8c3f0b3a02444de898507e60d1c0f4935ea9b348a43278a3f0fce26d461f859b0b3a26f44c28a7b170a556426154cf88b6027c04e94491d8a1dd40de8ce4a45329fc53e868914e617ec32787e7136a30fc4db82a70d1a1a2c2cd859d089e02449148a3f14ae0bb404f809d127e1b0436686cf22ca29e441f871b160e1154537504b812229ec261845d08b607a45a58347147d161689f81bf0fce26dc4ba875f0ed21dac65a837b136a30fc4de898513162eac2cd859d0cc22c5480188d710c2026c45d891b0b0a09843ce904a962b32d421287691596272c5c28c8320aa2c542a954c3841a43d2a5fc59b14e517ee1f785faa65b2b345648a2f1aaa284a825c745209639aa2fdc5fb265952ae61f959c9cc32a645428e611541526e5658a8b191e2ab2a45d48b153951be2bf8a9ca8d700ec01f8b651be5494e1049252a89f09d458f544d8036092aa23c3f3290d50ce8d58a56a50f1ca4943507f8e360b52748d41502ea209a1bec37d20fd35861f8811d1ac1060e0c18e90a097147c825524baa0a3a9492544f389f213cc352543195d21b0456d542d9b6a2042a14c72f003a12d2a13ca351c4228e2906c79909861f6c141920c9e7b077c79e5411955a4c4456453d986c20d029c1cadf15662a449888ad6a6ef0084076535b83aa1bb28dbcbdd0062204414f86eca2e345c43f3499b93361f626cecebd1b3a1bacabc8b2c96ef3a845bb50558ebe46da808ca812022295a26cc4d9001e3e5c10187c520a91d9e5738ad90ece2bb29a8c1c5146d37165048dc514494cd69f383bd05260e92998ca77261f332c53752b9882e1c3a958c7c526a1448e8918a6ea4bf50d453b523f823a18ca669c6c119a548a61f99446a427082496151f9932a2822728ce510a0d477e85f8346a39736045f44fab8082451c7d551c79f0e0fdc5fe91caa30329f48b7c79914f545462e48beea25f295c8d58a24a1d729f453d8a772aee29ca872c7bf21d5424e3de955ca10311e48b2505996ce3c540f0901b805e11127f1c20906ce23646e84fe19d7a105c8b24fb5a57225b27d4c75d0dd636425bcc7bf0eb50e66052817d073200f434683f1023a209c6f9882d10521e5c2ba8fa9001a0e841d3856d07522de412981b1077e23ac3198f1f08f21c5438c91c915462a9c92e8a9e9f5304741f88ee4873305f4052839921ea083c95491b30fe61c4221ac7f325590e660be80a507321a2434584350e3e43d47cbc00d008211e43e38e82886b05f41cc868b014a10d487a4f1f86de244a667d59f1399330e1b6884e886b010480587c722dd0e6678f817d014a35fc2ba8cc30e421c6438f802121ea003402084890f8a10d441488270fe21fcc6c8878d0ada02fc1cc8e5b1eaa03d453c8ccf14e13d56a978194999f029421a817d0f8a36ac0da81ad035e074c38b83a5242614bc29a83a90a262a043008ccf1ea9396e010937f1cb50e6601081170732065407a8eb70636396eac08a7914e24cc45e84d7f87de4872661c0a51f2e05f402087c50bee23440d695031f2e0104052817d0f8a234441385f7035a20a475e8d7f1cb617fc3008cc31501396e08b83990c4d35fe7cb8041014a05f43e2870f08ee02fc2fb820311a200840d888291d7a3c7c6bf8e5b022e381c7d481952101396e2ff8e5b07493ea608b8e07032a03ba6bfc5d91afd3e5e0be80a5001e3e245b2921d00813e263e284730e1d3c7e416817c9dcb00ec3e44e598ee23e5a6eccec11272166a61cc7ff1501269629d853f0e1d08f62258aa282fb08f407580a50ae615b42fd90f5134a00ec0be83a71cca06c43e78fa8934b010413583a716ca0b3c38f84791d051f264d283a68beb174cac942c385860afc388423f858a0b24388423d81d60294226803f007a43d42fd820f22a107fe5188aaf14961f2c4fb415d957228ec52a87cb140103ae87a800d014a07fc11e823f007e00f441780eb0e421c64244878d02ba17d461c9103299e0ffc6d083630bfe0c6418d81d30f9130e62678c388beb02940ff823d21ea03ac38f87190e4208fc41785f50cea0f545418a711ea62a0c40c8a791f6a10ac5374675841e424a2fac0a503fe08f401e803f21ea0574417823f01d61c643c6800d09121c7c390851507fe17d433a90ab03660e6c2ff85350a721c5a33ac39f0742099408b85fd187200c22fac5e10362380c1d381170ce90576a0b85f504ca4e0c1d283ff053e083c0ae40eba1ea003400480a503fe08f411f803f007a20bc2f085f71d7a080c10781ad03620ffc1d38e03022e17d4075912f2b2a1bb2075c5150f1a03ac22486751872440a33ac3a91b222a0440089c7173a27346c083d304f219d46618f1f1bb23964ab28ee49e3f20044e7898f139a36045388f1f0c42187c53c94f71dc9330e7198a7097a3362453740eb8b9e11bc2ac87f9239e1af4075801c8ceb330c538462990322a0a11fc43521e908f62b690f5001a2f44052823f0e3e11e43148675047a00ec08e87cf29560e9233ac1ad035e3e2438b46298ada43d400680a5047e1c7c23c8bd103fe20bc38c8d910e4200241d48fe3047a00ec3e7867507aa29c45408801139a3604661910326ee18a47f04cc3998637647a995271dc93f8e1d4856d21ea0034052823f0e3e11e40ff882f17a21c643c68d910012)) (q (ReplayFast.packedGroup 6 0x356c53c8a7f0fce26dc4ba900b08de29f41e0913f20aa32d40da8543083a421c18c927901ca03a42594d5b9ab629fa7e5ca7f14f2356c32683f103fe33742b38a71201629f4237851507821f9c4de8d5f136e262c4ba837b0bc21e7c360875f227e32d43b481b5083a109457b90870632017c1bb934701ca12cc87a854303361f7c1418bfb14ee1864014886912422304a8c4d5b8c9a07fc0dd83d51f962bd43f3846f136a236c38b81e9147e4cfc5124cdd83761c8c46841ff8c9a0fc40dd8f9703fd20f602f908683ff29fc2b38a7103fe29e43f389b712ea522c4de89170e1e113c6ad8a6e847b080c2fb41ff8ace175c32683f103761cd40ff83c114e208f41d28cdd210e017c41e4f7f885631b241ed20b0fce2b9c56c8f7f0d821d7c41e520b936e25d48e3c59914f908f608b811f032a4d2c12082430636446475b41ff836e1cd42b385d70c9a0fc41ea81bb0ae615d402080bf001e080c38b844f0a6a18c408b8e07073a06540d981b5048203c453f87e7137a26d448b88db047a44fc0ff4d618d82202617290428c9b06dc41387c5238e193438d88088c9b471c2ba81b7104e1e5c0dd8f97023a3b946b0863117c20e9c1d082df097a094c0d781b107520f1491f920b289a1932905c7230c9b193453f87e7136e262c3a2875f14f1471e2ba8573036e209c3e281bb0ace471c35a87ab0082047477283a7074206bc40686f2a38f06dc41387970ace2c328c7c8cf08613e5e3e28040961b47245864f7f952610ac56c4b0d954a2a8c9c09055153d298e54e8b0d159106ee2b681b70ace06ec052921d0596159c05287c7007600fc87a87110e3e3e5a0d2ca81034a28fa4a5c3cf23b61a2c90584b090e729bc6ad8a788dab289c6ad8a308d13296c5308a631ab6296230dc7e7136e25d42ccca6f21ee29e20ddc56d037629ca103c01b1b5d06ee0dd88388393197482441bb8ace165c15386891f161b5430d81bb0da63dfc53d8a5714ee29f43f386c70f3244dc4db89bd136a24fc6af8985187e0bb41188b85147e1a849af41bb8ace165c3448f8b0daa186c0db87e7136a30fc4db8bab11b626f44c28917137e0484153803b0bc2072439b87c31ed229ec52b8a7714f228fc35f95691d660bb45c28a6f231e0be441383d5283628240dd865d10962484103832f0692252c1aa42078cba1afc2cc809d0e0621cc58541bb83761864103518f947e0bb45128af52a7a2c1c989906a839329f42cb85670c361f9c4de8985054e29dc0e48a7a8dab1a247c582a70bc2137c1f786d514f629dc53f8a7d0b0a1f9c3638799226e1b4c4de89b51abe261461f8b851a3608c48258ff58d4216722c2c5850d1a29f458ac7e7137a26140e4c799098629e40cec7e7137a357c4db8bab12ea44fc3af8769033a1f6c10f828305b62104463900311520722346c7e7136a30fc4de8985136e262c4ba8cfb15922b3487b8b148b0b1f9c4db8bab12ea33ec56f8ad514661a3487b85849eff00ec01f87c30efe52225e8c57510fd252e00d91c690e71094439487f867e4d5c1a346d587820df2350c65d10962c1c483933918aa1a844c88f248d1b2b7c56a876915be2b2c56a8a330cba19643b5900316511a2e8ed92fe8d13165c153803f036e48746bf87c707e60b2c2b9927114f229dc52b8a7f147e0bb43f389b7136a30fc344844f0b3633d432e8659013a252a344d1c527ee24fa21ac71922c9081e3f389b9136e26f44da89bf18aa2eac4c28c3f12ca4374279857f0b3a166c6798fcd0d4e027c22e81311a82081c0fa8ed4840f027422e845b013e2c2c3f389bd130a26dc5d586bf1d66533c3d29168836f492410381b70d12159c05287c3042210d438846898d1229cc43f85670c9e1a2c346820709be1f0c0db80a51f16295c37b8a77147e185c1768bd1089e166c49c86d51e463b0453c4bd19de6459453c871f17a121feab181b68d671fc495243058e4243920ddc7e7136a30fc2cd845b137a26145c2859d299e21fa0dbcf8b040e137c3448567297e186c153864f0fce26dc4da8bf5187e0c1419183f3231e530c53b8a7314f628942cd859d08ba0b9c048944725e253640db8b071b2e3b1467f8d0b03763c920dbc7e7136a30fc2ce8091136e2eac801859b08ba323c4df8965137a21445fa82a702b2025c7fa89eb0d66282478888632686216c0db8f7ea5e30d249788ea0a9b3010c87954c98efe532491654c3840e137c52b43058ace193c10384df0d12186c3f389b5187e0a9c52b830514e628fc53d859d05da027404f8ec50d96269a182c5670c9e1a2410384df060a186a8c7c3f30d12463ca284305860a1f9aa5fca7f0fce1a245398207136a30fc3e1864f0b36113c74190f4a75344fc6aa954ca69b4ea452b45fb8ffe13cc92b4305936a30fca5f42078bf6081c2b380a50f8e1c64a618710840f29f42fd8567014a1a241cc8f8b040e240c32783051e3e295c5398a79147e27ac997c6c119750c164818a5714de29e451f842b265d081e3e3864f060a1c7c10391fd24514ab66aa8a78840f1f1c103886a860b20a45378d9114ae4ab45a189cf06094ab687b948b14622b6c2a8934d0f6148a66d28a2514122ea453c490386c64ab22fdd2290d12159c48185fb0c35240e3448a7329b229f243fc7e7137e25944da8c3f19e6027c04e8b0710fe240c0398c6d09e6) (ReplayFast.packedGroup 6 0x208c03381b70376034c0f587e7137a26143b181ef024212742b9847f0dde29e43cb8567262245a40f492ed068e003c05685db0b0a476c1e784b114dd16165928c70893b06dc0dd81eb14f507be0db81bb0b0907ae9798df281a7019c0db87630ace07ac3dd812101a61dfc6cd922d0dd6369457a81b5083a1fac4db8bab17ea29c42be86011ef60ea43a840d380ce07ac3dd87631f161e5c51f87e7136e2eac4da8c3f137a26146af89c114ee072452b82ed14f629e40698df1046245a40fc8b4b0d7e3accaa78b0683d71d8c03381bb036e1f2c2b98f8b03d6048423f8e2b147e159c03381b70fce26f448b8763024206ec1fb880907aa29dc53d8a7914ae55a41768a6f2836252c50441eb8ec6019c0dd81eb0efe38ac3d5908e83d7019c7c587cb03761d8c1fb880909ae05bc8f5857307aa28fc0aa8a7714f2295c3f389b7136a2eac46d8c3f03de3a6c0f58c5283df2bd41aa89871d4a3664a9b41eb85da3a6c1978b4103d202744f58717089e11e424e84a10b361c8c07786591412017c0f581ef20721602404cd9927111f2e0db88268ed30fb46b5476380ce53b480591dd00cd1bbe0dd80408d4353143784619925e400c4978fa51e961b3c30c883b0a9e22849b943d98ec20bb43f59043139226dc4da86cd0d9e0ecc1d88bd911b630fc69e861f0c9a0f64835468d869e202232ec71d2485193643288611086337404e87d68c3320ec4218861113609641d5839382120e4a0ffca7d0d8e4d32064c11d07e20e82033c83914fe29cc03381b703fe03242b381bb0bc229ec30c851514ee3e2c3f389b7137a26d44ba898b1abe261453e8a570d8e1e6489b8231134e0bd41798843000e20ec48f8907190632ac99c825928024afc30a88608c331f342c2d2f3104d0b860ee86ef293d07fe5398567037603241f68067036e40f4a0a85850f9a14543cb8a7b0fce26f44da8d5f130a30fc11882e114e229f49dd91371a36412c2ce86190da607fc35087af141118663f389bd162a29e43af888e85c3159c53d87e7137a26140dd81b7207a1f34299853d0f2e0fb42f08a9d159a1a34a3f86c703d20b848d9834703fe0de406d80df09721eac2594585878244445f08117023e21fca0981b108bb0a4c13a41ff8e521972064c0c914fd06760ee836b063103260648a7c81a7117432640c980ce159c0648a7314e21f9c4db80d314f628fc3f389bd1abe1e6436389b5187e26145c28231098644dc4db81c903f22d2c583859d11521a843af913f2a7a4832069cacb0d8e07fa064ca730b0a0f04033856701a61b4c57c87ef136e26f44da89bf1abe261461f889314e21d8c1e08acb1492272c9e7947f0d8e08c45c2908b03ba2c2c843831900be0dac06489f481a7019c2b385e114e21f9c06989bd130a29ec51f8a790f32130c0fc819c8b0b019c57a87eb137a26d46af8985187e16143698f8b0c321d8e53d8a3f226e1e64363823109862e140fc8b4b1fe919764138539271a17fcacc811717b918665658a49278228ba2c2c56715ea1fac4de898500ce17845388a7b0b0a28fc53c8799031707e48b440d38d1a2a72033c06714fd01e60da811a80cf019c03c81b70ace06ec5388a7714fa295c069818b0c323a845048a2505ce29cc3f58847136e26f436686cf17562fd46af90031e2219740aa83f5104e1e5c7a68d5b0eba20ec7b580690c02339c5bb465d8fd626dc5d59003137a357c02085150f8a49a453785510cba3db43cf8eee8cbb26fc4b289b5187e19742ce81590d55186657e85450a7a24ec5b140d394ae29c453c86c1227e1f9c0da89b7136a25d45d5893f269a32d43b482f501a6109450490c50c3215fc02f806d27fa27aa0c5c0670aea01e40dd8573001e159c10781d70366062c13b463195fa08242a292ef16c51516104930287af02b49ec425f85e64c32069d2c704124244a4f835f227a034c868824680cf29fc0db81bb00f24ac4318804100ce2bd43e58b5880cf3e2c0db81bb00f24ac4318804102aa1fac4de89b5137e357c46d8965195a29cc53b8a7d147e0bb44d386cd0d9e019c74d832f03d20274586884310761e5c12f87cb141207bc7a188711ab6152432c86190d49097e49d876303de2822033ca7d05da1fac4da89a70d9e1b344df8965187e26f46af89b711d22eac0aa86d307aa0f5c41387970ec61f2c5048cdd12023d0c6ad8619257e40ec2bf9339025a019c098854504bd3d0e3b282d90fb5356e9918f4c99bb21b441d809d1ee91d8e53e82ed0fd626d44d386cf0d9a30fc4de8d5f136e2fd45d581551276289450490031e223db47a68f750ec63d0a656c07914ad2c362b992708f971c7471f8c790f961cea49dc71d1c7e1cec0888bdd285a46da3e5c11117b918c63188a7e8c9b19642cd463180f20dd653e8a3f14f2295c17690d683ff2984a208a4881a31c8c6b390f480f306dc2b381bb00f240f41f687970f8a010408e8be118120e9c3e49263101a06bc0d88dcb0c6214048d98091015a1bcc1a48379161a1c8c4a5844f14fe1fac4da8c3f0b3e29ca03cc1bb0ace19341ea83f103fe208c93480d106ea01e453f43758ace0f042b990f503ae2d9c84383190f5624ec1bb40799e6a26d446d83750042175c5398a3f144a1f2c65689eb01224a9c88c937f00f206520ffc64d07e206ec7cb8fcb0c9a0fc40ff8cdd0ace))) (q (q (ReplayFast.packedGroup 6 0x6dc31380c907b21abc37780411a86189c3b0856714e2295c9bd81ef29b6180424e80d114f20bd4179883b269210945a18cb48ddf0d241fa86ef144a3a841ad820925d627aa377d2cd07ae0d76504835d13d51abe1a48a5715ea28fc176898701a21c74ab943d98ace019c538876114ae1a7c3f589c907b226dc4de89b527f60ec41d98a3f17b2357c4c28c3f26f613240f7860110c6249c37786af14f61b1c3cc9137170a154c3ec46af80ce1abc24e80408ddf295c0688a7905ea0bcc874842510751abe3b0815525fa0fd43cb92cd141219cca2286a185ae21b224ec03d00ce19e4958857521ea075c6d0849c8ce745146db87d88193032453e44d9991e19346a344c98eee4132064ca730c4e136406485150ace17845388a7b0ec21b1c3cc87e70b0a26dc22d8bd9131634f47108e711ade188430f84c904fe3c22326c1670ce5136653e8a730c4e13643008d4489b3019c33c80c90f8a40f43268af516b206dc01e857521ea1f140338679104e08f410181cf0e4606cc26c839d26dd193606481b70c4e3e2c3f589b7175626d461f88db137a357c5ec8975007a43d40cd87c500ce19e441383d5207a0dec3b08e211a7a0ea481d861f147e0df404f809913d61a843268a250772075c142831f06324d1c3ef80e32a65193681082e520861b3432646a194f2471c9d488d10e4628221bed04f1ff20cca064c627036e010453e8d431c420ea406441bb83ae1bb20dbc56d0ace019c41581bb036e0df435086ef0d5e28da377d38515011a8603386791ed20b341f9803b17a10df60338679036e3da416682c907e606ec415803b0aea2c7c8d98347074e21fc1d48349012203e408b83d304f229fc5408a730ace29c43f5904f136e27045ec942714f641f422d8a7d17b23c6c401915905d23f420dbca7f03760df453d8a3f14fa1f9c4db81b71e350df651f8067105606ec35086790dde1d443138a7d15ea1fac4db8a7b1e360df417292188ea343d40eb947c8ddf1f9c4db8bd9150239d442a437d93920ea41be46a187de019c33c88268c4f019c243c82b150106ee033803f0cf235fc3e3921d1ed20b2c2b9927106ea29fa0dbc2ed14ad069653e93ef1355034653e90d714f1019e2b381b70376019c05280d10f760694779862703d6121a313c567014a11bc3a844878ace019c05280d10f76069438c87110dde06ec2438213036206b43aa86f10eba10745388a771502417460a8c92890f159c03380a501a21eec0d285730e321c441018db0834b15b42b38067073206ec0db80a501a237cc3dd86ef08960fdc2b981a50e3e1c4424393891b62135c2ba8203036206b43aa879500560a8c31383991502295c51f8dc514f118666b98a5a890f47a46638f830ea9112e6f981eb07ea13747259549212506962b38067036e029406887bb073237cc2b981bb089647ac1fb847902de471438787210fe21fcc82b802101ea00240d68a711b561a8a068c56d0ace019c05286ef01a21c646ce81bb090e06942ba8ffd0f8a1f2c1fa90f51b9631c430091e92b12186437541a58ace1bbc4a6856700ce029437780d10e3206947d48619883a29c45408d8714f906960db80670ace02940dd80d1090e112c3e581550e320e6437785e114e229cc53b8a8114fa295c51f81a519260bb46c38ec1139a271c20e895f11ce1a8430c8a248f971c644688b630869121e0688067090e1d462b380a50e323e242fb8b670aea50ea243c56700ce029406887190ae615d435a444b8ace0e6495880a481a315b403386ef0ace02943a8871f01a2208c87a844b19be372c227809114e62a0475784871399112e37780671b22159c1cc880914e103460338567014a1d4438f844b007a1bbc1cc81b7104e03441fa81750ae615d4388943b0f9618048468d9f005a4e5431392288f9736443e5880994ee29f452b8a790d8206923e5caa71546296c5218a9f05da1b048f647aba81e189a20bc41708f11d462b3931f00ce112c01e86ef0ace02940db882702f215cc2ba913508f2008438b870f28761fc43f995511b56396a225c56d0ea2019c2b380a50376208c22587638e3e2342225c56700ce0e640dd875107ee208c37780a5036e15cc2ba8041001e083c6d08ce10bee21ac22787f10fe600841a1876323d209dc84c81b303ce0c6c02f860114e215fc498892f1686245c4e6844b287229bc87b8ada8ec717fc787813f27391d460338567014a06ec0db8f97104d1bbe41480668dab29cc53e8b410d821f8a033c56d00cd1a2648b8a710cb321cc53b458597321f9a033c06714fd07ee5d58bf528ee15f20f7d02329d243ea0c5c7a50315019e033883881a706c4109406780ce034c0f7877f1ca507be033876301a6159c0f78a7114e61f9c4de89b7175625d44e081bb0b0a29dc53d8a79144a54f480184dd0f821454ab08e5316661d749b7888f03f603e4583809b20f9161626e87c1007a55843ad85751666433424ece8b26dd07be2b3806701a61f040db876309ba209c7c383d5007a06ec72595610eb6202c129922f219a15d49b78ce11d1603e4227846f0fce26dc4de88e9122e1a245388a77283e1b52069ca7300ce06dc3b181bb01a607bc24e88230ace07ac6cd8121245a29c43bf8c3d0dd610fc2ba84372876107462a86011ef646dc0208111029236c40bf833f03a24b7a24ec0d303de) (ReplayFast.packedGroup 6 0x1742b4800e9ddf19544ed89d91886248c82f90a70bd628fc04880f906c62dd445b83a512d606c484a4eaf9d2a141a478ca79073229c453a86030caa39d45378eaf0d4a150c777892b173a23ec4784eef8afa15fc20e805f063643e43f987f509753abe3018e8b92be25744918b9d11e139d63018c299a0e30a459f4e679dea106438a4e5d8ee237f211dd5410b8235cc8d880b1047612842d94e5b951a1d7c5484e0b9c162a7a1ddc30b060e04dc14683ba9caf13cc2be486f8efe4022195c9b511b607cc1a989bd130a1bfc3f08331065a0594364870503da30fc428832b01320274762883b10de3eba729cbab1ecd392e14e82de9c931994753859b0812132a148c291049538ae2b094fc9c3f180c28b470396fa323c22c8d470cce1c0a6c9cd930e0937be85386651e01354e3328d528d631ac4a294d4983e60d2c04c8d4911c6460a358c7f30d6212e25a9c55b16a53716015826912f936c62db8dab88e216ca381c09d16961c1438187a51e5d192e0a8864a96d32da415e82468c6b18d46f74d9f88e210548e74d9d9552185c5784d9b841e014a6ccd0ed102d35ce1b78d1d1e2605bc7aa4d6b88e2343c113853326b9356e7798d45a46e1c5257ec1dd0dd2007425d464595fa11d4104871d0bee1514911800f1b964884abf45938a1a0c7ca0785930c890cce52e833311be395a673c3671c291eb626287ad0e8114860018047253a17ac29084ca99bb196c3288a5500ce291a488c9111ccd2c0e3ff8b031e65331e77984751d521c6473681ad04664162656c81b102e39ec53e83d50f2e324e74990149907417c4fb4c7990ea2a0a465c8cb0af931c695c8ebd223d319e53a8a7718a7181c5404bd18ae643d41078ef480a725b40298fb4973315cc2ba800f04063bd25c2ca8114ee2dde3038bf896db003477a4b638d8229f2592ca9d14c615f258ac3a5073e05d48384b0d87aa0e7c580d3c914ad0cce74d940506652b6e4d98aaa958f2a542158ada94d317ac4e5ca81138318345384993a7923a6a4c3d4b913b6237c9038a5692ab4704067485b90324ffc4ed4773a4c60e823b4d52307fd1b465308d0714b1123e2e680f701e616540a58fc0802300446338aee88671dcc8af4011890203245548add125e36040088ad3105e2bc48ab87710db61b8436286c3038e2c8c2c040119b022aa448a892f0aa21da42478ae500223d745b687730eea400c2198580802300444978d81036a07140e38a1f0da2295442d86db20061604759843290b7234c497875d0ee22bc42be86011e4a204442d83a9160200523b4caa9125e1bdc0528769158d2536058937e9223244461f90b69297077c0184457835a3bd2229c45308ae2c220c2c609030924ee5b587db22fe0a0c10f932691cf2a7c55e86031591231e2b7943b063122a670f8ac515a2180c55344a1894200823e5c6cf127d090e1b480850b9a46943fc823704860cfc3e580f690ff17846a748739e6e02144078ea5087a1652423c7211fc52026832820917aa1c8406e92c28f9755447aa47698c0615f23a8ccbd0b011bee75e84e28ddf3e0cac546d588d610dc25a46af80622f746ea469b89aa1d4a34ac69500ce1a6a028c06700a11936326857e8d0f11bc2aa84b488971944225467980b6003a326ce1f0c062b12313ccd71571137e6e8820911b101861ad82eb00c113664ba913317b21b04a5e449d8e361baa225c9b7136a26fc5d58c3f12ca15f485a86a5083a42a21fbc08706c622e418e831b0dce05442ca43d9a33a00841c1c08706de173492880f686fb1cac94743358636441404382a100610ae638c85f724e10aa653491ab146d098e410882302fd097e3e087bb08f5056e03386870b524d72090c1c9157104060ad8159065d03f61b58e5c81932aa4a938adc80cf019c41680c881a328fc53c89eb05da1b52064ca7f01920344a7680670ada14542b3882b0d3e204c2f0862714e6295c53880fd14f61f9c4db89b517b230fc0f7895509b229bc2ac8e49089e33d4326859a81fb00fca76803d00ce19e43e0909b07ee112c72595610eba505c3f3849d136e2f64a6d40d1819203442b680670cf207ac4158101036e04842b38a8114e6295c5388a7b00824bf43f38797136e26f44da8bd9130a07bc11880fd0fc2097a07ec56714e21f9c4da8c3f136e2f6403392fd0e6e19e434f88130bc224fc35f8a792ace55c49fd8a2522b22f6481180fd03dd07ae3e18f68836f37cc1f981ea8203137c3b440d1819206dc2b38067105641bc2b68a8101a228fa07ec9551176225c474893f0d921b2c41d82631fae3eec080955481a329cc52b8a7114f60bb43f389b7136a27045ec893f11b630fc81181ef09921b24365883b013a33d407e8f7501a106de2b68a3f0ace019c064882b20de19e46f983d50ae62a043dd86f70e6e204c2f08a7314ae29c40db8af5130e0d4c3f389b511b60aa43ae877114f20ad638e8c7885530bb43f39349136e26d46af8bd911d230fc0f790230992200444b89930766218c46382b50fb60b6c15582a906690ad61768fa10f720ad415c8335872a3f5c19a41b794e60bb442387eb136e26d45ec88db03de3a6c1be81e9013a49c48028a788193032453f40d18df64c4c19a40c98ada29f453986270192295c3b080d114f61b1c3cc87e7269226dc4c78bd9127e35bc1c18e2081a3)) (q (ReplayFast.packedGroup 6 0x29d4539889b13b62ffe49793329137436485283d511360c8c59c489b947e4d147ac48098732190c03d8a2506e20e6432188291d3a1804404889b122642f454e8a9915522a145ff8cd4a17b1c841cc864310523a74405860114ee29bc683896112ba36044978b9d21ee15f4677922a91370e6432188290c02542c74e8e4687ff0e941cf817507fd20261cc864310523a74300889b022a542c4048e4794e629dc6abca6f1aae29ea404c37110112cd63d090d8913729c451f839914ea0e643008643105229dc74e889b1272257c539859d0d4e02440c08dff2869226e539892317560b941bd83990c02190c4148a771d3a203c405807b0afa3e94801841d150629f42f585e701f212f427687531c8e41ac3cb8b351bde29e404f842b11352ce65398a25147e2ce44f54e7594f229bc73a8a74a153325c5d5909b92be50d2482c9751756555a44dc923127e17ac2038107113624148c78842a1332a1454d8a9d1532424e81a8d37191d26864d086a4a12329ec51f8a7d0d8e0b94696508f85ca561a846c02d11de42f41d0464d988624bca4d864d290142261b1910103ba25fc88588b90b4e02ea83ed149225525fe1b1910b007605e44bf506f843254c2836d0830afa455c0368063211141ae13883a4a09f181c8148dfca09b4b0c01d8faa852315ac2b4800f08824a1a0e6c1cd0522518a825d0bf017605b40a950398082083493b87bf05a140de1068e850e2140260b686bc9ff31bb437581df088600c27fac2a103c53f9e4d291649e031eec78091c49faf00fc3de91429fa30a843ca4fcb8ffe2bc27e0c72117313ed63068aaa9f5f55445fe4d0b8e2217dc3e74bb1987e2e7485289b30b3d177e2ca85650bbd05761ea815c974b01bc0e2834b05ca342c5d28bb09f2f2a943068ac2963b3f7c58e8b069f13019c5554f6d93e2283c5438a9921722aba7b4c7f9252a3a527b3c3611e25393e3cb8e4e9eb72efc73d4f4d835a084a5c1d0a51706429a622c665188a42927a5c05f1e5f420c5384f2595063c460338a749e1f0fcc1fa925300813c067c1875a9ddf019c77787550ea648bc01792269ddf019c3c08783244e48bc3ad4d8d8e4e3f8a6c5c82f14ed32b640b82bb10352dce3948c1896771544303884c92df199485d8cac91e31c944b3844121f212ec35b8d8d0b2916366df858d24e9231e0938577832e054a19ac03f07fd053e21589ec80f7053c2b8807b14e50a4e1b1831a80f720bc41482931d3a053c03d83c1150629d402e805707420c6c1ea83632b424292149c8290ace05f20a7c8f10782053c18d87f50669053e0a791950f161dfc1e0829307321d74414882f00f6017c75b83a5074252d412983d5001a46e40eb81b10fe61bc45b3841d0aee2dcc42d8a83286e20644ec898b1fcd216e5728abf15422b2ca1b860310b50cd603d83c10a8e00740a791950efe0a4c1cc8829105e0c6c84383630fe6075c374800f0ade106474e8d5b096e29ec9ac9437135228fc4ed8c431a02362c64793668527053c8ca83c111e22f743c48087066a421c3fa86e90b29053e414882f00f60f04405896f24aa053c6df82930632164c3f986f511e1053e3d581af0526003c59d814f118e0c6c3f98e8b882a1baa59dc08b00620c6c864850d0fe61baa4b7c62f02f9231e015814f219101ee1e0836f063601ec18c8f310732020474581af001e0a4c018882f1052231c6fd8eef1d3a3c0401d8275162213543a98797102e0f041b7831b01023cc41cc807b1d160c640d782931052231c780803b04ea2c448ca8601105e017c59d89db125e0f041b7831b01023cc41cc807b1d160c640d782931052231c780803b04ea2c440078031232a143401e84d50ea61f4478487f10dd618044178eef1d3a017c4b74f09a0ca2f4c8cb4f018246548c1ff83a09ddf0dbc18d807b25f53a2e1e08f0e9bf720a454148c790522a0c1e0836f0636020418c8f31073201ec7778293006206bc007882f1052231c74e8dfb1d16465c08a8275162254dc26a87530f2e3c041d083d510393c0686583d702453bbe1e09111074a0fac0914e8b87820dbc18d807b01023cc41cc83191a26151c0eb81df17ba003c8ca84390a061bac38c910b015a048c1d0906d07aa40dc3a94dfb86de0f047988399105e0c6418d807b118e20a474e808113b6277c621896511e2344c4bc854703ae2f7400791950872180437587192936442c048859d25012cee4ed892f28dd25be4b7857f1535231e1b788c7236125be4ef896513b2248c4ed892f07820dbc18d808100be0c6441785eb01f20e94a919197035e0a4c13a95370062143428486a5167617544b74b3b8afe4e024b7c01b231123c6414882f078229dc54188f106de3cc418d839914e2017c53a86030caa3a2c6838a6f1e3e3d6459d881691e320a4541882f14ee0f044f588f11e0229d432a8eef0c024654784896f06c628fc788802d0056372404393e703c61594a758dfb14e53c464148a83105e29dc32a8f5b102e276c621905f1ef125be1e08319063625bc8cb80871e1f49b48884f0987820db4941946106360cd403f80870f0a3244091803b02ea09d48884f01878220bc53b88291506159c4784eef878220bc53b8829150627ac47886551d16341c5378f011ef2276c62185c91dde51b482f8a3e9e0320a45418cef103629f41ea94eb17c2) (ReplayFast.packedGroup 6 0x2a0c5048f591396004c2bf892b126224d44978b9d10a222544e68819099242147ea88f2960b1a8c459c9eb144a0d5c50446198d7e368a28bd2d10ada159430c8517105220b4411882511523eac4e68a81281640f44598271160a1d527d5c82d10523eac512502ba05627fa7d5c8a9125e1d3e9998a708a2f18642b2856d0e9e145c34792c1105220b4459c8a9144a29c484889ea8f9b4a9c56645178e9e18642b2856d0ae215bc968847b2152209c414882d1152145c2d980b9112250547328a812816273449788b121c21a8e53889eb144a22cc53a4517905a20a400f87f50fe23eac3e68517209a50ec0d882511c960b7c3ac802f09c1145e4548a7113d628945048a3f0d460d5c1728b67036a145a7d5c7f10fea20b4414801f00761f0c7d58a8114f622a49dc92eb25be29c2854c74f0cfe159430c856d14f61a443278829104222a444c90a927724bb454e8a8515462a6caad92f18ec22cea976d2df14ed42a64ff8a3915a242a455352eb9492284c99d8acca5bf29bc848912713f54ac616881b305320b8a44cd2d124ee447a3a7c5710ade1d3c348868f0b5a47da3a7c6190aca209c414882d0e9e42bc540889922d71f043e180408e9f159430c882d1052209c3a787c11502226653d946914e11d3e2b7847b228e02dc8b585b28c334b4430c889f25be4874020874f041e42ba3a7d2b1105a15942b8856f06e6226438c8bd316ce16943a752df8ae215bc2d5869129214ac630c882d0aca4b449828b5d040616ac4358df3263d18669688823174a1864822c20310d52e9697a847719c1186641192b1105a15b42b28829115220942b8837317a6560430c900b07e2288e23b80b90b6518665d2940b139a24bc4588b25144a43845118619208a27aa958c7f10b4a1c3a5ebc9f3157e2a6c5448a2d148e2f5c508523fa47e28c2953d2a71545401e4179006a503195485450078aca15b438c8a7b14de29c49408a749d17180c7454d838efe1bac9168c3d27a601ec803489b8aca29c439394d50aca360c05293751136362c9588a24913720bc53b85651b06226a870d0e11449202639394d5294a0db440452b194ea4be44f5489b814a29d43018dfb0caa226a953c9fb15824be451a52a593f22afc56592f914654a3e5508d6f15452e0698282031701360e6c18b5d25a1360e238856508ea4c146c14a2394be296c4f492f914454a0e5418cef297219540be8a74a50329dc3018e8b15054986540934f14e113162629260858f0b1c7f9841716f1398e1a0833f1cc6002410a5121a2422aa25d2ca47157a2a245088a2d13e62e9454d4f6d9eda28aa068c0d114ad49e60a283a0a4db29b41738a3a816702cc0075255a6ee1762929cab10cca2afa211c4231579494652d8a9914864de465d52498b7a1c7c238883510421fe42d992e9255202bc1b9523f944e43dc5144a0d941628545068a11143a2864215930887472f6449188030bd60ea407c83a2a47b10ec379414f829e27ba2c9c77f1fd253242c94d459a8a1c3a91bc1eb25a251420c1c6a703061a92756ca2b1d5a196c0338a3a91c702641a88cf311c63bea7f8c36d03ba0ad4128829d1fe146a68d487f8a4634884968522b9d264b42914c5c106de1c9c38c80b123623d9c4b4910b0362554489a8bfc9fe307747f852239d5e141c2d9803d2479343e2de87251a1e11c475485330a0d488600693e29d17195460040a981523a2c007520da7623af4869520b83ba0ad45ee880d29c147ae1e48bdca3d302041b0831a8b27164c4084cf780ce33da8eec07d063d475603e800e8d0b1e2ca73449189224c92341c6830d09471e968856f27c616f475484710f8a141a8e0c36f0ba62f4a8d4c5b91069463e0488dee9297252c18c46d58daa11ac2af85331de546268c4807d02264e6c1d0518986de4a7a6d7c7271b5e385437884a9003d45fe39094d4a2d3003420d9230a2cb1c9435746858d0a0102596c7191659457e86985390ea9452613886eb226a434c88340cf9bd203360a18e6480ef0334067804500ed3bd62fb87151dea4eac8d44c21801a0024a1d87090dd908ee1b48f132362308411d4ffd8012337c7fe853d0f9d40a681487fea287173c41a4e9b8f464ca43ec4335807a0cd23f1c2ed0fc63a6a89ac7550a721d6272ac7bd1ca9447e2b7856d21db1d543ad850509c1432e1cf83a507fe05d444880410d1e1f043fa85b30a6a1d6a4d9c59b0b3e19444d9507b87d241ea6ffc5cd06de02140794cc386c63fb248fc03d007e0ff2389c5d500361cac9bf8dff0016475401e847f0a0d125678f872b258e4b34104913d02f207641fe9097059e330c38941a78d7e10942168d01181a1e8460989ab102e069c4ec8923131617ac2f3804f0a3e210c45f891f09961d7c24a8b5f190a09ea49dd4a30eea24ea63cc2eb05ea28bc03d8a6090eb2a54546854d151d00461cc864300f6004451248099bb6007a181c3030b05004653b83990c02190c4048a71002220a454188752666226e4958bab173a257c6838a6f102e52dc3cb8226802320241cc8643105218041b8950f0b8238548328c790732226c54b801112c2341a44dca750b2e226ca5b50bd951e30a456a489b93b2248c2f389df12ca276c6808d07151a2a3c35f8c13119e26ac28f840905d6197a404c3990c8620a403d860110122a0c5128a711d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c6a35ac06702fa4edc052871919111a5e2b380a500ce05f478f950b272d18ce8338a7c89135684617433394fa1e6c8e442c386ce41920b8c5750ace0294033817d09121c640b88bdd236e204437694c51b6905c62b380a509121c64319806702fa0b0c87a800d02e226942fb882f0bfe07a4107943b0ada05040a18b01063e4edc11188b314ee0ccc51e41718ada019c2b38489014a43d44178719058605f40b8873b0222010481b81d7272d05c63198567014a122487a800d105e1c6435a87e300ce05f432786950d2e05c4088921b1ffa054c15c8b01150629c402f943b10361bc479389da8fc700342b380a50e32019c0a1880d0bfe1bb434b81ad24360ae2161c567014a019c87a8719001a31840e8823d04062d74943886b092e1f3c161824a8913159c052863300ce05f4244882f0fc6372440881430bfe15b42b98697001e486c82293968fc7019c2b3817d091220bc31993970ace0294390806702fa15b43f190f5047a080c3e7886a8913159c24c808b09121a1e50690f2893300b46e49504891343cc2b3808b003a02942b6927500621224408831b063e143c28587f30fea06b425d8b6c8913159c0458633105e159c052800d00ce05f493a80310932122438f953f0ac239fc01e94a68933159c052806702fa15b40068499089220bc6618b0114ee2a0c3f18687007a2694a534687a6ba1f3c22784930e22311c3fc81e906921a1a3f1c06700761a5ca534499901a1262343ca451ea21a1a24cc567014a019c0be856d003a20bc2898cc3160212643fc834901a11a1e3f18a5c8933176424c868726b918ce2b380a500ce05f44a6881112c61bec01684d31b6a022c0078a0d0a022cb43194a0d86da2bea319c0670ace02944b186fb099e134c007894d105e20440be8db50ada17f42fc802d097a330c1fc8633008208fc10692b115061e5ca5c8a7913b2262ca63496380ce20bc2b380a502fa1c849cb894d0fe6159c05287190e3e204441795050792134c267808b001e0c742b681ad08f24c7c38b494d8ace029403385050df61c8438c8791054620bc3f98e6f126b159c03388f382fa4e5a37dc8f325721bea47bc4750e1d23ce29c87cf22e600ec7f043cb829a0a7c18b83ca8e0f267c6af88df1c2e1c1a448ca2505ca2242182c56514de29c42b785710ada159433a85ab10520c1453a8a831d1629ea44ac2cb04311c1e49889630afe1ab402f9068860b1a7c41a83050e322d9ca1d8715089e35943cb8d8314de29f42a8928311ee2772182ca71060a2a0a33ac1cd25a20da433a8c6f004116ae2d586f7039a1c1c44a80210cea28fa44ac5650ade4b4423d837118de2924417882d12a51c1e6c587069123282481f8a7c8e0f16ac53b8a25105a4b442b785650e0e1bdc1728a830f423e145048a5703e60d2c81f8e4d14fa0f547328de9028623bca1f8e5f1d925172383c47b105a4fac54145ab839a16ac8bf8a7a8b5729dc4178a77144a28240e680210cea28fc3838a7b0aca204c7c2834b05ca073401086750ada15c42b792d114e229bc53a8a8114ae18342d58a791e4622445b383a9036a34c484245ab885616aa448c71916ce50ec0d78b151ac91c1e4168a828ceb17042b2857106d225322d5c771160511ee3938c60839b0734512430594ea195473a41cd8aca145c0e6856d150629c44f58a750c064a020e6c1cd14ed07c67c28a64839b16e42b2856d0ae215bc0e685ab0b5a1a0433e81f1105e3f9c3fc830508f62c12182c5650ade4b44630867483e307c4390870683e3073433e86810a2e0c14398900703e10c160e6867d0d0201042d585710ade1bdc21a94790f7e23ca0f8c517008216b432785650ada15c42b792d10e622c1418281f108f70dcc97291f6860b15b42b892d111324b6c732924d1bd107c6582826b03e206cc49a93411c0507c658281b528760d0c54189a917ae276449181f107520e9407c8a6883e32a0454189cb1a5107362dc85170aca15b42b8856f25a207c40e68305112a20bc3988b05112216cc8ae847b0a5e00f401f853d066a08645b08a0d036635f41ff4a0d929224d41d090e7024649e435e493591de24d2448c0b9112205e499083a11cca42344a48935ab2a3b2244ac305039a1c1e393882f0ceb145c9f243058a2e07c40e685b90aca15bc968882f0ff20dcc63093e4839b07c42dc85170aca15b42b892d10cea1c1c41787f906920dcc101886b039a31dc3e7823f206e22541cf86a2839b4b440f885b90e0e1fe41b982030aca007c0e68349105e15c433a856d060a0b7c12581af112a432c351489591de4af4a1f47078ae216e40f886750dee1594968856d0e321c84459882f112a1c1c479911f04e21a8a479c82f0aca15b449a48958e4222cc28b85650ae219d42b692d10b6602e4448803b02f2225438b81b1074e1a8a44ac8b30f9e39943514675807a288a0f8c5170aca15b496881f10dee083c42388950e3219d447992e51caa20bc49aca0d144a29c44f58a6f21723c8a33ac67525a123ce968820f123e1fcc1a185af016e2d5c670489583e2211c45992d10aca15b44178cdf0b5e372c97386a283e316e428b801f0aca4b44417889506ce08046738b6903663b4cac781b503e201bc4648a95158e2ed4ac141f183e2280244ac9eb0a2e22cc1918a810aca29c42b68565144a01bc5378a7514f6) (q (ReplayFast.packedGroup 6 0x323604185cd01dd25a6a96948d0b3a323c04c89ec8abf310ca0643f794e622a41f7ca7514ee194472343d993d628241a88a3e80fb01f40888f570f021dfc3ae937507ee0f6400e855f220620b44b483ef0e4a26cc96890150c8622a48c4800f082a106477f84b50fea150c18d805f1b0a323470c8d8a991b2adc5558a99191a37f26c2cad11b0a51ba70cc65114e9362e53b86a52b3e25824d9c1d72aea3a4c9a0821887df157c03e8781220625a441681110efe1d741f78de9104e4b4480a864f11522a045378a7b14e6386c64743ef8f0201f42af882d0ac6440c4b483f726ea04447ab877f112a0fc41f788252aea010480a86432312003c20c841b0a8125a63e187c10e9a01041f8839e8abf157c3f989688abf0f641fb81111eae1dfc3ae855f1b1638640eb922124d615941d48a8113663f9270cd2d1202a22a454087ff139a26ce6218a7714de29cc53d84591365385e0eb81b29b1720b403e455f80fa20b49ba83d9003a0fdc03e81111eae1e043bf875d0a62157c7c38e170b7a17246a78a711152362c37491870969385e00e875d222a12ec2b28dff883a22a46d1c9d71b3b15f453849d791521bbe49789cd1871157e3c0807d07ee157c298937507b2007437787f51d2a275a6c5c6f1083a10dc2be800f125e47744e683a929a1275e3fa8821222a1a4444c46efa6ea0f6400e83f700fa4b0441387f50f861d3488a8afd043206cc968455fa6ea0f6400e83f700fa1e0487f87f922021ba4968882d202a176429884b5083211fc73e86ee8a63157c29886ef9f0e4b021ecc3f700fa4dd40888f570efe1d74416808106de25e44b4952f0ff2312c1ec92551152016c54080bf13ae1ffc0bc89cf104e357c3cb933087ef01f49ba87830f020d8c4b490ff220225fc885805b2112003cab6841b07ee0fcc377923687ef09cc02087c10eb501f67ab878107ee440cab68d8b06c633344b4831b00fa42226c5c3f70f0255b4881811111ca4b445418a752b4635f63328a729abb1fd435e4d31a25629c23b4c13f031a1da2472c27103ae37a49a083fe87ef23940888f570efe34c41fb85c5106934c641a8b011506021c3ae86390b8a16542b28a810dd249ac1d48801138e2e7453a8d29a14a29ca66eca831502330c4e08a7494b7284c32a8a1091cb1dfc0888f570f021d749ba8a5b12d243fc9ba8a5b235220d4a2988e515e22adc5718ac51aa62a52472d37514b620d4a2987f90ba646a488088e52112442c03e809106360ea440089cd188629d454190a714e523965808a8311ca34a46614a5b86920d8c5808a831502330c66e8a5b1a53183453a4a5ba656296a66ed3191541330e7ac8c4e95a72bc45358a53156e287447189fe82b7367456941118efe04440ad4ca3a1ca31724eacca905ae27525bcc0671505296e52d8aa92242290c55082ed2b2115d60e8946682231dfc033883301d715d48798ca301d63d5c0888567014a1c642fe8b790f7a4a5c2fb4ca38f06505c7ab85670ada029438c8ca30bfe13743a58c711aca3bcc15c85cf035a0104378818d1c31328e33d86770bf22de6020927716f10ae6006820d057132262b3839881d703ac7ab81170bf243d4643ce6525b62d82630c3d507525082075c0670efe159c075883298bb01043de88d0988f16dc6314bd7929e3c025dac30b0b0243747de49098b3615f435386a521ba061c28c88a1121211825ccce2d10e102d60588369004202d46b9937e96af075c9684b33804237fc1b785cd1a5605b42b58565017d2cb604293fc960b17343fc4b03994606ca57dc091214d29a61e4831a947b0d0407a80f32aa2020c0ca4a238a6e2d824b1c71f180a20b44149248929b1c7c2388e4f180924d61b480b118ba4b42494c47119be4b423f1c603190d09ee4808907117621b4014827b0cae3b7a3d5c56701491cee0428fc88df73f3c3704697a1c228fa343ca4919ba2912045c56701150cce2e6837120c9022e0458371014a05f42e99064847b29f4360934c82fb05c40adc0671069022e2ba8573014a05c46c8808b0e42019c007823d04061c443e78c77007615b40528721001e080c388879700ce05f405d8dcb15062c0440c89db13b2237c5ec8929285d022e052872100ce43f41b685750d2e022c4d2815b26ba176424f846b23fe003a045c57501161eac2ff92c50d0d022e052872100ce1bec199802d01161cea3d5c5751d6e1a1a39dca0d001d1a5e05290fd0e42173c2dc8b988667019c26986fa82e3159c0b88b330e760ccc1e386968e7705c45998567014a1c643c5935b21e90cce2b380a500ce05f439d872106663f8c6d243338ace05c41998a790c0229f453889eb144a1b04696473b82e218ac49a433382e22ccc19983c70ace1a5a35aca87155e2ab46ae8ab28d2f15cc2ba87ab03a6003a199c1710c561a5c2b380a500ce05f4199856d0d6a1c645e846b594fa1ad4575926d0e750cce0b8862b0d2e159c052806702fa4e5c3908e3f06661f8a35ac79b242105c6417856702e21a5c35a856d06d20294033817d0ae615d4007820f06860cfc056891f08f231dca3c46b58ada1ad23f1caeb14da2954176873a8d6b05c42b380a50d6a1a5c7e046b580ce05c434b8567014a05f435a83330e32295c644822286670ccc53846b580ce05c434b856702fa2bac5368a5505da1ad439dcadd0192) (ReplayFast.packedGroup 6 0x14b65268a41148a1a1c64742d78da21f045b084bd14ea29dc3038910811b016c393856b0ad2003c0e886f10b0e339c8ce8565052204445418a73011a052e3328a74811b52dc4ed8c4312d1016e04682d700b615940a5405b8efe2a043c08f570222016c04682d711da14b4383807d0eba15949e586390cca28b47c28a5e8c7352646fc94b68a5b171431c85690aca15ac007813f14461af42ae852d0a662d82511c27115f6050c087839f0d3a4b6c5114afb9cca321c29b92e4827f052409f906a91db1dfc02d883485af1dfc540807d144a023416b8a7102221d7447649d79e0a160a476d1bf11da27aa16bca7100421c1c046877f0222016c03e8f570eba20d44eb8a750c1a44ac4e689cf138e310c6af8b9d15f61e8416b90d90cea283a16bc7a105ad2bee4fc83690ba6064468e80f515f62ac216bc3230fb60b5c53d8b0d88ca3e14627881702d230ea4ebc75d022223b6037907d14e921e602f90828e0f016c54144b19bd24b4205fd2a51541023602d8a830efe016c3ae811100fa023405f8a7b14ea1e845048a3f14de07cc2b28a7321b2116469a40bf817e337212fcf5914ea272c62740bf89622a045418a7b14ea1e845388a09147e29bc4e5912b03e621344e6848325ed023602d877f00fa04447ab875d017e023420e825f09632a045128a8314f61e8453a8a71141228fc4e5912b07c20b940f9834b240a47b442689cd0d961b2443c892f11be20fc2c180452305097e3bf807d00b63d5c05f81110eba3372046c77f00fa016c7ab875d022202fc04687251e2a1bc40d7825f019b0f540668b0c84bf1d743bf811119b902fe22089670b920dcc6398834811b2a0c54094991602501c4008cc32632271c3d094ba80b7016c12f808d096201f43fc882d0efe289454094990eba044405f88a9069229c44eb8da511da307a372c03f00761f0c44c46e382de054a258c25f011a016c3bf8111105a02fc03e8f5702521d746d2870684bf016c12f86e50dc612c2383c8a918a22a0453b87250e0e29ea371c56f0dc51c1e0108a75144a29c45048a3f14de37f41a581f30aa227348f687070fbe24bc36586c905b2455c7d28b2098a32a0460ac8a914ee29d45128dfd182a1d3a258c25f017e20b4088877f0e4a0fda12fc08d017e20b403e81110efe1d7412f84b11bfe1bc2501ca8118a237f2488ca8114e6194481446e38ae24b446f5906e896304443c18f570dd207846a786d10f8211b45b091db09611b46004800d1bd601048058a6084bf01f402d808d0ff20d243bf8111105a02fc45487810eba033c004800d1a9e37ac2d58a750da2489c12f8b608da329ec5408a25141228fc5378e991bfa0b9459d85b3138e47b437c80912481033e82c84151e29023603e808d019e170428b40cf811a033a298cae3158a2b4455b8d5915290fbe1f78a72811b02fc2de87250efe044441688a900fa1d746a78f15083a368a02dc111017e01f404685310e4a16f46a78f15086e003c02d87f5221514c603e8675019f02fc41681110efe0fda046c77f022220b405f808d019e46fc1fb448f80be024407940cf905a0234088801d14e6033c53d8a7513d629dc504891114dd033e08880bf011a353c0678725105a01f43c18f151ca200fc3e08e8104e6209c3ad8eef23b612e2067c725011a02fc416807d02220fb46a78f151ca23da4960408d817e20b403e81111eae1dfc33a92d1237e1c9404683ed019d02362b8808d003a190c3ae83cd118e00f4aa384bb083a22a45408e1b139a24bc6ce40bf8aca02fc416807d02223d5c3bf875d0296123c2e6856b0ad2161c00786e30fe2003c416807d02223d5c3c0877f0eba1bc44598a73036a06bc29886d08dc729cc6a486d0891f20b43bf80bf029601f40888f570eba15ac2b4800f091e1b8c2c5858f0ff20da453986d11a92280c6c5c3ed1d25280e1e6904b14060fd44634a03904e0d1c94b853721a5123e05f814b004220b47ab8a0301060da42474a038ad215ac05f8781105a052c2b1807d02223d5c3bf875d140615a423e856b001e29cc3688d491b1602eca9c8dd707da20942a084bd14ee526440089cd188629ec70c904f1c7f323c5444dd78fe60d026c5c03b07ea209c3f98e629a931e5c3e187c125ea01045308a772932375c2a88a6e94c3043c7324a03801e20b403e81111eae1e043bf875d0de222cc53981b5035a06bc36885310f861f044118041068e4c84a4c8a7714c228b45198a0313ca24445134a61900227344698d9514ad14c63ad84e1007a14dc0cb903d079a049c298860102a6017c6a48607145e46ac5304d49945a46ac52f46d195c62b1450e8ad1152a24444ff45318a62257c5ec8e3e8a632a045128eb514be298432886d0829746fc39285c90882007477f40bf905a01f40888f570f0202fc39289670b9211041b98f150de215942b48083035e1654878814520d614c4258922708fe14f43ad40bf8aca29cc3bf8f57022201f44168d49010600843ae814b191a024498e80bf079a362c0a989cd0c0238fe5408e1ba932201205fd31d0ad615a400780bf02f239926c5cc4314ee428c53a414b8efe3d5c088807d105a35242e680830eba052c0a4813f0b2a10ec2b5800f20d62a04a4c8801139a310c5378a7714f642dc53a4d499a9229ca6c2c05b017935265378a7b144a27ac5048d49147d))) (q (q (ReplayFast.packedGroup 6 0x884ac991c11a5e0084052889913662a0430c80cd0ade4b440eb8319272a3b224d9c36f016222dc8d8891f1f5d22668e080a50b72564caa0882f06de20b444c80b1116e0fac8d8922922160f5436881b1074a0ea44d98af115c6352c57449b3950650dc2b8916c9133029444c89538c322a0244cd2d103ae09c44d98e8511321f4230cc57101af035c53d4221905e2a047f0882f04420dbc53c8a71073215c43b887ff139a36044978a6f08563d7465e858284433f84aa0882f06de20b452b82210e623b4c780895305da33f45788add152e2b943b8861899fb0884417945c844320b45418fe12a821c8401089350b7220bc52b836f14f229bc5048a3f150229c43b8842b1fce24bc46f822119fa3bea7f3ca81139a1ffc2b68570844329c42158d81125e237c7ae8221240e33f6048856d01e615c467e4fe582823a1a7f0c69f0b553f563d290ac9f9f0b3ca124fc792da437c02b92b7221139867308aa29f833bd4781803f00760834840843508223c52781cf031de93ef6306906c9f5727cc0378a9a9ed3360449786db0b02018c8024f518e42302a79bd02f202a441c1388da125ca01049908dca9e4f181c827873d23d93c161b08f309e0331bc9684325864a24fa717c6131c5d3bbe67092d09dcb341462b47cb85de1f2a57fcaff25a13ab68d8820f25a13a6e337915a9d2b3b648304e9196ae1bca743ce8702e61b42743c05902e6002a613c8610866071c37047b5984e1ed483b48d991b20cfa740cbd922b12f6e3f38bdb22b139d61a782e520a539be3da8b8e9cc7171c2ca4e518d7e4e2a727c3691225391e6638d649a6f34dc82f4e258666386e78f8b328dd3171418a81df0dd248d42ca4e1998721bb2695c36312d60ccc2e68085165a3cdc01080f3053e0e0c69580ad0062065441793949bff40546fcc363041e0cfc5ba8deb82f202ea6ebc2d9045d368e0d681e09b3f1c6461e4be58cda2f9205ac5c1016935663018d589ae71c9460c4d49aa8e30620d3c6550c062cd44ed892f034e15f269ac6510c1a407472e4d1da762046a66ec77503863d72661c4d5008531ce2de8bef003a1c7c23884b70aca367a01ac5eb0bce14840838035099531460ed8dbc989f3a1c61cc1d72029307e34080af1b6130560368bfa97af1fac4db8bd90c3e53ec5e04bd185d601a418547459eae3fe2251c7450e8e1e7c3ce84a295f710c42c14adb8d9e1d0a52fce710bc61ffa4aac4830af924ee4aa857e804f009c49d40b5926a02d224ad2930929261e191898694471f8488640cfa02a033a4b4c59712d1264e35f8e9a92230c8c4c948ed82ee3a42463c7bb17ad11ee006847a8f5b1b1c3d647078ada2f42092c1191dc9048e2b38fec80ff1eec3a9400f80fe003a089c113001d0436086800e82330464007411f823e003a02ec05d001d015e02b800e80ab015400740438086003a005c00b024502f600580bc8013002409246d18012048a093c009024d02e600480b88177002405d4667943a4acc54a45bf93de27cc84289fe8ae3272c53a408f8aca15c4968856f0cce0d0c1a09447040250ec97a8e99011e437c0ff80210e0e20b46b941ff88da16fc2d9408fa5a2199c1a181b106824bd40ff889907ea15c41f68201041e1594368808f11da065446380ed01e216fc01048ed8ae215bca1d92d10aca311c38348c794fa29fc4598a7b0fd61b1c9a689b491333d5c89a41ff8cce0d041fa857100ce0fb41a192d1288e3a6497a856f287606c4100820f03d215940ff83190da21c1c623846d0b6616fc87188c71166190c3fd869114f629fc3f589b7137a2eac4c284c30f9907fe333834325a20d0497a83ed0ae215bca1d81b10402083c0a6831d079a1fec34881ff0da229fa383d26f16cd1b46702867483ff29ec75087e903fe26d2348c5872269199e968857100ce02dc33383ed236606c49278e028ccf199c9688565016246e4058856513d629c4512806706b61a4441586a28d23019c53a8a77125a4be2333c5a725a2159405891b914fe256433a4249923e0ff41678898848f074412382490e52007a2c5c5b30d221a3c44c45878efe2a02213c60b084e31522b5ce25199514c67b582e51eee3b521fbc77f019a20e21f7c03f00761a540f5415f8cce4122066c1110efe1d7404680cd00fa2a045418a7b0f4229d453989cb0cca481203ec75d0efe044403e805b011a1cdc066882d14e222a40af825f0ffe273449783f7262e0fba1fbc57f16923ab464b89f11d5a325c32889f284bf2b145688651156d057e4548c3911522734497815f147214c498b902a82bf2734621892f1152097c2bf815f145e526c037931713e9057e19189d112ca1a942a489cd125e15f44e8896509e61a9c2bf89c711f6310c53a8a73205217ac8518fcd21ba407c265815f01422234490425f939a310c1fb93172b3903363bf8a8100b61c9ca6a875d0efe044403e808d182a016c04681111eae1dfc3ae882d0b72339c54192d1150215ac13880cd04bd15ae580825e8a5b29bc16bcc532069023602d82910e4e01f408887831eae1dfc3ae85650ad615a48ce800f03a21bc420e85870b1e162c6738e150692023441682d715c6294c54a8ad113fe2adc2a8845901323f1a16bca25003e0b5c1e69499118e200401d89cd05be237c621824b03d229dc296918315b618e64f5905f14e5) (ReplayFast.packedGroup 6 0x537c6534aab94e2180c53a48f38daa20bc3928469126612044798aab14e2180c5088ac1187228b2479c82f0e4a11a436a893315063d4c24088f3155729c45668a13187228ba499d22d0efe2524375915f0eb123ce8df85d50daa20bc74e84690e4a2a0c61789db13be24bc6218d0112ca29c442d8a2b1556283c5a8936690b715f420e86a524fa166a28dc9df12ca276c621892f0afa431c86e8fa5277a3b5a25ace9d003a12d455d8a9d13ea2ab4517851b21b112d640b8b37102e276c4ef8c4312ca29cc352859b0a86113c25a841d1b391df623489328dab11a441788f288d31c9403d8469189205c2234c7250d0a45941e48469199a01ec378843716020c7c8ea805f083a2a0c7f38f5312f200744178d4f1a1e216c3be94b888d31c943429165005a25e400e81d71ff220bc36a846911720d8c4bf910b0b7a487a234c82f0e4a01ec7f38979003a11a47f68a8288d316f423492229ff301ec39286851fce075c8b283c912f2475414981d7150601ec41792d11fdb2c0474e95a10c653f9e916877f1fb74ec437590d3087e10dc01f90cd1e413f1e7e38e5c9f9737a480a4fc7a39627326c1c7191b051f5684287d521053c3e2b4901504e23c8489a8f0e9f5f0d8c6fc8fc69f2b05d43684f27a02a09c4597906a9e431d543ac853909c13c3e47786189c131c540d88d448d3b0e7c58a83ff05961c4230cd2e5073d0ae601f803b0d39035e15c857901ae382454182b90af2035c8df93170c323c7c53a8ed3873252c230cc0a50c3138262ea8ac5014a0e6478f919b27990ae641a8a7112ce0dc42ea91bf147e11044788a830e4a38247c28a5718323c5437885652b2a06bc44883ff162a0ae453d4e0991e2289269bc2e51df1035e5418a7d1502183469e89c7173a42ec69b91bf0baa466c06b4d378baa1c945e98a0314e530e60b88a751872314e8df8a6e987329dc5418c3916a229ba61cc655043a26a44ed8d011dc229ea5a8c5d50e4a180c541865505f208742bc817105de2f4c501881713b6353c4978b511e29280e2388d6b26ba036c4d281fe8fc7514c41a473f86da385239ecc390de1128e04b809316110bbe6298121824216945394121998e1fec41a87e3230234dc090815b00ce331c53b84810dee4fd453a8a7d05de28fa0adcf0f2689048666393f514ee1f8c7a991811a6e331c504812114fa1e5c0ad8a830ff6019c53a8b7f221e393c0628a71139a27444f58a03125e310c4b2841d0afe47d435385430186382471d415b8ff625ac7698363106a29e451280671aaa29d45a189cf1bf9048666387fb1a6e16948c08f531e42019c5758a550ace019c0ad83991f962aa452b93b7139a273c1768f1f125e310c4c789ab140215fc09086cf0e7a1cfc03184a29e43331c69b918114ea28fc53e84810dee0bba769ced3242935fe01f803b0d2a35fa780cf0f2599331e6638a809da711048d690149b1f2a1c55b8a991b122aba69bc5a514e61e5c8c08f951052019c69b42ef8ca237f4793904f139a0bc41778c431d76166a69bca7d14ea29dc5378a8116fe031481a896112be310c5ec859b1b1e113c7798a78922b27ac69b82d68e770da458246ef8de206b478a45a5a3021f8c3cb86ef0e1e16943fc46efa3021f8c3cb8a7d0f3e1e7448a8cc71f2a019c416856511524b443888227040606b428b8e6d1b221cec3778b24998f20a47ca49159ea637ec7a98a830f2e46041b8836f14fa1f8c033882d14ee282448a87110aca331a742c92b187e429a66cc05f19b134ee16c877919911f8e7a987e28ea325d45d587510dbd1f8e54188290fc63d4c5bc4d2f8856362430f86211a5e27346c08f6919ba2182697c1ef204621b47b48eed0cde4db2669d05f14811f8e3f18c53905a3e523f1ca7d23021c6439087e314ee282448ac91516ff314c53a491594f22a046698a248fc7460438c8d2f0e421e743cf8a770e7728246c88a810e76181c53a473b80421bdc53c8a7514de1b043f18e5d0aa229c44e689d1070624544b289eb206a341c790865716fd0e0e1b785cd07061cea61bcc3715c934be53e871f22dd340e0588f13221609c497281ff25b614dc3ad4c81885639aa533c7190dd51f5602f87d49157066c96847d587520a4a32dc72319010abe3ec87df05060abc42040c58ca2196c792407985ce1f9c4db8bf517b215e469d919f1c4240843ae87710eee29e406281390c260c3403c8a74818b0b9c3f389b5187e26f448b89b711d22fd44308865117622044558a6700ea1f5406290d494cf0b9c3f389b717ea0c2418683590396068c86a407580ea000453347d585ce0d6c35483071076068c82140c588a2101c3ea80c509152cd659a8d03181914be22087250b9212ec25b852f1a91302e3918c0a99fb1e9c3348b9e97932e9c4ed8a73150633f453a866521b2429473d879707aa30bc5e48e931ba608fc1094cfd950632c44ed8e771912295a658ca731506196c336866f14ee20bc5408c8914ae32c44e689db195221b40f78f8a9963196c53b8cb106c639e40914cb19886237c32d8a771912295c51f8cfd0ff2174c4f58cb10132113c88d920699fb0d241b794ad13d532f638c8565238d2bc638b83470f8a4bca571c6511fb6428a4d9c7750db9238630394c0913300bc3c491c28b73238459e41db83b6092a110c5651fc216e4417836f105a)) (q (ReplayFast.packedGroup 6 0x102c45680650fd626f448b877100be06d47b98ff714f21ebc537440b97b2467c5fa8067155601e45b8828b075e200c71484fd10d222b4032840b1f7d01e61d78803233e1d743fd82f91d4215c43b88a790aca2dcc539807914dd2b064a9893e9557254453f4a5b8aca3e5a50bc6bf155d28168be8212930f019c5ec83af0ff6261c55d8b7f1005261e5ec83af172229da4a9c28b25ae01924a8c8e517b20ebc3fd8a8316f2200c4168c6691e72cf40f9947291cb1f8c47285c517ea2f648cf87710eba29e447983491c2a3e12479c2f916e206d43768727295d0d361a6942b1cd100ce019810891cb2f643fd83af10062e143f1c7e317b21fec17c837b24c24dc405286f717ea2f641d7837b14f23c8c8cf8e210eba29f453386ed036a4ec46ca93d30692514a3f1ca750fbf29c45ec83af2109019636b80648f5f11042e185950c02411c379479d880e179c2cd84ed081a147c3bec4311e1a11823b4d1b1212a3c4a36ac5c91bcd1ade42380a48ca70d9485f45498a92194c35246b1a29a4b42325c185012651222fec7e717261f7a2f9c6eb05aa1e4a2dfc4611e1a10ba2a6c6c505e6269a25ac5490f3a4152244c6c110d221944608843080a3b2c3a3879f04c110d605892d288474f5c7a7430f801a3c82124c29f12a1083641a8249019a3c7c639801d0e3e23cc2e78a83061e1e5c7a9871108460e6487a83f91b0a083494b8c5d079e17f42fc84bb0d7605fa211ca830492033478f8c730e3e23cc2e7842317910c3e12480cd1e3e31cc38f88f315060c3c1e689db0847310c0a5ca73029656721e6c489102d0c3e54183990d61092606693e4831b461412488ea82ab189c21192530cca153456240eb8bd61dc43ff89c7173a27344978817103632b43d38161160e247407584ed084a132a075c9770b06011c7c840d78e4a016c25a40cd8e4a035c07580cd1c0a0dcc0aa89290da9055623480cd01d6035c7028373003a2a0c7a9864b014a2894540832314fa29d4538860d0ec234f44e689c71a022e745048a7b0f5e2c32066c0d701d60074234872515060334a598399031a05545148a2b145a486451a90bb03ab3134895418d958a2adc57490bb13b624bc6218d6928ca389c454841d089e42820aaca730ae229d453889eb14fa325c59b90ba819b03ac06b84690e4a0334052839902220f3408d849d21c643d44a481d5276210fc3aa80310bfa17cc3df8153106a063462e40cd81d62a0ca588469086a0c8c06b80eb0e4a2a0c6a784b51e2a1d740668f57083a10dc08980430cf241ec62e815507d60e9c1d0874d07520524779817f089e193c45986b7061e28e45158a2d0c1a33e2187c5bf102e32b418746b7954e2a646b18800861f1adc40089cd18860c3c4f885a30f4e365a35bcab713fe310465345bf93b627645ec88010b7e0c3c553443581d6035c23483730fc503ae06b801d08d21c9454188f301d63d4c21a80a50732192c358ca571b9a276c62180a51962567221ac0eb0e4a11a447980d7003a10d44a9864b8e4a35aa21aca83086a12266be8a74886b03ac541846901ae1c944798488821b2b043068aa281d711a441a872508d223cc3be80d7003a2a0c2e78769021a075c81b8c5d007a03ac38a8ef3086a1ac42d981e90f2e02444c38a3e81d71c940eb86ed01d611c46a7410d8e4a11a447987691602035c00e85cf14061df4a298a8321ea356c227846b08e211bc913864b11ca0c7c35b81df0062043402087bf047e1d543ae8a73150215c458087ff1762271a472c31523aa3d5c37646b7803a280c35b464b95060ea4188864b0de21bb4248875d1eae05246ae864f28422b4a35bc31f03be4ec40188afd0d6e1aec0a947698e4a035c00e85cf140611a4479877d15060e6488188e51ab64b44227846b00ae01743b44a038ab610fc25d4769a2064cd434e9523074200c410983d50ed248540a987970e9a180424e841d1032276c621892f140615f47208a98940715f454c89ef1d1e290a479d14311711df602d87250dda1bac0ef81d711e610fc0188437066a1df4881899b82260e823bec0d707b22a0c3be8a5691e7029486993ae8efb2c045048a3f14f63d6477e40d788d21c9406b877d1e3e016c05286ed0dd610fc21b956d1e424ec4866803f21a51df623480d70e4a1df441a88f30ab2269475e846f0f7a1502479c77d237e11a447980d70e4a266c6b286ef150652c41cc8d4f21a641cc109499b8efa1c948df846901ae23cc41a843508d617543df8041031e52cc1cc8d4f00ae3c54053849701dd10d66ad87151de610d461092911a9d23ce06b8725106a089c2388c1f0f7a4b8a3bec46901ae1c9436ac05b014a12d637686eb129210fc21b8f2088d31c9454184690daa20bc3be8933096a23cc8df899b144a280c50b8a5b140a34dc50c4a03890229c461c8a7c933738143928a0291e738142de872512663d4c417801d06e6343c53b8aab15462a844798d0113352aae392882f12663d4c2de8e05003a343c53b8373155624bc68087cd254a266e36386fd089e3abc2d984b90a0e0ce42a1855524c60e7c4a486ed0eba266c9004aab93b629ec40b8655158223ce4ed8ded14e912d6541872508d21b544998f53105e1b4c2408e9d11e622cc25a8aab1576284c54e89f5155a28bc5a490d91bde182c30789db012624bc4698c43176a) (ReplayFast.packedGroup 6 0xfac3e44a1785ca512a49dc343068207a4603476f83a607641b094e522151db63b7876d10c1231674f8a1b1f4629421a9c7e1136a236c1a9832b14462e6245ac3290b3d1c4e5418e9d296e276c6218a730b3a02444d589df12ca1c4ca40949b0b3622d430190350a92289c4ed892f1d723b5a45ace3f157d1c4e38980cd1c451c4e1b887129113384c5504351942e2ac2117cd8915a908b60f9801306a224bc45a8d01045a08bc6f882831f7904ce1a8899f139a276c4448803161e2314099806d127528b653d87a114e629d45048a6f0cca07cc22c8d928197032c8534a118d7e2f0a4d1ca77018a29ca4c3cad922662b9a281d1070a060c3a4a8c3431bd60cfa460d2f5067d14a63ad853721d90f6e3918ca284ff4a7c018403991d20bb45878e6907b63bec81890530a523b0c01c804b118224fc6e7839504fe3eb2489cb550635231640184c907711a0681d925681d718343b890290ffe271c5ce88fb19de03aa33ec67d0d02010245fc78109aa4ec243bc67f1b624a2496880b72595217e39187df88e22bfa2f4c36518dd176e404836d011d14c638d84710e2a1bc40d692d0864f30fc2ce809d173a2f9c40d8cad064e21da284c3631f5e014c88542c79532180c556414f923e0ff416782c6802f0fc41cf82690742043c01884e91bd2046420088bb02e603e42938df300ce1cdc58887530f2e20a441588bf118a18046df85090a1a4b443f389b7136a26fc4918c3f12ca005c5658abf156240d42a48651216a11842f48ea31215005e6f492d10fce26dc49183a101f2005c54e8a9b185a2a6200bcde925a21f9c4da8c3f137a26144db892317560e7c13483a101f215f42bf805f0a62421c18d80170bb61f7c1bb814f03ba36ec59247df868e0d7c83a414f8bb60ddc0ee8dbb1d2a10ac0a78a8919a62a1a00bc05f06360d240da92d101821f7c9d281e30da6454c24084311202241c42f801714ee244c0f68b89107607cc0228a452146291a489ca0f185a2842298c7e7136e2eac2be89b5187e26f44c2892312261f7c57a8951155a292455d8a2f0e0637c429886bf0d19254653a8c2d14e5244e3f389b7175615fc4918b49122630b47d58a2c922728ac67f89f0918b043ca5048bf905229fa45dc27104d2046408784d5006122a601d803d0c320ffa3efc34706820d9483a47af9f4a027474246a99c662a0220bc70f2aba105c4d146738ce6363a343cb0f0d0e205a350c57123c919661e683992971097e41480671502097c53a46538de210445b3425f8e42019c41687bb0e22080c9688653066620a445483711226097c71e870f244e01fc3ae8a73089e1ffc4e68c43216a29da12fc06711521eec387844f04be363c0338659153a2a6c5428a9f0ca2396232cc7bb0e1e113c03386731db21a842be8931122e1962350ca630856194454446738b3633e449c8c4314c62f644b08d0715123974546425f91522adc12f8aa7158e33e2329c8291502019c53a87bb1ea228fc4f587210f7620a4388820325a207a4387844f105a019c53b8a7316fe194482f86531272310c5128bd912c243f46838e5d14de29e424f8ff08ca7194470e4623805e3e0a2f6c61f1d61102e3cc8d50875f4b440d686ec8727044c0184391867e194c1a34357a27a073c968430da34a073c80a42db80420e0a157c82901990a0691682810d0a1dfc37593b11fce14049e98dbf2a090a06a718280834720a40d189330ace03346c141a38efe1bac916807b189248320cfc0b725b104e696c8716825f4b4420c84790a6a253c7eb41098fb619cc35040fb875201aa063c2fb0fd501e63938075811a1bb40e8901480cb0a0c15782db118a246c43684cb01f6195c2f64033883a1652002c07912a223a45fa8bd9075e0b9c8cf88031c4240843ae84fd0ee200cc2bc81090bc2184c0028d95061a218c42488691106230403a835b018e0d5c5778ad914362dcc52d8a93156a04ac7ef8b82800b04245ec83af00f24084401919f09fa184c43488ad05ce24fc032800515050426019857917b20ebc03c8803233e13f48108bf505f20424097821d06b2088c714869f0c4504be084813917b2467c3b883af1006408471088e9025d04264a88fb700672f644a8810900f22a940f788bb112e456457787df075e467c4748bf505ce00140d1830d00d200cc49f8393072104263ef8bd900f2467c3b89021075e388440188e9027204245548005025f068c09794590816067c83c88be83472f648cf83af0346200a084c13917b2467c3b883af100613f48108e2111d22fd4173915903de21a444b88bb115a102c019830906b2072c000819f184900ce5ec9159233e23a41738069127e04240b0803282732f641d780791006467c27e90211c4223a45fa82e705f23654186834906b604e4750884910d2219444e8883118201d4034893f00660f541c993ad1ba2427c572439387ba0f7c7cc83928067534c61980331f31068e27e82e7158101e65ec83af0ff6019c401857117b20ebc4018bf500ce2aac03c8e29233e13f45b8828b10d223044748e210346102e1d782e707225164159813c83472f648cf8bf500ce261c555807916e20a2c1d788031c520b9c27e85790d3e188c49f81a31dce0ebc5fa8bd900ce261c5558079233e2dc414588031c5223a417384fd1092220c43488c1061215e471080750d52)))) (q (q (ReplayFast.packedGroup 6 0x421469089cd138e274449788fb12ca15fc2be85e70bd615242798d07008e10140ab84311daa240444b891b10da356c265879f04b627f228bc5171b72087c4d1806714ea29dc30b83a90e02216ca4c8a79181203e42f588fb138e397242dc3a900ce29d45c28ccc8e030ea46dc89a300ce29d453b861710b6257c2918d07125623ec2f580f918121c04a4c485b8752019c53a8bd912461ffc2f385eb0eba12f407c8c0929324dec45c8ccd0dce298a291c3a9134636e40338a7514ee185c683852325f2314c4f545179b72087c4d1806714ea29dc30b9085139a271c4e8892f188623ec4b285eb1a0e145c4c189a7009e35a4380885a9ad31b4c4d18db900ce29d453b92f905d2340c82e90dd09e63b524c1c5170da636e410f806714ea42144e8896514ee268c30b8d07139a310c497898310b64be45a38d0393e246fc5434b478b363b1c8fa485b9456289c392885a930736e40338a7514ee185c10f89a3210a27444b28d070e030d8c4ac8a6e8a2f36e40338a7514ee145c51283630c2e42144e6892f0afe017c5c2831c8a2f36e40338a75043e268c53b8617210a271c47d85eb0bce27444b289cd188624bc17c8d0713064efc52b83ed0a2e1c024c1c3510b3647d47dd840d1d8d1c061a080910c2e421469089cd138e27446c0892f1886340447d89650afa3e9480190a30bce17ac2a484f3080a0d445588aaf02ae528ca24451786ce2d1a10fcdb90e02087c28b806714ea29dc2bc898328da2d1c1b191af170b06d45adca791f8e29ea5a3cdb900ce29d453b8a7914f6289450481c51f8d260e28b884d8bd229da380c51714ee16f42f4c6171c65162e4598b46843f15e410f80b5094317a4968421f9b720da462585c10162145ca85821f1a0636cc07984a10b1620842d9421f9b7229dc30b82ef19f650e44e289cd139e21346c08d011abe263c2a187db14f21b741778a7b141229f44c1821f16b6289438084bd116e113c5924517970a36e40338a7514ee145c702836306ce27ac51280d725f229f449789cd2251145e6dc851706c6023a6b1c57d00fa44725a3c5790ff61a8a291cb47144905865ce88fb1036205c65685e70bd605842918c3a9abb277c4b28d07150e146c5134b47968e0a4a577caef0149356e023812d020d34fe5208b3f1495349e1778d27287134de0d890ec9687205c7008e2681af019c06b4807858a085217fc6bf0ee224ac498892f134e2d0c4e68be905fe201a68ec25f1905334e3b889db13b236044978c4317b21b6c2c08cd303dd2bbe1cc811115de4f4c5334d0f95962c865458d531559262632a8d3f1cd1051e0a3819884b326244d387410e860bcc26384c104b22c822dcca7d147e29ec50482ed0b712f3635f8bcc99f324e46218bab13b615f42bf84251b3133c64ec892313b624bc307857f025a17aa669cfcd200932c67728efa994f0cd487642bfa52a0afa14ec5c90539328e2ea9154933b26044ce8c111be2264c32f4c8380ce1eec388870f08de11ac87680d3858a034a637cc731a1a43e46874c5d80ce31bc666831d18ba05341f691b3116e08547438e6498df465c63388eb10461d6c3aa85051fa1319e0d6821498bb019c666831d029a4e54aa983d121fe1f0414a91b50eb13136006847326152b865768ae715c21b1c3cc89fc98932de4413441388261baa4a7c7190f7637cca358ef31aca38f49138753129e1d6c942922f207a084a620c4ab0b29297e3b0898d139a297a61cc1431d0d30ce03e86ec984b0a4c1f68c091fca22da5d3c1dd0e422e9c7f886f10b2212a40734c218e420d9c94482090586056c909801f01ba3d444118344981f487ca38442f89ae4a5a04dc7e7137e25944de9171111e13cc217809b12012c0e98884590f2e303c3aa81e91605301e545941115952f2685b8f7893c32b748748aea8c5f18fc6df862f24c64964678435986b227825ded4e50685189e55b8aaf0c4e39747c449e1838a2ef214cc00b00a909ee3cc8e711ade3ce43ed827b13c109361268299049d2f0e13490c893ab1ea44ea4b339a562cca5dac7a7160d2ec603d8f37202a1e1c1078b9984e2459a5c9ca0d20292e464148e9c9713383c42044b785aa1bac25d84b718fe1e4a25bc6eb097612dc3c08f4481cf11ec0ee873f04a2007c07391a280eb1c9c12f8074970b46fc2e08ce70aca02d215fc0cd0e4a17242b28b4880b7016c787425183ba1c9c1b6824d04a20afc7f890d1199a30725bdc89b0aca03325bcc03f00761a5245acb6f187e22d25b8c03f0f8e49c222bc4570dd9131676f8b7b0309097612e8259098927ce4f9865113e926863b089a096cf2c343e092f496a3003c4bf921e9693110477f4b3784e24052592d2f5104620942a04ac586de2b12586cd7507f916e62dc93a285b70b6c439c5c910e52bfe3af9382853b11044b387251dfe1654148829c95fb42c4436458d8b1a405257acff5063d2bbe0888d1c95a70fb48ef8c08958b02145624ac7810a0d84562d2af20292b0601f803b210126862a889a119952af655e8c8314952afe2ca8dbf2812405255dd0150aca083c7334aab810a0dac0ee831c954f2a6c80a429d81ca00720edc29d03b52a6e1018b6c8b23077487e836d175e164418e40ab815603ba544d27f2029298e9d886f294b711045b9886e813721b404d883a948f172c2ca4a238082) (q (ReplayFast.packedGroup 6 0x462c7e4425ba3de29da112c6170d7e08944e68e5c844b24bc4d582e51a7d087e47d85ea825b023c6dc806714ea29dc30b86bf0ee23f1c50b91ec820f01c42cb80a7011e36e40338a7514ee2884519900d146203be30b8e5d1b121dc47e389cd139e2f648f68977034234046af888f05e210942168007107e264c4ce8921160e1e6432b84cb209d01c6053808f1b72019c53a8a770c2e1fec4d18107018203bc0968071144228cc8068a311cba1dc44e689cf138e413c621833b111e22d428f81c910e101c630b8071139a271c4e8892f188623ec4b2857f20ba3e9485185e70bd6341c35390dd02ae05644d593bf1d9a356a0abc59b1f4a10345a340719cba2b546ac8070825b2914515862706a20e02077ca73014e29ec5128a77020e268c6dc806714ea356436980c11b72019c53a8a7700e3185c0388bab17b2248c740857d204213242f38405204a10c2038c6171272257c038857f125e27346bd90210e5901c630b895f0d4e24e485181590b36116c03880690e5a061c1da88a1283a096a057cabd155d029e0968a77014e1c7c2f440a7825a087c0538579015e268c0478db914ee185c0ab80670f760894077412d8e3204b410f80a7015e268c0478a770c2e097c20e857d08eb52ac495425f8de2075c6a2844f1bb229ca10fc0a7015e268c0478a770c2e087c5d38b38843f36e412f80a7015e268c0478a7702db185c0abcccf287104b605380af020f268c0478a770c2e2ce2057c0af14ee049408385e8824b1c843ef4107815e1c843ef80af0af211ec96840af811e029c00e80af14ee041c177812d0e3205b2083c08f014e00740578a77020e36e43dd808f014e00740578579024a23dc3878f8f02ae37ca0b6c1251b72019c0b687bb129e16a4387416d9b72023c053801d015e0bbc0338a7514ee29bc9788a7c824b049423a84771b72019c0b687bb21da1c440d892d082db36e404780a7003a02bc3fc837314ee0bbc65e812d8c2e2714a1c89cf1abe4c3a092c08f014e1fe41b9801d015e29dc2bc8d45244217a2057c71f0b7a11c491140a79b7202bc78f80a710be258a053c0af2a1602bc4d18a771b721c7c0478d1d1e3e04b40338a750c2e15e407787c50f8e010410f8d4508d6049405394992816271c47d8d210bd606040b6421f9b7215e40338d4e82db03e413140ef80ce31243888d4f042502be53b81071b7204b40478067015e097c3dd8df30e1e1c444d280ef11ee3a6411f852881df312450240af94ee185c05794d5134617a4760909a815f0bbc6dc8a77025a019c53a8579015e03bcaa08c4b1c8e087a077c08f1b7215e4624884d1de635947a68652815f36e453b86170f8a1f1c4108041015e06040b6816b01de268c35393f912bd03be1778a77025a36e40338a750c2e15e42e09541189616cc1a480ef0ca6087a077c1b512920e9c52b8eb5144902be6dc87c70f8a010401085790a2e1704aa080af01de381c13145179b721f1c0478579109a3c0c1b791010426399a096c08f1b72019c2bc8823025a1c7c113950b044b1c446a79300825b36e4411806714ea29dc30b812d044a53544d1870f089e145c5398ec1127242d228bc5790ff619ca112c12d1b72208c3888db90af2023c411812d02ae0bbc0338a7514ee4c041658f4d1a9e39b410fc9c5167629ba0abc0670e1e1c449808d4f036211dc88f412d94ee041e38c85e8811f36e409688251b72041c09688211ea2041c04789350af2393c6dc812d1042268c1b4806714ee185c01084230a7614dc779870f239a1fc488789cd13a224bc4b2857f0d4e017c0c080f6825b041c04783691b7204b43e292f5084504b66dc812d020e4a2453b86171842055c4e88965011e36e453b8107126a268c30b8d0707ea1d8c537412d904e36e2047c1071b7204b42d885791b72041c096808f108e019c10f903d0b15087e3e292e925ea4b4a047c08f25ea1f140ad408f86c6211c45b88eb011e366a10dc7bb1be6056e5d292d082af019c9bd894f23c904b60838db900ce29d453b861702ae42143ff83a90eba04b44818ccd184a43349bd87bb0ea904b653b86171b72041c0ab806714ea1ffc3ae9085075204b4a058e5d06ce2c7c1128a7882af29dc30b89d112ca268c53986a50a861a9c6dc89cd020e1544497857d083a310c80f859b13da113c38f815b1c75041e1918db900ce29d453b8617043e268c3268107043627344e789c713a224bc62188fb12ca15fc2f586a714e615240238157203e16746cb89f913ee1dc4447421b820e29dc30b91e4820f145c3fa864d043e36e40338a750af2041c8dc821b210a0ea418d8547221625fc607421b8da6145c6dc821f0c9a15e42ec84811346019c53a8a770c2e27344e389d1125e23ec4b2857f0afa179c2f586a714e6148c02384ed080a407c12d8ed50d9627e2083c6d30a2e1fd43f88db9043e19342bc85d90902268c0338a7514ee185c09689cd020e24bc6b1412da10a502c1d483ed04363022083c6170af227344e3892f188623ec2bf857d14f61f342f385eb008e13b420284310d8e04b476a89011356225c17482f313ca28ac85881068c9b145c2ea8a6f043e268c6dc806714ea29dc32687018c2e347c842464d8a2e175410f89a31b72019c53a8a770c2e15e43fd83a91a0e25844af864d1246017c2f5829301f23024a4c425b8c2e) (ReplayFast.packedGroup 6 0x20b438f8471125234342b7935d06e6473c06d8c62817b1fec2bc8071014e02f438f847112523434602871506e61ef460f9146817b1fec038882d27c9029e2e7882d011f2fbc1064071817a01c40538db914ee035c04785db0bd1023e05e8db901de035c53b8071014e023c2bc87fb0bd201f408992d1001a075c764802d272a3d941b7831882274b4413895750eaa0b3410c40ef81ae29dc05380ef28862b7a077c2ef01ae29dc053808f1b72019c53a87612252273c6af933d01de2cec54740ef94ee36e40338a752252273468080d7017a165c03880a7011e449c9d180ef151a202450540d781ae29dc05e859700e2029c0478db900ce29d42de8bef14f628fc50480ef03e629e44bc8725003a488c089844f05de29f43828d0114bd044e5ab8c3281af044c06080bd02da16f40388bef003a29dc6dc80d70b2e029c047806714ea29ec51f80ef14f21c94702922308da402c12b9103062226ea12bc579074206f675b86b082db044c060807101ae36e453b80bd014e019c53a857914f629bc2f494430e020ea496886b11d6e41aa089c11313d5051e8a492d0822701c406b8db9017a165c053808f00ce29d453b8a7b147e03bc53c89792ada29bca21802d0e024b441d48de904e2041e7ca83a481df1afc07740d794ae29dc03882f91b72019c53a86170af2041c06080d71a0e1a942a4854f028e443c82789cd139e271c6c0892f131e23ec2bf857d0bd63b7c2028105020601cc089887d1106401441d8849037a1b720a3ca770c2e341c038836f0ee229bc7c08a78820f295c53b80bd014e36e40338a750c2e035c68386a50a92153c08389cd139e271c497898f11f615f42f385eb1dbe1014082810302261dc40b685a50e6e132c4908147005105b630b89c711f617ac08285e7139a24bc2be84051dbe05b47b788610d8a246c76884ca82db185c4e388fb0bd604142f389cd125e15f420283b1028e24842658c8524b9051e3698617138e23ec2f389cd125e15f42028007037a2d6a089c40508623b544808907123621b401484cb0f3e095c3bc8ada820f29dc2a7854314ae02f403880a7011e185c53d87ff0c3a47948118a3f14de1f4c431880905da16f43929313003a0f6450484b9089e23ca06bc96112be24bc5ec89230afa1ffc9bd91e50bce10743ae84bd14c502f6539811314ee36e40338a75011e029c05e8a5701ae041c53c816d1a6a0bb48f889f8820f01c41b68113011e029c0ee8dae81af044c0838a771b72019c53a808f014e268c05e8a57028e035c392807d1fb630ca089c10714ee36e40338a7500e2268c30b836f0baa3e048f28a73139a27444978c4312ca044a12dca41151e282c9cf8a90828f05b40a389f91a6a2b520b6ca4b1a6a279a0a3c2ed23e227dc50a89d3157902f605e81079346029c53b86171aae29ca05ec07106f6268c17c808f14ee185c2bc80bd028e25e4083857d2b3a24e46218bd912c235ec2fd93dc828f0bbc04780a7134601c46dc806714ea29dc30b9439139a27444978c431a0225940b685d506de466c9b38113a14615fc353809100be060407840bd817a01c46dc808f1346019c53b86170af2353c089825b028e097c2bf857d00be107418d90c9063e43e4017826905421d5c8ed92270fee1a2a12fc08f1b72019c53a8a77125624bc61f89cd025b397405741138af236e403380711a9e02f43fd808f014e268c3218a7712f21c9403e8e3d028e539c3a98031082646d402b8113007a15da05ec0711b72023c05389a300ce29dc2bc812d1a9e1f0c3e0804107e202f44bc872500fa051c37583a1082a046205ecdb9025a1f0c3e0804107e215e403380711a9e023c4d18a7704b6051c293839f017a2f0a0a3c6170752333c40140bd828e3adc0bf80bd28e1096e2bc8db900ce01c46a785d506de466c4b6805f00e236e41bd89a305f2019c53a8a770c2e15e42bf892f139a35ec88790850992495a096c7fb00e236e404780a71346019c53a85790c8629dc30b9415025a17544bc836f0f1a50e44e287f91eaa27348279119125e12f425584af0a26440c6b8412d80e236e4053806714ea29dc30b81070afe017c096836d063a06d40ee8b5a825b36e40338a750af229dc30b8071020e15fc02f857d083a268c00e88231bea04b46a78dc1074624e44af82258d4a29cc2a18ced0b3504b604789a300e229dc30b87f31a7224e4ace41079346023c23a40d794e628fc4f58a7d259e32ea038ca25044a041c0388db900ce29d453b80d704b603042e09593025a097c178c34b1411097e30b825f1c6223842648a6f1412218c2a888a305e215f42bf841f11562c8a178c1f305ca24ac5d588db12be2cf48c186ad02ca061a12fc2e50c2e27344e7892f1356357c36486cb14de28248ab8d3b164615fa12dc0d7020e023c6dc806714ea29dc34b8a3f05ca097c12d89cc84bf15e430b8e310ffe29bc4f5874f0eba1ddc2a88d2d1c3e24c40da8953122e3e6c37940d7844a041c03880a7011e36e40338a7514ee185c702834901ae0dcc10e8a3f05ca096c4e68e310ffe27ac6968e1f0eee254a12dca770c2e2ffa06bd31701ae224451f4225814e29ea096c08f147d041e0538a7b14ee36e40338a75011e029c038810714f2185c2bc86bf025a089439585bd04b60b941758fc705fe25dc0da88b111ae0dc400d8129183a))) (q (q (ReplayFast.packedGroup 6 0x2145c941478f5a09ea099cfb51531046e17287d682232f740418abe81df498c7bd8c512459039e260860b0bcd01e60388f8a80cb29ec02d8a770ff601e4541806714ea2dfc07780e714f22d6c72e86bf0ee225dc0e289cf138e28246af88fb022229bc2a88b3b199210a42108dad0f4a1e8c03241118ff629dc5bf946d28be28fa077c07114e229dc2e485b514de268c8498a7281cf1fec02d8a7700f22a0c0338b7f14ea29ec0388a71014e268c539909314de0a7422087251ae60b540469588814f01c42b28a7080f31feca2a805b85f21fec4168a83011e171453d807928ba339c7c28a570ace29d402d8a7d014e039c2b293ba81cf1714673882d057e259a053c9851a02277452f89a880f328fc03c8a09069629ec0f982e5105a2a0c04782f90ff651747ac8f851c9a295c1ea856714ea029c046901501a309c46f488ef061d01e651f82e5011e20b454187fb28ba01e45fc80a794fa29ec1158ef8811f29c4038c07112ae039c077407194e6029c068836301ce023c038857902360f5447583410122044453a80a507321adc1078a79026629bc53e896d0ee21b0466c411180e220b454190a7022224e208dc0e714f201c44168a8301a215e43b8814714ea0e6435b80e7011e15e405280d1014e01c4099811a828f0754852413380420d8c41680f51f5e174c06b411b814e0d8c038882d15063d4c40c89d922c629f207ac14f21ea083c47540d181ce029c2bc807101a2174c1b780f5014a419451f857900e220b41cc8a57160229cc0478a8314f21dc45378a090856362409589d50c42187c08d83b110c221b46e3866f19a5046ea1086fb0cde070c5944113808a0cba07aca7501df18340478e3281a3039c04787fb01a229d430686a881a301c441680e70af20e6458080ef01160f6406840ef8af20e6452b808f00e220b40738a8314f227ac5378a730ee210ac09580ef0cb2276c4ec8f6917b207ba077c0e714f2023c537877114e615e41cc8a57014a1fec038882d15061e5c3d480ef1a5e2822077c72110d610bc20b40e7814e023c08980f50e3215e491092d114e601c44168113011e029c07a91c10af2039c1ec8a8301de29d41cc8aef14ae2c047a98dcd147e276c4ec82ed11be2f644d5952117e607bc36786cd013a20ea077c11301ea1c6407740f5814e023c2bc80e700e220b454180a514ea03d41108a2d148229346a98a448227023c053857900e220b4541811b23820884052811314e9046e05383630ff615e4038882d02361c648d4814714ea04cc539414786c62502099c0a706c61c64038882d150618340888665229624e440d8c2b214d046e2bc80a514ea029c1b1808f237201c44168a8325a2044a088c0a717562f643ea40f58af2029453a860d014e023c07382f900e220b45418a0913d629bc51f8a7b1eb2004c116813281df01c44168579014e023c91080e7150618348a586590f2e0bbc6b2821305960b146e980db960234a206bc18f015a03d2053c071105a2a0c2bc80d71da6023c5378a750c1a036c05380ef0c1a362451840ef8af21fec3508d89139a3fac4fb40d781ae029c038882d15061fec423945c81b7035c053808f0ff615e4038882d1506174c11080db0d6e0b0c53a887519ae18346a9822e81b7023c0388221014e20b454180db2961035e51280a7011e15e4038882d150603bc11080d7011e01c40538a2501de08842e987fb0af220b45418a5729661f8c1b889d920ca39ec052815481df01c4416857915061a5c08880a50732295c6d28b010fc623744ec811b065a2c3c0778f848237292c4f3877100de50ca088c08f0ff615e453a86a10c1a2734497837e81df1e5c0f4886a81d748fc51a40a7811e01c434f85ab0222029c53a80eb01de29ca075c071105a2a0c2fa80ea81df0444053808f0af203bc0478a7500e220b45418a7b1aa629ba088c071105a044438c811b014e29d4047812582262a0a08dc08f1fc201c2088c08f00e21a7c2d580711cf20c8c0538a75011e20b454181111b1a044e5378a731aa629ea088c0a71166289453a860d00e220b4541811113d629cc3328c9702c224aa088c5790ff60dec35140a780e215e4053839914ae20b4a578a8281df1c647e040a78af20e64038949914ae023c57780a5105a2a0c17780a713b23634a5c40a78af21fec5ec87e3284d023e3fd857900e220b454185cf014e2564066946d011e03bc53a80a5073215b452b81110cb227643f18a2482231e5c7a99303022208cc08d40ef8ff601c42e7882d014e15e404780cd28da2a0ca8587250bc2183407580ef28161ffc69e875d028e29f2077c071105a1fec2bc80a70e4a173c066808f0c1a542c51289590692273449788d301de0b944f5928d00de275a077c071105a173c0538579019a51b451f40eb944a27ac3068a73126e28fa053c7fb0af201c441685cf011e28943fd857900e220b42e7808f014e526452b94b3233627ac173806f00e220b454187fb28ba29e416187710d2e26b2053c071105a2a0c2bc80a701af0e6406b8a7481b701c44168a830af20e6453a860d0ff647944e38b9d11f629cc33290a521b2349c2f385eb07aa1e5c25e80f90ea60e84ac68e5e81af29cc53c866501d5029e3fd8071105a2a0c053812528b902f610b8219112a0b3474940a78ff615e403880a7105a2a0c05e91170b9e) (ReplayFast.packedGroup 6 0x42f22fac07b0ce9173e0478a80844b29d454187fb00f63dc432385cf0da6339c44d87271a9e3a7434989a90bea29c44ef896513b2248c4ed8c43125e045453a86030bd6179c2be86a51aba03e425e841d0a86288c112849f0a8117d64d489d91246276c621892f0ff63dc45178acb159a2a745908aad1e36039c240950b0b3631e41748f4108b63b522e7c7fb1ee229dc5388a8314ea19543fd8cc700f629ec40b89db13be25942f486750b9d17a654186030caa0d9ca85872b1a1a1a9c539901f034e27da067c071198e3dc453a80cf1c9e1c7c2e98e9d0bd20d9c5ea85f3812237bc53945e980e2331c7b8801d14ee176e539860321b2276c4ef892f188625942be841d0449174e38f8928819f15e40388a81019e331c7b891c88b9f01c45408cc700f60dec7b8857914ea3a7435a90d913b627646788d81125e310c491948b0c0635742be8b3f0bd6179c2128ecf144d033e03d87191fc611a433a8d4f019d16ae177817110221d7408382530e8629f2083c107073d16a653c8b5f14f90b4e169882915061fec7b885e100f60a642b28e9d1eb2205c4ed8d01180e18242d48a8d144e2a1c54784330d7e08c44d5892505d620ea2d4ca7b102e162e4ed897114e50b4e4148a830ff63dc430085e100660a642b28e9d1eb2205c4ed89dd1a02357c9878c068533211c5d840338bc20a6401985650b5100ce40883c524c60f0c1778a830ff63dc403d89db13b227742c58d011316357c2b281151e161f6474e90d10a8600cc1998cfb26d61d047af84bd083a144a019c3671506007c42381e5234e4dac3f880331ebd0a6617787fb1ee2178403d85650b52276c4ec89dd0b1634044c58d5f1e160b4c3fd8f710aca3a744068dc905de2a0c19985cd19f64dac3a192011ebe094c1f5841d074a16547ca82988b530bbc54185a5a1b229ca169c9dd1abe0bbc3ed82d313b634046c08a83003e162c423836719f64dac36e81b51a2240522c5c9dd1abe276c6c0930f2659153e5128c4f14e114e663a87590eaa0ffc29c86188a8f0d0c8c2910a8a771e8c907452f843a0de4a838cc4822702c49688dcb25ce3382024c0490225148e1b08ea523d2252a01ccbeb05da00e40008ec28a2f44f489d41ff9ece4bd4058868f03fd14462b7805889831b6463644b786c20fb48f48c091d0e0d02257c085274911ee175884288eb020c553442fa0061cb2214c2b70d1a30ea20bc2b718750116022883e881b378468d43fba5a209c489a43b58122372a1d1c6410c5d0e4e588880d24d50e06138911082ef37a4732817706ff050c36843738a7e35d434c433b977a4bd42398716865f4b4410782711caa186217fc2691b790b760da81d90dba36f43ae919482cb05940b4859c859726d45ce89bd130a0b2a16ac141210d0b36881844315110b2e3d08be508b230d4a6b8704857f453480a42b986c22f8475b908685531864150cc39074d0a2e172903084f709bc13488bb00821344877839284bf1b0c5a242598d0620e2103c36b0e52081a12bc137077109261cf83a7078a3a1a119c2c9059a41ec1cf8c39068d08be61c839e845b1f743ed828b09ee218a0b0c845114904464da8c3f137a357c7d091451b6e3542070c7eb136a2f9c5eb8b2881ab1a5c3514083888241fc38d86f118320a4411685671b46252490a87970106035455f8595246a489428886490f76038206ac0d50522110483f871b0de208b46d187150b9223142e585c3089e28fc53f80e58ace3de43f589b5187e166c2cf809913e503863ae8601246a43c40a28f9304460e94536920514d5035611780830e360a4411680d5003a03842e4837881c3110483f871b157e165491a84b681ab020c148844120fe1c6c378822d1b46485460c873b0b962afc2ca9235244a1eec41840838522110483f871b0de208b46d1921507f6306406a80e1010652a47ab92f518ed038638d8c190522110483f86f1045a368c2c480d5045e017c1fd8949202a00740448fc3097605341d28d4901c220bc1bc40e186921d748978a8081ab162414884410e361bc41168949036a306406a81110f12058400e8fc31f72231411983a710563694512805f27a20c2c5a68f3481ab162402f82910e361104378822d1292159c0da8c190eba035425b801d01ca3e0404182331eae092206ac71b045a0a4460c8257105a259c070837301ca038c06a8c8d1ead095e220907f05221c6c378822d1b46485416e858900be0fec2b285690ace405460c875d118a08cc12b80e11eae40e4530912f279903862c48291088241fc38d86f1045a368c90a83fb0aca159c80a8c190f9e55e42f982b90112280c070863484af017c38d84410de2252483f8da3036a30643ae8c8316e255e42f9808918fe12ec07082490d0618d2124c8c50492095c5288ac3159e2b9c51b8e1105ca305c18542578fd627244db83a917b20e7c4a24249918a294c5768a39143a0b945dd8f168467162402f8291088241fc38d86f1045a368c90a83fb118a30643ae8b65059e08cc25d801d0222020c7ab87cf07e22a0458d82a8846705bc0ba8fcf129231fc12483a504c60fe2117c71b202e2362116c4410e7908ae3ac87551aea14e48a3422182f6402210bc93f05ea0962106cfa10f3e2c1a0f7c711040640520eac9c9010e3ca20e1c41d1fed05b63fd8f710a5d05861b9896a82ab)) (q (ReplayFast.packedGroup 6 0x4c8445b80d19cbe034208cd015002102360089015006620a41f6808d02320d1ca238e0323a6050c47686d0823300cc1f68011019e46cc1b481190243159405d4119a82a05ec81e40cf83620a84701408d806620b40908a8107da00446e5820f0aca46cc475925b06d20aa45698253035e1fcc1d495950dda4e644e7898f0b51013e5af8a788067004480a804f15023dc400883a300663e4c2b28119053a44941388691019e1e3a019c08d0022013c5408a7500660a646638565046600440278a8100660a64046871f1ffa17dc1f4823f0552521a119ca7315062aec3f9918f068500ce0468011009e2a041d18f7114ea2a0c119856525260d9c74e833f05864b944ed89d91a02248c019827105a6346411c403395022a0c0088cc700662bfc9b54233809e3dc45418a7514ee195411941e7aa6242ac9aa81e6846702340278a8100f62a0c16189d9046625d48559531058f29e45048a251aaa29f2119c9d9131600441d1807b102208cc3c38b98858753ac4d4423399f600441d188111b9216aa046c04f15023dc453a8a83002207a410781b11f26023411294eb0456276459889231bd241ac19e833701f217c425e875b0f2e29ec49d8a78844b4e9c541408d809e3dc40088a810aca1a4c0d881ad041e0e8c006808d053a499c323847d101a1e2430c856309ca1502046c011011a4054138822a809f013c6dc415393b6310c8518a72822b37f453b404f809e045453c801102331c640418aba822b016c08a8a25002229d45418363158a046480a92af0aca2c9c0a981e903cb19949d3415380222b141b190150aca25445588ab30362352c99080ba823300440468b37202a08ac70b4115809e29e2067c1e50fa1013e0088a8314ea4e1c2b280110b8a0b0c3b88a8314e6199480a820f009e28946ff88eb18c23c12027c20f14121b4c00882f9009e29f479b90632a61013e79d92a28023173c3fd8f7114ee29c402781150ff63dc4090807b00220e6453a8603019e20a45418e9d102e29ec6008a73034e146c6ae80cd1461033e08a83991052033c54141158732013c3fd8f71002229d408a815302320894651882915063a7400e8a7714e23d642ed422584660fb4668822484671fec7b8839910522a0c74e8f5914ea09246f788170122276c1a38c4303d2418459a8a7a844b1fec7b8839914ea0f541f68a831d3a207412489db18864184a4d9481034e29ea0f2c3e9046504660a981150732013c3fd8f7114ea353c0f2882915061a4c1128e4f02321e5c2f987fb1ee2054c1cc804f1a9e07944148693022a2a0c1128e4f02321ef4008801d06820d1c38687f50a0d04668fe870f11a211ac08c8679074205fc1e28198844b1fec7b883991a9e01ec0088a7510263a743498249058e497c473822506d203745178a9d14262a2c85c89f4844b08941a042c792c225746218b9d168509265568aaf15320b1c6148a8683cb0e64027815314ea0f541f583ed16ca2a0c3de870f089e31145394153822a013c0a981e4832f10643858679068d054e008871f00420e646a787fb1ee201ec53a88290fe61fc45418e9d0d2608941a183410e121c2c1ea83eb17fa37141478f6d21c6065c85289d91246054c5888e370061054e01683c50ac6150425e841b0bce01743008152844b19e420c841b044a02b409c92d9067a1d4c211878527a908960488f6d217e487c6f781790f2e0e84598875283cb00441cc804f1a9e3ec41cc804f1a9e07943f980110732092419f826f042907961cc8a7510522a0c02787fb1ee2024408a83d52726276c62181e504490b7e3018a76847344d459883a4844b51ec56541e594e229e453981a714ed0456027807b00220e646a789330efe1fcc38c9075068619e420d841510dd013e414804f00f62dec33a404f8b2e1fec7b8839914ea17d424085d3022a048467d8829150629dc32a92d1033629c43018a7b102e276c4ec8d011356248c2f585e7009e29e4608851f0812197a08ac5f50b7a174c3fd8f7100f600441cc811507f64b448c992e5046620a43e841158f0e2cc40f392d10ade09c4a988de925ca2c7c19e846d0b660dcc29440dd8c0629c2008c39906ce04542e787fb00f63dc400888471052089430e87f101ba226c6ed94d5003e08e4a5088110056392c0f24239878643440f240dd8b9e1fec7b88847073220a4112861d0fe2037411c82df1a9e0fdc6f2867885bf173c06e950b047242fc04887fb1ee2004442383991052089430e87f114e201ec08a836714ea17a41ea918d1c720e8416f81e524c62cc425484ad0aaa4ed402084d5016517a654193931706276c4ef8aad15620e5e4b285e88473173c06e950b0ff63dc4008884710520e6474e82250c3a1fc453a8a71150601ec08a8367178a0d040f483d507d64e4c11c819713b627644978d01124602fc1cb855516222cc42fd857f0bd6017c07c81528bf73034473455590220f0c93190d103ca155426884a9276903762e787fb1ee20044423882907323a74112861d0fe229c4541807b022a0d9c2ec80dd068217ec1cbc3f7072e1baa06ec0dd2586080419e8e3905be07941fb80a88c3b173c3fd8f71108e20a4538839915060d9c53a8e1528da17d474e85fb0122343c53a8603217a185e3018c010f4237bc54345fb94ea0d9c5e2834103d20f549c989db18864184a4d86032466) (ReplayFast.packedGroup 6 0x276c6c082c6822b01d42b38a75039a2a040bb8033002228fc08a89cd144a0b940d241cd802220b40198075105e05dc05781cd01061c647f08ef501a61bbc21d90151582115caca83fe839b01d42b28c89105a2a0c01982ef1ee205dc1e68a2514fa29e426c89d882f728249568a7c82ef01d4019807b150205ec0bb8bf882f71d744e287191c3105de0bb882d150601d403d803305de171454082f906f605ec61789d917b248143088613039a1c645e98e190dd21bc42218793100209e41dc41cd806601ec0bb882d150605ec61789dd1abe2a0417789d9240a184c3088bd905f202bc1bd8a7d14f233046578a0882f705dc4168a830cca02fc539417780f620d403a807b1502019c53a8a7702ee1594303803305de268c53789a114f905de53b807b0066019c53a8a81002202bc03a8e1b147e020c63989c5256a24e431c4175a0be27aa068c9e320be283a057c075015e43f42da872122a22a9a05fc56500e902be03a856500ea1c8423a8011015e20b4541803300ea0bbc64483cd13b22f6405f8a81138a20041d48721202a1a74101826b1a1502be03a856700ea0ccc0088a3f017e2a040198a7501a2271408a89cd188602bc5178a2b20be2792057c011147e01d419980bf150200cc53a89c5022a05d40f489cd1886268c3908a730e2a113c05785a282eb00cc0088a3f150229d44e28115139a1a5c51288df230602be05794831559034603a872108e902fe03a83330e4220bc2b28475002228fc4148a8300660bbc0b883cd13b629dc51280af85ca310c53a80af14e6417c4d586c113f501d65388071150220a403a8011147e2a0c5388071150201ec7b8839914ea00cc5128a7d14ee282408782e50caa2ea46178a7913be11a4891407580222a0c0198a7100e22a04177807b1ee20e6453a80751136196474e810f01a101d653880711502004451f803305de01ec7b8839914ea289453e810f239229e4172950b0d8234b44f54033806601d47b8403380662a0403ac07100ea29c2019c0bf00664b420b5cb7b14f102fe03a839914ea02fc087c2df14e1034600889df12ca29c453b8b391a0e542c53740bf905201d41cc8a751506004451f817505ca02fc0b5810f00660dec5388a7314ee29ec3d7902f02ee24e44ec8e270cb2113c3cb80d082ef2eac49f857d200610742038a6714f22cfc67c8edc82eb01ec51240bf82d601d41cc807b0022289451f82e5105202fa0b5c07507322e4205fc6f7150602fc7bb89d9296d043e4148b310022043c3a68b14821f00cc5988b1125a220a43bf807b00ea0e64008810f007e0cd40ba899a821f202c588877f166200cc03a816b04de010408781770742015c3714177905201ec1cc801125a205d62008a8314ea28fc74e8175017e0b949f08a29145628bc0d38a3282eb0344227846b0492389c344893c817f3a745418a3f0e2652dc34b89db125e237c62180bf14e605d42ce8f9f169505ae03a839921da106c3ad413f813a3e42068d0570e1d00ce03a83990022003413880d116622c446f4906b021e20a40198ca681a301d41cc8a7510522a0c068812d8caa29da068c075073229d413888291506441c25e91352326353c03d94eb13b2248c2f880f91cca4e3c96d8fcf0fa203440e685bd1b5503462e0917f0b6611c4182407580ea04fc3cb85650ace29d480a8de91cca050c07c816b01a220a45888a831f26441c1e684bd1ff62762068c075202a159c0688075202a37a4881816b0aca2a044d1856714ea399407c823902860ea409f8797002204b43ae8f570a1e20d43dd81770b2a0c5ca9880bd17de20044e689c71a0223ec6038b770bd505de54085890fea0c7440081b5139a360453d8b6b14f104b603a90151bd20ef40b585651502268c2b38a751cca050c368803d01f215a40089107059a12f42f88947188604b42e485cd0b121fd43f88479141a0c748b0871512d229ca096c075202a399407c856714ea05ac2b289a3220e12f42f888ff13a2251c6808c431bd2050c368803d21a608e4166803b027e1e5c00885950626021418b87f92a621c2410c8bef025a301a0b5c075202a39942b38de902861b440b5823902ee171441786bd01a2440c28584ff220d03467328de9028603420bac33126a629ca0b7c53f0a661af20a8c26322d504fe03a8c9280fb45ec2ce4075a02a01f41ce85670ad23e540168f2102ea004401990ed0a520cd4414807480fb0f540088a3f0ace054480a827120d6159411c807d061e441c8c9938f226a00bc28084ff0f2e4b6c020900b02de23bc541817b1d3a425c3e8881f14ce276c46f813f03ce07a451282e505e20cb209fc565001a2d74101872108f2213ca9885c91b7501f680a906b16621d741d4856504e200340a8856707aa397c09f84eb20161f042948075ab1a01f403a894e827f40548358b3102a2397c09f88ef0ace08e4138800d002220b419a84e121da321c019817b1aea5634041855c847309c48788502846720a45408065144905462b38a7500f62a041ea8011202a159459b906b0752440c1df8f270f2e4b6c019816f07e22a0c40c89d917b2248c0a88503220e0b3425e84ff02f6268c2f38ddd138505ee2e286bc82a3306c5404033a2d641c2008c0110ace00ca08cc02b0286513a046c15107a500ce01983ed1052023408c8d8b1bd23994138916b0286))))) (q (q (q (ReplayFast.packedGroup 6 0x1e416d9393014a276c4ef8a751d3a24bc4b2885302960d443018d07170615fc3538a6f0122017c0c085d501e103ce0088a571506016c1b7807b00f208ec41a8a3f16020b6c17680a514ea195473d89d911d2248c0828b110296180c2f384bd01e61d620a5d56f154104160408a6881e7094c8cb8cb9071d01ee03d882901e604140a5879705de089c2b287f10fe615b453a8079150619545388603286a25844af892f124615fc2f3805f097a0c74784875a82971e5c1778227002232dc47b871108ee15b469b812e820b03cc03d805b020a1c64aa08c6f189e48c2091ca8300f229d432a881713be25940d18a70820b03cc03d80790022295c0a581231e3e24d44148a3f15062c3c4ec89dd13be248c6af8965261e15b453a8a710c06195468385eb10a63b7c5468105200a10ca0f2c05b2421068e3019434824703cc03d8c73029601e42b68a7510522a0c32a81228297159407940f58f6e4c3a066c74304ba1d0203dc0cd00f629ca079ca73019b068c2e785970346016c07a80f30e321a1411c85d90d5e0f2441481e517360332079c1a314e2079c2cb80f5002203cc53a8079018a180c53c826121f200744148a83092a33e40a5426181e629d46fd80790c061c7c062859719f22c4c2ed42398ff220a40f241e7834603cc53a8079018a048e5388603286a258449788ca81eb068c02d85971e3e0dbc0798a7500f203140088a5710522a0c07a8b011cee31145c189df089e02444b28123030208e465b81e71a9e3514921921083cf0dbc78f80f314ea20a454181a300b6165c00880f516022e0c0488079018a295c73b89df12ca048c0c0823913b2248c622844f07f21a4c0f342398e421aca0f3c18100b6399c38787bd228e05fc07c810f0bd5048e35586a70c064e0207ac8291506068c2cb8f1f06de00440798a751a9e211c01080f505de43646f789db0122310c5ba88b71c4e084448f83fd089e55443f8935c81eb211c78f836f0022360c4b6808116aa2c4420d916927620f1c66640f38b2e004403381e502463c7c079823f02e2211c38380f500421fc4aa883d681e7019c02d883500f203140338a830022295c02d8e7713ba357c4ed8c430346165c0918f1f03ca05c46cf90f523a215cc2cd859d0892113c0488b5d0042079c3f8828f01e600f404085611622491a0f3d0f516ba05c48e88f1f00b601e43fc8e6718fa32dc3878f4d261e1ef49e3875d1c55048e03381e5150601e4062801114ae048c73b89db1886165c03c80c52b39079654180790022295c1a4836f06c628fc9a98cb08347159c00881e700f229d40f28239147e09842c887190106068c48a8a6e84c308e451f8a750022079c03c8a5704c220a45418c5702ea276a130c239147e004453a81e700f22a0430391e5139a05d66218174847f016c41a42398022079c2cb8dfe83cb00440f281e79a5638920f2c5971bfe07949a98a3e83cb165c6ff8a7500f2428c6218961018a004452b8a3f14fa27ac9978a79189e020c29640cb92da2d4488540bf8e76173402d8011070602145968021052648e462040af905201ea04bca71014a3a2c53a407b814e2a0203cca7700b73dc4038805b14e101d60088a57147e0bb480c8efb1e9229ca02dcf791ee21fec4168a830b8a01d402d873f21fa517202dc0750b8a20b45418f710022295c03d805b108e41941998a3f160236941a4807880f701d42e2882d15063dc40088a5719ce467451f8b011b4a1a5c03cc56714ea42944ed89d911be23945a089e480eb159c53a807514de01e42e2882d15063de450486d30022295c33294af158a27ac6a988e31e4622e451f407980ea20b45418f710022295c2b2807b14e629bc5048a79222e1dc4a5789d5166627ac0098bf90cca238c51f836300f237e41ea896d116e017c04880ca80f3004452b882d150604ac3328c4517061144049809709462c1c03c8f9105e647ea03dc0750b8a0d243fc87310aca004452b882d150652bc5998dff07b101e60088a57105a2a0c3d3856714ea2e0c85284a313b60bcc36289aa80eb3dc43fd882d150601d403c834900f501e603a8f710ff620b4541807900f725aca2e407980f2004452b882d15060d8c1b78a3f0aca29cc4f594ad11be276c4b78bf880f320b400894b280b73dc43fd882d00b6563a03ac5c51ee223c404180ae806729cc4d18a7d14f635b4537401183ca2a0401980bf00ea29ec53e807b1346004451f807905ca20a477c8a8283cb01e403a806480f701e403a805b1ee101e603c807b1ee201c453885c5144a1fec4168a8300ea1cfca2e407980f601d453d80bf14e620b45418011006628fc50481f300f2079453a407980f601e47b8407b817e01d4019801114fa29ec5128a7700f62a04038876114e243ac8a887ab1dc2079c53a40cd8b92033210cc1af08b9079e95a8980839b3cfc13041778b921c945a4411580e2558a083ce111a664e8a057c05b144901d60578177020e1d7408a80750e3200440418a67087615940d2c4571dea2b041094115820e05dc0578033138a2a047b8817105de32fc53a882914ee2a0c32a881713b636040bd4107822a1c6403a8177015e020c2b28e670dde110c00880d30ad2405422b8c89039a00cc0d288292af2565408341a58d3a498c41a4115822a20a4019811502e202fc17781cd02ee02bc5418e9d102e) (q (ReplayFast.packedGroup 6 0x1240328721015e029c540889b22fe1a5c53c8a71144a29bc4f5842b00de2f3c0328a3f1506004452b8b9d11b637348cc891080e31594078856500ca004402d804914ae088ca87808b014a01c40b580d481170194024805b0022295c51f8a830446543c34b8b011b4a2532038c011009201945418b011b4a01e40528a750caa29ec3d086bf23f50196024805b0022295c03280710b7a51b41118115011501c604580711502019404788290195023e03280490ba619d2045ca710aca0196032805b0022295c04780a514ea022c1738079012e2a0c74e8a71296e29ec30189db13561afc76b8a72812f0194078408f80ca29c408a884700f5022e0248a2480cb012451280652526023c0458065108e4a4c0aa408f80f2016c0088a5700ce29d44148a811346181c002909a811701944238a7a80eb0ccc53d406580ea01245128065150220a403d407580ea01ee0088a5700b6012411140758092004452b80751c9e020c4598829150229e48fc8a2480eb004452b806714ea012403c8abb0e3220a45408607136229cc4e8896500a740d4537404980a601d4024887302090126029807b00ea0dbc7c0804919f601e402d801114ae029453a8a7100e22a044148a830caa214c51f823b044a26a40f489db16ea310c0488f8d14e501d603d807901e6029453a80dd00f603cc0528a7500a6016c03a9541017e01c45408829024901d607985cf00f601d439880f3014a29d40248053018201e402d801114ae022c5478a851522096c05a8d03018a37ec6a580910c2d022e079807b00f229ec04b8dfa80eb1c9c02480f305de0792029c08f0aca01d402480c3011601ec029805b14ea29ec5378a71021e29f453c875f1b51032e2b28152818701d41b68053003e1c9c8808250811f014c024807b00b600ca03ac07500b620d403d8a7b00ea2a04038805314e22a0403c806714ea181c7bc80c5212629ba03ac8290022295c03a83d9009201ec58085b880eb01ec53d804902e229d44148075189e032a03ac04905de05c402988290245014e029808f00ea0d8c4b382af0b9d023e1be805280eb01d400e80530092023c0b682ae811f28fc03c8a81047e019c53a8a09020e29f203ac07b14f5014e03d8a7b00f6012467d80790022295c0618a75011e15e4038860315020bbc03a836301a2151c029819b230a23ac1ea817910520ff454182a70caa52dc8fd89d905ea35dc49185eb0bce040c204851f161103461b18071150229d403c807b00b6376c4148e9d150652dc4ed839713bd01d602480c314ea023c0388a8105de01ec67d805b0022295c51f82ed1356276c03a836d1bb620a43438a8280eb030c53a808f009228fc03d8cfb0022295c17688cd11fa230c4c289a712e626ac4cf807115020bbc03c801d00ea29f453c91d901a21d7c3ec86db089e16f46ef40c38092016c0be408f80f6012467d807900b6004452b808f06c6030c53880cb10522a046c8860710b620144e689c71b0223ec53c86dd0db606d418e8ccd010e0f442b28279202a268c2f585e7033610142768ee681970124177836300f633ec03c8a830caa52dc4ed8d010dfe07a45ba88eb02f2159405d80ca81874544538408f8bc2012403d805b0022023c1b691511bb627bc7559250811f28fc0088a5705da012417780c280eb33ec3fd8cc71a11012603a8a7100f601d40528a7502ea023c0a580490b9d030e53c8bcd1411012603c86030022295c51f82ed10522a0c580865510a6262440d89db13be24bc46f89650afe15f44888efb0202152402480c3080e2c2c4fc417580f601d40528177011e052c2e78175147e29d403c805b0022295c1a48a7107b2180c6ed882915063a744298a7919f21afca4e414b829605de03d807501e2054e0528a7500b6043c03c80a514ea2a0c32a94b72246277a0a5c363002201ec03a80a514ea023c03c805b0b9e052c0ba817710522a0c74e94b702a602445dc88b7040a247c58690df03b23e0c1158785236a1d6a0bbc0a51a9e14220bac0110e4a3f9a0a5c08f00ea01ec1b185cf0022376c70288290a8e02dc0c6805280eb023c03d801101e6454400e856502ee01d41b180cb12a206b40d8820b063a33340438b2f16ce22dc05d8d751052317203ac07b01e6023c8a8801d0aca05dc0a5808f01e645441ec856500f6016c008882915062c0403a9392829701e4540814b00ce29d43038a7302ea27348f24175947e05d403c414b80b6268c0a540f38aca01ec53d807b01e620a40aaca8300b63e4c537858b296d03ce02d80f31069052e541801116020f640a540759a0a01d20a5d58500e903ce03d807900b6019c53a856514de29cc4d182d70abe2582047c05b011e03cc1c18085105204145c98020820b02142e6836f160a016c1c1801109563cc418e92390b2903ce04780f19052173a05fcaa11d564262047c08f158a29c403c807b1506023c4bc8ac515de29d432a94b713be25940d1408f8022295c541807b00f2023c3d5950b14ea195405f8a3f1cf6277c4b2815510a622243018d07217a1afc54640bf80f61eac53a950b00b6004411d824300b601e45418655296e09244ed8c432902418430181a72179023e1b7807b00b6004407980f10f56023c16d81051a9e2c4483a897f2a9623aa047ca81017e023a078c23f00222c0451f807b01e6295c541805b06de) (ReplayFast.packedGroup 6 0x53c6e841a5841206368d98a570fce26dc002848682e33a840b18349144a0d6c53b89eb02e229ec10487e7136a2e7461f84a114e6268c0c68a8300ce29d431891b3216a29e452b844f05ce47140d1d0d714f906362508a730412335453e818d012202b496c8c590b4106361048ceb068905ae00d816a82ef12845394171944a05c4537835b13d63a840b184a102ed05f62ff8a7482ef1f9c4da8c3f14e6268c64741718dee28941ad89eb1d42058c1a484a1003629cc4d1817100a21ca453a8a790fce26dc4da89bf12ea2eac61f89652946167404881770b9628f20bbca7714e2043c21741719d42058c512835b13d612840b88a251d42058c1ad89eb0942268c539801b14ee0d240bb803d051e172c53887e71a462a0c0338a75021e112a0bbcea102c628941ad89eb0942268c37b83490fce26d45ce834102c64bd46fb4175a1ea29d20b8c09102db2c644d1927282d71c8c104865b049a425c6e84011802214ba0b1c0112741055600885de82a70044a144051802201420a5c01127e5051600893908283004468b413380224f7a095c0112541049600887b2824700444d741218022175a08cc01106ed04560088378821b004450d410780222b3a082c011106d040e0088ae681e7004457640f180222a4a06fc0111569037600885dc81b3004455240d5802228da068c0110e65033e00887348197004439740bf8bce17bc0b19202816b3a644128e0c814f248c2a685ef127e1b0c77340a580220d5453f408d8c0e29da02cc3ed00ce029401d8059068e511c162839f014e0e9a02cc0a500b2019c01f83ed05520b148d9834904d629d480a808c814b00441f680d507420ea40528067017e02d40658253019e016406c8aed15b21d9c50d80d110021e5c4e6903d1b023a644c3945126a1036603383ed014a02fc06791b301aa0e841d4834900b225ea06ac06707da029405f80cf23660d2405a80cb04a606bc04881731d0e4cdc016814124b64f9c06a903d0c9e3a646a7805b0fd2215c7bc40d5802201643cb8d9114fe33ec3f489b713161d0c50c8ad7205a28d2065c06701aa30240658e8681ab0fb48c683650b5a40f43cb834900ce02d41298059075225ec068c01115da2b9c92e8ad8819700441f6918d06ca16b481e8067019e02d40d78173072253340a293370b4e05bc41c40bf8f9202fc11740a587da019c1a380a5041208043e488ed00ba046400540a587da0d1c03380cb042a06c405288ed074d032e1f68dcb202a0fb41a0834900b2019c53a808d9b222a04538805b0c1a349202cc3ed00b20d1c0468e03163e30241628e3504321bcc20a805c811b0fb402c8347011a06c4162839b0f9102361f6805906820d1c06582a30f26143c0688dcb0412035404686f0814f050c05340cb80b2032c06880d587da0d1c384821100f103461f683a70286019c47680a5014d032e1f683a7028601641a380670196082410088ed014d031603380c50fd626dc5ec88031c420432062c0110189032e1f683a700b20d0403380d111da029406540d187da01641a08dcb0197023437640c595ce3e5c6c38aa4811b0c44635405987da019c02c82a1073d0166008806707da023405f82c9058a01641d083a9236640f43278253150220e433f80110692019c06294e50ad229fc3f589b717b215c440140c580220d2401d809100ce487c5b8901515c21fac4db89b517b230fc401859d02650166046806700b203e41f680bf058a46cc1a482c9207a193c53a856900b61fac4db89230ae217aa061c4150de502fe3e4827500563a1a046c3ed00ce02d4135808c816b4c84052408d8022019c1f680cf23660d24540808d016a05cc05b83a11a9e0ea4166875d139229fa05ac06707da033c8d9808d06c202bc341903d035e099402080bb0aca169c04b92c9220605bc28695890de5025e6048eb7229902360578683207a099403383ed019e46cc04680ad01b2037c04b8040811b094c0578683057a40f40d7826500ce0fb406791b306922a040469415024202d2046c01100ce0fb406791b306f2003495487c525aa4b8438e8ad308f2092c046849b093e088205ac0110f2e29fc3f589b714fa262c5ec806714ea34f43068761251d02be0088838814f002c02e40a5873e0dfc1d3409782de023493c86d11811023e11b82412365022e00683f10ade0f5c20a86f303ba41d48d9831115a501ee3aa827b0ea501e60088259104d01d600882591be501c62be857f00da3dba032c5cb1691016e0088a7e809320cc008c01114ae016c03c804900ca28fc0388a2514e6268c03a89eb01320d34541806714ea20a48518a81000a24e203ac07114e601ec0458a832a1629bc0478a710ace01d46a98a74811f019451f807900e229cc0088a5700b6022c5418c5713be259403d8049144a2764a858a6f0aa2268c355813511d2276c6218b010182369486381c902563afc6a083ab04aa0e3a045c07b06e2022c53786d501e1022e033882900f201c42a8805b13460124512801114ae2a045bf87b080f701ec045807100ca012403c806714ea023c04b80830e323bd441486ef150210ec30381a50eba4ad44af8a6f206a29ca04bc01114ae01240328a3f144a282453c834b132a558a047ca7b00921bdc119408b81e201ea038c0af0aca022c37b807102a5022e53d808b015e01ea045c56500e2))) (q (q (ReplayFast.packedGroup 6 0x541475280570c020c6c1a4805b0fd626dc5d5857d0a9d014e0628a251056313c7888053104e193c2d68341069229bc02d87eb137e259453b810f1a0d014e512875d018a08347888c4f10fe03cc41592cd0f8e1f140208709067e0d1c1a480910166030c0da83111022180402d87eb136a26fc61f89650a9e2fec081806d02562a1c0298a8a825728244df8965137a21449598e8905560a1c53b89a30305040e4fa90a313e103ce62786eb082a31ec33c881122820d02062c19700b21d7451280c51046056c0798d9106c20fd441183f325ea3c4415a8ac724d221fc19d833d0256015c20d847301862c940ef83cb015e155c13f40f390460fd41f980591e22364493480f315021d7408182170fce26dc5ec937b1396084c80a425b92a219e41a1421788320cdc107870b202a015c7d48445272a0c6a079c71703d2082419b901721be06d407981030fce26dc5ec937b042318343fe93da818b0314106c5b1113e487496a8040818b28940cb820d0422031434180ae818b08341078d91202a07a4966875d104e1f14384870d228e3ea437683d7083a10540da801d016601741a0817f015e0d2435c86bb097203cc08180c50fd61ff49b040f381e627fa106c0590eba0834a289015243a3644109ce1703ae1bcc945927a841b2a0419f83491e22040c0dbc7eb136e2f644e0937a82071d8408141978eba28943dd8755036e47f41f98ff304da065a0dbc75d0f76083401583ed00f62f84057402b8f761d5403f8f11015e086c20d802b25ea06dc145862328a100ae3dd875500fe14dc96084d11b4248bca829015005633da106c75d0f761d5403f882b25fa1a0c03a8041207a14d46d0922f219a1c5c14a83370631081606982130eaa1d6c00687850a6e0a2a050c51908c2243c44680a11f7617aa0fac98b12461f843a3838b0bdd07ae22f890b121e20fc0fa884a83cf4b441fd900b1bd106366a1908482ef26dc10b89b481cf44b43f3409f8dd61bcc3948948808f180c36686cf008e24e404f90a31216027441f40478d9e1b345d589230afe15f407385eb008e3b5204fc93912be42d42a48eea80fb0bb4301893f134e01f44d5893912be24ac04f89471dbe24220b3c9b50d9230fc5b78702829f083408441399f9a1e7206bc09f06a5014610788d880971f6c27b87dc802b064412d86bc800f28941ad89eb027229ec7508163000e29bc00a845902ed0056512835b13d63a840b18177069228940b8816315e63a84092835b027229ec0038a6f002a0a9c0a787e7136a30fc7838d470c9e059c0f582cb150500564f584a114e644dc3f38a7d136e26f44da8d5f122e26145ce8c3f1e0e351c06b8041002a19b45be8f24802b059c47489eb00a2216400a848d009630d438286cb03d2444c97782b70c51035e048816711d214540288859002a1234245841d009630d460887050d9629e40f49113068a0aac15b87db10321d7454187c12366430a025c1670c9e1e5c3d087a50fa62a0c1f38d97207a20ac025901080a30244442886d01421e94175804b0e0a07a415882b7068a0e5440c8a5707da2a0a003ca2506b627ac7508163027205c41a4800700a205dc2e8801b01ae0104102841d031a11045388cf5091e31b20c6c1e7031a2a0a0f3ca7b14f21a0c0f387970f8244e453e42058b2e156425984bb0a7a119c73e872903cf29ec53c86bf031a2a0c81e882b14ae2a04a8b8771138e467a0c6ca7b29ea29e2003c16302e228941ad89eb0ba20d24750801b01ae04e4227800703ce0a74259852b0ab20104102818d16d22a0ca2e8637202a1654a319298853b001c2208a79083a04e453d86bf144a2d3c17d90d4800f04e453d81631d4205c4512835b13d6113c2508a7308b6174400d8a710fce26dc4de8bab1abe001c35f86f90d9629e4394852b097210742a1857d18da1f644c884fd1645001e86a813914f6058c7508171144a0d6c4f5844f09421f9c4db8bab12ea29cc538845b0ba20d2400d80d709020bac17382e905f60bf40038a570afe31b4483841d09f210c42598be9227e156c2ac8a8114fa498c020826f0c310936328824c804f008c0134299805e492a03dd19300f508e63e28238852700ac6bc40098bc20022147c5e10da1049e2f0812680171784005428b8bc2138213dc5e109cd047e08f8a74822f045c53a411d823a29d213cc5f914e9098e2698a7484c319ec53a425d8cee29d212dc62d14e909663158a7484ab137453a4251899e29d2127c4d714e909363018b46806b183401a424996de0ca20fdc1fb1ef9090e1a7828a8483003422b423f8c1a148211dc2cf16cd03ce33380f280cf019c25b421b8b62086a11cc03f189908de20185be84670d843b4422f86d6482a113c565154d08963918f008443170c31a41e78b862d4a0f2c603167d069e3c194e6834b1044248410d9d4204320c6c1631d4228940b8820506920632028c1631d4228941ad89eb094229cc102801b027229ec1a492ab15063d6419f83d5058235dc12780510e5229d45088a78829f04e453d840d14f904e6512835b13d63a840b1834902d629bc1a481631d4228941ad89eb027202b45ea41398692058c7508171144a069454181391ea61f9c4da8b9d10320f546e8413986920d6c4f584a109020694104814f14ae37448eb8bd5027201046e18f6108e62d84a72414f86f6) (ReplayFast.packedGroup 6 0x21418f81b5189e172c02d82b3102216543ae841d04ed02662c68098858730fc53b8639147d048e00b916b1b890266091805b102252847bd875d0f0a021c1618099063e0c6c2b481b506be465c7fa82df14f654ec53c42df9e221eec17e42d185161d6a04cc09902450b0e09194a1010e20443ae8f7b0066016c15981050b8616541c9841d055706d413bca79172a1b82091c033189e048c2c6808505b6204414c8790824716341878c4f058609dc18d835f063e06d43db882b0066120402d82b30af2204414c8ff50f224584274850f0b2a3de416887ef136a30fc78886f70246208c6e580912146167c7ba823705550b0e13b82df202909de2c685651022313c196829714f20c3c415875d065a0bc413b805b0566313c3f789bd1abe29dc4db8975137e25944da8c3f130a33ec78886db13d629cc4d18a7b02da2824858853b09e6437447c821e852f0d7c1614277a02a0034107825b062a06cc14b827716f24a22196c30f1056016c51f9475187e3c4431c8a7685ef436440b865515590b4667d82d085df2c5c18e42e3a5ca372a019c58d0065055685a8a7281530fc40054033806652847bd8811010e02a44158155015220ac78880331ef620443ae805b056649143f789b7137a26d44ba8985187e40547bc8393061a06bc0d681b5019e399c17180f52a7629ea171ca8b15922c0c56540f5951a2abc85b8ad4815300cc7bd88110eba5284043805b01520c7c18d81b506be033c55d8bf91ef229eca9d8a8d1aa62b72054c0331ef6204408282ef01330b8c80a403380b60acc1878c4f105620443ae80991e0a1fbc4de8d5f130a00cc74b80a914fa29ec3cc80f485a3339453c4033989e00cc80a800d1576083c067835f04b502a605482aa81330264627837500b5039653e8cb321ad02662b2809881532b345458acb1a36120c2054099861e20443ae8c4f1056016c15987ef137a261404c84af01520b440da8cfb19ca523a04cc75d1e22055402f8a790fde26dc4ba89b5187e0dec17c90151ef2066c04c90a30ca229f43608e6b21aa43740268bad05ed02667bc87ef137e224c5458a4913ea0aac072809909090ca63f789b5173a2a0c18eca7d217629ca18bc00d1922002c01d8e3511510bbe04285c705de1652188cbcb214a2ab2187c05b05662a0c53e87e9136a2e742b28a7321762fe216dc08505b50c1610d800885fb1d6c6d0828a80131b9400442fb9316550c88842f195a62c7c1f68e03058a38d20aac15505df105486d42e3a942021c16fc31f0636073c08c42d380fe1eec63842d18aca021405484af05324584163c0cf16da078a159c3490566016c16982b306920b0c163863f010a0b4416dc43d148d0b4615982c7189e02141a4896d019e0144596802f22c2465c1689245005a0cfc08292f505b62c4489a42db8f6e43aa168c2c7005e0acc1a4863705a20f0416d8b2d010a2b1c2e3830d248a06d48b08f790b2a2fe419f841d0a02143c21e93b107aa20ac0678abb19f629e436f813317c625ca16dc05b05af0acc1a482d385860d72168c637058e00b402d82b306923c1418c94a1036a29f41ae81dd219d0b1e02d82b306923a94782831b0632021c01881d906b90b0e2b29015061a0b0610089508567029418682b196b2016a063cd8117e226ac06386dc855f1afc3d18b8e85572b348748ac883b713cc11b400f810e0ad438e8baf088610ec018800f0406076a154cf7715f509be13787c30ea907e66f881f90d92210a0fccdf10dfe1bf40fc845283a30744101953084db09b401842a78f522ed2133c7bd04cd0a863a9824f00610a7636d86e10d8a0a2499342878fce180c645426d822e41ac0ba42278e3a089a135d10702e9099e12a8752828f1f9c89f9171136e26f40df81c71246262c6af888f028d087e328864a80cb1ca4041801b00c9082e529805914d5047e1d3811d023e0104943820b05c60b4210bc21904ee406c37940ff841e11346d0887f04b205f4408839b24c606cc2ab84be81bf183c07f80df0af90856300857e84274f5cabf8340841b1ca46d392d0839b4b44135948704163fbc0588e170aea04520ccc2592329065e21f8ea483070c6c18f81dd0231056e1b09101046505461048d0a8257460c84780a282430acc0e640f789d203dc2784107989e0f04081c31b06323adc06c40ad9e220fb480a9267074606b40d78811068e0e9c1e280ad051d03de1299263073d03ce3b2932281e348f400740df843e24aa06cc3a52a460862062c03b043222a2059c3c122222f8475b831b063e0d7c8cb40a987824642029c361136e26d45d58c3f0afe167402f809127fa0d0c076823518cd00262b2882b1e22014c3e0916b104642bc1eb80b706820d7c6338215057200340d88759051600b40cc800902a1014e74c8827207a4bd489a92d10ea6433413384d10062503ca824021832e29f43af8a79018a008402d92f50f8a20ac0ad8a730fce26fc4b289b5187e26dc491854f1e2229dc8fa8651216a180c2a185e7089e12f45924021832e1edc512820d259a03143ae8f111056313c43f80530a460d841eb93d706823d5495494e50152209c934841b0186193c73f8021024212fc07b860100be02cc3f389b7137e2eac4b2857f283102ce06f80d9020e03c482d903480a70314512875d041a313c788887f00a6127421f841d082a)) (q (ReplayFast.packedGroup 6 0xcc51282e5012228fa0d1c7bb0eaa01fc1698f610e3a471480b80d2832714d49854187a6420d1a0c2d193202905ce3ae8bdd0e8604a42bd41619a9a39ca0a3c71d153504b65e48a7a813b06d4916409385d211ea001c05b14f2000c0198093144a295c53d82e7176d000e0018033007205c404e85650fd626d461f8a7314ee0246048901481eb17c42f38bb30c0a3b9a04ec09d0066024c001803902e21fac4da8c3f14ee15a43dd8f11202a3de485a844f118e051c8e28ca11d06034c102897d1be600b47c3828a813b027453c40919e2242d4851844f0122511c07a409d806600e40b887eb136a08f4049c05b013a024c80a8565000600cc01c81711ef21fac4db892302c205cc0968a7882e709c4006803307da362c58f8e6522d61f049318b3102e611fc21e9107068e0d048ed8201022a032c778412d800600e480a809d1ef200cc0b887eb136e248c4da8c3f02c23c4409690b50b3e292456586bf049104b60199015013a00e40018f790aca05c43f589b7124605844de8985033629ec0b6812d147d05861388f110f7625f45b083c5097a41ac07c8a770ca217c204ec05b007200cc0b887eb136a30fc7bc80031e22405453b90a3012226dc0498481144a15e40b08185013a2b5456b93e11e35027604e82e50345061678883ed068e06c470183a7078a23b4147416194f23c4437b81710fd626d461f90b50ca226fc4b284810af2058453e40f5841e2bc2049c05b202a024c13880390aca000c0198f1102e23de43f489b7137a26d44ba8985187e29dc85a844f028e03d45378b0314f5051e8e287bb0406033c387409380b6024c01c8565006605c4632409380b629e4019803902e2000c3f489bf12ca26d461f89b712ea3de437b8565202a066c5128f110af2024c0a38651214642d40488185026a30c47d9817b25ba01320c2ca9102c343a425a81da828f2894566932d21ae0b9452483651a29024e019803902e2000c7bc8565202a066c1bd8a2514de3c443f489b712ea26d461f89bf12ca262c53b89a314fa1edc4f590a3030a152c874876b01261222096c18b1ded027652791f3028e2932026c15914e609ec51f80c1013a05840c340039506064c0968481006600e402d8f93202a05c47bc80030fd6088c4da8b9d187e206c73d859d07aa0804859400397f240540cd81711ef21fac4db89b512462e7461f8be7195a206c40b8e9b1c4e16745838871000620fc486804d08c21be449f4003800610247534195822e0e82096c0330072064c541805b17f2159480a81711ef21fac09689b5173a30fc17b8e270f2e29bc227845919c229ea0c9ca8300b62fe41bd80390aca3e4c80a803302e23de43f589b5173a30fc5f3831129d632b474d886711ea28941f282e52806410a096c171025a3d6a0b5c105007320ac2b2803882bb0d940b5412194e6199458b94b6807300e402d4099822e2f7201cc03917f240547bc87e7136a2e7461f8a830b4a389c3328797089e3384a5b4089a14a2e8c55840399056016c2b28a830066058c3f489b511b62e744db8099011203040908b011cf620645fc90a50cd6291401c8a5c824303b45fc40998066058c04c40db8c9e30ba044c05b0aca2a0c9b489b517f22e7404480db01db3de4066d0150cca53aa044c1210b8600cc31b8bf901da110414890150b2a02247e1802d26ca26d45ce88db019a0c740ae87728243016c2b2803302422fe40c98a8302c61fac4da8c3f173a26dc49180db24c62cc4694827714e613a41bd873721b2199474d879705760a9ca75891d1c92330c3a941938066058c3f589b5173a04845fc8a831a522c0469483d51f9504865fc85650066058c19440eda6d226d45ce8163063a28ec56e8aeb1ac22952066cb01173a18cc541409b82422d7a019c2b300b600cc1e383c9189e026c04280cd1e2220ac3f789b5187e064c596836101da02447bc90a314ed03b61a0834307ea45840ca823501d9064e02d82b300663a9431f809b05b60334922882b0fde26fc4b289b5187e236c4de8d5f136e248c78880c109d20f0452b8a7314de29dc4d18a3f216a154476f8c3105da040422a8d411d7e38b44c840cd80b60acc0198ea50c7e026c9228a7305b6313c3f789b5173a0f04541830d17f2033c33294b7157639ea04dc565006608840c9882b1e223a9462784e90782016c159857914f227ac53b8a5714e6268c3f589bd136a26fc2a684c5130a30fc4b290b5214642c40668785005629ec35f8b7d216e116c10f87750135033678887eb136a30fc85889b7131625d453c854d0f6e29f408886c1196a033486e879f0945064e0198c4f0782016c15981930aca2fe453c8a8313d629dc52b8a7313461fac91d83df07ba26dc4da854d17ce248c61f8b07216a428c04984a31f2210244d3822b871217c20c9c22100663a9431f82c30aca10f42e18193202a16542b487850626096c10781b104550b0e0198c4f0782016c15985650fde26d45ce8c3f17f229e45378a8313d6295c5398be71952429c713854d08a2128a13bc7ef136a30fc67e8a9715721154331859a844309dc110805b05663c442b2827b8fde0b0c4da4277905608860198bf90782016c159856516021fbc4da8b9d1a522a0a0c9cea50c7e0f2421e855b202a2fe4006880d0a2609ec29b803d0326088204cc32917f100ce2c680330132) (ReplayFast.packedGroup 6 0x26d461f8b9d137a261448b837b02960c8c71c8dbd030e001c5128165102e04b43278169036230ec53982b7181a29ec9f880b702250596191837b000629c43cb8f590f4e1ea461d816514e64fc4089c11313d5052e074800314e210ac3f389b5173a26f44c28d5f136e2eac4ba8a3f07c20f8c0a588170c9e06c40df8f2d0cd24afc4368861039b10cc3ed82831eb906fe327869f0ce204cc1578a7a83634364988813314f5052e51f83e30f2e2054193815114e503a60018a7108561f9c4da8b9d136e23a45d5897501d220645f5881b0f52052c52b8de31e5a19aca8892bf10da17944308433184e337464a8f5d053a1f8413e838c8297000c53887e7136a2e7440d864f10321ea47ac879717d603a4539842b136e25d40d88133022619ac4f58f7f257e2c1c4368063029506c60748a730f2e0542074c00314e210ac3f389b5187e2e744db88e912ea1cdc5f390a51efe4afc40c881b1d363d643d482a70c9e21b445e8133086603a452b419586be077428b405187f64b440e680411d260e0405b8d748073014401c41158f2e48aa03dc0eb0efe0f5439b87970f421e9c1538e930ea601ec6e2891d27a62f846de8fe90dd63dec0f092630e3a13a434d8ab10086392205bc7bf0f7a084c0208435022a02dc64f4187878202cc8f494a082d71efc3de816b04c201020a5c433029505ce42e87dc82670964099816b8f7e1ef4020811d02fa093c3a5926482a348ac968833504e2447a0a5cf91192904f658882a08267371407fc0ff049e498c136412d973e256c292921681ff2d840ba40eb8efe02b4135824f24c500ce0198a7c81d33d7464a813d0fc2404c7c8403380662a0a056c259102100ce0748033015a03ac02d40f78e3a151432282cf02a103ae537879b000629c452b87e7136e26f44da8d5f130a2e748009067102e52e47958ca907aa03ac7c28a09144a3d0c7b3835d13d6255c07ac6691dda183c60a40eb82d20f5410e864514f61b1c737937d22260bcc78d40e980b600cc056879b0fce26f44da8d5f130a2e74537831d2002295c9dd80e9295e051c0ba40e980061e6c3f389b5173a29cc5f38a5720ce0f54a5c89bd1abe4b3450481751e8600341078e1701d23bb4164812917ba085a074c00d041e3384938844f123e0ed467a40ad8006016c3f389b712ea29bc53c90f714e100ce02d8a7d150603ac0748033000629c4537800312ae001c3f389b5173a33bc334906702d226f44c2879b06f603d419180ad187629ec15b937c81eb1f9c4db8bab136a2e74677866920ce05a43cd89bd1abe400446d8bf5144a28fc17282430f963c74583887110da210c7d2806917a2183c184822d050a2182075ca8300060dec074861b1c162a7c51486c1000e1fa467189b7137a26d40e381bf1316357c5ce809a81d300cc0748a8301ba1e6c3f389b7136a2eac4c58b9d00a2419c8ca803907aa1d7488882531ade29ea074c61b01b9038e7b380b281bb000c53840ada5a24c1410780ad0e2e1e5c40c83d525a6036e19f80b1022902b623b85af05c500e68ca8bdd0782000c9689305244245340eb8edb01020c645f0811907aa206497387971ddd00ce02d8a830fce26f44c282ef277629f453980030fce26d45ce8be504b200e4677906707aa032440883a902d200cc53888db136e0dec056832302ea0034120820f01fe49c4a6e87ce815b2f94677906702d22fd40b18a25147e0b9412187cb1e3a02b418440c997ba20340ca40ad960e01a441f409982ea09645ee880d022e0e84972825d1b4205f2019c05b150600cca4b409181320662019c7e7007200cc4da8b9d063901466de821503be20f2019c0030fce26d45ce83c104b206643c58bdd022e52d45f080d9260a45341ea8319010231a440c80330232193c3cb92bb19c214d40be403986f6000c02d87e7136e26f44ba8bab130a02441e0805119f63984099936b015a06d418c908700be08548ca849900720d8402640ad8dba33a472d409180b6001c0488a790fce26dc4ba80eb16c61f9c4da8b9d137a357c4db898b12ea1edc36e81c7037e026c5488c951545026e67790670f3645140b4809a812303244f0405180061f9c4da8b9d00a2180412c814b063a0322028c3c10006204424c803901220d84028831b062e21fc02b409189320f0440880b3009a0c6c843829906be0cdc163405186c20c640ba8051039e033a026d51f1d6e324201cca7916c6000c3f389b5173a29e41e088110eba26dc4ba86db0dba03240da831d0632421c01980db09320f0440880030072038c35e850b0aba1e4401f817504ca0ffa01cd51f02e900ce07480dc8007016c0018039006605c40b58f11144a29dc0268441010629ec3f489b7137a2fd4491898501221dfc52d8fe916e6027c25e8a090eaa1e5c8b587c3104607b463380ad147e15940c38a731346295c11880f4815b020c53d832b1ef10246019803902e2000c026808314f61fa44da8a7d0d8e4d34019803902e2000c0b5804d010629ec3f489bd1abe29f43cc829114123d0c4c284c303d23b8436389b713160dec1f691b301ee04540b980ac809b00e453b803302d63c440b88a6f0fd626d461f812d02d629bc001804d0efe15940d1404d94fa15940b58f11006600e40b88a770fd626fc4b289b5187e29cc4d18fb3214604d461881b121aa1b3c048804c8363)))) (q (q (q (ReplayFast.packedGroup 6 0x37143aa8dbd013e1f947bd4039804a00cc00e812101d500ce00e877f00d2000438d849d245a10fc93180ef129214e2012c01d00022a0c7a98a7d14e628fc3f589b5173a42eca5c9067004a0f5451280c905ca009c5c58a7a804b09641e0809103320e84a9180251921009e05687e5093900963c48bed066a0034271817c803b016c000807b0072165c2408003004a0d245388a8314f2001c013804512ae29ec7ac86bf003a295c35f87e71a46161486a89b7137a149433582f50ea2261421281ea804f001c1a48a3f014a2d64721885f162229ec7ac80270d7e295c77494b8803b01142db80e301d20f546e183e9103219f44ed85b31b020cf400e4027878246540378318804b000403d80390b6e165c34f80030fd226dc4de89b512ea357c4c28b9d14e22a0c53c80330646011453d8f590d7e304c6068027089e031c52b8ca9296e20643da864f07be16cc338809b0162009407a89ea818f1fa44da8b9d06f6255c67e8819102e05a420b403394f22a0c000807b00721fa44da8b9d137a26144db8a3f02262c3c52b895719fa391440c881702d22c1c438803314f61afc1928c0c806724344ab800314e22fd42cb84810dee217c0198463141228940e280ff018d044e51f8a791506000c538800100f600e43f489b511b62e744db8bf50f2e3d6442f84710196282462f80d314ae1d54019875d144a39d40e2902d054e03fe5e88f90808b037c02287bf0cf9032e2388716808b037c0cf8db0803b16dc071804501d246c41f480cb003a1f442ac84b881d3038c07483e90cf903a607183eb07d20104623855908da02c419c854106ae0f3c0a940df88e23bba01cc039150501be0ec8dbc808b0f0416e949e8073016c022807b0002037c53c8a7314ae1f9c4de89b5130a2e7461f8be70a9a436440b8819297232a474d864f07aa21b401c8a7b0d7e304476282f521a900e642c8259000629c43f389bf112603fc01c8007003252ba01cc7bf0f7a01041eb81751b9642fc0be874b00710066240821d02ba4b3464f801913d601bc51240df94f21e5c022807b000212045398a571eb21e843d387a90fce26d45ce8c3f0a9a3a6c153886d1096243c089825901fe28fc074800716b2029472180de81ff1f9c4db897514e6302c07f94ae82271f9c4da8c3f173a26dc4918a730cca42947138eeb08c24354204822a81ff000c538825901be04a41e48175086647a467089eb089e33d412f84a281d31f9c4da88db14e60bb477d813f21a9037e588813d005e5412022c04500b5012e025817281372c1c4368863086610b48f0404586f601ec53c8a730fce26f44da8985173a30fc06f90d9008a026c53d8007144a1afc5c3950910323a6c21440df8fce26d461f8b9d06f63d643d387a9008a19948528e9b064e30ea063cbab12ea24fc0498425081e1b7c2f18302816f093c289409b878209640cc809b29421d3408b83a4813706643c380fe80f72a0c02d809b14fa29e43cd86c100f6435452b87e7070e24644db409b816e1edc1bd805b150629f453c8a2521ae433c36082e9038e031c4c6899f13b6026a037c06f1dc501361e0908706320dac02640b780b62a0c7a98a7d14f201ec3f383d505f626da03dcf5318050006000805a80d30f048ca82ff0a71014696888111b7a18f40e98f6480670f04019815125a209c458a404584b204cc0b5826104ba371409e8041078a045ca91400180022a0a01cc24f2a0900ce1e0832e800300cc0018a7114de1f9c4da8b9d008a02dc1ea8001187a2c0452b8039102e01444ab842700d2034425089eb032a001c51280f505ce0eac0d540698fce26d45ce8ca907be19a443888af084e0c8c1ea89bd10a21bdc3228a091f0a28947b392d113d60d740cd80f5002607f46eb4051936a2e7401c88170c9e295c1ef8ca90646000c61e83d50efe29bc53990d904b202b40288a7b01a20874165405194ae1dfc38e94af02ea54141e48dcb049e479c0be40398efe000c3cb8f590ea61d549e98fe9219a06bc0978ff2800300cc5378045016e0f543bf87e7136a2e74075807b21b229cc028803314de0114075800314e21f9c4da8b9d00f6205c33480b702d21dfc4de8985136e2fd451f83e110e2000453d81f90072107462a8c6d0c0201a48ca8a2480731dfc0018a711fd21bac0da80d103ba001c5e88a24800300cc5378045016e000c53887e7136a2e74075807b102e05a43348a3f07c2219c4458b0710964364539864f084e0f543bf88db137a357c4db8bf517561bdc01c922b205e001c51287bd05ca010486a800118aa4afc9f8860110c627ac4c885bb031e54ca000c6d30e6e107420f8fe910f606d400081a9025501ee001837b016e0f543f389b5187e2e744db89230f5204545398e9b00f502de3bf80030fce26d45ce88190f2e1d4c3aa93d31fd206bc0ba90a525a229ca022c00314e21f9c4da8b9d137a357c4db8bab12ea1a7c3fd8a79085603a405b8b0114ae32a41ef8045102e037c6f18f2d0cd24afc43681cd1dd9037e3f389b5173a32a421589bd1abe26dc5d58be70afa436458e92bf10da250c31284331f3901161ef800314e21f9c4da8b9d19520f5421589b7175625d47ac87a7102a0a9c436804514e6255c79680df1dda309c66e8a25259a2822022cc3f1f6616747bf854d008902de53c80e907aa000c538842b0fce) (ReplayFast.packedGroup 6 0x32c39188c703d20ac450484bd04520b640534039934604e4539402794f2008c00083c1004a3c4406e8a77050e017c84381b50072009c53d953b0eba079a01cc3c101ba009453b800100463c44143805f06360d2401987e7137e25942a49087136a30fc4de89852a2229bc51f827b134629cc01c80c10d4e072453d81310316350201cc3c10002005c788800307b6048c43f81e2806700040128f110006043a013c3c1002e02d442a8041004e2c440f340278782395496881ad05aa41aa011c0250002000c013802d14f229f47888a710fce26dc4da8c3f12ea1edc360893f192a29dc0878a5700461e640fa854d05ea29ec75d8e9702a900b6000800307820fb403380b2804f29e40728a7d14ae009400180011e2203743f389b712ea32d4212913f036a1b045d58f2d0782421c57b805f253615fc52486010c1e422c24c9195218a0134509402590560002011c9b7136a05dc4ba8bab127e1534011860f19b60bd4038857f036a54944f5401d8c2a395a00dd2b300e5006611782b080030004082401581262192008c60f1f4d000602d8015003a00043fd80190036009400885872966009c01992d100a2065c93f40118002007400a801b004e009400c85b7005a2a0c7509437292629ec3f48ba3173e26f41ea864f130a346c512844f1f0a16cc50380b1002100b601280150036000400e84810d3e009c019835d150650dc0168a7a8067148c1198789087e49fa016c5970fd22e8c5cf89b7137a26d453e8169131626145ce86c70f6a331468d81e9056e212c338890f25a2117c70b84c70e91009600d8015003a00040018081004a1dfc10640258da603dc5418007090229eca1b85970d3e2e8c3f48b9f14fa05a44de89b50d8e26145ce84a10dfe1ed401693c48037006400a801d00022c0401280330072369400d803d14aa2b94a0d8a1e807b058c5128ba303e1006e01c816300323694000801d002a0094019877f0b6e000c3948da700de48b437583a91b6a203c1e581b5086e46dc0a4801b028a28fc01e87e9136a2f1c5ce8739147500f65508a33035627e200dc01b015500e6000801d002a0064012803316020a0439482b1007a2a0a019c77f1d521c6c29887bd245a15bc4ab843f05164ec2012c0191602005400e8001004a00cc01c8a8302c600f65d18a7a80672c0454182b1006500e6000801d002a009400c8b0101fa02940198a5515d62b9453682ed171500cea1b8ba0804b16dc754871b08e21c549ae92d1075e00f462380b90f162f746de819102dd006600a801d000200643bf803300d201146ba8025271e0fec3e84025804a03ac2589263078a10fc44c828f1cc9006600e8019007e01ec01c8ea080f700fc00e801500020064013807b150629ec3f48ba3137a0f544c2808903d2036c1a34089998a29f203dc01d002a000400c802715060f040018a7b17460f547b381bd17c100fe00e8015000200644ab80270da61204001803f094200b6003802d15522bac5728c371476280436393f119fe2e2c2c2860b05d20bac2018ed4805b165ca1b8a7114fa29ec51289eb0d8e1fa45d193f1171626f45cf8cfd02d216141758985080607aa013c71b1251006600080150b6e007400c802d02c6009c158402d805a006453e8a3f14f64f04512406f9022314437640198002005400e8531087e498c00c402d800200542db801d07820064013802d14aa2bac5728a1f186e2f7a016d43714fa28fc53d8bdf1411009e1e080030e5203f40ee81831d6e2f841d29523066a2fb415e810b0082092c0bc85b3092e4a1c64886f480331c6c238885f1c121a7200ac05b0002007400a806f003201ec0038003004e1dfc1a4808106ba148c016863b0ab610fc93f851320ea1354a7283450476557a03dc05b000e01ec0408a8314e650dc53e8a5714f628243f386c71f3e348c4de90d50b0a19bc4c282f508b63c6437f40818e520b8203dc3490e36137c750835d0d0a148c01686ae80df006400e800100de1dfc0128069021a3a8409280d480df016c00c8015003a001c01cc349078200fc18d831906ba020406c81d7018a244c00580908033016c00c8a82804f01bc01c40258efe1ca46ea80ee803300740008019004e009403787eb136a2e746be94b680df1dfc38d849d245a10fc21b93b11d7a0a2a012c027003a00643bf800104b202b401283a91d4a1fac4db8bf5144a295ca578d950e52027201cc2590efe0094056871b093a48b48db93b1029205d413c8cdf0926069435e4027803a00643bf800101d601a402287970fd626d45ce85a48033005400e80010006009c5388f5314fa29cc52b87eb136e26f44da89bf131626145ce8c3f17ce224c85d8e9b20ce32a41ea8fdf10da247442c801914f61b1c5c58231070e32aa00cc019295e1c6c0ba81d7206e3ff2013c015003a000453e8a730fd626d45ce90bb0072009c323403f87824c5201cc02704b24ecc1ea80c9232a02b41e192630ab610fc289826304a2027c08f40278132009a00ac01d000200540b180a501fa0ac200ac01500b500962ad843f016d00565418bbf00720fe4580801d004a1dfc00094b91cf61e5c32787530eaa0054044871b245a38f420990cd007e0a2a00ac77f0eaa1d4c056824f04aa0a54752803102ea027c0a4814328ae06bc0bf922d1b0a12942538014807300e454140458efe)) (q (ReplayFast.packedGroup 6 0x199401e40458eee184469240418cca33ca01fc267299500f66568c3f173a3a6ca2d402780b629c40138a78807300049f24027944a00740038026806f00dc156804a804f1fac4db8bab17ea2f6446a803d0072009c3f5403d8fd626dc3f0803c80731b1436185ed007100f64ba8bab17b2233c49f88d522b20bac7b795350b0100b61db8fd31939009e4db88cf0fce26dc5ec88d517b643541758f6f2a3a2d3a012c7eb136a30fc5ce8e9b01c100760008a80802b1544172856b0bfa38b48bb8840802342c461d40098e463012001c5010515000602d801500120004512800700221b4c7888003007a1a7c3f589b7137a26d45d58bf51246357c4c28a71021e29ec94d90031ed615f420e8027147e00b453e877f1fd21bac0da801d060e0ea40128a5714c6545c1d584bd1eee1b2c59183ad107e3f1432b8fd4803b00443bf80010012289478880030fc20b9c52b83ed04de023c00e887f18d500b678d87991a360ba47e2840310763b54079856a804f000c0048001144a001c01e869f0fd626dc5d58f1114e2043c2be841d137e25942a48f6b25f2005453d89b5187e236c5fa80110da60b9478d8a7d0efe3fa40da8307005a00fc52b95171eee0934365883f004d00fe3f589b71e220b9478d8a7d07522eac4df8965136a30fc369803f03ce29ca01fc2e5049a410a012c3ed011e37a4635401da5a20fec6c580410f2e32948574015804a1bdc0048001000e00443698f110fd626dc4da89bf175630fc4b280dd002a3a5c53b801d14e5005600180011e2200245128007004a1fac4db8bab01ba26fc4b289b5187e236c37b80110da629dc0878a3f25f23dac2be82e5003a152420e801514fa1f2c78e883f004e00b632b81010d4d009e4438b070146046a00ac011001200043bf87bb02c23fa2008c05b001200940b88001144a3c4400187fb004e1fac4db89b512ea2eac5fa80dd002229dc0878a7914f63acc7d2857d0d7e241446b84252a2e26cc00a83ba804f29e406e8003000200b400480250dee0c8c0b88a251e221fac4db89b5137e2eac4918c3f12ca00fc3dd8a77021e079453780df004d00fe3f589b7175625d47888a7d021e16640bd815d0e9d00b600480250002000c3fd8171144a3c44016803f14f1010e7bb909d127d00fe3f589b7175629c40088bf5136a3cb453b810f147e29ec94d857d05ca1afc48286612a2e0eea016ca251e2200b4538401d8c0615242be8651216a40d486e801d0ef900b60b887eb136e2eac00889bd10a200b453b810f147e29e497c929b03ca3dac2be82e51e5a233c537842503f62c8c41d885f050a0704504402d8fd626fc4b289b5187e26dc4918bab005a00fc53b810f134629cc0f281570bcd00fe4df8965136a30fc4db8bab15920934557403996461304185402d8fd626dc9f4893e80573e1c980800d0515005e08c81028013016c0008f11000600244158017005a1dfc182887f07de00ac019907500720a04068803f0dce10fc7528592807f298c79e841b04e619e47ff875480730f040338ad280672e340ee80c300ad00ae18287bb005601fc81e83c10a6e149c34a402d8fce0004004803310563c444db8bab01ba29dc301802c80671f9c4df8965136a30fc4db8923175603740008009002e00cc191882b1e2200f4301857f14ae268c53980450b3900ce000882b00060f041f68067163e302404b81070572086442a82c516f214441a34027934629cc2ce86a702b2180c2be857f0ca242d485191f515c643744aa80a080330d7c32e40178002002478880dd002e00f43018287004e315200bc0011e22037400480190efe20ac00b87e7136e248c53b860318aa107453184bd234229ca00bc0011e22037400480190efe20ac17c837b078246541378123002e2be42c9860122d601043f581d717f61d4c26d84d1136e010c02f84bd0062248c0c18129018201cc43e889720a1008e3dd807f056a1d5406991c5242a4f4c7488f6080331f9c0118019136e29f451f8a57237a29ea011c01901ba00cc00483c115f21fac5fd89bd00be261484381dd1655006601180dd006600240168bab136e00243f5801926d100b62be857f004f107402f92d1229a47ac93f402380460004004882b004e29f451f8a57134629cc53d86c705da32eca42904313d629bc10382b0804f00f401180dd006600240008f1107822be494d87eb00be26dc4de9087124626140ee80d901f229f4616904126cd008e0008f1101ba00cc004882b0da61bdc01e802314fa28fc52b89a314e626e40238cbb00f9008e0008f110782008c57c805f2535008e41583c11afe421c8a680d904320174888823920150026013802d004a00040118f11006603743f389b7175615fc02f803904360024406880b0f0e2c4418d831f23d20d7c8b08ff5215e049c2bb4039807a03740008f110066008c01380250fce26dc5d5857f137e25944da8c3f124600b419183ef007200fc4d18a7302da011635385eb15c62fda01fc9b7175615fc4df8965136a30fc52e865118b62b8c0c0805313d100f60128a76807300041f7802d1e22000c3dd802b10fe20343c38b1104e61d6c20d867923aa4b1c57a402794f2009c012800100463c44001803314e2544453b8a3f14ae29bc17687e718aa0a1c86a89b7137a26d421686bf0db2248c4288c3f14f61eec01c930708e2) (ReplayFast.packedGroup 6 0x4e00280a10fd226fc44989b5187e26f448b89b717b20094028869f00923c4456380450aca029c0518013014200946928c9d0eba0ea404f4013a04615e4788861310c621944518881000e27ac5378a0914e6004c858818900ed028e00281dd171a028c02e80f0814f001452c89e914ca297422c901503ae028c0688a0703861bc2050c02500a2012478884410fd226dc5ec80a714ae028453d40a7800a180491a8f3d26f5028600285c30882165454480870eba3d5c6928a7d0c261e643638176804b009405080491e221fa44db8bd923ca184c308860100a2014c52b902310c229ec4f58f110aca29e44da8c3f137a26146af87711326223c57e8a7280a700142e380851e0a16540298415088d0286050802594f2295c53d8025147d028602887e9136e2f648f286010902012478886130c221a7c0508a572046218c4f58a7b0fd226d461f89bd1abe3de449390b116fa3f542a9903314f1028e002835f058102860029015001a2cb4782830d05b61dbc1b09197035a0ea402588c1226a308a04fc005262a405406881ba813b001422080850b96165480a8a8921e24532046c08d23c9025e1868004812b1fa44db8bd9012727048f2406983fe0012032cac7000901860378d2480b3271401fc08d1a4900de6238bfc806b00142218781151100b60ee80d0804b1afc9f64015800e421412b9082800f0be4002c05b144a00740308007002a1fa44db8bd9000a295c032802d147e0094037809d0ffe34f4541875d14fa01fc13787bb00ea464c0c9900a805b00dc003802d0fd226dc5ec902100ca29c42648849113a00a4490800514ae248c5d5802500de42143ff8d3d07521d7453e803f14e615fc5e0803520a100fe0308e970a7209c49684025800e1fa44db800514ae2f640328a71012a40844da8c3f173a26f46af8037005a01847888a8312ae29cc74d8025054e0ab440c94450fb60f5453e875d007e047402c4065800e1fa44db8bd9204226d461f89bd1abe00dc016801500c2020c01e804500522184431899900ca28fc04e8a830aca29cc0af8227141201a453e8761029d01a600a806101061fa44da8c3f11b626f46af86f70e6e068c3ae8109022238b43dc4065800e1fa44db8bd9204200dc016803d008a218c00a800514ae26d461f8b9d00d22a0c2b28a7321b23a6c153403d9e22012201bc2e5147e0b9c52b82eb05d21f8400387e9136e2eac5ec8923204200f453884c922b221944248843113a00dc0379085017e0c042028582806f001c3f489b717b21f841738a5705ca28fc01e8a7122b24084264802912420bac1748865108602544da8c3f173a26f46af8f111506255c5398f6317ca3a6c01282a7055a00dca22841f08a21334207403d8fd226d45ce801500d22fe454180ed1ea629f43b0803c80c3016c04b816300922894788801d14f628fc3f482e5008a26dc0168bd920422194030809314e101862b28049144a007404b816314f61fa44db8bd9204226d446d89bd130a2fd451f82e5005a3c447bb8045002a1b4c5398099013629bc504806100ca27aa04bc05b0092289400380151e22007453d87e9008a26dc5ec8005204238bc52b886500d229c4037908517f60c04049406980020fb47888569202a362c6f48e650f8201a40a1828b012d00d67b984cb0cc600d204ec2e50fd200b44db89b517b22e7446d90211c8a39d467e80451651026e0f989b7136a0cac49f88db0f46035c1984099a086059c3f6406185ca018204ad02109924564431406190d2219443188ad012a072c0308842812b07dc6f88331012a3f5204bc2930061024e3068f6b008502461008246811f2b7c5598a4f152228647a387ec81130fac860408187524214538407d8eda44c443040599cca05d2000c00100b101e6000807880eb000403a407b80025632038c001247101be00089ca80d300044774067800255e202ec00109dd014e0009394809300040244051800202ba026c00107a1012e0008794802b005453c403d8fd22e7c69289b70bc650f200ac015144a29ec00e87e9136e1dc472840278ef6200414486dc80230044852401594f200f45128f11004e1fa44db8bd9002a1dc464c8045000a408472e8e2f1002180426c83a914ee21843f489b511b626f46af89b717ea25d440986f714ae15940268a0900a2012c51f4051841246cc1b28ad2809b07148168f330fc2401420e835900c2017c73189ea802b00f4512802700a2017402680530aca00043dd821d15a21fa44df8965136a30fc46d89b717ea3c4455b8651216a113c8e28ca104122a5451f854b026a0052029c7e9136a30fc4db856500021d7403f84bd15a23c4455b8053216a1b5c227893f238a0b941048a3e809b00043f494310099017600080510fd226dc4ba89b5187e00f45128f11004e15e450e8d5515d21eec02e8f330aca000456889bf12ca26d461f86f7156e194485a811109e6113c11b870f0902033a02ec00112ea289450e8d5515d21eec5cb8f110eba01fc3aa84bd00a63a5c06987110196033a029c00115a2248c4ba8ab70ca242d446785e70be218247dd8433200a55ac41d4051890e00f2026c001136e26d449f951705ca082a01ec03d1505012e1728047808e2e243ed404790d2265c71688410a3a1ee201ec02717f200740228a250fd226dc5ec90211c5e26d40138f79173a))) (q (q (ReplayFast.packedGroup 6 0xb2050c0450096024e07d8092808b0114025875d0aca01dc0078b590fd626dc49189570ef21ddc3b0806f01423272022c00900a2012c010803d0aca1ddc3b0804516b21fa44db892300de327414680a1805229c2022c00900961d7401e8565005600fc049808d010a01ac1d486f30ec210e49e9807d220e0634551402180420112025d1e3007a159400c403396b23492014c0c117f604dc01488651242220411f804a800b00cc0024017802e001204fd27f0009026e98a80048133060c002408b8116001204ad1910009024e0ce800481230b34002408d81fa0012044c2bf0009021e5558004800f001c34040859a26001203fc745000901f65aa800480ef0ad40024073800e4c9a038d575000901b600383b880d7468c0024069a7ce0012033c1410009018e8dc800480c3440c002405da20a001202cc0870009014e0428004809b0c6c002404b800e01ca023c1df0009010e0eb8004807f0774002403786c20012015c36b0009009600280bd2aea405200ac005001202142e38b2d1e0a465c14f83a9220648d42ca900f0a1e1d6400a4021800a0d848d88f130162022401b401b800a2cb4782829f077e009200ac9c500d5004e5d58bd90029002600280090692004c1ae80a5003607745c6931500ba0534026829b012200ca00dc01d14f200843b8801a80430014004801305ad006e02480191e21004e002800900420d2402480131e220074538860d22ea039c00d83a90ec2077c0eb827f122622fc53e4021801200845ac80650025008600e800500262aac0ee8a71003700140248f110c1a00241a491750fce0ea44db8321175621e2009c0491e2200740098a710c1a350c8f24013800a004c0048b59003a01241a48085165a3c144b681d322c201c402692ab118254bc00d85c700a61a0cad2401b80923c446a1808c8027007404b80128033350c69840138fce26dc5ec804901263c42007cead0009002600e80070056002400980491e22003c3f589b717b234c43ae80210046006a007cc9b007e0124788802b0012004c40083a90032003c53e87e9137a26d46af8c3f0aca018c00fc059000900660028019007e0124009802b0012012c0218f57010e011a00cc005007e20041d480491e22007c015801300322b1c2b287e9137a26d46af8c3f00c229f4031c7ff0c22184c52b8a0914e627ac81190b110c6053c4304061800a2b1c3dd92fd202a075c107914d017649ac2c7955f068d00fe00380050026012401580090eba008415a804327e9007e024803f1e21003e0028019056a2ebc55580670a1e007c018800f0546060a02cc085057d012e002871d03ba07543a24047800a20041d482be803700140038f1112462f645d5875d00421ddc9e19423056a0bb41088803051a0ecc3b08a9114322a8c87d88652106394c48d8881127e315411f81b5083e210c0d4801a8047008c002404380fe1eec3aa856501a63d848e2402b800e00ac4e280471e22308c3f48d25027629f44da86110086087452b83b114f2433c2a69326808700240238f11005627143f48d25136e184c308897517b2200453e8a57076229bc53c8a0910ca44cc73581b90842010c4214047805627140048c230fd2349409d89b7137a26d45ec8d5f173a2a0c53e804714de1e6c6778579114e453c66587d90bc613d2023c9c512ea29f45378a79190229c2015c03d0fd226dc5ec91e500de012c02480130f76002402380cf0055011e00987e9136e2f640248813007a47943088613136a236c4de8d5f0e6e1bdc10e804f14ae29e43b89023147e0bb4023404f852e0012025c03d14f21dc42b2806080571c4463892968013004c004808300923c440db80051e221c6c3dd81a71c7a48543878f8308de11ac1684009805600244e2802d80920184788402b800a00ac004802d14f21fa461189b7075229f44ba9133036a0502016c005005600240098723061a4da44db898b14fa405410181cf1ace06cc3cb8253009d00ae002800900923c443f48c23136e0ea40158f05005900ae0028009138a01243f489b717b226d461f89bd1abe3c4469286110026016443b8c23027629f41128a57076227ac504806914e500260248f11012a0014004804900261eec0318a790fd226dc5ec90150ee220041d48141232e074c3aa875b0a0a012a004c0070026012400487bb1e2200843f489b717b2200404683a925fa018400287bb202a3c1467080bb08de54e2004c7bb1e2211c474b80090196231c02880d30cfe1d546f98505005501a6858807d10c6053a031c7230f7607ba021c2f5241100b65ec806f28710096002923505b600c2009c04900a2121c00280430fd226dc5ec8bab004a012478880130c1a15f43ff841d0eba1bcc01686ea808b001425080d102b5010e01280491e2201143f589b717562f6449180130c1a2fec2be908509924dec4f58a7b0ffe01b4031841d0eba0a34424886514c6227402184bd253a0e1405f4013802629c2022c005004a004c02480fd008a1fac4db8bab17b201a45398a5714f6282451f82ed013501a60028f1106c229c43069085237615fa022c005004a1204369801300923c4403487e9136e2eac5ec8a57204629c430684c9210a409c53d8a3f075200a417686b1120e017c15440258026012404a8f108027012478880a10026159453d8a5714de28fc53982ed0131) (ReplayFast.packedGroup 5 0x124000800702320044788809900ce0164021800b01b202a402a400b9e220e7c1d0827500aa00ec00540158092003c0038009002a006404c8059006a01fc7ab8031008e09a400882a5048a006a00ac03500c1004e004800725a2159400181d10232018a001c00700121594001878125a201840318071066e37a2008c02f008e0172006c05900d1000e4ab92d107f6003404f8003220d003e00e800f0092004c788400f80120124007801f00023c4400380a518460ea4008821d0232019c026919701b201641cf80152029004653c8009001e012400f89c50002001c0528d251e224da44da89b717b225d45b18010803f3c4401087bb202a01ec7498f27002b0fc4147400f80723c4400780070fce26dc4ba8bd906ba478c69288010c22184c53c800906f6005200dc06700330fb47e54015941229ec7ee806c801f00e4788800f002729c43f389b717b218343ff860d00120dec3f3917518aa26dc14684fb0025004630986110dba009c03981a1134d003e00791e3043a013c53c800726d226dc4ba80a517b254547888d250c26184401386dd00e6066c80a400f97f215943f389bd136a26145ce8c3f000e2a0c4f58a730082001c004837b150627ac53c8a7314f611948bc8010800f007401e80070032003c003805100a6025c2e38b590fd234944db860117b21654400841d0752025400f82aa801f00f400a8019000f00f400d80090eba1d843bb8779004a001c8f1807716b21fa44db8bd91246003c015802315460844014402b96b200f43bc87770ec22aa4037802980524212007c05301220222003c007004a00f40078009012e2d643f489b5173a0c740668a72804b0054003c777007a00241bd806f14e245d4496800680431eec0c24015812e019400a401b804229c401e801b01cd0086010801b00a2002402985c7004a01945ac8d250c02007c2ca844300c1009602885c700a6008400d801500662d6430087e90b2a26dc20e8bd910020ea415580948043006c04b80190042006c04940219e22232200dc01b004200945ac9363136e248c015806f0ec21ddc3bc8c9d00520084538402b8042006c012936316b23c443bc8a091506003c4db8bab136a2e745ec94b7005629cca7c866f01c2391451f402b94862a645508fd906550096010801b0eba003c0048037007a009400091b310fe41d2012ca83001e0482010c01b23c6003c0048065013a2d643b08025011d006e8f1875d001e00240158087007e0234042806b0de6017c20e843927a61f9c03e89b7137a441c5d589850b02398200ac0510012006c00a400f8042003c0164021801201440258021005b01142b280a116b2)) (q (ReplayFast.packedGroup 3 0x1e0402b8061013100363dd959700e9002e024800f0012000c00380830aca40540a3800d00023a343f689b717b20044005400da02a010c0108781001a3d5a001c01d001201247888015000600040039369136e2f6400283a9001e026402f8bab1e5d001640182111001000e00a80491e22003c003800326d226dc5d580051e960262002c049000e000c9b489b717b200540408f10800700540248f11001e001c004800310fe00143c0806101362b4c4038b1e800b0fb4137800520ea01e41a3916b011619e200ac015001201240008565001e001c9b489b717b200440058291292900461d488010eba0242005c009001e) (ReplayFast.packedGroup 2 0x16c00e8049001e002400180071e22002c0068001014a1fb44db8bd9002221fc00283a90132005c75b8c9100ed00460048049001a00040058003001e001c968806317020462006c00b0092003c00480031e22001c009887f001a0fb480580230472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h96 h105 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4031,Z926,Z926⟩,Z1640,Z2329⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨(R u6 Z1067 6),(R (R Z4100 u32 32) u96 96),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1799,Z2415⟩,⟨⟨Z592,Z3632,Z592,Z592⟩,Z1275,(R u70 Z1938 70),(R Z2617 u52 52)⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,Z1431,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u128 Z3245 128),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z953,Z4048,Z953,Z953⟩,Z1696,Z2348⟩,⟨⟨(R Z495 u3 3),Z3469,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1102 70),Z4117,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1835,Z2437⟩,⟨⟨(R Z627 u69 69),Z3670,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u7 Z1973 7),Z2682⟩,⟨⟨(R u1 Z800 1),Z3829,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3320,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z992,Z4065,Z992,Z992⟩,Z1733,Z2374⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1371 u89 89) u123 123),Z2005,(R Z2721 u61 61)⟩,⟨⟨Z856,Z3864,Z856,Z856⟩,Z1514,Z2259,Z2846⟩⟩,⟨⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R Z1025 u5 5),Z4082,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1769 u3 3),Z2392⟩,⟨⟨Z564,Z3577,Z564,Z564⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),Z4155,(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R (R Z1214 u72 72) u96 96) u120 120)⟩,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3760,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,(R (R Z2062 u72 72) u120 120),(R u56 Z2755 56)⟩,⟨⟨(R Z892 u66 66),Z3886,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1552,Z2276,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3184 u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R Z4035 u32 32) u96 96),Z933,Z933⟩,(R u1 Z1653 1),Z2333⟩,⟨⟨(R Z468 u66 66),Z3425,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1074 6),Z4104,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1820 u44 44) u52 52),Z2420⟩,⟨⟨(R Z602 u5 5),Z3642,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1292 u58 58),(R u70 Z1946 70),Z2627⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3801,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1440,(R u105 Z2147 105),Z2796⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u128 Z3291 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z973 u52 52),Z4052,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1705,Z2357⟩,⟨⟨Z503,Z3489,Z503,Z503⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1840,(R Z2459 u64 64)⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,Z1336,(R u7 Z1978 7),Z2689⟩,⟨⟨(R u1 Z808 1),Z3835,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,Z2201,(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z999,Z4069,Z999,Z999⟩,(R Z1743 u66 66),Z2379⟩,⟨⟨(R Z550 u44 44),Z3550,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1152 71),Z4140,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3739,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u56 Z2019 56),(R Z2726 u61 61)⟩,⟨⟨(R Z866 u2 2),Z3874,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1526,Z2263,(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z431,Z3378,Z431,Z431⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1774,Z2396⟩,⟨⟨Z569,Z3591,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4160,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2586⟩,⟨⟨(R u7 Z706 7),Z3765,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1411,(R u121 (R u105 Z2098 105) 121),Z2759⟩,⟨⟨Z898,Z4018,Z898,Z898⟩,Z1571,(R Z2298 u41 41),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3209 u122 122) u125 125),Z141,Z141⟩,⟨Z942,Z4039,Z942,Z942⟩,(R u65 Z1670 65),Z2337⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨(R u70 Z1086 70),Z4108,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1826,Z2427⟩,⟨⟨Z610,Z3652,Z610,Z610⟩,Z1306,(R u70 Z1951 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,(R Z1451 u61 61),Z2158,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u128 (R Z3311 u120 120) 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z977 u52 52),Z4056,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1716 u2 2),Z2363⟩,⟨⟨Z510,Z3505,Z510,Z510⟩,⟨(R u7 Z1122 7),Z4126,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1846,(R u128 Z2469 128)⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1346 u59 59),(R u71 Z1993 71),(R Z2696 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3841,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2214,Z2820⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3335,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1003,Z4074,Z1003,Z1003⟩,Z1748,Z2383⟩,⟨⟨Z554,Z3564,Z554,Z554⟩,⟨Z1158,Z4145,Z1158,Z1158⟩,Z1881,Z2511⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1383,(R u56 Z2028 56),Z2742⟩,⟨⟨Z875,Z3878,Z875,Z875⟩,(R Z1531 u96 96),Z2267,(R Z2857 u120 120)⟩⟩,⟨⟨⟨Z440,Z3385,Z440,Z440⟩,⟨Z1048,(R (R Z4091 u32 32) u96 96),Z1048,Z1048⟩,Z1780,Z2404⟩,⟨⟨Z576,Z3602,Z576,Z576⟩,⟨(R u57 Z1232 57),Z4167,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1915 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3774,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R u121 (R u105 Z2106 105) 121),(R u56 Z2764 56)⟩,⟨⟨Z905,Z4022,Z905,Z905⟩,Z1576,(R (R Z2302 u41 41) u61 61),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z949 u67 67),Z4043,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u105 (R u65 Z1681 65) 105),Z2342⟩,⟨⟨Z484,Z3443,Z484,Z484⟩,⟨(R u70 Z1095 70),Z4113,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,Z2432⟩,⟨⟨Z618,Z3658,Z618,Z618⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1965 7),Z2675⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3825,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1457,Z2188,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z986,Z4061,Z986,Z986⟩,Z1725,Z2368⟩,⟨⟨(R Z521 u67 67),Z3515,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1129 7),Z4131,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,(R u128 Z2480 128)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1354,(R u71 Z2000 71),Z2706⟩,⟨⟨Z849,Z3860,Z849,Z849⟩,(R Z1502 u32 32),Z2255,Z2832⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1013,Z4078,Z1013,Z1013⟩,Z1754,Z2387⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,⟨(R u56 Z1176 56),Z4150,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1889,Z2551⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,Z2042,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z882,Z3882,Z882,Z882⟩,Z1546,Z2271,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z448,Z3403,Z448,Z448⟩,⟨Z1057,(R (R Z4095 u32 32) u96 96),Z1057,Z1057⟩,(R Z1794 u67 67),Z2411⟩,⟨⟨Z580,Z3613,Z580,Z580⟩,Z1269,(R u6 Z1923 6),Z2606⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1427 u96 96),Z2117,(R u56 Z2768 56)⟩,⟨⟨Z916,Z4026,Z916,Z916⟩,(R Z1582 u96 96),(R u105 Z2313 105),(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4032,Z928,Z928⟩,(R u1 Z1644 1),Z2330⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨(R u6 Z1069 6),(R (R Z4101 u32 32) u96 96),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,Z2416⟩,⟨⟨Z596,Z3633,Z596,Z596⟩,Z1277,(R u70 Z1940 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z746,Z3787,Z746,Z746⟩,Z1433,(R (R Z2142 u41 41) u58 58),Z2786⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3246 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z956,Z4049,Z956,Z956⟩,Z1698,Z2351⟩,⟨⟨(R Z496 u3 3),Z3470,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1103 70),Z4118,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,Z2450⟩,⟨⟨(R Z628 u69 69),Z3684,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,(R u7 Z1974 7),Z2683⟩,⟨⟨(R u1 Z802 1),Z3830,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),(R (R Z2196 u41 41) u59 59),(R u56 Z2812 56)⟩⟩,⟨⟨⟨Z368,Z3321,Z368,Z368⟩,⟨Z993,Z4066,Z993,Z993⟩,Z1736,Z2376⟩,⟨⟨Z528,Z3534,Z528,Z528⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1372 u89 89) u123 123),Z2011,(R Z2722 u61 61)⟩,⟨⟨Z858,Z3866,Z858,Z858⟩,Z1516,Z2260,Z2847⟩⟩,⟨⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R Z1027 u5 5),Z4083,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1771 u3 3),Z2393⟩,⟨⟨Z565,Z3578,Z565,Z565⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),Z4156,(R (R (R Z1215 u72 72) u96 96) u120 120),(R (R (R Z1215 u72 72) u96 96) u120 120)⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨(R u7 Z701 7),Z3761,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,(R (R Z2063 u72 72) u120 120),(R u56 Z2756 56)⟩,⟨⟨(R Z894 u66 66),Z4015,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1553,Z2278,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3198 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4036,Z935,Z935⟩,(R u1 Z1656 1),Z2334⟩,⟨⟨(R Z469 u66 66),Z3427,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1076 6),Z4105,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1823 u44 44) u52 52),Z2422⟩,⟨⟨(R Z604 u5 5),Z3644,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1293 u58 58),(R u70 Z1947 70),Z2630⟩,⟨⟨Z766,Z3803,Z766,Z766⟩,Z1445,(R u105 Z2148 105),Z2797⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3293 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z974 u52 52),Z4053,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1707,Z2358⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1841,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1339,Z1979,Z2693⟩,⟨⟨(R u1 Z811 1),Z3837,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,(R u105 Z2207 105),Z2817⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1000,Z4070,Z1000,Z1000⟩,(R Z1744 u66 66),Z2380⟩,⟨⟨(R Z551 u44 44),Z3551,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1153 71),Z4141,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z674 70),Z3741,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1377,Z2022,Z2729⟩,⟨⟨(R Z868 u2 2),Z3875,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1528 u96 96),Z2264,(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z433,Z3380,Z433,Z433⟩,⟨Z1041,Z4088,Z1041,Z1041⟩,Z1775,Z2398⟩,⟨⟨Z570,Z3593,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4161,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1909 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3767,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R u121 (R u105 Z2100 105) 121),Z2760⟩,⟨⟨Z900,(R (R Z4019 u32 32) u96 96),Z900,Z900⟩,Z1572,(R (R Z2299 u41 41) u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨(R Z945 u67 67),Z4040,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨Z478,Z3437,Z478,Z478⟩,⟨(R u70 Z1089 70),Z4110,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1827,Z2429⟩,⟨⟨Z612,Z3653,Z612,Z612⟩,Z1307,Z1952,(R Z2643 u113 113)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3818,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1453 u61 61),Z2161,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z4057,Z979,Z979⟩,(R Z1718 u2 2),Z2365⟩,⟨⟨Z512,Z3509,Z512,Z512⟩,⟨(R u7 Z1124 7),Z4127,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1847,(R u128 Z2471 128)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1347 u59 59),(R u71 Z1994 71),(R Z2698 u120 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3854,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R Z2221 u123 123),Z2821⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1004,Z4075,Z1004,Z1004⟩,Z1749,Z2384⟩,⟨⟨Z555,Z3566,Z555,Z555⟩,⟨Z1163,Z4146,Z1163,Z1163⟩,Z1883,Z2541⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,Z1384,(R Z2033 u8 8),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z876,Z3879,Z876,Z876⟩,(R Z1533 u96 96),Z2268,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3386,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1051 u69 69),(R (R Z4092 u32 32) u96 96),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,Z2406⟩,⟨⟨Z577,Z3606,Z577,Z577⟩,(R u57 Z1234 57),(R u6 Z1918 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1422 u96 96),(R u121 (R u105 Z2107 105) 121),(R u56 Z2765 56)⟩,⟨⟨Z907,Z4023,Z907,Z907⟩,Z1578,(R u105 Z2307 105),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z3234 u59 59) u61 61) u64 64),Z187,Z187⟩,⟨(R Z950 u67 67),Z4045,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u105 (R u65 Z1684 65) 105),Z2343⟩,⟨⟨Z487,Z3445,Z487,Z487⟩,⟨(R u70 Z1097 70),Z4114,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1832,Z2433⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),Z2676⟩,⟨⟨Z792,Z3826,Z792,Z792⟩,Z1462,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z987,Z4062,Z987,Z987⟩,Z1727,Z2369⟩,⟨⟨(R Z522 u67 67),Z3517,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1130 7),Z4132,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,(R u128 Z2481 128)⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1356,(R u71 Z2002 71),Z2707⟩,⟨⟨Z850,Z3861,Z850,Z850⟩,(R Z1505 u32 32),Z2256,Z2843⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3352,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1015,Z4079,Z1015,Z1015⟩,Z1760,Z2388⟩,⟨⟨Z561,Z3572,Z561,Z561⟩,⟨(R (R Z1184 u8 8) u32 32),Z4151,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1890,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3757,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1391,Z2048,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z884,Z3883,Z884,Z884⟩,Z1547,Z2272,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z450,Z3410,Z450,Z450⟩,⟨(R u6 Z1060 6),(R (R Z4096 u32 32) u96 96),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1795 u67 67),Z2412⟩,⟨⟨Z584,Z3620,Z584,Z584⟩,Z1271,(R u6 Z1924 6),Z2610⟩,⟨⟨(R u71 Z730 71),Z3782,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2135,Z2771⟩,⟨⟨(R Z919 u3 3),Z4027,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1583 u96 96),(R u105 Z2315 105),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3182 u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4033,Z929,Z929⟩,(R u1 Z1647 1),Z2331⟩,⟨⟨Z463,Z3422,Z463,Z463⟩,⟨(R u6 Z1071 6),Z4102,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1803,Z2418⟩,⟨⟨Z599,Z3635,Z599,Z599⟩,Z1286,(R u70 Z1941 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z752,Z3789,Z752,Z752⟩,Z1434,(R (R Z2143 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3247 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z962,(R (R Z4050 u32 32) u96 96),Z962,Z962⟩,Z1701,Z2353⟩,⟨⟨(R Z500 u3 3),Z3472,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,Z1837,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1333,(R u7 Z1976 7),Z2687⟩,⟨⟨(R u1 Z804 1),Z3831,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2198 105),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z995,Z4067,Z995,Z995⟩,(R Z1741 u66 66),Z2377⟩,⟨⟨Z529,Z3545,Z529,Z529⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z668 70),Z3735,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1373 u123 123),Z2016,(R Z2724 u61 61)⟩,⟨⟨Z860,Z3868,Z860,Z860⟩,Z1517,Z2261,Z2849⟩⟩,⟨⟨⟨Z427,Z3375,Z427,Z427⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,(R Z1772 u3 3),Z2394⟩,⟨⟨Z567,Z3579,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4157,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1903 u69 69),Z2580⟩,⟨⟨(R u7 Z703 7),Z3762,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1409,(R u121 (R u105 Z2093 105) 121),(R u56 Z2757 56)⟩,⟨⟨(R Z896 u66 66),Z4016,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1555 u32 32),Z2280,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3199 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z4037,Z937,Z937⟩,(R u1 Z1659 1),Z2335⟩,⟨⟨(R Z471 u66 66),Z3430,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u6 Z1077 6),Z4106,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1824 u44 44) u52 52),Z2424⟩,⟨⟨Z607,Z3645,Z607,Z607⟩,(R Z1294 u58 58),(R u70 Z1949 70),Z2639⟩,⟨⟨Z769,Z3805,Z769,Z769⟩,Z1449,(R u105 Z2150 105),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3296 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u52 52),Z4054,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,Z2359⟩,⟨⟨Z506,Z3495,Z506,Z506⟩,⟨(R u7 Z1118 7),Z4124,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1843,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1344 u59 59),(R u71 Z1988 71),(R Z2694 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3839,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R u105 Z2209 105),Z2818⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3331,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1001,Z4071,Z1001,Z1001⟩,(R Z1745 u66 66),Z2381⟩,⟨⟨(R Z552 u44 44),Z3559,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z676 70),Z3742,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,(R u56 Z2023 56),Z2730⟩,⟨⟨Z872,Z3876,Z872,Z872⟩,(R Z1529 u96 96),Z2265,(R Z2855 u120 120)⟩⟩,⟨⟨⟨Z434,Z3382,Z434,Z434⟩,⟨Z1043,Z4089,Z1043,Z1043⟩,Z1777,Z2399⟩,⟨⟨Z574,Z3596,Z574,Z574⟩,⟨(R u57 Z1229 57),Z4165,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1912 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3769,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R u121 (R u105 Z2102 105) 121),Z2761⟩,⟨⟨Z902,Z4020,Z902,Z902⟩,Z1573,(R Z2300 u61 61),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3231,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z947 u67 67),Z4041,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u105 (R u65 Z1675 65) 105),Z2340⟩,⟨⟨Z480,Z3439,Z480,Z480⟩,⟨(R u70 Z1091 70),Z4111,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,Z2430⟩,⟨⟨Z613,Z3654,Z613,Z613⟩,Z1309,Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3823,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1454 u61 61),(R Z2169 u122 122),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,Z4058,Z980,Z980⟩,Z1720,Z2366⟩,⟨⟨Z516,Z3510,Z516,Z516⟩,⟨(R u7 Z1126 7),Z4129,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1848,Z2474⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1348 u59 59),(R u71 Z1997 71),(R Z2699 u120 120)⟩,⟨⟨Z845,Z3858,Z845,Z845⟩,Z1499,Z2252,Z2823⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1006,Z4076,Z1006,Z1006⟩,Z1751,Z2385⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨Z1164,Z4147,Z1164,Z1164⟩,Z1884,Z2547⟩,⟨⟨Z686,Z3750,Z686,Z686⟩,Z1385,Z2038,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z878,Z3880,Z878,Z878⟩,Z1534,Z2269,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3388,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1053 u69 69),(R (R Z4093 u32 32) u96 96),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1786,Z2409⟩,⟨⟨Z578,Z3610,Z578,Z578⟩,(R u57 Z1235 57),(R u6 Z1920 6),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1423 u96 96),(R u121 (R u105 Z2109 105) 121),(R u56 Z2766 56)⟩,⟨⟨Z911,Z4024,Z911,Z911⟩,Z1579,(R u105 Z2309 105),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3236 u59 59) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z951,Z4046,Z951,Z951⟩,Z1693,Z2345⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨(R u70 Z1099 70),Z4115,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1833,Z2434⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),Z2677⟩,⟨⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4063,Z990,Z990⟩,Z1730,Z2371⟩,⟨⟨(R Z524 u67 67),Z3519,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1139 71),Z4133,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2483⟩,⟨⟨Z656,Z3721,Z656,Z656⟩,Z1365,(R u71 Z2003 71),Z2712⟩,⟨⟨Z852,Z3862,Z852,Z852⟩,Z1512,Z2257,Z2844⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3353,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1019,Z4080,Z1019,Z1019⟩,Z1763,Z2389⟩,⟨⟨Z562,Z3574,Z562,Z562⟩,⟨(R (R Z1212 u72 72) u120 120),Z4152,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3758,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R (R Z2060 u72 72) u120 120),Z2753⟩,⟨⟨Z886,Z3884,Z886,Z886⟩,Z1549,Z2273,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u6 Z1063 6),(R (R Z4097 u32 32) u96 96),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1796 u67 67),Z2413⟩,⟨⟨Z586,Z3623,Z586,Z586⟩,Z1272,(R u6 Z1925 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3783,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2778⟩,⟨⟨(R Z924 u3 3),Z4029,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1584 u96 96),(R u105 Z2320 105),Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3183 u58 58) u61 61),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z931,Z4034,Z931,Z931⟩,(R u1 Z1650 1),Z2332⟩,⟨⟨Z466,Z3424,Z466,Z466⟩,⟨(R u6 Z1073 6),Z4103,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1812,Z2419⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1291 u58 58),(R u70 Z1944 70),Z2626⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3791,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1439,(R u105 Z2145 105),Z2788⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z968,Z4051,Z968,Z968⟩,Z1704,Z2356⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,Z1839,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3690,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1334,(R u7 Z1977 7),Z2688⟩,⟨⟨(R u1 Z806 1),Z3833,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2200 105),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z998,Z4068,Z998,Z998⟩,(R Z1742 u66 66),Z2378⟩,⟨⟨Z530,Z3546,Z530,Z530⟩,⟨(R u71 Z1150 71),Z4139,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z670 70),Z3737,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1374 u89 89) u123 123),(R u56 Z2017 56),(R Z2725 u61 61)⟩,⟨⟨Z863,Z3873,Z863,Z863⟩,Z1525,Z2262,Z2850⟩⟩,⟨⟨⟨Z428,Z3376,Z428,Z428⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1773,Z2395⟩,⟨⟨Z568,Z3589,Z568,Z568⟩,⟨(R u57 Z1223 57),Z4159,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1904 u69 69),Z2583⟩,⟨⟨(R u7 Z704 7),Z3763,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,(R u121 (R u105 Z2096 105) 121),Z2758⟩,⟨⟨(R Z897 u66 66),Z4017,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1559 u32 32),(R (R Z2297 u41 41) u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u128 Z3200 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z939,Z4038,Z939,Z939⟩,(R Z1661 u41 41),Z2336⟩,⟨⟨(R Z472 u66 66),Z3433,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1079,Z4107,Z1079,Z1079⟩,(R (R Z1825 u44 44) u52 52),Z2425⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,(R Z1295 u58 58),(R u70 Z1950 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z772,Z3806,Z772,Z772⟩,(R Z1450 u61 61),(R u105 Z2152 105),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3302 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u52 52),Z4055,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1715 u2 2),Z2361⟩,⟨⟨Z507,Z3501,Z507,Z507⟩,⟨(R u7 Z1120 7),Z4125,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1844,(R u128 Z2464 128)⟩,⟨⟨(R u6 Z642 6),Z3710,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1345 u59 59),(R u71 Z1991 71),(R Z2695 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3840,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R u105 Z2211 105),Z2819⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3333,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,Z1746,Z2382⟩,⟨⟨(R Z553 u44 44),Z3563,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1156 71),Z4144,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z677 70),Z3743,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1379,(R u56 Z2025 56),Z2736⟩,⟨⟨Z873,Z3877,Z873,Z873⟩,(R Z1530 u96 96),Z2266,(R Z2856 u120 120)⟩⟩,⟨⟨⟨Z437,Z3384,Z437,Z437⟩,⟨Z1045,(R (R Z4090 u32 32) u96 96),Z1045,Z1045⟩,Z1778,Z2401⟩,⟨⟨Z575,Z3598,Z575,Z575⟩,⟨(R u57 Z1231 57),Z4166,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1914 6),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3773,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R u121 (R u105 Z2104 105) 121),Z2762⟩,⟨⟨Z903,Z4021,Z903,Z903⟩,Z1575,(R (R Z2301 u41 41) u61 61),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z948 u67 67),Z4042,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u65 Z1679 65),Z2341⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,⟨(R u70 Z1093 70),Z4112,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,Z2431⟩,⟨⟨Z616,Z3656,Z616,Z616⟩,Z1312,(R u7 Z1962 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3824,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1456,Z2170,Z2806⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z4060,Z981,Z981⟩,Z1722,Z2367⟩,⟨⟨Z519,Z3512,Z519,Z519⟩,⟨(R u7 Z1127 7),Z4130,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R u128 Z2475 128)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1353,(R u71 Z1999 71),Z2700⟩,⟨⟨Z847,Z3859,Z847,Z847⟩,Z1500,Z2254,Z2824⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3341,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1008,(R (R Z4077 u32 32) u96 96),Z1008,Z1008⟩,Z1752,Z2386⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨(R u56 Z1170 56),Z4148,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1886,Z2548⟩,⟨⟨(R u7 Z688 7),Z3754,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1389,Z2039,(R Z2750 u125 125)⟩,⟨⟨Z880,Z3881,Z880,Z880⟩,Z1545,Z2270,(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3390,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R Z1054 u69 69),(R (R Z4094 u32 32) u96 96),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1789,Z2410⟩,⟨⟨Z579,Z3611,Z579,Z579⟩,Z1237,(R u6 Z1921 6),Z2594⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1426 u96 96),(R u105 Z2112 105),(R u56 Z2767 56)⟩,⟨⟨Z913,Z4025,Z913,Z913⟩,(R Z1581 u96 96),Z2311,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3237 u59 59) u61 61),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z952,Z4047,Z952,Z952⟩,Z1695,Z2346⟩,⟨⟨Z493,Z3456,Z493,Z493⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1834,Z2435⟩,⟨⟨Z625,Z3665,Z625,Z625⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1971 7),Z2681⟩,⟨⟨(R u1 Z798 1),Z3828,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,(R (R Z4064 u32 32) u96 96),Z991,Z991⟩,Z1731,Z2372⟩,⟨⟨(R Z526 u67 67),Z3521,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1857,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),Z2713⟩,⟨⟨Z854,Z3863,Z854,Z854⟩,Z1513,Z2258,Z2845⟩⟩,⟨⟨⟨Z421,Z3359,Z421,Z421⟩,⟨Z1022,Z4081,Z1022,Z1022⟩,(R Z1768 u3 3),Z2390⟩,⟨⟨Z563,Z3575,Z563,Z563⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z4153,(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩,Z1895,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3759,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R (R Z2061 u72 72) u120 120),(R u56 Z2754 56)⟩,⟨⟨Z889,Z3885,Z889,Z889⟩,Z1550,Z2274,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨Z457,Z3413,Z457,Z457⟩,⟨(R u6 Z1065 6),(R (R Z4099 u32 32) u96 96),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1798 u67 67),Z2414⟩,⟨⟨Z590,Z3629,Z590,Z590⟩,Z1274,(R u70 Z1935 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z735,Z3784,Z735,Z735⟩,Z1430,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2784⟩,⟨⟨Z925,Z4030,Z925,Z925⟩,(R Z1585 u96 96),(R Z2326 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
