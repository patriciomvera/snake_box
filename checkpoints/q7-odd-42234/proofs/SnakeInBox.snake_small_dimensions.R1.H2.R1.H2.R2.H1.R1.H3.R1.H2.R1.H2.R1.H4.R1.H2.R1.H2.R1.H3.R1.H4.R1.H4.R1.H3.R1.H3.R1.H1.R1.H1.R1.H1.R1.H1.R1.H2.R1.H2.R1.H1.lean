import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2466968 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 572024230805094462) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 117661971955796) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956091) (lf 52232909938719)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 12684992683) (lf 98530627489893313900199942) (lf 131407143526567)) (node (node (lf 118209782145171) (lf 819207) (lf 118209782145171) (lf 118209782145171)) (lf 4279896855820162596884) (lf 16040714439) (lf 7315693613)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 136901614297257) (lf 66526426865737) (lf 8389599349))) (node (node (node (lf 303109) (lf 17249042680) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 126458467762266) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866543) (lf 6376104017)) (node (node (lf 5570207763) (lf 12214902838) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 3837319128084159954952) (lf 66527500755017)) (node (node (lf 119307817394327) (lf 12080021521) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 6107619411) (lf 8523735143)) (node (node (lf 8191210140627843104918) (lf 12080414772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 52233044189259) (lf 8523800631))) (node (node (node (lf 40134926082057) (lf 3260685) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521225897) (lf 139653681234026) (lf 128105521225897) (lf 128105521225897)) (lf 292768064398032928) (lf 6913024067)) (node (node (lf 83418980732527781374738436) (lf 15436128358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 1053955576194228418) (lf 136355080093864)) (node (node (lf 102815008792731) (lf 819217) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 120960776315028) (lf 140203773452463)) (node (node (lf 11476983971) (lf 138550679928886) (lf 11476983971) (lf 11476983971)) (lf 35738222026797) (lf 68725718605909) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (lf 129205167038635) (lf 46734412161093) (lf 4280131071041755185188)) (node (node (lf 30238650343447) (lf 12080021511) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 6241394717) (lf 10201071640) (lf 6241394717) (lf 6241394717)) (lf 66524279136281) (lf 118761685827734) (lf 958563)) (node (node (lf 99517413531813) (lf 14630469696) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 995415378645057692) (lf 563017031416119356)))) (node (node (node (node (lf 1335429) (lf 4686022498755334094910) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 128657088397396) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956079) (lf 140202699612375)) (node (node (lf 139273) (lf 1089543) (lf 139273) (lf 139273)) (lf 15906250925) (lf 127007486173379) (lf 1071984270166999206)) (node (node (lf 7896026202252887867526) (lf 15704342535) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101716973740197) (lf 663631) (lf 68726792429613)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 5973286937) (lf 8389566565))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 3837138962656239321096) (lf 139652607492186) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 860289795624386718) (lf 6241787937)) (node (node (lf 12013707411) (lf 1089600) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 58829979607107) (lf 7047258185)) (node (node (lf 119309428007061) (lf 12482723857) (lf 119309428007061) (lf 119309428007061)) (lf 4353710855362368126998) (lf 46734814781461) (lf 8523735087)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 121510733373595) (lf 2039929))) (node (node (node (lf 684626317392527492) (lf 3244303) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118005452542083208) (lf 3615931174303144902723) (lf 15504007331)) (node (node (lf 117108525670547) (lf 16644087928) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 6241755205) (lf 4501501009324950700106)) (node (node (lf 120409073885339) (lf 15704342545) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 4353854988144777773126) (lf 1144045712696787118)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 8389369941) (lf 8389615723))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 117111747289283) (lf 61029808136231)) (node (node (lf 47832446984211) (lf 12482723847) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 10537361557) (lf 119856968712216) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 5973401685) (lf 974947)) (node (node (lf 810742502202318980) (lf 16643981376) (lf 810742502202318980) (lf 810742502202318980)) (lf 139100906021021) (lf 1826911) (lf 141304224653533)))) (node (node (node (node (lf 1597575) (lf 140203773386943) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 119861129461846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 140202699579599)) (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 8707709976289488486564) (lf 1035941177349128326) (lf 1908841)) (node (node (lf 18143619768329) (lf 16912449543) (lf 18143619768329) (lf 18143619768329)) (lf 103916265447573) (lf 663625) (lf 138554371817644)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 1116994424628641944) (lf 119311441764505) (lf 7852564533))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 16912449636) (lf 101716168335525) (lf 101716168335525)) (lf 1144019320927797406) (lf 51682952740896)) (node (node (lf 801725406134829203) (lf 14228168788) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226791) (lf 120410282221763) (lf 57731139051561)) (node (node (lf 7969822186296669536392) (lf 589841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957927) (lf 4280059004650550607892) (lf 69826438291535)) (node (node (lf 87045020344130017658339344) (lf 12214403126) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 102816351084699) (lf 999920078253801626) (lf 4464643554372395663416))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (lf 58827831877675) (lf 13624729795) (lf 57731139018789)) (node (node (lf 117110136316053) (lf 17046741118) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 14832738507) (lf 131407546245291)) (node (node (lf 120409073868947) (lf 16912449553) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813353) (lf 4353854988144777674774) (lf 7449747505)) (node (node (lf 55528894275619) (lf 126456320278586) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977645) (lf 121510733455565) (lf 8523833435))) (node (node (node (lf 9961593105864873607174) (lf 3277119) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 116561924366468) (lf 4353927054535982366758)) (node (node (lf 84023517546404981246148614) (lf 589831) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12550824083) (lf 14027448523) (lf 7315742797)) (node (node (lf 12684894365) (lf 136349643374616) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 5973401673) (lf 1007699)) (node (node (lf 30239724216359) (lf 14362001480) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429913260) (lf 6376087583) (lf 140754468831452)))) (node (node (node (node (lf 873787397950718084) (lf 140203706269886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 136353804124246) (lf 26940786663461) (lf 26940786663461)) (lf 96111964126363120197550110) (lf 1144036915530088606)) (node (node (lf 1204243) (lf 11275378728) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 3837319128084159971396) (lf 57731273498665)) (node (node (lf 3246879176145877778440) (lf 10200743953) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 846777897163571348) (lf 5839167571) (lf 7449960551)) (node (node (lf 14966579355) (lf 12080185396) (lf 14966579355) (lf 14966579355)) (lf 4501284810151336230938) (lf 119311374647448) (lf 8121147479))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 138553901154406) (lf 128104447402121) (lf 128104447402121)) (lf 35737953509409) (lf 7181475939)) (node (node (lf 46732801122323) (lf 14630821978) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 129206509461699) (lf 66527500509225)) (node (node (lf 50031738724379) (lf 14362001425) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 121510599237781) (lf 131407411994799)) (node (node (lf 11208532131) (lf 12214632502) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 6241869909) (lf 141303956185273))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (lf 102816082665643) (lf 1613893) (lf 4280131071041755430948)) (node (node (lf 7822230220957683957892) (lf 10200743943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 15906513101) (lf 131407411962059)) (node (node (lf 981886983818403986) (lf 92369177608216) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558553) (lf 119311441649815) (lf 60480119504944)) (node (node (lf 55528894341157) (lf 139650460008506) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311901) (lf 139103053766813) (lf 8255135803))) (node (node (node (lf 1302663) (lf 3162443) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 47834058006599) (lf 131407277777095)) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (lf 64325524299813) (lf 13893198023) (lf 68726792478797)) (node (node (lf 14832607389) (lf 100066832859176) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 48934106505241) (lf 679987)) (node (node (lf 56628540137507) (lf 15704342600) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 8523604047) (lf 2089087))))) (node (node (node (node (node (lf 155655) (lf 572024230804963390) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 119860995244116) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211759) (lf 69825364418639)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 98531217785703672605851654) (lf 127008828350631)) (node (node (lf 118209782210711) (lf 1106020) (lf 118209782210711) (lf 118209782210711)) (lf 4279914870218672078868) (lf 16040845519) (lf 8389501005)) (node (node (lf 6375612447) (lf 117659019165736) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 48933972287513) (lf 8121131109))) (node (node (node (lf 565253) (lf 3162371) (lf 565253) (lf 565253)) (node (lf 31338833158153) (lf 128657491050586) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866527) (lf 6376103969)) (node (node (lf 5570224147) (lf 12482723845) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 1663051) (lf 66527500754985)) (node (node (lf 119307280507017) (lf 12080783412) (lf 119307280507017) (lf 119307280507017)) (lf 34638441930775) (lf 5839151171) (lf 7449927759)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 52233044189211) (lf 7986798679))) (node (node (node (lf 79790579942186610048679940) (lf 3293453) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289417) (lf 138555109113976) (lf 128104984289417) (lf 128104984289417)) (lf 292766964886405152) (lf 6913024035)) (node (node (lf 99516071190675) (lf 15704342533) (lf 99516071190675) (lf 99516071190675)) (lf 4362477613) (lf 1679437) (lf 16644907176)) (node (node (lf 120407194837147) (lf 1187940) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530086) (lf 118761551593620) (lf 1144045712696983758)) (node (node (lf 12013854883) (lf 139650191573046) (lf 12013854883) (lf 12013854883)) (lf 35738222026781) (lf 68725718605901) (lf 140754200232120))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (lf 102816082649251) (lf 55530505183301) (lf 1892455)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 4093878293) (lf 10201137176) (lf 4093878293) (lf 4093878293)) (lf 35737953542185) (lf 999917878962077846) (lf 958547)) (node (node (lf 774711505958748292) (lf 819264) (lf 774711505958748292) (lf 774711505958748292)) (lf 103916399665309) (lf 1135028616763703452) (lf 563017031415988284)))) (node (node (node (node (lf 1597573) (lf 141304358887647) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 136353669906516) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956063) (lf 122610245099679)) (node (node (lf 270353) (lf 1106053) (lf 270353) (lf 270353)) (lf 12684992677) (lf 127008023044291) (lf 1044962122311188646)) (node (node (lf 7896026205551489900678) (lf 15704580202) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101716973740181) (lf 5436448841) (lf 139104127639757)) (node (node (lf 3468267126628559306774) (lf 128654135607336) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614182553) (lf 8120901657) (lf 8389566549))) (node (node (node (lf 1613957) (lf 3227907) (lf 1613957) (lf 1613957)) (node (lf 3837174991453258285064) (lf 15435874404) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1144019321196298414) (lf 51683221241936)) (node (node (lf 10403111059) (lf 589829) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 12175328519692063703115) (lf 7047258153)) (node (node (lf 6789122479188201341064) (lf 12483436602) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4353683833214512447510) (lf 51132995510293) (lf 69826438324327)) (node (node (lf 2214830105) (lf 139650057355316) (lf 2214830105) (lf 2214830105)) (lf 105015911276715) (lf 122610245001371) (lf 545000433883349080))) (node (node (node (lf 756683911430455428) (lf 3260687) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560118009301034123400) (lf 13356277955) (lf 15772442819)) (node (node (lf 117110136283283) (lf 16912449541) (lf 117110136283283) (lf 117110136283283)) (lf 97318457409680) (lf 7315628109) (lf 4501501009324950700074)) (node (node (lf 102815008776339) (lf 15704662122) (lf 102815008776339) (lf 102815008776339)) (lf 855784546461073558) (lf 3468384250458863616022) (lf 1144045712428351662)) (node (node (lf 8338730055520019054755) (lf 117660227125306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 6241820701) (lf 8389615707))) (node (node (node (lf 385041) (lf 3211569) (lf 385041) (lf 385041)) (lf 837765199746654370) (lf 112163408068740) (lf 4353927054535982596166)) (node (node (lf 47832447049751) (lf 12483354682) (lf 47832447049751) (lf 47832447049751)) (lf 12282388643) (lf 6375989319) (lf 1941613)) (node (node (lf 12684861595) (lf 10201366552) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 48934106603593) (lf 974931)) (node (node (lf 1368103) (lf 16912449600) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 6376087639) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 140754603065566) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 14362116182) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 140202699579551)) (node (node (lf 1319057) (lf 10200743941) (lf 1319057) (lf 1319057)) (lf 1433647) (lf 1035945575395639430) (lf 7047274597)) (node (node (lf 48930482233367) (lf 16912539772) (lf 48930482233367) (lf 48930482233367)) (lf 101716973625493) (lf 114912791199888) (lf 130307833036972)) (node (node (lf 14966595743) (lf 100067638165556) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 136903762043033) (lf 7852433461))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 17046683748) (lf 92919941079177) (lf 92919941079177)) (lf 9371806279240076607646) (lf 50583441113120)) (node (node (lf 1220629) (lf 14362001413) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 129206375243971) (lf 8121032777)) (node (node (lf 7969822190145161576584) (lf 1187912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107957911) (lf 4280040988602572242964) (lf 69826438291503)) (node (node (lf 88521290514576) (lf 116560447045686) (lf 88521290514576) (lf 88521290514576)) (lf 855787295844221098) (lf 120960977551514) (lf 545000433077911608))) (node (node (node (lf 9887797121271134814212) (lf 3162391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831894059) (lf 15235342531) (lf 64328745918501)) (node (node (lf 117110136348821) (lf 1187847) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 15906480331) (lf 130307900334283)) (node (node (lf 837756402579759250) (lf 16912621692) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 4353854987594686316566) (lf 60480388137040)) (node (node (lf 29140078370853) (lf 128655343566906) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977629) (lf 139103053766869) (lf 8523833403))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 1630279) (lf 131407277777123)) (node (node (lf 100615582834835) (lf 1105992) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 14027448519) (lf 7315742765)) (node (node (lf 14832378013) (lf 138548666662936) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 8120901719) (lf 1007667)) (node (node (lf 56628003282983) (lf 14630469704) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429913244) (lf 6376054863) (lf 140754468831420)))) (node (node (node (node (lf 1089541) (lf 141304359002361) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 138552827412566) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309487) (lf 1144036915530023070)) (node (node (lf 1543675923) (lf 12080021509) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 3246987285079943315464) (lf 8121032807)) (node (node (lf 3246879176145877762056) (lf 10201735192) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 828761849185206420) (lf 6107603027) (lf 8523735147)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 4501284810151336165402) (lf 136354006220952) (lf 8121147447))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 139653412798566) (lf 128104984289445) (lf 128104984289445)) (lf 2398355985748246003744) (lf 6778806339)) (node (node (lf 29139004497941) (lf 819205) (lf 29139004497941) (lf 29139004497941)) (lf 3288719401) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 50031738740763) (lf 14362484822) (lf 50031738740763) (lf 50031738740763)) (lf 105015642841255) (lf 119311307415701) (lf 140203773485263)) (node (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 6241869901) (lf 141303956054201))) (node (node (node (lf 1286277) (lf 3211553) (lf 1286277) (lf 1286277)) (lf 129204361732267) (lf 55530236715075) (lf 3984965149814424109092)) (node (node (lf 7822230220957885309060) (lf 10201653272) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959873587) (lf 14832738501) (lf 131407411962027)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 66524816023607) (lf 122609976533143) (lf 59380607877168)) (node (node (lf 88253503491431971867082756) (lf 589888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 139103053717709) (lf 2072701))) (node (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (lf 3984766962290204688420) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (lf 2213861519564692815892) (lf 14966972619) (lf 68726792478765)) (node (node (lf 8117414157133615939732) (lf 102265856147496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 5973385289) (lf 4501537042519412064306)) (node (node (lf 56628540203047) (lf 16643981384) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244535) (lf 8523603999) (lf 69826975227999))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 572024230268092478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 14227898452) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211743) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 57349) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686309) (lf 98531217821735768159698950) (lf 131407143297191)) (node (node (lf 6715326495144419672198) (lf 15435874311) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4279914871868140847124) (lf 8781650092566125297862) (lf 8389500973)) (node (node (lf 4228112411) (lf 119858042454056) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 66526426865689) (lf 8121131093))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 57728185999397) (lf 136354072559706) (lf 57728185999397) (lf 57728185999397)) (lf 140200551833775) (lf 6376071201)) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 58829979623499) (lf 57731273269289)) (node (node (lf 119309428007063) (lf 12214255633) (lf 119309428007063) (lf 119309428007063)) (lf 2287648496959042666518) (lf 5839151123) (lf 7449927727)) (node (node (lf 2214846489) (lf 128654940913716) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 122610379350219) (lf 7986798647))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 139654620758136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 15772475619)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 4362477609) (lf 5436448837) (lf 1925227)) (node (node (lf 102814874558611) (lf 15435874321) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552530070) (lf 120960574849172) (lf 1144045712696983726)) (node (node (lf 15235080355) (lf 12482773050) (lf 15235080355) (lf 15235080355)) (lf 68723839311931) (lf 68725718605853) (lf 136904768684216))) (node (node (node (lf 1679533) (lf 3309863) (lf 1679533) (lf 1679533)) (lf 129204361715875) (lf 55531042054213) (lf 61029808365607)) (node (node (lf 47832447000599) (lf 12214255623) (lf 47832447000599) (lf 47832447000599)) (lf 12148170915) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 122060220711062) (lf 958515)) (node (node (lf 810740302977712260) (lf 15435874368) (lf 810740302977712260) (lf 810740302977712260)) (lf 139100906021045) (lf 1135028616763637916) (lf 563017030879117372)))) (node (node (node (node (lf 1204359) (lf 141304358887615) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 138552693194836) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148527) (lf 140202699612367)) (node (node (lf 401425) (lf 1187845) (lf 401425) (lf 401425)) (lf 15906218149) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 7896026205551422750854) (lf 16643981319) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996995733) (lf 5436448841) (lf 139104127639725)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 833265998702641304) (lf 66526426767385) (lf 8389566517))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 3837174995301750325256) (lf 15704342628) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1144019321196298398) (lf 51683221241888)) (node (node (lf 12013723795) (lf 1089608) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 120410416455883) (lf 66527500738633)) (node (node (lf 7969714099905612644488) (lf 524305) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4353710855362368028694) (lf 4280059004650550607940) (lf 61030076833839)) (node (node (lf 4362346525) (lf 102266795671606) (lf 4362346525) (lf 4362346525)) (lf 105015911276699) (lf 122060556427466) (lf 545000433883349048))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (lf 8560118009301034107016) (lf 13624713411) (lf 15772442787)) (node (node (lf 99516339658901) (lf 16912523388) (lf 99516339658901) (lf 99516339658901)) (lf 97318457376912) (lf 14027432139) (lf 131407546245347)) (node (node (lf 120407194820755) (lf 16643981329) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 4353854988144777773078) (lf 7449976881)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 8389369933) (lf 8389615675))) (node (node (node (lf 647185) (lf 3178809) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 116561454579844) (lf 4353927054535982596134)) (node (node (lf 84022336846697872777953286) (lf 524295) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388627) (lf 7449731143) (lf 7315742821)) (node (node (lf 14832345243) (lf 126454038577176) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 66526426882133) (lf 974899)) (node (node (lf 30239321546787) (lf 17046683712) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 6376087631) (lf 141304224522429)))) (node (node (node (node (lf 1597587) (lf 140754603065534) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705567) (lf 1144036915530088654)) (node (node (lf 1450129) (lf 10201636888) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 1035945575865442438) (lf 66527500755045)) (node (node (lf 3246879176145877778452) (lf 17046683655) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103915996881045) (lf 14027440272) (lf 138554371571884)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 136903762026649) (lf 8523817079))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 128658296356966) (lf 128104447402149) (lf 128104447402149)) (lf 35738356260897) (lf 1859683)) (node (node (lf 29138736029715) (lf 14362386518) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 129207314784459) (lf 8121032745)) (node (node (lf 7969822190145161560200) (lf 14227767313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091751) (lf 4280059004650550493204) (lf 140203773485287)) (node (node (lf 88521156264080) (lf 117659958689846) (lf 88521156264080) (lf 88521156264080)) (lf 855787295844221082) (lf 122060489179290) (lf 544999333566283832))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (lf 58827831861283) (lf 15235375299) (lf 59930162274341)) (node (node (lf 6641530511650192507012) (lf 1105937) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 14027432133) (lf 130307900334251)) (node (node (lf 981871590655615122) (lf 17046683665) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136309) (lf 122610110881991) (lf 60480388137008)) (node (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311925) (lf 121510733455517) (lf 8255266907))) (node (node (node (lf 1433745) (lf 3227975) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 47833655337027) (lf 128108608643271)) (node (node (lf 118207768879251) (lf 14227767303) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 14966989007) (lf 68726792478821)) (node (node (lf 12684861589) (lf 139648178307096) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 5973401625) (lf 811091)) (node (node (lf 56628540153895) (lf 819272) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022429847708) (lf 8523604055) (lf 140754468700348)))) (node (node (node (node (lf 73733) (lf 17249059068) (lf 73733) (lf 73733)) (node (lf 57727112241189) (lf 139652339056726) (lf 57727112241189) (lf 57727112241189)) (lf 105015911309471) (lf 1144036915261587614)) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 3837319124235667931144) (lf 7047274569)) (node (node (lf 101715094462613) (lf 11274616849) (lf 101715094462613) (lf 101715094462613)) (lf 846776247694688404) (lf 5704933443) (lf 7449960527)) (node (node (lf 14966579351) (lf 117659824472116) (lf 14966579351) (lf 14966579351)) (lf 4501275802401721630746) (lf 136354006204568) (lf 8523800679))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 136355146301546) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533936) (lf 6778806307)) (node (node (lf 46732801155093) (lf 1089636) (lf 46732801155093) (lf 46732801155093)) (lf 4362477615) (lf 129207314768067) (lf 16644907238)) (node (node (lf 50031738707987) (lf 14630469649) (lf 50031738707987) (lf 50031738707987)) (lf 105015642841239) (lf 121510330671253) (lf 140203773485231)) (node (node (lf 12013838499) (lf 128655075131446) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 8389369947) (lf 136904835801273))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (lf 102815948431523) (lf 46734412128323) (lf 4280113054993776934948)) (node (node (lf 1237015) (lf 11274616839) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 15906480325) (lf 131407411765419)) (node (node (lf 2214830101) (lf 100065759117336) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 122060287959238) (lf 974965)) (node (node (lf 99517145063587) (lf 14227767360) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810909) (lf 139103053717661) (lf 68727329366077))) (node (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (lf 11879686315) (lf 56630687883331) (lf 128108608413863)) (node (node (lf 100615985488019) (lf 14630469639) (lf 100615985488019) (lf 100615985488019)) (lf 4279914871868140961828) (lf 16040714443) (lf 8389501029)) (node (node (lf 1302559) (lf 11274813480) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 8120901717) (lf 1859763)) (node (node (lf 88859811084653856798556166) (lf 16912449608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244527) (lf 52232909938767) (lf 69826438225983))))) (node (node (node (node (node (lf 1204357) (lf 572022031244836926) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 126458065109076) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956087) (lf 122610245099727)) (node (node (lf 1187857) (lf 1105925) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 118211393151171) (lf 1071984270166999238)) (node (node (lf 7895918115861830975622) (lf 15436144742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447603) (lf 5436465225) (lf 68726792429645)) (node (node (lf 4228112407) (lf 11275108392) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 8120901705) (lf 8121131061))) (node (node (node (lf 1220741) (lf 3195139) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750325284) (lf 138553095848026) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833759) (lf 6241853473)) (node (node (lf 10403094675) (lf 524293) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 58829979639883) (lf 8121032805)) (node (node (lf 119307280490633) (lf 12215001142) (lf 119307280490633) (lf 119307280490633)) (lf 4353710855362368127014) (lf 1744981) (lf 8523735119)) (node (node (lf 4362346527) (lf 136351522422836) (lf 4362346527) (lf 4362346527)) (lf 103916399648923) (lf 122610379350171) (lf 7986667575))) (node (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 15504007363)) (node (node (lf 99516339626131) (lf 16643981317) (lf 99516339626131) (lf 99516339626131)) (lf 91880723694654925561987088) (lf 6241787981) (lf 59930565173291)) (node (node (lf 120407060603027) (lf 15436226662) (lf 120407060603027) (lf 120407060603027)) (lf 828762948696850582) (lf 1761367) (lf 1076488969238724782)) (node (node (lf 12013887651) (lf 12482838586) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 6241820749) (lf 8523849851))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167055019) (lf 55531042086981) (lf 56631493189671)) (node (node (lf 47830836371475) (lf 12214919222) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 10805813403) (lf 117657945423896) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 1777753) (lf 1007735)) (node (node (lf 810742502000967812) (lf 15704342592) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021037) (lf 1135028616360984732) (lf 563013732344234044)))) (node (node (node (node (lf 1335431) (lf 141304358756543) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 139652204838996) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148511) (lf 140202699612319)) (node (node (lf 663569) (lf 1089553) (lf 663569) (lf 663569)) (lf 15906349229) (lf 963883583311200390) (lf 1071983720075411622)) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (lf 99517816152213) (lf 663629) (lf 138554371817676)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 1116994424628740264) (lf 136903762043093) (lf 7852564565))) (node (node (node (lf 73735) (lf 3293443) (lf 73735) (lf 73735)) (node (lf 3837174995301750308872) (lf 16643981412) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1144019321196232862) (lf 51683221176352)) (node (node (lf 12013756563) (lf 14227767301) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 129206509478091) (lf 66527500738601)) (node (node (lf 7969822190145161576596) (lf 1187904) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091763) (lf 3394597273064513765396) (lf 69826438324303)) (node (node (lf 4362346521) (lf 12214337590) (lf 4362346521) (lf 4362346521)) (lf 105015911211163) (lf 122060556427418) (lf 545000433883217976))) (node (node (node (lf 368657) (lf 3195157) (lf 368657) (lf 368657)) (lf 1400875) (lf 15235326147) (lf 1053968771877191842)) (node (node (lf 117108525703317) (lf 17046683653) (lf 117108525703317) (lf 117108525703317)) (lf 97318323159184) (lf 13758980293) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 16644186232) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 4353827965996922093590) (lf 7449944113)) (node (node (lf 29139809902627) (lf 12483067962) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 8389369885) (lf 8523833451))) (node (node (node (lf 385055) (lf 3309885) (lf 385055) (lf 385055)) (lf 1053944578930204834) (lf 954875284410613892) (lf 4353900032388126785574)) (node (node (lf 84023517438318590189256710) (lf 1105984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824099) (lf 7449862223) (lf 8389501035)) (node (node (lf 10805813397) (lf 128653061865496) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 48934106603545) (lf 1007715)) (node (node (lf 56627600613411) (lf 14227767368) (lf 56627600613411) (lf 56627600613411)) (lf 851282596235411612) (lf 8523604059) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 140754602934462) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 128657222615126) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 1004422578034032798)) (node (node (lf 1712273) (lf 11274616837) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 44535120453701) (lf 57731273498697)) (node (node (lf 3246879172297385738248) (lf 17046757502) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 846777897163571364) (lf 14027423888) (lf 1957999)) (node (node (lf 12819095707) (lf 12080119860) (lf 12819095707) (lf 12819095707)) (lf 4501284810151336230954) (lf 136354006221012) (lf 8121147495))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 35738356162593) (lf 6913040483)) (node (node (lf 46730922074131) (lf 14630469637) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 120410416439491) (lf 7047028777)) (node (node (lf 1269787) (lf 14228267092) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 121510599237829) (lf 131407411994831)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 1810525) (lf 141303956185305))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (lf 10994736874783114616866) (lf 1017924579749298371) (lf 4280131071041755430980)) (node (node (lf 7822122132367603810436) (lf 1187975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 14832771277) (lf 130307900137643)) (node (node (lf 981886983952629915) (lf 17046839422) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558569) (lf 122610110881943) (lf 60480387940400)) (node (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311917) (lf 139103053766861) (lf 8255266875))) (node (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 56629748359235) (lf 128108608643239)) (node (node (lf 100615985504407) (lf 14228185172) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 16040730831) (lf 59930565189677)) (node (node (lf 14832345237) (lf 98967321215016) (lf 14832345237) (lf 14832345237)) (lf 94300641405253634983526424) (lf 66526426882121) (lf 811059)) (node (node (lf 56628003266595) (lf 15435874376) (lf 56628003266595) (lf 56628003266595)) (lf 1135011022027194524) (lf 6376054815) (lf 139104060407996)))) (node (node (node (node (lf 172037) (lf 17249059064) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 14630551642) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866551) (lf 6376104025)) (node (node (lf 3422724115) (lf 12214255621) (lf 3422724115) (lf 3422724115)) (lf 7449468967) (lf 3837319128084159971336) (lf 7047274537)) (node (node (lf 119307280507029) (lf 11275477032) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 5704933395) (lf 7449960495)) (node (node (lf 14966841503) (lf 119858847760436) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 1794139) (lf 8523800663))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 138554169589866) (lf 128104447385737) (lf 128104447385737)) (lf 292768064666533920) (lf 7181492323)) (node (node (lf 46732801187861) (lf 15435874309) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 981897982156300482) (lf 15638249640)) (node (node (lf 10404368998033204142098) (lf 14630920282) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 120960776315076) (lf 140203773452495)) (node (node (lf 15235063971) (lf 136351656640566) (lf 15235063971) (lf 15235063971)) (lf 35738222026805) (lf 6241869853) (lf 140754200363224))) (node (node (node (lf 1679493) (lf 3227941) (lf 1679493) (lf 1679493)) (lf 129204227498147) (lf 55531042021443) (lf 4280131069392286416932)) (node (node (lf 47830433718291) (lf 11275395112) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 15906611405) (lf 129207851638955)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 66524279136297) (lf 122060287959190) (lf 1007733)) (node (node (lf 99517413499043) (lf 14362001472) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899919622172) (lf 1135028616763703500) (lf 563017031416119388))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 56630687948871) (lf 131407143526599)) (node (node (lf 118208171532435) (lf 14630838362) (lf 118208171532435) (lf 118208171532435)) (lf 4279914871868140961812) (lf 14966972615) (lf 7315693645)) (node (node (lf 2214846487) (lf 11274879016) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 5973385241) (lf 1851570)) (node (node (lf 100616656707747) (lf 17046683720) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244511) (lf 69825364451415) (lf 572024230805094494))))))
set_option maxRecDepth 524288 in
private def p2466968 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x743e2869116392c165d988c7175e126c44d8021003e2cac45980dd118e22bc57684e91126164c2b084ff113e008400f8301160a0b444518b0706892ebe27488930936226c010801f07062cac44f4bab8f422ed224dc4e911262eac24d8bb70b2a2eba5dfc40716a12ef623d866e9777159c3e1449b97561d7424d84e9112603745dd8595115e1e2c465881b119e229c2fa8bad10052eee5d58af3975e13a4449888d110e006c06888bb0a821e2457988ca9757229c5dd849b175613a444983890f8a19862ca86609777126c5dcc57111552ede1c487c2976b101c4014baf915e1e3c45d4bad87f2101c59f889e89372eb445984e91126164c24d4bad916613a444983890b262ebc3e28b9d176a13a444983890b2603744468887003603445d64b43973a2d0a5d8c3890b260344576812f0a82184c0b981b2975f13a44498baf11962ec45dac8af176715ec4554bb18712164c3e1888d110e006c0688af30a812ebe3c488ba975b012c0984bab8d22008400e8b9d16e6225a5cec69110e31aec5ce441980e21064425887d10e12ea62008802974f1e6431f869b174311ec3354b95910e006c3e987d10f9e228c45b88c305c61dfc54d80cb02a202c25c9c36d16a513a627488a6961b1e543d544e9961a231c1b98b9489cf139c2744b598d661eca426c79b0f5d20ce038883310992c3658680e5113e2d6406e8ba117252e961e5839897432e8444d8365114d2e8e288863097432bec453836f112e081c45f88ab08f6008c00e849d0d2e22ea5bdc6bb16f52be63c68af8973f1df43714b0d91662d6406e8b0d17252e7645f8b0f11752c3645388ab06b20dbc44f8897161a22fc011801d0a221a742504b9b8ef214ca5ccc44b09212e4e5ac8b93114d126e06e8023003a158423988ab0a22126a398c79d0e612e5e1be87c4972b2d645c9c01f003a06bc08d4b918f3a200a5c7c3e50fed2e360a883ba97171e5440147318e621ffa5c4c79d170f1c843ff4b85856210ba114c2c504512e0e1628440961f008c0108b0e97031e643d54b7b917e1e8c5bd4b698bd62da25bfc72116fb18dc3354b7b8d2207ac10388bf115622ec23d8b798c6e19ba330cb41115d196e32d87610cc12dde103868896eb0ba420f83b496e70b141174b718c222dbe39f881296db081c5914b6b856202125b4c5bd0c592d9e239866a95df1e4c5774b6586fa1f0a274c4e90ffd2d8e2f487fe96c317242974b2d965a226a5afc72110012d761de843e96b70b6c1934b598b1222aa5abc01f003a046a5aac79b169913be40184ef100114d630485ae8a5f14bc3b1853496a71e1c3d74b518bea1e7c4014b4f897a16ca5a6c7810f5d2d2e39387fe96930f941da4b478f321eba5a2c5ff10052d0e11588969683008c00f85190a652cfe170837d06892cf61e287e29677181c59cc4bb0b692cde234853e966b122c2b24b3385a20c02598c58f0f892c361c08b0c965f163c3e14b0d840e1aec1a38b0d091629ba596c021003e2cae1698300965317bc4014b278bd2157a592c60b0ac92c8e1708379068d2c8632e88ba963f14cc4574b1d91562c6e28884a09633008400f8300962f0e1c3e24b158602226a589c6090ac92c462de87e2961f18dc32e4b0d910e006c585c2ed16130bac00c43058f260c0217dc2fb0eca0c12583c88d110e107420d8084960b0b54010801f05f60efc4534b0388fe1524277866a960311cc2a44aff909221d643f887495fb1e8c29085fd08fe152257dc2e106fa0d1a57cc2d507960bf257bc78f08ca197257ac6370cb12bce06883890fda17742ed831f00ce07840258131026a063c0d94af182f2179426884df0dcd2bbe3ea851b0ef52b562688ad495db163c2af4adf8a022b7a575c7410a020212574c2690dd12b9e3c287aa95cb080435d868a95c718e437a86c895c31bd45424adf856a021256ec64900312a163c68a8495b7134c141806695b3134c2d94ad783ea19b256ac4d30fe12b4e1d385ae95a309641db4acf8c921dfa566c6ed0cad2b2e07580e9159307e40fd8a7f94fe0012563c0b30a612b16056877e9587108c3098818958305e41da4abf876a067c2d74abd82a216ba55dc4650d52195a55cc0e506512ade0fa8326956b03942a64ab389be1b82558c6d50efd2abe322877e952f00140ec8a96955b175c0334aab87d22a42554c2ef05e20062553c6e30dd20a3c2698066954b211c551c053105320a441e4aa18e3219b254fc36714d5208e4118004953b192c25e86e69537192c32680189533001454bc0531046220441d4a959036204a549c35b14d52a46386870b00cd2a3e25d8a8d8c1a16b2545c78705f929be3be8a6e95131e842088800950f1bf4542c3d50fc12a0e3d1866a950312dc22b4a7f80e2209c441884694fb211c0384a79826e29e253dc35b0f5929e605980b094ef0b6c3bd4a75889e113437047b58d361eaa3d9c7b50eba1eca539c0fb0ac129c634d87970f5929be103868a94db1a0c1a54a6b8f061a9c3d64a6981a2150a533c367135d29964d78a6386e225e2530c69b140d297e2b9858713e1297652d89af06ce264a52dc35506b6265a52cca57145e1a4c51b4a578d4e1a6c5154a558ae6284a528ca5114a715f42b98a0094a3282c2b48a18949f1eac526c7830f0a2812525c153000e019a524c027014e05a40a9807300cd) (ReplayFast.packedGroup 6 0x1e443c78923126e0c541888539043a24ba61fc40116a108760d789330ace30fc10e891e987f0254048805900ae09343db87130fe1309e10c894b0c7230d432c4c218e5619aa60dc94b0442254a577c5f50ffd08863c48c20843714642e485308433252c31c8567039a309c4a78c3f125e086c620891f03ae248c10c82e306360c5c05983bd07ca2bbc4a9893b1836246c1b78c5701ba0394110892698371e242b38595126e10ee60d8932843318e40e68c41123e075c491892f0ace24ac10c80b315de24ec21d891b0b2a24dc499878f183714642328532887724bc48f892b043202cc577893b039a159c1b78c57183603740728317124e0ef4110c34507f206bc1b7811b044210ea577c5670b2624cc48d81af043b01041b7811a84330734049809106360c7c16882e1077a249c1ab83fb06520c9c06e8219025610ec0d7891a843724bc61f8c27129e07342b3894b069a1ef45778923070e0df41c4891f124e246c622892b07f60b6c194832701ca07ac10e8219043607d449d8947182624cc24e81af08e610ec08d868b077a02cc3be831c988b309c4a7894b187e24bc57789230712246c1be8927070e247c376834d039a0b8c628893b01ca315c059831d18a619446224c578ace31560d7811498a7252c376863907ca254c3c486ab0cad31464a58c27129e30fc4978aef12460e2448d8387123e159c6098933189f1ac458dc04116352bbe3de87bb069a073431c80950122075c48f83810716091c493891b03d60b4c195832701ca0fe4203893b12ae163c49b88170c122bbc49f4c4d8ea6312e288893298930b6c1944c41812a0244122824d03d61a4435d8aa1128d30fe4978c35184e253c0e6894b0c721bb461f8c41188f247c622cc3b1265310e1be82e1062d31063ae8c37124e1e9c49d8c130cad30fe37689331876247c35d8947187b1c646064c3b858a30e6288875a986f02540488381049930d63548932985f1e0c3cb8c2e984f159c4978783039a30c46138947185f1a543d54bbd92762ef44994c278f06309c3d8834d06b60dc46178926984f1e0c04a80910d221abc613891e986330c4619c6a70f6530c63cd89270f2e251c1a68371185f247c616c0950122081c1224c2b8e5619b2614c3750f65309e126834d0f5d309635787aa98431f24610446388c6195a60dc2d105c2306c4934c2387f60ca2610c6f50fc1307e28e851f1531307617282e70031306e1fd8ab898331f5c53b4c1790361fc260ac0e50231304e2c7893308ca24da608c7830c721bb43538656835306a405d8114904f220c4134aa5954a01c2607c5e90c593036288875298170b4c1944c09834e10142204c0786ce24ba602c0bb05fd300e0d7863098030efc21f4a8b86ce0b541df8a8a97ff146c5fec5b90a5920ee41d805297f7075c57b4bf9877a1f8a5fbc3cb0fc52fd61a68b4697e714645f8c0bd0a612fbe3568be4904b0dcc3d74823904a208a5f6c47b0a912fae1ea87e297d302f417f4be78dde1f7a55dcabb12652f96232865697c710044024be1817a075c1b4830097bf18e45eec6f50cad21e6440887887e71134267846e87e30fcc03083f097b71f1c3f14bd9815a04125ebc20704952f5651786a913f52f4e56a84be97a3136c2374bcf979a25fc35589f4979b1adc35489869797284c3498a14979327fc3588a32978f0da4020811a978b28742c78a0e97871a5c34c897e978316d42d68565015617640a94aad8bb22ab2443c88d110e1d0439f808497731ae45dac3710f652ece2c8856097630fec21f4baf8fa2200a5d6c78706ce2d1a5cec7d117552e5635087aa96f71f4c4014b438f0e2132599c5670f652cb63cd87ac96571e643d64b218bd618b258fc4730d1d2c7635c87b2962b07ac1934b0788222d42579c5650cc31a0c3bf44e98d5e1eb224dc407100108a635a87ac800300043b7875f004600841148691164108a6463800104520d3424d42298002231c274889304521dcc3af8021003e19845db8b14910b0e243e0422980021dcc3af8021003e2c5446380010ebe08a43dc87b70ee213a444980dd111a221c011801f0036221445988ab0ae214cc45780d102622e74025488580021d7c3b88023003e221445788ab0af614ca442c001118e13a444980dd111a2ec45ca88ce845308a4463800109371dc43af84e91126008c00f87c50ace126a438c6450d0d126e2ca8b1e8453231c00087730ebe13a44498021003e0e2458a4001918e126c000834d004600743e087c30d22159c58e40018936231c000822910e22c1c44d48718f6e2bca114c34d09d2224c06e87c50b2a164c45788b30f261e2c44d88cb1036233c4538bad16a1000624d88c7000208a4453869106c621c2114c34d165503c62c987c48003226c24d88c70002229c1a68b2b0d220374010801d165a227c57d81eb16f608a444b4001914e231c24d834d11362cac27480dd00022214596889f01e22cfc429882510da0ddc10b87b709d2224c06e888d110e006c0258133026205bc0c881b2965b1a441ab887190e2225a595c4e911261f14330c5670b2619844594b05880e0c9a24dc8c70936226c5828b078f2222ea582c8c7160a13a44498bb90cc22c1c44f8baf0936226c010801f0f8a2ccc34880dd004200741a381eb16852c1e24d8b2c960b231c27488931166164c5d78b050046)) (q (ReplayFast.packedGroup 6 0x35862f787fe9abf10044004d5d8f1e32026adc7a308f61a4c5be4d598c721962424c84900e1355e23d854e9a9b246c67ac373125d1ec62b3893f0126024402a80590bc217943d88cf51a9a04ac2ca834d12662d644a74d4d8ace16dc6a6894f0b1e24cc49d8d558bd632e26a6c7a90ace24cc6a6859a9a8f14842a64cf59a8e255c2f780dd0ace33d449d85210f3e153267ac5b70b1e33d26a9c2e10efd354639587fe9a9f10444014d478ace312c6a3858f1266253c6a6ccdd16b1352e3c186589a930fe41944cdd99ba24ba6a3c07311ae24ec29085eb1a8e35243cc87a3129e251c2ca881b020e205c40980ad066e1dfc33987c09a9324ec06e85670a99351e49d85eb0a4203742b389271a8b1e9c2a64d2d9a5a205a6a1c5210bd615326a0cc0b124534ee03988d701a2032c0824d2f80b201542f289531a5a24bc62585b711ae224469d877f15520b8c1d689230b6a0f543c684bd1a5d34ee3be8953189616dc46b88911a762a6c0a889430b6a1e2437e86df07720ef43f34d3b8b6e34ea69fc01502a230c269dc943129634ce3778d318f92318a696cc4b00b201546998d2d1036254c40c892f0bca34ec69f877d1a620ed269fc94b0dde16dc3bf82e31a7a248a69dc953189616dc46b88911a760ecc55482e31a6e248c3758d3d87aa1e343f34d3b91ae224436d86d10efe34dc5544d358f022f9e3e48be69a5b34cc625807500e6015c02a88191a6a0ecc1da8d3102aa004c696877e9a630544698877e9a6b34d44a74d398afa1eba69bc4bd153a0ec42da4d3585c6248c1748d35124d34ce02b80550fda34cc17183f69a6b1e6c1aa8a6b128534ce3f68c4b00ee016402a85e510321dfc698801502a216d41dd86dd098134c603b807511ae224456e8a9b0e8d34be4a587c90fc534b636d826c9a57024c04883890b2a342a660c1cd0cb1312e66085e90b6e312c3154cc1998224ec694c5711265349e3e587e29a4b1bf43f34d23956a246a690c3a50dcd2fde3e68bf69a3f0d6c5aa4b3d8f9a2cf268ec577126508ae0eb822a9a371acc4994d178dfa1f7a672c07311ae047405281049983339466089530b6e345c68cc7891285345e4ab89530f8e34563ef8d138dfa250a688c74b0dc1343e17183b49a1b024c048834d06aa0d84491891b0b22342e06881349a131e246364d07874a1dfa682c3d51a071e343f14d0198ea1c844a58aaf128d33fe2c48cb899fb20743df4cfb8126024407d8cf9870604ca660ccc100ee01cc2e9861a96132c243bf4cf78d76247a672c05500b218242f28cc10bd216dc6728cf5929e33c44994cf38e3218fc3354cf18a22161c3154ce580ee235c02a88911036163c3e187bf19ca247c1c5838707021aec6778561173212442a1801501a933be03988d700b222440828015014a11ac2a14ced85a60bf2675c47318f133962c7892f126614444a1881b0f7e1a44162881b0eb61d6437586ed0e2e3392674c5890c65339e1fc8ce30ea93396642894a99c71c5c40a4ce1835e16243164cdf81960c7266ec09301220d341ad8373124e246c07d85910265336e07d8bb299b3161c49948258b16209266bc38f01a20e4266acc970efd334e3c881d715e933462298490999f075c32e4ccd8db60eea665c593176d33262be8ae6998324dc2f485b7198131d63e78c74998f1c843ce8cc58f9e1ffa661c6eb0cad2bfe57f8070998332ec49947b58f0a15f43da4cbf8afe325265ec0bd060132ee2bd8cb98a2218aa65bc0bd0b0611942974cb585a61dea659c78f1963075c17e4caf858a10f2656cbab124d32ae232865a9953075c32d4ca78c6e1dea650c09301220d341b68ca0994b1c8438d89471296328e32286e09943246c07d8132993f016402a85e6993b04ac2cc4c9b92662fb63d18bec993314646404c97802600543274c95835e18b2649c7a30a322fb256ec8d71122191c56e4c91812602441a683730266246a647c04103ae2dca55ac7a715693236162822c97e715a45f94c898ade3222645c0b318c132263c98bf2990b01d402b881510261fcc3f88c85074209ac0e38c8783921dfa642c07700b21b9437185a508aa12fa641c2c50ea93206232852c98ff0ef417e4c7d8dea196263dc5190a5931e638b866a98ef0254048838117ad31d638d87fe98e7174c2d64c7198d624ca637c94b043231b631c8c6898d7252c10c86390d5231a6376865898cf1c5c4094c5f87020d1a10ec5670166087448d8c5f126e1e3c633843b8b2610ec49d4c67929e252c10c821d1236317c49b863912661ab457b4c5f8ace16542c8894f127624cc3c187990d5a1eaa613c5c90fbd0876613821d186a317a632c3870f81318e3c487de98c314642984c5f929618e410c89530f12196262ec2db18b714643bd4c59841a1a3a62bc20d0d151ec602c80550f61314e3c7851b0a6131460d78ba2988b146c607c5b90a61087610e805900ae015460787130f621fda607c21d021e159c03b805900ae01544488713125e1fdc0d785b70a72035c00a80a70982303c2da4c41898216b2618c4c10b691ec629c85e0843b159c10e894f18620c541888c410f6130c610e894f077a02cc10c892306da0bea3d8c783125e0dcc61887b09883025404886910d5e093448f4bef8f062fba613c6ed129508764a586ed0439306e327877e843b0ef460d80b3184e) (ReplayFast.packedGroup 6 0x363462587b112763074579894f19de15946bf89470efa18d406e8aa91266164c48d85d3126e224446b8a9b020202944a189270d2e36843d28af7039a368c49182d306a60ca26d1c93b15e6253c554859312360c7418d83bd069a24bc6cdc1af087d36362b28d7f128e18d4499893712861e3c6098697043219726bfc07700b22b743228d7e99df24ec579894f08e62aa449985670a22250c60986a9093133463e98a8895532bcc4a78c1d0f6224ec625807500e6224446b855f0aba33bc40d88170f860cdc2148cd10efe0eb46d98aa899a33074579894f19de206c49d8c4b00ee235c409855d0f7e19e46684cef8f6224ec6258af3129e1574239855f1122235c4ab8cef0202366c3bf86351536252c56e8d8d128e1efc3ce872b0d2219aa6c6c89111ae24ec6258af3129e1ec42af8cef020230742ae8d9b0efe2a6c4a589570fda36341fc83370f8a19d44a3879d1b5d366e6cd8db31615363603980551122235c03b80590efa368c6da83b302a533be4ab8c4b0f6224ec579894f183a15742af85d30126024403a807300ae015444888d700b2249c3d0892f0862101c67787ed1b1a36ec6d4877e9b7702b45ec813501b20b8c1728a49003236ce22885b49b1b255c49387a101ba0d34194892705a60b6c491892b07123632677c92718961ec449d8af3129e157c497840719de1f0a6a0c5110af634b6232849899df0d3449387a101ba01cc46b8cef020a0e246a04cef8f42037403b8059015a02ac6dd8c491255307660e8af3129e24ec02a80590b1e179a60ec9530b6e3074491878d19de34b45fb892a9a5b16dc3d88c4b1276157444888d7155211442da83ad1a5a255c6db892e99df36cc625893b0abe327c2ae88d700ee33bc07a877f15ba33426dacdb50efd33be677855e9b7b0e343e24c1d8f62327c579894f189624ec2af8db300ea01cc46b807700b234ac0828bd9015630744ab877f1afe16d436c8819102634bc2144c1d8abe02ac493807700b230741fc84111b7624aa60ec55d183a249a6ddcd3f07761dfc6dcc6df0b6930763d089530f8e20043908da5128e122c60e4db78f8e34126d9c93b15e6253c625805500b2179c2c78aed0aba04046d94db59536114c6184db38b1e33ec02a889111ae01dc6d9848b15ba2c2c3bf4db389222e6422985431aa603526d1c07500ae224446b8da29b63032c18c4af395e624ea6c8cc2f128d35ae3bf86e10dc612f40e38d6a9aff00540558c309943246c586c0fb124d2bce3d885b715e6174c4a987811afe1ec45798ca112661acc2e989530f02159c5868d91128e1ec457985d30f52312c4108d929b231ec45798ca112661acc2e989530f0236426d7cda51b5b1f3c4004dab8dbe0ee26d4c77d1122235c6d288010fa61f3c495894b153605442da8da78dbe0eea6d2c7210e36251c322894a9b4336844ab8407125d368e0e48a9b04d936861fc8d2d12560fec4974d2d989634b2579caf3124e1e6c49b8d691265367e03980551b3302bc0a94af3926e2bcc4a387b58f2e1ed2579c7b1126e312c03b80591b3203ec2b2848b16162bcc3bf85b50c8a1302585c89111ae2c2a579c0fb1b361dfc5798add068e05444a1834d06f60dfc495892f1246247c16a8d9d877e32ca6cdc07300aa0ba417681529b3332843d4859c9b2f159408082e905d62f0425e80189b2b01d403b877f067e0cf434788170e912c3658689569b271cd44094d918ace346e3cb87aa9a1b18dc66ec6fd17c932866258d1b19ba254c686855f01f6246c65089470f2e1e042c587aa99433434625855f01f6246c080855d1a36224446b848b126600642c68ca10f65363e38b875299430d3465083751246247c0ee8c2c983b224446b8c1d0efd3436493879b19ba254c3c08d1b0f5a015402c8d0d0bcd337668d87b11896174c66e89369b1b01cc46b810517b2353605583b499bb15f466487b30f36157c49380fb1a991ec602a80590bc2250c3d8894f0f061a9c66e893b0f3215cc3d54cdd92861ec44a786a719ba362e4998d878b0e1eca6c1c5870f552e46179877e96130f9421447b19b061ec46258b091722255c40988170f861c5c1fc8d8b0dd6361a6c5c7bf1b131a446264d878fe60ef46c3892e9723360c58487b1172134063ce87fe97232e444974cad8a42329a5c8c93f0bde1f445c883bd1a0232b26c3c34d087e10f40d782c512360e2c48f4d018f860d341c183811236247c0d78c47858a110a5c8c93f0bde1f4402b80590fe61bac3898b9107f2101c200892712560ba455883b29723311c5c88946988f1efc34886bb188d2c266c189430f62312c02a889100b21fb440d8957125e340449d8aed161215742398b7f128e122c2358543014a0474672837d01a92dfe349879d16fd34066c1881b12ae34044974ca58e2e3292680c79f127e17bc3e88b51177e1ffc200892712560ba46804d778ae232e2584c89111ae2bb46bb855d0f8a361c3ce87a1128e249c245867502022c226c3c93f1b0b17bc5d74d8380aa01642f24d819a56248a6bfcbe7129535f638b88009af716343d94d7787f235da6bcc48b0ab935de0398055080e1004493892b05d20ed40aa80ab0abd35d63ce8d609aab15c46aa4d738ae235c623d8d6f8a2212626b6c2e30efd35ae554826a9ad31acc2c08ae69acf1f446b04d6585ce1dfa6b1c7d10ffd))) (q (q (ReplayFast.packedGroup 6 0xd42414ae58c922b92022c01d0089010e00e8042808f00740234ae38f922b8a67dc27f1cbd09f604a827c98ef164c67d4b99807a2e625ecc6bb18ed2f460158bd08a2b00e45ec4097812e1452247c03d091d124e01e8492892b00f424a4491807a1242236c02b08d9012e01b804a8a2f025c28b4513812e144a06ac02701a9035e01380d681b3009c06c42cd812a0b32167c095059d06d604981b4809300dc0244adf807a2b7a082c0390209041e01c8106821700e4085410980720422108c03b0421043601c810c81b7009c06d42cb812a0b2a0f4c02903d106ce04981b2842b00ec10a42138076084a237c02b08dd11ae015846a88e300ac23841e78052079a0f1c02903c5079601481e49cc3009c7304dcb899e372a1f9c02b07e53a6e0ee81e104d909f613e82ca9d330ba47184e97835e0d9421f4e9582f2179c749c06507ed3a4635387aa9d1f12ec3734e8d891a1a3a5c9c4bb0c8a1cdc37048478976141241ec44b0d151cbe2ff87fe8df71b5c2d946f98b162e4a1edc7c707ba1cbc0388847110620f41ed86fb0df2014a745c77d0d113a260cc83b49d0f1bac3aa4e8584c20eca422c84500e13a0e141826c87bb173c1ee87e287b71f843ef83dd07b617340294e8185420a7c1934e7f882e39f62fd88029cf702ec1ee82fe9087014c43d88429cf317fc73bc5210a9139d63e48e738dde1f82738c5bd140539be22c84989cb70b4c3d380e51cb539b62888e689cd717bc63a4e698dfa1d4a733c7c70fc121ae31b8a04904f209c00248298b7a2f9a163c2c700a620a44354b9f973e0eca732c0b305fd398e3768a089cc3029c0b480d89cbf06ec0f34e5d838607041d94e5b86a60caa314c6290eb539663e58e578b7a1f7a72ac0e512c9394e1de87e09ca309fc1d94e4f8e2e2062726c7a503f2190c3364e4b84d20eca724c2e3076535361788d4c9c8f17a42ae4e4588b219725cac609103115de2bb8b949c7738ec3354e4394a21eaa720c6fd0fc138fe25c84569c7b14845014e3b8eea153a71cca071c6f1a6c68d4e358f062812388c3bb076605ac553470f8e1e01943884e338c6e1e74390866c9c63081c1a14e2f8d56320a544ca89100238b620089ae9c5738ac3d087a7143938ae4da879f138538a63cc879b1369389e51d879f14293896106834a9c47018c03087129c43174c3fa8e1f8b5e16b4147816b15aa019a70ec7630eba386a216c19b033e2bb2215c42d00fe10aa62bc64918ad386e0728e198af2153a70bc2c5080210f270ac2af04d9384e2ee85db00cd3846031806507dd383e0cf842e9c1b144438c869d0dde1d4a705c56918f5382618d831702ea035a703c7a51c0b18fc3bd4e0393a60f144f34e018c6e2f926ffc63f0cd937f616d8dfb87f60c9a6fcc46513e537de23285b91beb1e3c2964df385b637c63d28ab69bdf34c44fb4b6b80762daa6f6c421102937ae013802b0a8537a62bd851b1901379e05e811a9bcb0b5416989ac9bc71e4c3c88a049bc3163c2a04ddf884e184c40b4ddd921e02126edc19b0ac9376600a8dd7802e2e426eac5210ef5374e31b8639146937460b585b298331e9c60c4dcf83ae1962422c8811089373616a877a9b9711342604dc988f617ac6dd4dc7832e205a6e2c027005615126e1c56d15cd370641088129b7f1e0c3d54db38222253c4a1878315361e642b987ab19371a9c4a74aa985aa0bf23d8c41f06950446554894715361ec408885d31896250c3498637126e1e8c64d8957103636cc6da866a993714642b485f5193536ee3d185489a5b1a4c6964d2f85a62ae268cc7c715dd327e3e387de95e71bac320c2c50eb504464a98c4b1552251c0888db30e42255c697892b125e16dc68c8b3c82232aa44a38a9b126611ec2db8c9f0222251c34e893282231e8c46980930122021c44686710cd61dd432089330ae214446bb81110a9e17cc48d80dd15962bcc0994db588f624ca68ac6930cad327e4a985b7193e1dc43b18d14993f2aa44a38c9f12661a7454d847b0a22165448d85670f4616dc088c49f0a9e04443194db38e2e1c8440989569ad70ba41a54aa98f622aa42e98a9b0b6e250c49b878f0ad214646408932955335ac55486450f622a6c62585b70efe36cc322854711ae01dc499848f0d0e1cd46d789569b67015c02c84bd0b6a367c38a8d369b5f17d46bb4da98f16345a6d1c3b10efd35ae4a18c6b12a61bf402b80590e2a24cc3488aa90c8a1ec403a889111ae14446c78d6a98d724cc4a18a9b0f6216dc2e989370ae214646ae4aa98f62252c5548691128624cc31c86ed18d6174c6d0c9371a631e3c5f24c6b8dda16dc698895295532aa463587be9b2f15d464a4cef85d21dfa635c94b155231ac4a986ef0f922a6c2db8cef1a5e24ac4978d95878a1f926c6c5f518e935fe3c587de98d72a6c6bf87be95532aa44a9893312861e246354d7f903633be4ab8c718bea1c6c3e7879f0ffd2aa63d885d3126e2aa44a14c1d8d6e30ea579c383124d2aa63c78c7095371ec462580731122235c49d8af3129e3074554859319de159454d877f17b20cfc6cb8d7f128e1a2c3db8d949aff1ec460e85d3126e24ec579894f1552164c54d877f11ae312c677856500e62f6417089230f2622446cb894b0c7e250c10c893318261a5c32e4a9b9276312c579894f0f6233bc5548c1d0ba6) (ReplayFast.packedGroup 6 0x15342a48f6d0b7e00027c1c9c307f627b257fc3951e8d000631481870c7618dc00089ff090700d420987ff09da2bfc2414629811e022c31840018b6e00d4358847900021fc43fa89ed0dd60ef41b182c50c51000631e863b122e104c0c387a9000224b40388a7d0a222174413863101be03027c0ca130bd6287a49fc93f0022003400788669eff26147ac899e9efb14b423289989ef7283c3cf8a009ef328cc3cf8a129eef14b423289f09eeb11944ff4f7387061f027b8c8031edf10044cb4f6d8fa61f645144f6b940a260448b89dc9ed33d9c519484f909e21227b3c8031ecb10044f14f63900610044be4f618b321f0a7afc65b0b6e1bac3f840058c7a18ec31b80350a5a318423280b900093d76418885c800b120c00288769eb7245c4ef4f59922e27827abc5c708ce14b27aac99f0bd626727a9ca030bd628027a8c8d9123225a4273c51b0b7218ac31684e700e22174060815d0a613d3e1de8aa89e9b26843578cc89e973d2c1b8836712ed3d2e4be836b132d3d267a4835f06d6264a7a4c97706aa25e27a3cf451c59245e1df89169e8b1f4c3e889cc9e871f4c7164efb9df63d062f785f514213bee50e85eb145138b67168efa9e7f096c3724f3d8b7a289279dc6110c26004279ccf1908a6158279bc6ab12f91c4613487109e6b1ebc3d68a550d5e15cc4c14f338a1e14245524f318ee21f242a6896f01ca26f2797c8d711c6347c46f4f2d81ca1542795c9bd0dea26e2794c7ab0f2a1e6c4e14f2783320552792c5bd14513c8e105868e9e43020c27d8f1f8dd2241c1354f1d8f9a1f244e94f1b89fe13ec22b4f19807a00e42b04f1792da38344b14f15833a042a789c4f5012d3c462bc8ab49e1f1f2c3e48a22985718fc3ce8c2a9e1b16f45114f0b9df638b46a7879d13753c262008411135d38b64018d4f1c593bfe77f8f0794821bd45194f059a9e3c0e63a89bc9e0306640a94eff94823bdc5194efd843a250a5eecdd317b93bee4e28bab13593be645c887d1def18e432b4ef580fe186a6a7c7a11a9d3bce2888041093d3bc630a85030c3601fc0ce874b0cf21582777c5030e963bb603f861c9dd700a4013831a9dd3193430cc2e50efd185630c80810c293b9e03e80790c393b963e687c713b13b8e325877e9dc306740834edf8ee2153276ecedd0b0e162c4b14edd92e216244fd4ead9d6e3ab276dc19d02193b6632386869daf1aac35a8a2e9dab0b943bf81bf062d3b4e18c831f05ca078a025c09100953b4602581349d9f3b344bc835912b13b361b7835712b93b2e37786fd14593b2606785409d8f001c00482f29d8b162c4b54ec38b7a287a760c96901ca26da75fc017038e12fc3744ebd9d3a179429f4e9d8a8605dc29f4c4b9896174474e4ebb82020d1275cc7cb0f9a273275bc5730b16259a75ac57300313ace22684691d41380600982e71c013ac63e68bf71d5f1f7c37e89a09d5b28642ba89709d5726742b989a69d530bcc01c803b06913a9e03181529d4b00a4013831e9d4700f401d868e9d431b84483871496571ad45954e9f92b60e0c4c94af983ae2be274ec5a50baa241c0334e018196343618d83190516078a67dc4bd096a169455bc46b0a7d245e16a83631961244e1fd83570879243e4d882eb05da222a485c4bd08ad241e37082830dd1240e3d288fa91ff06bc1b7844291f70b6c1fd8357156d23de2ba8ab48c5318a422145778f2e15da479c78f1c01086e2b4821a91df1e2c68648eb8ad6324a00cc8b50031239e45888ee91c722a447548df9142239a46dc8cd11c5235e46488de91ab234446d48b9918a235a445c8ad11a9220e44e888291032254440487f918221fa43ec8bd10f921ee44c887a90e7229443948679172219a042c8910109217e448885e90ab223c42a4037804a00da016c88900590a8e0148cfa84fb0a8c13e404b804a012a024c0250091011604480448087022402140478112011a022c02f0089010e0178042808f00bc023408591160212008c0110109003e0078084801b0034042401991f60062477c8f7003123ae477801891cf239c00c48e39226006246fc90f0031236e48b801891af242c00c48d591e60062441c8e30031220646d801890ff241c00c487d9206006243dc8df003121ce475801890cf23fc00c485f91ae006242ac8d5003101ee03d801880f301e400c403d807a006201dc03b003100de01b8018805b00b400c407d80fa006201cc039003100164398004905f21ec417407190fa01c2418c87d106120b643e882c905721fc415485390fe217a427c87f10a920e643f88389097220c42748419102219a41fc88110a501c6425807080a720fc02948319082014a002c831000920be4178004905b20b4002482b90560012574c64d15d138ee3d18e3a9cff1bf46314e018d2e380210dc78b04352c0e3d18b02959700c45654ac980662b2266ac0af19a9343634e8d0c950f1e245434ae18f922b8273dc78d1cf5397e3d08e7e87bb1e341ee4e1b8f4e386a68cc79f1a3106a61b281a897c71f4c5f14c8590363212583c7d3160d2e9e38c8ba69c671a4c7194e2585d638925fbc78d17ed2d261718b4899a71a646694bad86aa2d0a575c573175906c601e8aea81df00c407740c1811606c200fc01f0181076e01081da81db00c407641fd806607f2240c0350901121601a84848907)) (q (ReplayFast.packedGroup 6 0x27616a8fef05fe20c404e8857027d06060c0862c8537200416a83cb05360e5a80cc0b90605404e2c98fae8a3f147c05c85309fd311740004f4d83d638ca398c6030e6111762e48bf6800b211422e8a7c8003000400289ab113a248c4d487d31e9a266c2e98e1f0bd23dc27a6c9a90fa625dc7a689a71ede3fa480989969fd31f4c40185e90bea26744cb8fe912b62e0e0d78b82a02f1c844d150158e3626927f4c923113a387c55685d90bae0e547c38fe913261c5c668501386de0d5c4ad89931f0e2d444ce4f4d9e9a25da22ec83b08ba209a241c63d0c76209a002c005090540462009004a01f3f4443a851d8a3a147c413500d838209aa805c3291006037459350098fa62d425f0c0dd0a9900165f08001000a1f4c4c889ed06c627b41df82d51f0b32cc5194005800a3e12803c9ed200b0efc74b5003877e32ba7ffc51914393e1e2c98f86909f0bac17688d4800b00144278fff131940062fa8fe09fff261c2be85270d4e293a427c84f000a3f0a7fecff1041a15943038fd89fe308342468fd89ec71c6c51e4f4f811202341174e8188ca1ac4296877515ed213e002884f1ec5117628e845d0a59213e1df8aa9000a3d3c7f885fb0bf217d42008801109e17a47fe484f877e3a5c69c82d505fe02e4486894d01df0ca4740884f01dd3ff620083bf1d2e149c7fe856714a215f44b88faf137d3ff60eb87af145d3fc640184011ec734e44f44f4f9a722632002c2d51ec63d3c1a6835106c60da40024feb8a3215ec6404f5f924e246c63b893a800b26bc7f68f8b0f82277c2b389db0bea146434888a70ef6152423c89e303ae11947af80049e9f3d3c7f84f678c8a1b8a7a7c3951ffe3d8c7b38feb1e9d3fee4548a911fe93fae55483bd077e3fac3fa4f4f9e9e1fca7b3c1d7072a3d9c2f48fff1ff63ff27ffc05500ae04441f787f49ff722f470f85d91ff53ff60eb89e30ffa1fcc1de8cae9ff72a447fcc71b14593fd638d89e69fe31ffc2fa8ff11fe93fde31c8a169feb200420082d51512277c65e8fec9fe33d8c0eb8ff09fe7164c44a4ff19eca20027f7c3c703a62aa27f6c9610b263e2a7f5c6eb0bb222a454889e713c618e40eb8fe38d5619627b1c91f11323d8c2f485f51306387c55685d90bae0e547f187170ffa25f41df8fe91d2e25627f4c5930abe157407c80f502a616d427c845109823c647f3ca911fcb193412f86e29fc7357c4be4fe18a3215327efc3bf034e10fa7eec0e512b13f6e16a83c9017e0bfa7ecc011001a00ea7ebc04104593f5602084a09fa7122c2cd4fcf8dfe143c3a94fc386d60d8c4f44f6b85fe1ebc05985670a812f860008be1090728c4241898e97c32f847b54e1f8fea387c3f84f7d95221fca5f0c39517c21212710c4fb1b952f862e987f50fe20a3c1ca805507dd12162e987f50fe20a3c6e28e21090a05d40338ad50b66029c7804485851e174c6e2854509ba11ac033844d1ba100067b68485000226ac4cd897717c23d344d34be1933e17bc4cd8f7d1336267c5f089a09efb159c2bf87c31d3e2eac4cb4be18b72146c7be40019f0a12140008f6d1f863f3c5f04fd18b96171c5514fcf9f860dac69c8fce8a531dd4294865c9f9f3f0c1b587ad0d7227ba7e6c2ed0efd3f2e51385ef10063d4620089ea97c33d442f78a03144a2f8450f4fc98e4233427e2c0dd02292f862f785e905aa2f844b485930f86157c1a6838301ba26dc78483289ea33db4401840113c23db440184011ea227a27acc5610abe122c243861b00fe084a7a8cf6d1006100420984151f8a3f1c7ac85670b263d427e3c5b90a3621d27e2c8031f6b10044ee4fa78a3a147c4114f599f16353c4d74bf18af6276a43ac57f17e112167b68fb5090a267c2f78f70890b3ed40008f6d1f8a121443a836b09d112167b6848510eb287c2f78f66890b21d448b84850d62276a43ac5ef1eb112167b68fa7122e27a47b689170a8e163c4ed851110061ffc20a84131e121c9c7c5892d11da16240208849093e128443a844709093f167da8f6d1f8726142f78f629f833d243d64fbf8a221c6c3a94fbd8b1e1efa7ddc1d718d93ee64a2890515493ede0d781189f6b26ac7c2c9911f0a28ca7d9c8ff122625d41c189c29f6316447d7c0fb0abd3eb61b589ff0d721eb27d5c5910a7d2a2e0e68a8a9f5316ec2854fa78cc63e62285c50b0c553e9607d83449f470b1447f4fa183ea30aa7cfc9c3120627b27cec51113b53e6e28889f89f33200c3ff840118493e5e3f887f315aa3e4a7caccbb13e13e4e0bc85e09f2314642a44f8f8ad215c44f74f8d8b7232ea7bfc2c506c610f27b4c41106513aae280848e984b1c844f240019df63db40008f6885770aec3ac4aff98ea28b2000c00115fe25dc4d38eab18493d6e16a8dd49e6b1df41a24aff95fe26347a58f3495ff245c4f4836b1e69000677d800113063d6c4ce400180023dfa416c01f105a2142000c0010ace3e342ba895b1f0e2bfc4d54f8d8ace3db42ba8f8d1322200c57f84011f153e367c2891715fe3e2e3e1838312c13e262ca8f8787061f0a000cf6d000226ac7b78b50827b04f454c40019eda00044c88c3f12f900067b6800116a23e12000c2d50a423db43bd80010907245c4f541878a22127a000c63b0c6e14847b685490a9a061c314800109063e1648b89ec890735dc24140018a42) (q (ReplayFast.packedGroup 6 0x150429f84cf089a3aa406780c51492054c02b808100f23f9c6e54f719e0216ca7acc5d30c3e1f4c087900510062d442f48f7113bd2336466861e9777012c09a48cd880210441fc87d3072a3fa446685e90bea1ff43e9896117762a22466c8cd13d616546f587ff0e2e38b4497838318ea1c844f38f5913c93fa620084110fa60e5408788cd0bd217d44f589df0ba63dc66f08ea90b5d23363ff87171ee2174408885d50ba623344e0806718ea1c8451f8a390c8a1dfc48382ed05d612f446d4f718ffe1c5c6e289eb1c5a31d439089e713ca19147b8877f05da0bac4718f21097a16cc0cc8ea91bc218727a4cf490b593ed62e580bf18c13d7651e8639145d05fe316862b02fe03042878f5c9f1713fc30d4bad8ae221762888d7702c218c2378c0dd0651143628686f10ea5212e17580718c9a1dfa00fc7d310061ffc393800310960b5403883c703a6007a1e4c2d502b60f2409c8a910dc6093c1ce4071882a104c038885d08022eb27acc6450ba6216c7b8877f05da0bac7ac8ea29ee319142e9877f0b5a0bb417584bd1d452c7e0f58b1e9edf06640584f6b9d5216ca7b4c6b312fd3d6679084bd0c3a3d260cc85b2860716441814f3d841e1a3a754c169014e0352738c1690a89301601a802f030e23c25ddcfb113bd2eb60608b4b9e6618c244fc473093d224e1df839890d30b541e48c0490b703ec1a283491c4a0bb41078ea91ffa122c592461f903e0002111c08f011618ca04ec7290575000e20a841314f900060018001072a3b944d5809d1336088c7588f710b6e17a42fa86230c3e26742c78aed1bc21f0c06e80b3069a047408a895a8d8f0b6c7b443dd8802095a111c003134e00041ca8ee5135625dc1ee837504450f764ad89a7013a266c1ee86c71ee10f361e687050fc11b1e2f485f50c3e26747d88f490f5d0f7659e8996813b3dbc04e880284af0f146cd418592460034008800f110502762fc85fb0b921f7c3f183cf079a2484470889b0e062a8c53e87291001000e0008003013a3c945fb40a18ae6287204ec00300020614050836906a2000c000809d04ae01bc4db8f8912d1095e050836b0002000c12b430381f60d241a282eb05da3d64754429b8b9239c212bcf3d17ed028600180010142061603789848143000c1ca80011dca0284037893d11fa22dc42d40a1813a0284037841111fa24f44db8f8904ae25a2050c09d00de28945fb85b705aa0f2c7b5409d88ba280c037c5bd17ed000e7f480031322283c037835106d60da44e18a451f1225d2037cfe9000626442cf8001030a283c0508a4507960b5417f80b3072a3b941ee8955122a233c5fb87e10b6e17346f08541143a16544ba80b52036148c7f7884310d22aa40e782d507320e5c04e806f053506167f480030002283c4c880a1148a167c1e583951dca2fdc1ee87e10b9a061214cc1890be629f20c2c5b712aa245446782d515523fbc17f81cf108602cc4348de10a8228742ca8975016a406c2918299073a061404e429985320a6e363877a81432fdc2db83cb141e0b547b540039fd200041ca8ee50142000c4c0829b0606200a42bc011001a20c6007887a86070d342fa898306062cbc4c643039e920db418189588537200c2fa898305aa0f2c5fb85b70c3e1ebc4c68e651bc1000e1ca8ee51696000c1a6835106d60da414d880287b7003c46b429b8bea0a6c42887c2853726fc1ed897080072d2c2cf83dd113e200c16a85f500062c6414d89251272163c805429b87ba0b5414d803106522392001cbf70c46187c2fa85e91126000c04489391f622bb448c813f81ba0462001cbf70bf60f2c7f785cd07ba0b5414d88310006215c09f8398913f3e2c80f880317ee2eec30f88c7175a227a7c5d01f10062fdc2f485f50c3e188c5dd889396ae22cc7d8889297772fdc30f829b0f5e24325a5cb4b06c627725a5c8f5126a22bc42dc3dd10060a6e2fc85fb17ee17347f78aa3053629f2050c401014225f2285c5cd0a1521062fa8b4a814715442a480a301d90c0e2f485f51f62260a111c58b169902867f4839500023b94050834d04463ed45dd83691e1210044768f8b0b2a214442d8962803f0c0c420801e90b717d444989190802104c20a83cb17ee0f743f085cd0e0a2a8c42d50238dfa2bd2420c09b0a4a1532111c001072a3b947f480a106d20dac1a68841044540863958a369083159c5058411137e25c446483f917ee16dc4208e7b943215c44fd422380020e547728fe901420e54772836b06d2282c20889bf12e20f6c2008413082a0b541e58bf707ba16dc2e6836906d6253448688c7044627ec42d884b154640840e9830290b7216c53e80c1044b141c318422386d6282c4a6890d118e408c059853f13f60c0c22c822503a6088c55184a10a0e29f2420c0fb068a2ecc1a482eb05da14fc225803a87b717a42fa8fb114310286200892d0802167c05088ed04af0f2c16a8e7b1fde2aa458c8413082a2fdc2e6809d073a2c6473d85cd107621142fc8841039e0f6c12b40a18b3e0282428c58f0b2a259a050c3cb1552073c16a82ff1fde2c64209841517ee0f743f085cd013a20ec418884110a2007c050877b073a1b1e3638256a04b03ec09850238a82282a1edc3db0ffd4086505801f12e2028404d85910a9a286280fc94d169a40762c38930a0372aa47f781cf1531) (ReplayFast.packedGroup 6 0x2202763c79305a2009c012800b0012001c095838b10f632c445e430780b6002c00480071d8e0c1c838907d1101420e40d87f50016002400385e90bd62a5440b8867073e0ad42d79081832e10a283fc58f1bd541f640d88a511420b440058009000e1f0c45483fb06b241f483c80190bd2002c00480070c12163c43388b1115a16e4670507d914222a445283fb10361f04168800b0012001c54a8817056a10a4040819b20f600642b28679092141ee1ac90798f4e2ae283bc191102d41c640d87c3004e009400390710b263b6c83ac12b20e7064c0d95071952a205c15a842903360644095506f8bea3d0a836cea50fea0444556506b8e322a0a6acc1d91ab141a61c4906781a20c62832c7a30a9d417e3d1905ea0c711f423f8a7ea0c30fac1f68066a0bf11ec82ec6a50cdd387623d8e1ca0b70f9c1f48e1300ce13743f85059890a174c3fa87f107ce0fa426e8066a0af05242d947038a3215bc381505581ca25d263fcc7f0fe5414e0b683b8a0a30ed414083baa09f150c507504d9a1e0ee41568e82a0971e241ea836303ae4112824c635206f40dc32b50478d563bda7ddc7911f75411632c8a978eee0bf243bc37d15f60d0c052841d020d20ce20f83b2892f074454b4481884e041a0c4c6370d261e7439081890cd50a761be834283131f1c390879d0ffe13ac24b803510020a740c486930c6e1bf43c48fcb106621dc32b84eb088e17d424044978e421a4c31b86fd0f121d4c24b8656853b0a7471950438c22410639f8818a07f065408247098c8e192445c44758a4611d42a7445b840e0e0412440b5816a0b6417f40bb87aa0d943c482fb05fa02ec05a877705ae196432e87070e12116c54c4aa18c7e2a8278fc77d1e3d40f60078011007140ee2b084ff173140e62c18bc6a06f116429f503581ba3f82819c08f0112128449850318bfe284a817ce650a8140b63908fcaa0570af421e502986ca2fa2813c28f07dd407e225846aa037114427c848e879f15e41e74fef8ffe31d43908a34872f093c1cb4fe98dda1d4a7f3c02f006608ac4804fcb811e02343ac4f4f9e9e075c4a04f5998ea28f2610c63f18413b4601a80310a9d390623386ff19512b3631c8acc90b31bac3fb4703817a14ca30fc571079f11ec33587750a91000642c8000859f0f34167883b0b9a1c0c3ef42cf8b9e0f3c3f141a58a22162467f850b0c62173c0d2400585821d6a000c00513561f4c00083951352187c4cb840119f217a42f785f5133e20044bb899d132e0b144d587170e361c844d289a30c8a29243bf84bb097a190c4ad90130b2610ac2af80ad01f2220c0c281c703860adc3718289059d33e620989968c870dbc0d7844083df190c0f7866c977714fc554c44d10b7133c23541cf9d521512051c4011b3500161ca8003000a3b941e58e41146500160018a4719f226444f682c506c60efc16a82ff01662eec4c889ed06c60efc55481cf05aa0bfc0598fef01463d645078fdb10b602e40028974830711ec24c400593220b144aa8915119e110c21e8ed10306188c1fe8593143a17cc0024f5993220b147ac85d31df6163c7684fb39072014a051c99113da0b141b183bf05aa0bfc05980a31777159c76840a393da2eec5078991058a028c65d89fe814726441b183bf1552073c16a82ff017202cc42d89751fb63fbc4aa8915119e171c41d891308863b440d3859313fe028c50e4ed19322255c47f84431f6625d40d18ed09f5b11ec2a84bbb93da0efc16a899106c60bfc05982c511fe110c7d98975034616545dd4f59858a15042ca88ff12e93cce28d852c99f3000c4c88fad1489139e23a84e6814720fc411847501452fc62c8854096f7174c2a0449d88b21272434c4cf0b652176288897e90b70da45f44003800621663ed881d0001139e2918548882b1a443e2401f811e3cca001c61f0fa60b54001897d0802007c2f485f5130640144ac8593202625e41a7900a803f104c4be40038c3e007c001441388022dea060c0fd0689000e00183c913ba27842f788ed125a1f4c401841508263f1c5f884e68007000c06044ef81f6164c67c40c1818217a42fa83c90fa60b544b089df2026164c78489af06a2402a060c7d3072a200c3ff8e2d07f2105420984010e4e1c844ee88a9125e24b4476896113b6279442283830af6216c42c89df0a2218c442e80c080070da43e982d50006200c40084ef0bf61ca47f78869163240144ee892d11da276c2bf884510763ccc35b8f589eff0bb417588e294931b843f485ac800710044ee88a7125a23b44ed857f0a221adc52485f90005292635b85110afe1f4c3ff87270007000c5248f5988c23f52466c6350ef5007e3e988cd003e3f2a524c36910d23fbc551401f803e0f262008303877e3dfa00fc61f1492149c3e9839513c2229c454892f125a23b44b085ef10061ffc7168c7507f21c5c390838313ce2794181864513be276c2b883c9003d06960d28aa4949329243e988030bde40444f04a498fa610044f0892d11da17bc3ff87270006276c2c485ef125a229c1b488691fde3ea455148cd8c3e233452487d305aa200c5a885e914362bb406e8f5912e63ec44e0835106513d663e98b511436163c40185e90aba11cc4fe85890082144435b849e949323343e988010c3e1f4c1ca87171eb2174c6e2880316a217a442885ad0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x223c444801b016a0bf41958475036e209c14c8a7d08f23cb286fc8a9000e002400580e111b60f540d788a1164f0d3c21f40e1800e002c00490eb0032038445690ef20fe22c42bf80bd115206bc74b83bd164e1fd45a5c5b721bd2c9e0058009000e1edc3dd90b3178e21ea070c8a91142001c005800921d6006483f88b121de3a5c1e983d10afe06bc87680dd01c22d2c593862c9697223c444800b0012006c00385b910ce15842af84ff0bd2182c0428293169543be45488a1060a016c0058009000e0fe41fd840710e6234440d8815102e182430886131e4e021415783baa1db001c005800921d6006483f88b10afe02f445481af11420d3c08a50eb9142002c00480070f4e15d407290eb11ce435c6a18866a1d722840728575115206bc1a780bd022943a605e90aca1cf15ec44550e58b9232ea871c5f51d8d438645690df8a2218ca86ec6fd184d436e3c687e0a1b3084434750d78056009c86ac5d30a89434e3c98fc6830317dc0c050c98d4e22f284fc6ab1f7538163d2878f1c0908a63d2835f04510c1686483049fbf0fe42f4881898ff0ffc7ef430580160024003830511ae31fc84f87b28c071c9c3018806898f11040af843c898b13142638c7a82bb058c21f816102ba31820b1c16502c63182868c717100d433e1d2826aa19b1d04042509f8012001c005909f11c5432e46f840105d221ca84fc00b0012001c18288d706ce0d6c84f50c980160024003830511ae00ac01385670afa150c47350c784ce1b8a6e2c00b0012001c2db85c91b8a239a089c1a301ba009c0128567022604b444a50c58d5a222a861c7d31abd43060d58632a17b067c0cc83b6a0ef41cc83b81b2a177016c013802521353a961ad884c860f12442b243058016002400388e3060a227417088a121763a94171805b00ba0fd418388d1114a002c0048007217a226485990bf8d763f2443f50bd860a227417088a121763a9417188a507f60ef41ab8caea1770c1444e82e111420b8c452800b0012001c1c48387110221ec45490af87f62242805c51b1be92d863d0900a91230b14321430591222d8418288950b2642e43dc90af115942e602d8027004a42de09a813101f206ca857c89120fe22c4003800900160c1444a859318fe22a43c982d10f8a22f41a6838b10f6075c85780b9017e0bf41e881d7111e222400d8e4115322bda85ac63b0c7a208a182c0070012002c4458305112241fc458846511790c1618288bca167017401280290492093415282ca860b224483f88b10afe02f445482d10f260d9429785c70b96223c444801b060a07440ec883b1f4e14ca63fc00b0012001c45e86a911152d8645e88ad0d52224463f87bf0016001c004859311021f0483f88b1117a159c1a680bd16c2236c4568465215e226445482f507020bcc45090b30a5e1c5c2db87f5077a0e7c74b8815080e2342859c5110a5e16dc3f890b18dd61d4a857c2d1215b075c1824c7f98fe22f27f9c1f50f4a19b263fc8a918fe22441a683651fe61f0a63fc8ad112241fc45884650d22001c004800b16c2236c3c98c7f0d7621fc31b90ab110202f42c186570dd61fc42db852ea157164c854c38b0f8531fe456889120fe22c434880070012002c5b088db10f6075c232879305a232a43758c7e96c3002c00480071116224483f88b1117a11945b086910016002400386fd21521aec654887aa153002c0048007112241fc45890a9117940960138025204942a6477887e96c3224483f88b10016002400388bd21520d343e285670b2622b44408465017a2d82854d0a911592a6631d863d153142a645e889120fe22c43c982d10016002400390a9017a22542c987c5071622a443d83d5196142a645e889120fe22c423285c90af614ba853c2c5122542963d38ca6a14702f43c982fea0d711ec31f906a8adf15bc55a50a183ae1aac822509b826a04c40c781b2987f002c00480070d221aec45e8fbb10f5224645a80070012002c84d88db187e22442db8d771159427e46f82e1113942762908beca12b0cec3474a4b891e1a3a448c00b0012001c2f485f50bd62344433881b152a205c84a82b51122108c1d6909f0109224654a881b102e0ad4448805d00b6017c84e8427010a292c84fc4fd0b69427640d8817152a0ad421483070102065c3f987470d9e16d284dcc3f0b6e016c005800900be001c3ed85e71bd6159c2ca88ad110214444549099835e18ca84bc637150711ec54150958016017c2f485f511a2204c40b87350e7e1d042608085032e16d2849c47b1de542462e487e2a11f17246d4508d8f1642262e48b3c987f001c004800b187e236c4548dc511621e2c2e4800b0012001c59e887305c6220c1ea907d8fce1bf445e4ec78ad2146455a4c3f987e41f446888b50016002400390891d8e220a844c5f50f3e0b8c7a188a49d8f41f446888b51b8a22c42b48c3f114214642fa88a9156a225402d8027004a002c0048007069e4224433908b211a04ac09687bb0fea0ef4763508d9db604340ca85aea11706cc0c690730b5d42263e88bbe987f22d483e88d105d222943e98c3f1151421e5f6887ea10b1cdc78f508389f616ca83ec05d00b6206c3fa907d05c20ba41f7507d90361fd41de88b51b8a22c42b4851900b6002c0048007114222a4841830705c60e7c4418817069e3b6c8398ec7156a) (ReplayFast.packedGroup 6 0xa41a081b3025500a602e80250052444a88fc02b060a0d1406e80fb116a146488ec47b20c9446e2e48c7aa2330d0409581910365445e2f48816a0031e7c8004eeb860a3baa88ac5c91b6d444601580250052116e35d845aa21f0d3445e802b00ba00940148c2f1182443c8888899040e444e8798244a223002c004800706e2238a887c02b117a30bc460834d060a002c00480071c620d1443d86af06ea2b9c44a879901f60062886c5ad2217140c37051098e76183440c51038d0a159287bc3410ac943ce15382caa1a30f2c3f050cd86ce1eb25a3c56d168d43263ce8000a1730ac41095077858a1a7c3aa4c3f8566084a10fc7cd0fc103861b38a708057002c00480070056235c0708567043e228686487b281c30384450879b119200ae003800b001200ac44e8305004e00a418d838710f60e24440831d077a3e8c45440e1800e0024005802b113a228407082db10e630fc46d87650ee60c140138029063a37145fc4c3f860a009c01488c587ca0c72070c02b113a22a44508305004e002c0048007005203841fd8873063a0f9446d8deb1b8a22c43c588bd077a3492070c0e1043f00ac44e8305069a3baa089c78b0b82349a070c02b113a22a4182802700160024003802901c2232418d831d07120ef46cd888081c322841948327005622744548305004e00a418e83bd087e10f4089821f0f65021628d85c10a6100ae01588a111520214468840721ed00ae02d88c5004e038444a802511420b4c01588b50f4e22a41a7808511a2101c19480dd187e04aa462c567005622d445488a10f4e0d3c0058009000e440c83b802b116a021446885f51152228420387a701c22254169834f00160024003859507161ef4458887b0f26146419381f51182434434486350c8a1dec3e788c4a0ef00ac45a808511a222a445084070f4e0b4c1a78b14a0e30b14426c5110eb1021617a8007001600248388873217241dc01588b501c2225445082d311520d3c013802521e604b409585670b2a1eec1c588b1115a21ec866808511b60f54169884c810b1e9c02d805f210e1fd41fc84210846178419380850c1a07d4409873f1181433617a8007001600248388873217241dc01380e1112a0094879812b025a0e2c43d85951162228445482d3069e0ef44265087916214640058009000e205440b85e9221243348435109860a017402d800900be01fc30781990bc20eec3f886d104d943ce85c8007005622d417a805d00b6043476d819b21e6441c40b5077860a017402d81b3032206348849076a1ef228401588b50f4e038444a82d311520d3c02d8027004a0ca406e8c3f0259074e1e881d305f943c621083b2a1df0f4417e8273087942e6450802b116a1e9c0058009000e235c2b988a90f0e42e261fc1a3036606440c68c3ea0e3228401588b50f4e038444a88a9069e002c004800720e2239c87785670b2a440a877c007001600248388deb11cd42e61a787aea0e3038444a802b116a22a457588c9077e22841ca82d3069e016c0058009000e117446d9071071621ec426ccb3117900ae0708895115222841a7800b0012001c87b88b10f2600ac2b38593109a235a61fc8a911420d3c182800b0012001c21f8c01077a43c2015c0e1112a00ac07c805b004a009c09690730abd2d0e3e885ef17551bc62c885428057038444a800b0012001c01590f711cd00ae45488a100562344070834f168622a4450802b11a2101c3d0805b0366038444a82d3069e009c01286f102592d0e3c987a1112a002c00480070ace164c3d788d68057038444a80070016002445088a9069e00ac2b385931686235a015c30501c2225402d81b321de1dfc3088085000e002c00486091e4e228417a88a90056009c01290b9025a150c06e855b11621e4c61f879b0f4a2324460838b219a21ec45e910b122e2292885c30500ba016c210881522130ed4883c81b07ed30fe003800b001243bc3048611010a016c79388a111520c146118873084243f41dd88c50c9e0abc155868d0d2230fc66488d698470b4c1a78c22a20b099c1dd51018faa1dea7d9cfb3008543de2c88deaa1df228487b910100b606cc454834f00160024003910507f243bc40c88d7219a1e1c538887ea20b038444a88a105a622a41a78027004a002c00480070652037409685670b26440e5a988d6a2031e6c3d288c91182433454a50f780b606cc0708895114222a417a805d0016002400388db07ee43dc88085670b26347c46b51019152038444a88a105a60d3c013802500160024003812d01ba440446b879b0651440645488a105a60d3c83f88b10b9234143b38328a19b1cfc86650f791522284182805d0016002400383f907f621cc1d990f7103143fe15a8430a1fb099c21083baa1f709b41dc50f98f4e0b4c1a7840501d60ca210fc2b903d600940148691043e091c44c4c01869e0fec60050f7855e021439d826ca1eb1c6c6d650f391421e9c2a382d311520d3c182800b0012001c06e810d032a0ca40cd83fb21e30ed443950ed831e043237cc6bb0f890a663e58d0481c3002c004800701c2235c450879b0df1038645082d311520d3c0058009000e038446d90df0532239a86fc3d50f1a2fa214cc8a11152437c2028403000e002400580e111b60f543c6834f1bd641fc2b388b5053222b2875c5f304490a6607287a705a6)) (q (ReplayFast.packedGroup 6 0x1a4434d88c0a0db41f42a04eeb800e01e43fb8eeb0fe21df4836881b1016235c751888f10fe1a6c6e2507d877a0b44059830d11061e1c1b382fea0db001c03c807d103e1874812c58f1e313f161b98d9a9dd716bc5698eb582d6054a6f5c407219537163d9834d1b8a1eac3c3888305c2238c1ad88de9b8b001c3be803b007200f43cd87950f2e1e6446f88d510fe00641a4868f191f20442b2488f800e223a5e9c6a710f929c613f826a916b001c45a48c18d1621fa45ec16d02a922c61aa8b2c912b230400388b110fa225446b878310be2a441f6803b007a238c45e8a7110fe2f1e32287350d1d23261a687b29183001c42f8a9107da225446b88b111c622f443e88d50f2a29aa45ec34d06e60c6406688809163225446b88b110f922d638b87211d4621fa458c2e111be1e6c54988e2912b001c42f8a9107da21f438686eb00f601f444a881b0fea1774556817711ce2f4c44e82e31e3e1cd443f88ad8c6e1a4c698888a913b0c6418e838703c52256003803900762bec46f885f15220fb4386807900f600dc46a843111c60b2c2038895113a0c6418b816903c62d2412590bf10e522761c48387115a220244ac0070e1a217c54888e311aa00e401d8afb11be0fb403d807d05c62254439830b0712220444e87f5155a219c5e985ef1e3e1c5c5f1489d800e1fa43dd8f190a82006487188e6912b001c46a82e310e61f4c168803900762bec46f84070e1a01ec165885f15220fb403c803d006e01f444a87e9113a03341878881048a22b6448887a913b001c01c803b15f6237c43e80371da6092c3db86bb1e32150443f801911ce14643c790a4912b0fb43fa906d0f8617740b981770c3604ac2b28598911f159c78c8eb489d7191434744978c0a102c40341638bea18aa015c46708be125a014c54f09d61532012c5190a66075c00d845f06020bec3bb82d902c61964415827900a5006e0e882d70601002e0728114801302f402f40078036002c004800721ce006c0058009000e239c2b38dea803722f4015800b0012001c0148025003622541c1837f111d22663228739218d006e0158025005222f40058009000e006c44e837d06f2223a444c7351029006e003800b001222f400d88c10052226444480070016002445e911110f61aac647888a9153065408348a58bfe31d2444c88911ad2286355904a9133001c005800911c5223e46b887b0d5e1eca02fc6b100bd222686287b28037009445e802b00160024003801b070222621ffc3d103b20bea05dc60b0abd006e0058009000e22f444c801b00160024003887b11520094015837d0706220c5e388808037229445a87a3117a002c004800710f61a6445480250056239c450837d1106075c456847b0036236c86b88670a4217ac2a4401b8016001c004802b004a0e0c440837d110622f44478889003602ea0c5c13b07fe062a452c02b00160024003887b115200944528883221e23241c1907f110222c45e3c1af017a2f1c4454bf38f22245a468c7970f5d2296003800b0012009445e802b06fa2262450c8bd001600240038899985e235a182c1030695016e290805a80bf075c856877715ed01763ba852c804b0024003800b004a222a02dc5ff0a9900960058009000e009446b88bd00524462013c6910f6500960048007001622f445088b10f1e00944688027112a409445a88ad08ca016c46d85c91c15016e4588eeb117a0c1402e805b00be206c44c83ef0fe61bac38988f3155e230244cc81b0056107c8434027804a2344004800700163bac441802b114222c44548029060a02f40d780271f8a0d12090c5c91b89009e01583f9083e401445240258012001c0058eeb110600ac45088b111520c140128881004e0d1c0f5888b000e002c00488bd035e02f45e38899222238cc43f4027835e02f40148fc4804b2fcc3e188a11162009c0129025024242cc45a4bf3914222c4013802520fa22d45f9889521760484859c12b01ba40025f9d07d116a17d445088b1001600240038eeb110622f43c788a9005202f40d78bf30b9618c408a800b000e00247758883005600a418280dd01c60d141fc81af1112006c74b844107a20af400f507d9152002c0038009204a22040d790e120fa0c1445088b10efe17a4310800b000e00248128881117a444c3db88ad216611943548fd510f5444e45e800b0012001c3e2855d08e619d45bf887e9b8b437c3bc88749143002c0048007115222846e288d12226220483f88b5035e17d483ec6310a22222a6e2c00b000e00244509113110241fc45a8eeb110622a40148dc511b6206c86b87c110ce14842f588ad0d2222f40058009000e2fb44609111191e21ea6e2c8bd0f220f546e2907c968b1f445a248a18016001c00488d70052228288cc6ad0f650486015830500b604840d981910689443e61788bc8053002c0048007069a00a4473910f11ae3bac44183671151443e1a6800b0012001c7758883221e444e2ca8deaa04b40940154029869a002c00480071dd6220c014910f91020d944714029a21e23440149112a04b164c81240298012001c005834d1dd6220c015805b004e00944548363113244640145113869a00ac182834501ba03ec80088b4a21f0024003800b069a443c4648eeb110622a41b1836511322254888887f2226447c44551138056016c0138025084e) (ReplayFast.packedGroup 6 0x217c55d894f0f021df403a807300ee1f7c3f387cb0f9a0ef449f892b02a236ac2d94c6f889e01642354c698dde35fa55dcabb128530d637588f2957730d455d811100b24594491915918d224dc2a28efd01961934325885e98d331bc63489530dfa251c6d2c8f3126531a6634916512462aec0888093012201d4039805700ee01646da87f10fea1c4c36986cd07ca193432588951b4a255c54a881508520df430b85b30156029c09591630b3136968b28923022236d43fa83e5125624bc634893b18de251c3d18da5218536d6634893b18de251c3d181111036255c2fa8db498df2aec08880590c8a3bf48b189370f1e31ba634cabb0c6a163c49b878f22d2251c3228c68a2d32aec2c789370f1e24cc60991651246044431a865711de1bac4a987f10fee206c1f2892f12ae24ac6d2879d2185459655d81110c6a0254048805705ea1e4463486450c9a45944a381e70b1e304c49989370cae197447786eb03ae254c48f87f122cf1eec3db824c98d3252c10c8c68a2cb24ec4a387a305ea2aec31a80570c9a079c499847b22ce45a44a986fd22c945a608887f110362dfc4ab5167928e11ec326805705ea079c3d18abb0c6a1bac8b2ccd3123e41840f5866ea2c745642a24abb8222016455d915aa2c31bf432b4bdd8f122f72626c61b0abd2aee4a1878f0c6a313455d515f8f1e1aa48984db59b4a31d43ff894b0fa6457c4954c4d9286313437e86ed12a6252c40d86450c9a192c4978957128e217c6d28db516fd457e32289470f3a1934325885f0efa01d403980770ffe201c3e883f9127e05446d385b29b6b1e742398db5127615742b085e90202249c8aec407100d455e34e8c0ca2ab172464f515382a216ca6c4c5c917cd31363df8111189a254c3f886eb22a6255c6d28d88989b454c4ab8da512861efc34886fd1899454e8a989530f86250c37e915712460e1c1c4892f123e246c16291550e2e20541fc8642a2af250c8a989530f860d343df8691022201648ab891f07020e2c493892f12360b4c86f915b926e14fc8acc44f08d5455e37e87890c6a373a8aac943070e24bc717891ea2a71f0c088807500e6015c02c87f50fe21c4c366881522a60df4584515382221fd43e187f100ae016438986cd102a24bc1fc89430dd60ef41a6807500e601dc0c287912142247c1c58e971235454622790a497eb1e042b9854717ea453e049809100e6452a8a6c093012201d4039807702660e145428184a29704d409980a50219452606885409c930f9472451478dda1b2242dca7510b545161a390b90689450e3ce8daca283005406b513f84d21b9a89dc31b062e05d489d513d85c60c5c1f1c3e107c6019a89dc28f00cd3ca63538f28a2730bbc17888dea26f1aec58b4b2b8f062caa89ac77d07660eec0b58f26a26715e45f651318dda2f92897c9b9031226ea896c60b029a16ba895c58f0a7d44a626f817900cd449e1719066a24b2a441f687f4952f2a5c32e450b840a1a220afc50b0c5618b4283815f1549448e493800f001a004446f465b8046008432d51218196034c0aa5083a10616ba88fc56921c1444e48d800f00220034440511185a61e9c3c88ca6a21f0b4c1a78326a1cf143c2e38162a1c306b42e5862ca1af066c08350cf82ea035254bc761152d432e4cc8bed1339431e38c89a4a18b205c770834aa17f37cc3d38327065207d4072896ca10f25dc4d18993132e240c4ca4df3942a37cc4e54da183d6250c35d89470f6e1a44088805700b21c5438987f5210e04443db805700b21c4c38a87f5046a250c35d89470c6e24cc3de869100ea20546d090bf042a070c03850bf80ae015420f83ee9b431bac03a8073161207fc170831b0efe192c42f80cb1b41421e31b87170d9a421c491866d21771e94859cd53124d421e31b805700aa0bd41f7866d0f4a33bc4935061812a024482dc24720b31ef4122503d85862a92003c00720b1403e003905a9ffb001c8304ff1800e40f27bec0071ef9387e0038e1e9fb3001c7f84f39800e3f6278cc0071ff91c46003871080f7001c03d4ee7800e3b9a625c007189501e600380788073001c01c407d800e01f201dc00700753a8e0038f18807b001c01e4e13800e3a8a704c0071e7137ae0038e1295b7001c7044aad800e2ab2555c00715b5019e0038066954f001c5534a91800e2a421ffc0071555011e05e81af00360ffc08d900f106e011a6e2c17902da0eda447c007007600f43be8dc50d1621fc43e8deb1116223c3fa908711ae409440d801911aa42b623d8b7ea10f001c01d803d0efa3714345887f10fa42b42b38c2e911f001c6f5888f214a1514445803b007a1df46e2868b10fe42b401c885f02ea0c3454880d511722ecc2ca8019174e235a6e2d0ad1bd6223c6e285950f6e42943fa854502ea421a6e2c8d70d223714856cdeb111e14fc852c4dd08d537262908dc8a0d71a748354dc58ace3712397c7d10e5d421e18680d49bd7222c2e988670b6e37ac6aa80189bd7001c01c803d0aca40942f48cf111ad223e6f588d71182223c6e24deba04a37ac00c5025800e40926f5cdeb111541b62ba862c9bd737ac2e988671dd717ac2db8d769bd71df43f888e31dd6219c836881b11aa22d46f587d10bde2012836c7f711c6235c83685671182371283fc281219d41f614382ca9183001c3be803b007a))) (q (q (ReplayFast.packedGroup 6 0x252c2888fe89ebf005c2474e87926633d44a78bd9125e247c3588e870e2e41c2743c93319ea253c5ec891f00821ac42c481eb04321a3c0c3c473030d245e03a807300ee0b841748185122e24aa67accf512661ab46bd4d238dda1d52650c359125d31de2c58c3298db1a9c3c18c6c986f172c41d4087810e24ba55bc015156d08ae00a80d4827f1f4c4004087810e04fc61b8e87186e021c691893b18ee044410c8055123e08ac6f08ca11aa60352650c2191f9908ae49b8087064230dc6918f5f04563284499846516353a1e5ec8721128d348e61b89331a46246c2fa808719423142694c7c7211d348e3fc8087186e1e7c691894717b23a1c8c04d23810e30dc1c1879f0bea3284691893711d624ca691c09301221654099893301ba3eb2650cd2906423d7c2c48932986f253c3c18795186e251c34a8572986f253c3ca8783027e1c5c0438c370ae508962fc8224992320dc0224c3784321a443578c90827f021c09f822b8d22015c11586a7129e32844a38699123e0e0461b8d2303cd3286353894f17b21aac48f422b8d220254048822b129e1abc34a891f128e0de45eb422b92661a5c358894717b2247a09fc08706421fe403a807322ca1e543ce879f129e251c7af822b027e3284217422b80ea01cc03b82e905c224ac8088184827f021c1908f5f126616245ec891f00820dbc0d7813f008201d40398077167e0d2c0c281eb0455460e31b866ca30308643bf517f83d2072a090c365024145968b28086a2fb0b8414e516f8bde15fc8b6c5b90c59459610c90c319de24aa55dc94f0f0615ce3d687ab0ace15cc55d50018ad240028a7c1b903c5439e1b884e89d0f01d4039807705d20b8449581851b031e440004d078e0220ea446c7a10c6e1a6456b4087810e247c3558087123e0b14683888d18d6249c1ab8407087a0ef474387f69a771e3c3c88d81126d341e4468c6b124e01d4039821900ee2d0c49f8d070ede18e45d5894b0bd216b42d784bd22ca1dfa683c927111a1c5c63582190e36252c6838d3b0fa635b44954d07911a31ac4938087123e1e8403a87f900e6086403b81850f2200040eb892b21ce1b8c68387f6a1cf247c3558d9f8dd61962274c78309d134ee039807500ee2d0c49f8bab0bd2367a446c9530dfa021c48f888d1296329638d8e2e911b01cc03a8077124e254c5a1893f1a761f1c043891f043236cc7178717194a1b8c25e888d175617a42d74d3b80ae016438a4d23812a024412681b904952d56126824b0372079a446c07300aa2234009826902a5223603a805710be0544135415d88a21242043c9270f42021c549894e810f1fe410c80950126024403a805700ee044469d808702ba246c1c58593026a45bc5db8b17103a1a4435d8933128e1d2c3908c0d0dd61bb44a586e30fee0c541f2900d048905760438d3b126e249c03a807300ee05742f485ef127e15fc087811100e624cc28886a908ca1264239856516aa04120aec7a1080e08645d588070fa61c5c390892b128e1aec344877f0d0e0804178848b10bd021e69d8937124e24ec2fa85190ad2348c69d8937127615a428c85f50f1e085c4938407010e223408789330a221aa4232815d0a5a18c4250843900861c04469cfd1106d057628885690bea234c043815d0c62439c2508499034e010c23c883522da211439487589a7724cc2888ce5127615c469d891b0b2a0e2c8a74d3b8bea300a672c111012a024403a805700b244ac2c78de108d6005c225856119ca34ec3e281e722f71aec10a8244a2f31e043d551758f1a45d28bbc6ef190545d61ea82d305fd38ee23d8e3aa2e71d2c37151718f8e200a8b7c0930122015409a8133014a03628b6c8d3010e223481ec2bd207945ae57d84308c0b038c302854ca2d31adc5b9c04106de2dca6cfc2190b5e1dfc1718d9ea2cb02bc6cf82ef10bd458e3e683c50fc1456e38d90c29b6b12f42d64d9184d61ba2673cce70879360e03a807300ee2f648308927161207ac72d81849aff04ac11bc68f0d0e08dc3614ca1843233ba648cb77123d31be3598d7a95770d6c6488373194224ea10ccabb129e086449b8943126631bc4a38645129618d43768bee887310e461c4d1d8d5a36fa63ec31b014a2b6a637c219126e2aec4a7857d12862aec617894e97eb114c2484b55815616ba5a6c34b046e0d1256ec71916f9086602c91590432254c6358545128614fc10e8abb129e159c63e42199b66086254dc1510771234668e8a9a843308646c1821900b2456c2e488d101662aec4a7878112861a9c29385310ed6293a468cabb129e234448d8cf50432150449b8abb129e1e0456e8b4712752b7655d894f18de08642a089370afa157c5a68b550f2e249c4a3810115b9234604982190a8224dc55d894f0afa1e040488135025a0d345fa8add11a2251a5fac2191576253c07a80f317ea24ea10cc5671576253c4a1821918fb19146c842199afe250c55d894f0f0218d44a5821918f935fe4a18abb193531be55d894f126631bc356894298df24cc6378d7f12ad360e4998abb129e01642c0915a9aff2aec4a787950f02360a689c0c50b3531be6378d7f0a7e24dc2e48d129aff2aec4a787810ace24cc3598d131afe2e065c0893a9aff01d403980770c1216f449f4d139576253c3c08be71296344c6bf4dab8f023a426bfc64b0c9a) (ReplayFast.packedGroup 6 0x1aa46064edf86c6428275fc7f9000131a63e48c689d671e248b0485f8d52217a015c0210055187e3d1861e9d0300d48314e418f3e41ba001c7f9000536ce3c78e809b4b1d9c7984da18b1632526c7c7d31e0934762c08d1c9b171e4482243cf8f460f3a381c7930e0521de17488769b07113c7594d7f8f4e3b7a6acc77d1d7d353e45f8fb89a770e547a14a898fa62a22697c639228d18163cf8604960b1e845824d2b8f4e34ba68dc36521bd33de2b890ea8c071e7c30148b18f0e22c267ac7891a4933b63c4902283a70d8c0e94ce58d5639021e6c7cd079933763c88d588a531e3c29448758f2621d266cc5031e4132f63d38f2c996318e48af4c9b8e56450a5a2c79f168902163c5808480b71e7c02d4b478f0a2d1a00dc7910035147e3c9851e98d71e4c7ed4c498c923c8a619c7d31a9d30be326913e90670ba44194c2d85564032609c4f902b9301e0e3907e94e306ec5384bef815640fa384c6450e112ef602a800f001a004443f4bb58dfa458a5b5c36315f12c3602a800f001a00444714b0b86c632ca454c0ab11512aee02a800d0022003c7094ab7931a081c51b495780aa2daa4a9c00f1e71253e0598318928f1e341ea8943869e33b249dc1f5221d24de2f78be280ab01544a1493385de1dfa497c5ef0b7a18aa495c6eb1819249e38c8752923f1ef4096491b85d2107c1a1491785c203ec1bd834691a31e4c65e457385c22b6c63e8013228914d63c5915488771f1c5df40878f9a021a10ec7cd0fbd08661e290a68223034404ac3850635024e068859a8123161c5ac40878f1a434203bcde1014a2bb203ac59507161f12039c1c30421015e3908d1880ab460410c811100aa015c18680730dd61fdc37e895280e70154171892b010e255c10c8ab70a6a246c0398bb71036254c8b1892e80e7015402b80b30a6a246c10c8d2b126e2adc2b3843a80b3114478f40578a6a246c10c805507120b9c10e8093012201cc09581350b26043202ac57304320444043895710361fd43f886eb00ee01d40398185043a015c02a805907de0bbc1cf81e7012a247c669894711121c4a2b9c9530dfa24bc03b807500e6061410e892705a22adc02b834f07aa15cc49582ef03ce0254658891e812b086429a891b012a024403a838b22f609322b9cab722c5087610c8ab70a6a246c04a809100ae0e0c17082eb05da24bc0f3821d067e091448b891e843b086429a891b0126024402a81330256165406c42198a6a246c04389570432024c0488055129e15cc468879b0f2e1e644938947127603ec10e8b0b05c20bb42458bb30aca03644058d7e843b253c66c8c9b119214d448d894f11a21e6c4938799127603ec3cb894701260244099812b155e0872491c1bb03c523464978c9b157515ce4a786a7129e248c2b98535123623444978933176a247a468c5670afa23448a4893695d7034418e49338a6a246c1c28cd91b160d6c49382e1156e14d448d87ab185e1e644a3893b040e03ec1a3457392a61bf403a807300ee0614603892f156e412c48f853512361ecc2b98aeb0ace1d9c3cd893b161a4532491c92312652ec60ff834297030fec624492398d614443f886eb1246247c320892e9247253c2c3807500e601dc4918bb10309248e49189370b0e2adc29a891b012602441c280d1026a16445c049238a6a246c043895718d61fc43758bbd12460e1402b80590e261fd403a807317de32ac31b81cd128e22246168b08977b161c5d8cc0718652ade29a891b0f0634ec4a745358a6a251c31b8bb112a61bf434987890cae116481181cd04322adc497882102221dfc609891f19ba14fc5de4cdd812a02448b34c1383ae248c17082e3124e240c4954bbd9b4a24da55bc535128e2ec44a986930f122adc4a7858b1a352ade29a89470c6e2ec44a986fd0d261e2432b9023039a043c03a807300ee04445de818519a6247c55b81eb19ba1f0c6098933127611ec3d1866e977b14d44a386371762254c37e86930f12195c81181cd125e2ef448f8ce506fa249c0fa8fad1265339629a8c778d7e1f025dec6930c6e086404a8091070e09143e190bb03d6304c5de4bb18a6a251c349808712ae31ac67a894f10361fc463b8bb1125d31de3758535128e18dc087808712ae01d40398077030a1e446698af50cae247c0e68c77156e33761c08cdc956f015402c90611266119449b8541156e035266ec535043201d410a8c8583861dfa63bc09501221f043e18da104892ec60d7808712ae31ac40d87f518ee0ef41f2892b190a2ec44934c858432354a63bc219125e0d941ac90b3124514d629a893297b303944a5c2d3065514d663b8db3010e255c10c805700b21aa42888cf7129e24bc7d6891f0d762f646428d8312a61c5429a894b0c72217c49b8ce519ba363c3434cdd80ee123c225853f1dfa151242fc78919b914d610c807500ae01dc02c87350dc61b84344868708a20804806848f10be12fc0a885349b0733dc4a78c770d5224bc7d6891f0d7636cc04389570432015c02c881b0fea1efc3e087f10e261cd444488130d121a1c2aa82311b0624ea642c08712ae1bac37e86ed12a6252c39a8c849f5b0dbc743c041191933de354892f19430dcc6bd4c7792661aa4499851103d608647d6868f08e61a2474389271942162424f8c77008233dc4a74fad810e255c49987170e6a)) (q (ReplayFast.packedGroup 6 0x1540084f3b80aa3cea6f5c0551bd52ab602a8aac836301540d84aab80aa2aaa024c05500912b7e02a8ade80cf01540334aa780aa2a9a548c05515210ffe02a83fea41b0ee41d988bd832e22f2905c05512a60034008800f007a1a32904c7a51c56122c51d520780aa17542e88066a40b0344901c1730a8103863c380e0a4030a2c0f351cd80aa47328ffc37f1f4902d61b280b4a3fb01547fe87f323f70a3418e43db80aa00441ed4ddd80aa18343078ddc904f01548fd86130c22003216bc82715460b5c0e951fb80aa184c308800f1e76235a8fcc8151e620d2a8fbc4dd09be15128fac55b1e2947ce3ae875f16bd47c63c68002965b0d6c3c08b2ca3df1e9467943e380aa0f8a8f6c28b23d705e41fa51e9851e0a3418f51e78c8e192443d485780aa20544098b71033e109442b51e580aa2a44371483180aa0044418500d80aa0d1c345900d0d11478e1b987b2a3c313f48efc5b5162616b48eec16d2301476e2af91d9814a0412744c19f1d11333e3c88ccea3af1df43458ed923ab0acc10851d185da004c57d837d014a34328e3c57117d93f8e2e885b2980f1dc42fa8ab48fdf1fbc52387cb14511fbe3e387d1144d08a602a912504521fbc548870d02da05dc60382e3238e0ee418e86d50da209a40e681e3113a0e14118823d0dd63f8c3448a589fc71dbc3b3875f0cb228bc4f1882512d5301e02a8c07224a08a44e78a9102ee1fbc375876f0ebe4744172831d039a07747f1897aa3a3301c4e791d10d52271a8e8c055180e44941148a9123923d144ec91d70e7a2054158870d1d22137c2ee89c923a2273c0bb87ef0dd647644ea889d0efa1ba48e18bc723a947663b3875f0f55475e02a8c07224a08a454891c91e8a27644e781770e1a1fbc375876f23ae2054409819f1bf213ec66c8f1f0c8a227418e89d514b207346a551d780aa301c8928229152217744e491c91e8a27644e786eb0e6a47564e891d391e6271a114c055180e44948e485b70ee21d7c3f983eb1ffa0f946f584d11e8a27244ec822923a23ba47b6864b102e205443985030e7a00345638f6e9edb1b9c37082af04d508a602a8c070fe60f9489291c91e8a27641f58deb13923ff426889c5077a16dc1fc91cb056a1cec39a89d11bf2109c0cd8197135a3db432682e50dce29c411491d18ace15f42bf89d51b372edc4af42298ee21d7c29880b306360d346cd895f07120e144ea822912f53db63b8875f1d221b9c3be864b10e602c405980c312be15fc2984df980aa003c006801110e5301e02a912523920e547b687d91bf20fac7fe87ef1bd613445018c07144a474c8e5873523a1472e37091cb0dc9474e3ec8f6d111247463da8a20980f015489291c91eda1f646fc83eb0fde3ff42688deb1406301c40b8889102a17a42818a210e7a24fc3098a11239f15a464989f2980f01544f0839521e6473c37386e1055e301c6168e910e761cd45388013001e288421389b7120626141c3824506361f0c0938adaa39f01541ca877d0c9a192c322886714423a4437282b50e760034213819b032e26dc10a80b112060c5418880c3130a47360248244a3971934748c2ad04d537e602a87d9224a47247be85dd14061fcc0bb8a1f0dd616dc3b891cb136e3a4451291cd0f86159c6fc8df4a39b1f641c4838713c225a485789849d231d9c3af857d1d21472e3b782e1063a0c640e6837906fa261451286b51a95472602a85d70bb23ff47be512580aa44943f851c780aa0f947be87f5238b05dc18c505d83ea41727b7c77d033a3dba8e1c4f908a212fa8e0c6bb0d1146fe080834aa37b005408351bb8e8220628c0c195230146e637789a4a36f17ec53e51b5833e065c2d751b382920ee28d8c9a1031226a253dc79b14f546be2138425030946b62398bc6a3573bdc4d251a9833602c28d3c7a10ffd46960d3801e8d971da48d2424f849e1b2a8d2c6a91d65468e2e48d32a3431f1c3ff519f897a123a8cec47b16f9466e3e487dea3332f9c4d25197932a0b6c4c9519589a213028c9c569232317ac31550dd93c643744ee518f939e075c4bd518d869e0d8c4bc518b833610a28c4c5b50b5a05b40a9518780c2179a8c2c6fd139d46060558152a2f7015440b900d1025459e1ac916587f6095a6a0c6a91a81458602a800d1fe12f0e31b8bc2a2bf18dc68a50c7a18e268a5e1cbc30cd5144e349866a89e3098c1d944cd899a16d42d6816d09ae179a266c4f1099a144a8aac569229b1a4c6b7c47b08ca35ba8a3c3f30b6a16b40b684db0bcd450e101834298ab02f41b28c54a27f05d41fb50eb8a324442874c3810776070410950df956a25ca868c1eb230542ce21290b2a177184439d8812a1671cf440a50a199a6263a83fc2b50e8d41be1a99078a0c72fcc4c7506180aa003c008800d11b5411e7068a2ca08b1bac3708ecaa07f217c4fb5023854e092a806c19b15bd3f6e0e68cec9f7316e443a4fad94263c844c14f438b923ce637e8d3c9e630acc4a9c05512a53cb602a86131e76003c0069123007600e41a54f2385361f7a790c6fd19a50b3e3e682ce9dbf1e4476f4ebf842e3afa782c36921d13aee376904680070bd40014bdd8d8a2f72695c3531a5533b63498cec99bb1bdc66e4c218f3a30823a2c2ed1d751d0e02a816900cd178e3a180830e89177e2ef80630bc505fe314817e9dfb) (q (ReplayFast.packedGroup 6 0x26ac4f68367040e264435cc6b91b0d41063ca89ff0f2a28cc2b38027135627b41b39118985347348274c0f9e621a2a5dcc48b0d1d0c4e0809262804f1e5c3ca8799177241044ba8a1d1476009c189855b16da30a44c84313a0821e543cb8a3b062649d44c88bb9181d493e3768e2e981f30a44ba43138f2a2ee482089750f322874013819f2512162c1a087971476083c78c8a29040e0cd4189904f05c21dac3ae924f1db223546868e010166303c507524f8f2a25d42c5924f13214a263ca9041004e0c4c827879714761e6450e8bb912ea0b84347868d0c8e1a4446a8101068e0d3494452838d224a244ba504f833e140c15a8b1d801a004446a4313804e1e543cb904114761e6450e820d0c920c4c5b692750ab6473434743138f2a1e5c8208a3b0c9208340138799143a0b843d48991163a27fc941848d0aaa156c1a58347033e003c15681cb039a0c4c51987690eba197457b8459209d4a0e3618c56a39b140c0cf82b5001d2c7635c89fe804f1e543cb904114761e6450e8bb92506009c24689ff163a47344c886b920821e5494551cd841a0de45b681dd0336458415391cc963b1e545dc904112ea1e6450e87971476009c4f6837313fe163424588d502022db458e8990804f4a0c3ca8797208228ec3cc8a1d177225d494389ed06e64a3446a86470aca15741a08567004e1a2a946c7950f2e410451d8c570d224a2e5dc897513da0dcc944cd7b13fd30a635a89ff0b1a30a2943c1010ac94a0e3ca8797208228ec3cc8a1d05c24a1c9418564a50f0b84942866106954a1617092838202498c3bf526f8e721cdc8b0524f8d2230a2820d041249e2ee43cb926e90a7214c029526f85c2109c081834506f20d341a58613103249bc881c6130206440a940c6b91af549fe25e8f6c849f093c1d9527585c20de4718526189161234006803c9d1b0834324800f0e7e3a32820cbb90f2e41044f2896d06e6162c5ac89f6a08341041fc926117721e6493a896713be2db44488982a4fb0044006800f003149d6820842524c249d4406880f24f612342b2527ba4162aec33a8564a4eb4984820842507f22ee493a8b2324fa204c39f800d161a49ec418527da4c2410493a8b23084a0fe45dc88110c22215c586927b9122444a93acb7112ad41061709261068a0de41a6834b17721e5c3cc904124de1ea410789530c22260c7569274a4ef16f46d0504185c249841a28379069a0d2c5dc9277041e41044a95279841e3f642b252778f2e49be4b6858b24ed49863cb9261177225b4937837313c949de4c492758d6a1eca939c5b710b149be3cb9261177225b42c5926ea4e3208440b526f94ae1eca936c0b3022949ae0bb80d6a4d3092c12482850595499e170837922854986927810124b24984931868f091a156c9169160a4cb1ea476e87b2a4c719243238038a4c3493c0808341041e410c7f8525f95b6035c03081e2a4af42942a25255967a272a927c79924aa493c4ef525593e21ab4509524f8f322ee44b383730f523ab43d944f389e6123a5fec59b0a812ee6170837b17fa493c5dc925501ee496c7f8925724bb2b3c03e525b841e10941a152598e7e1d048b0525785c2494c5dc52559772493c1bd82e1068e083401d92538c8e1dfa928cf3b0ac92ee63cb8799142a2ff41bd82e11f4a109c2128bbd0c22279407d8917249e3ebc2b28567090e27dc01d81ff17722622927cbfd06f60b8400980f301860d1c1a28427249e4514058907504660c6a927c0c301e60b841bd8347040e004c1708d0ca0eb04ac0b381b297fb41d41bd82e10f2e1e543cc8a1d14763e9448b80fb041e08345fe803b018602c40cb842e97fb1e543cb8a3b041e1e6450e80fb0ed61d74323848b176615842b28a0f0ace067c4ab8f191e362ff4514507586f60b843cb87950f321ea43b5875d249e287451d8fa5122e03ec107820d083a255c78c8fd914522ecc507907511aa191c2b085650ace3c6c5fec45917f941d648b837b05c23e9420e820f1fb2081c07d80c30aca02c4025814520e9493e1bd82e1083e246c1a28fa501ee03cc50a820f1c6208344a9873f249a2054306924f07ca2082927c37b16ea055403080cd03c60c7a926c41f1031492e0e181bd048d492617382e511a9491e28c879f0ef5491637286e1039209aa921c207068d49066f0912b02ea1374033523f8b5e16b40a484b500cd48f635f8884a477148447b52398b1e1572742c3e71d0948de3cb879b13750d861b0896106b625721b0c37306c226ba91ac96f06e6279a919c5eb11ed48c63eb87d5139948be3f987f10bb63ff28c9c5b9232548b621291baa4571bb450b522983ba0c5a913ca1317e6260a132c265001d48963a08814a447297c3d952218772065c0aa521f8fee48761f4921b87ce019a90cc4a51549485e1f38dea99af0c5c66b831c9d571a24755868a9ce70f54739521593060dc44ef52138f3e430a908c15500ce065c1f3920f84ba0eca894c7890f1a2682748c815102e0abc281800c8d5f0ebc74846a38b3e3ae458846958d2a261c3518a2a8d2b1a54357898880ab0154894513b80aa44ea89ec0552279001e02a8006a01f01548074ffd80aa3ff27f8c0551fe13df602a8f7c9c3f015470f4ffb80aa3fea242c05509093f6602a8fd89e33015478c471180aa1c42007c055001d003602a800c8023) (ReplayFast.packedGroup 6 0x22d645a87210e361c2443f4355869a0d541a39122a5670b8c75452b1829205d41dc52af95920c9a956c18910f946ce1f191b2a557066c0ca83baa5530ac421852a7832a02ac08652a58baa3782951ca390b822882950c78d000134e60138d38a53f13fc5fa4b1d801e2c72462c2e311894a4e3c78656a523420c6e585b2a4c71e1c7328544a46f420c2d98dcb0a8946be63d852d0a362842779c735103138a63bf82e505ce00f23cdc9b910be26c2048c77d0635009e3cd8027012226c207fc0ff0ac90246013879b012226e23cac6b31875161617382e525150246013879b135e16143ca89c31c5248dc048834d06ce0dc41b08ef3132625e48d785b723fe26cc2dc89b70c1216bc2d68a790aca03e48b080ab24b212dc3cc820111bd29e6246848b224644b453c861911bd47fe2c89148a35f009c3cd89790b0e1acc71487691d66270442b89b3235b164474680d10a82136c6f58ffd234b078418f51358aba157c24680f922c13ece0d681af1f6516163cd80270f2a270c71492370b0a08144dc86a71362161c3d985870a223bcc3538c11093246b44de45858f36009c4d7879b004e1612817c6fd1cb13fc68d284408b0b25e41b886b50b093dfe361868c9de726bc1b383611de6264a09ec13902793bce22c846513663a3606886f09b4305ac0ab4c6f85620842599c9b90d5a26c253cc6490c8e237a42bc76b0eba32023ccc68f24c62c4a2c2cd8713610db62de8d0486d70bb4175888e804f16143cc836d13061ad4013836b13391a160cc82e907763a24140826c86d70dac91145858b0a0db453c80270f361a1235ccef312e51a1634286130c221ae4407880b0f2e3cb43be8aba8f2f184c3088797041e215c3be82eb25161a3a42bc20f069631bc2ad8c488f2f0bb4006820f237d1ae634286110c261ae408082ed001a10948fc46b98d0a184430986b9102a215c20f8425235e35ec6fc8e8d161a2fcc43e46b98d0a1844309874110223cec7968e8d030a20c4460836b16663a8a342c6850f2e1ae2342c013250e1a14212842724c11a1694382ed10321a148df47978f2e20648988e25251615923cbc425084e203474692610f2e01f4323929906821a3a3cbcff124f51ae65b888171af63d2c1fc841f084a109c8d78df91d1a0034586900310f5163617580788b0b1e5c01389a306da26241b586b913ed0db653c80270f2e1e643b6875d0b0a16344d18a15140e0db47bf85e90c2618443048bbd084a080c949887f05d647fc1a1834b12da27941a685570efe072489a89d1077e36842db902e9eff1e5c2c689f70b1a1e5c01389a30f3228542c28a071f623dfa1b6c7970b0a16345038799142a009c4d18a7906da0fe420f842513a23cec4f28fb1252d49de101834a9af71094213801086db1e5c2c68799142a1614503802714f235ec4d1896d06da27da827c5431d3a03527bfc36d12d935ee07d8fb106fe323e79d890f84060d222c6c58514f21e64103890f191e28042c682ed05d60ba400c89cb13e23dfc244844b1af649f421291bb06da259c1bf83490c2e41042db85d317ee286a820c545023e14fa1b6c6b306d935ee53c8585121e323c3cc820713e21acc6bd4f7f94f216144878c8f0f32081c2c6877d13e21acc347873f0e8249f46bdcf7f12ce0db61b68d7a9eff0dfc947458d8f32161453c890f191e2b3c4ef83670efe191c00c8a1313e21ab43d9858d12ce0dfc0799242991f081c7bf8305191e192474684250e823894347855b2375323e1038f7f060a31bc2129261209e323c347868d0c8e498c348856111c6159c1b387b2991f10949309131191d3dfe103877d05da0bac945868f0e820bac176877d040e1a3c39f9131162649442b2856111c6219c03c88e70bd21644889888f24ee4182487c20714f2009c3cc899d121e1df417682eb1106122c347874122624942487c02714f21e644ce82070efe0c14324864718de220c2129261253516163d48a790a4e1e640138585133a1e5c4d1890f1efe0d3494889989eff081c18292431c62496c89890411d1a4984347490f804e16143cd8a790f3226743cb89a305da0bac441848b121d161653c879b0f3216141a6836706da4a7c4ef820712c203ec1a382eb121e122c7bf529f8b0a0d9c3cb89e4a53b0724741529ba50e184c82745858f2e161494889f6a53300442439250a52f40144b65295877e2fa2949c2ed084a080c8df5041884e10947469261209e1df482045858b0a1e644f892918b022d62947c427251b03dc1a451198dde021a2c2c58514f21e6c88c82ed121e4a2e245803c921f0bb43be8207178e1a3c38b874122624944487887d251322e48e6c6ed1df944c60819258a233081c2938a790f521da43ae830518de10949308bc7209e4104345868f0d221cfc008888b10fa44c445c504fa50e184400650418c8e081c9318ea3068e0dfc2ce4c6f860a0d2c8df925924c62ee401c4585840e29e41758649060a3a3421291ff0e821a2434887b30b0a2a2e2c08962860b109c1824a798f2a27fc53c87950f32287407d8975004e26ac4f6836718dd29e63cc8795143a41042af879714761584245884f209e0d2c0cf848d004e26ac4f68367151629e446a4a8b8c92003c20d82ad13b22a2c0e54a7987f21db43ae8767001a106c4ec83bf05fe29e41cc504f8f2a1e5c51d89ff004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2842f483f90c0e0f6c0139340a507372c226807c953f3a9c8da83f9153e1fdc94887f1077a04dc994816b16f6054c8c087b7015e2aa42d685e9101e4ddc217842b01060ac430e8591068e0d34941880327671db4013839913a94a0e9418a44a76345242a080490196034c122807b03c211a403353af8eba1da43d0865713714eb68a4854123b2032c9458560a7570b8418d53a980024e76894939ca31f463c4ca53a78eba3bfc3cf8a131436285c7658ef6a7434e842d853a5938226a450d8d2b12e54e8e83c8a1aa73b28c43c889a8a733181c9b2c011001a3a8a7bfc1011d77121c01e4a9f953e3a9c8da83f9085e10ac15a82b1273a020c40e861d1d761af435f858f07021f0a75dc81d0bd24da422c86911efe163c5b286bb26ca28c451f89a9131e1e4475d5365a6ca44a476587690cae273c04389a09eff17a49b484590d224b3c76593a30aaa155c7bf8b6d27324d929d1d29127434ca42a05341a60e4d029cfc9e3082628ca9cec0831b9616b29cdc44b091d4e6601389d5010e269a54fcea7259a11643489291032e4e342f4860d102218244ab8a9f002200349cbd061117221f437a87891ded2a7e0cb932908b21a442128a9f0896113c34792eb272b3b2c97393930f12195a9c9c9f5145a28ac8358a12953f01ec0578a9f0a8233542b385950f7a1aec6869392a0c7275c51889eb20c626a29c9d3912726275c518906313d54e4e7659393139e25ec450c8a113894e464cc899718a2256a54fc0af256e2a7c6b2854119aa19d42cd8f7f08d64d1c9c74a9fa56a296c9c88a9f27273b2c0435391939e29ac4ea538f870a0c629c6caa90b594e2e0f28290a71316cc0a893879d463b9a86cc6bb21b13a9e75383f308da113c2d99385875a1dfa608c8d71172304443e538391724cb643e86f51df1299e0fa8aa094b7296c4df834f13d1296e52d8a669d4f0fcc9968ea6a5cb28c451f863925c94e065198a0f26ff29044ff8a470c72217a050d36f01414df675a87f6a6f705ac8c053798f1e1e145175377a6ee1f4c3e789d2a6ef27643eb8a40a6df009c9b78a44a6eb009c51b879d14893a9e1f98ea70b654dce4c79371a13e26a2994c0a726514dbe3cf8a18a6db113c3bf536b9372284c83c896aa6d33c744eb87d7147d4b7e96f8a42a6cf02ac083932902694d7e1de93559d961f829a6c07f01064d542ab861ca6931db43ce8a07131228ac4d18f0512d9370e5068dc314353a9e2368471002a3a9a9a3c06300ca0fd2966d2cd236a003c9a49347259a46d4007842125220e8c3fb8dcb0b5a17a4177841b07f211649a68acf26be4d769b092e10d224d749b2c80326154d8e4f183d513414d8699789c30f4a28ea9afcacf26021afa9aec803148d4d369a392cd236a003c210929107461fdc6e585ad0bd2106c1fc92e1269a4cea9a3d2cd236a4d1c0075359a6b21e043c689a6a6b71554247535994861e1c4d45357858a278a9aac33726a720743e153519466291c3c48efea69f1e4432e533f9d964cfc518534d90064d2e01387a1137d4d1e9a393498c9a4cca9a3c07f002e004c948815300c611aa9a2c26303954d0e2108423001d4d0697088031dfd4cfe3768a3ea67b3b1c4b8533b948a2a4e0138a3313da2a4c4e153399456326c51653059d7628d277fceff148d4b869709304a66f3b943e989d6a66b200c400872125e54cce15a82ad0dc54cc63c0878b14154c169828a46a65f1e743d089baa5974b2c518878f14194cb60cf81970b614cae2138425001d36064eb8a311b0226a2994c16902a539ee52f8e7aa64f009c3d552cd81024b3400b801308d6018c0a990828143200c0504ba585aa2e92992ca3713f628f48358a18a647268c990c99d134a41ac4cc4c85990a1a3a98fc98913a2279418189a2a63b28245038981141a277416287190dde1d5298dc131026605bc06c531993a24a5e4f2929713454c4e013931314314c5e4e5851913914c564c789eb112225ca989c0270f4628da988c5c914094c3e5208a4717ba28ca986ca2d142628ac4fa847b18414c2e8948efea5bb4b749748a1ca6131eac983c7810f0628c2982c7c70f9e28fa96dca3d193628da050ca45148e02848bcc02722f140868108a3c9e973d2c3d94dbf804e36fa966c2ef159e420c1d187f7259a116496d85e90c0e13ec617869126074bec9755301870e48a297dd2e125f64bfe9748feea5fb0e1c18b52fb94661e2477f52db802e4b6c2d652f9948e17d450d52f7a5e6062497ac5f514254bce2fa8a14a5e326445198a3b1e4226aa977c47b142d4bb651d8a1518e228d2975c9fd143628fc8358a389e2f3c5c4b752e98f3a389a973cdd3145a18fc51552e5947e28c450686ed25254b8e507856914394b863e387c914814b7e51e92c514154b763d18e26a5b712b423552d98bea2862050c0a114894b5e38d8d18a5ab207c3f852d3838a1dfa968c64912654b3e5218a3f182228c2966c60d05de16b43bf84ad22b14b2e3c4878b14094b2696485690aea2592964ca010afe259a963ca01142e4b162e48c68a5874b0c3d387a514294b0e4da87a313754b061d187f6a57f2b3c35e52bd943211ec67952bb9352269c4d2899b0b9234d254fca9f14854ae654287df0b92277295bc027137e1e9c50c52b5a56a269a54fc02713d62a7c51852b5804e264c4d08a5b14d5) (ReplayFast.packedGroup 6 0x1a44236938d2522523c2f481990ace11ac35e806323023664a31945f28a9527e0f08316a93b28bc77b8a3ca93706244dc545f8d224f44984945ea56b296c95a54998312281aa4bd3f908b21a449c693eb292b1af43a0949390422052a48c2e5159d523e9c6929128d21502a46c4fd1b95522e9c692910a82183c994548994661e0c5225487945e52163c889a6a907271420389aca9032aa47a4547f8ac20294751547d8c9a0994371547b8c9a097c373547182860534a388066a8f32234891547793da277c99b8aeea8eb15843bf81010c9a00e2a39c5ad28d216caa38cfe500f1465e50d8a3917da27f26f2cde5232d51be50b940116a151b61a28343007208248b0546ba5222deca34c1992651519e23e8548a8cb518c3608379283208d41a454638efe19dc1a55461820e0d12a2fc9d5186626faa2dc20f069543b609a8e0121da04c2a2ad3f31dfd3d967b289cea8172aa423584db0b593d467a889d6a803274c20089e6a7f7075c4d453ef8ba62f429f5c60d0c1e4fcca00535d801a054a701c3fb13c52a7e61487e31a66380a19dc7210e3628d211eccbb13b5028619d93fb28164fbc227844b089a005c00a945b0142136c2db845927d614f429b85d3240e145c99f945525c208f4008945326ba178c97585050fbe2a7c1719128a6bb33bc86c877f0a06517a11eccef056a0ac4347881d0d7e4d7411e87c2a6bb0fe442d945d26ba0e8c2f485b4a8a748e4a298560a8bf0eb42da544f85c6513aa2ec2ad054e0a42a2ad45928a943ee20d82e921f5516e19d93fb28164fbc225844d0142136c2db845927d6174c28b86bd28b65022a05c44f089a1b9c9998a75075e16d40cf940aa8b71084008860d0e7e14129f6ca2f147a18e49f6545988421834008545784c21b9aa2ad3850b69514e3039160a7df067c9f754518efe0bc41778ea29fef3fdc5095409a5c25022a27c2ef03c94d363be864d26994e660079398a89b1824a238adf1025512e306873b108d0e7e21082cd073e1dfaa24c7c91a09511e304855c90b70b8c42d5445a666098437186e709761d2aa21c19b22c1510638c8c82873f0eac1cf8290a87f005ca188cd9033e0042a1ec5a50dc2140c3a5543b8a6e2f42a1ccd19139550de01b8244a86b0c5c18f82e701ad50ce3bf8ee905ce01e2a18c015097a21a2a17ccff12c94ed64ec8a0f276a26aaa16ca0f135621d44ba542b833e181c4ab8011056a1a3aa14c2e505ce3a8aa13c9c9141e000c4cd51f3941e47cc5035425854e0912a11cbf72331508618e831706f6035aa0fc0bd0a5d50760bb81790639506e8f989a2a8330de49d5541797ce274aa0ac9cb01ca257aa09c47b23dd504615a8812a81f1e1c3c2899aa81b1e1463d53fd86f64eaa19dc0a106764ff40cf85a527c24fec53a940b8a060042747c25f001e193474753f58336065c03c82ed01610f2e1e583c5132d4d360588078a60718dc7594c29939e10ce59e89e28857136c614433b8142136c80f869127d6174c9fa93fd0bd2067c215861d0106140c219845922b21dfc19d868f260510aea0593fd033e02849fa93eb0ba614dc26d901f0c0e15848b0934d0855502e05093eb0ba64da42db845928134fcc99f87df259d501e40e8b6498532aa4614846aa7eb02849f585d30a6e136c22c869127fa067c40788110c1218349cd895727fe4fd4a03801108d5501e3e1842508d6005400b844f0efe1a3c17983870d7d50164eb9403938227ac51c8903131d4fd63068609033e4fcc9fa9401a0c24e0e008800f001a4e0a9fac425256e4fd29ffc6350d1e4b9a9fec0a127f600542268868a7f702849fcc4db08d54fde17582ed00f94fd699f93f327da1eac32b8a54a7e74c1c517878914854fc65178a3d17ba290a9f7c081032e372c2da53ed945e3acc52153eb81424fa626d8470a60b3ff45c852cd93124c145154c29802a21a62da816d032e054a42dc3e30639028642d80a10fee0f9c1f483a310d2019a050d3e910b64e349f580a1236a17a41fc8aa9259a16cc38b850318520ebc83087c70dce19145de879d10114fa642d938d014220449f453eb90b6028415a93e995524b3637283af0b65216e9f480a1236a4e349668015001a140c42d52cda59a02848da8aa90b66054c031806127c745647b6485b90b64f8c23553e981420ad442d93e0a7cf1e1c3c189a0a7cb28bc5228a43031228da9f1c06523954f8615a8f3f23954f7e3d28a66a7bb003427d9152a7b72af494185aca7b303142a04cdf85ce337a9ebca41148e27fc7068a3aa7ab4f54506879313514f563c6878b13354f4e2b2855d0b262fba9e0ca3d2782290a9e8c027269629129e7c5170a094f363a48abaa797275c00189a8a02b40544d54f7f8abe3dfc2ae53c993aa28f488c89a6a78f1c844e84df3936a37cc4c153c5819603241f8829100cd47c64e591f113394f0e4d4900512e54f064fd8e0d146d4efe01387aca77b1e143c08a0ca777282450089ef20d6281a9dcc9df13b641ac4f2489385aa224a9dbd2dd26694ed63c98000a72f268c9b6c9991c1a26929a0ca470f3a28e2753c08308512a7e9b68ee681433a9c54f92cd2522054494185ad07461fdc1d691b508b21a44050934108624db403d505f83ea417a9a0c69108422a3400893968143106c20f80a10efe113c8128ee681434b842f483f908b2)) (q (ReplayFast.packedGroup 6 0xd543d653fba7f6263aa2ac88310fa4ebe43d93ada13e22e29c1c98d145e269c84f8a3ca67301ec03e8079279941264f28407137539463e48e7313c9237e13483ba8d8308ec05082e308da1b0426d853d240e0f8c728885a8d8311b411d82e301421a4436088df0a76163c3db87bd155211aca05831b0efe454c7a48065037e078c445807b10fa01f400c8ee70d762ef43d188151df311ec38b8b7c91bf08ec2368b8f05c6116434885410196237c3bf8acf0c8a21f446d86fd0f123be246fc46d0a82032c8a4823b0d820b8c0508aa908d6502c7f188df2672412477353398c0e12449d78bef0ac141263608459047611b45c780a1281617a455488df185e412296dc9b913c6101c99c5049a5c21a449a8833b103a2d949b087fe91bf17a42a080cb22920b8ca73860d0efe4ebc824888b10fe220400c88df197b162423d8cbca0932e3c3488c2f25d64cfc9c9878920911b0611d8b8f08da0b8c05084592706159c29d8aa92816454c360953d0072236ca328f2e8d83159c17186910d824eb496d81dd11ae36fc43e52db8d824fcc348831b283202541a6859b0c124dd4a2a87ad25b54eb69f98567185e4c9c46b538388da1504050823b171e1af434880cb28162aa47a493f308b21b0c93a953d007a01ec46d807d275a18741f99382aa7b0b8c5674ba7974e22e2a9cd2e7267e4b2c32b9538aa7717245045539a67e28ac4c389e3288228b2664c02719914b6e4f492db080e26faa9bd2eb27ae532e19d8d18a8db281c51a94f118d14ebe59f837d299651b29a2d345001d228637094b30e9508ee45093ef0fee08ec708846a847708ec45093ef0fe21edc3fb8ffd099e11b4a398b7aa5f73d9499c48a1aa1208ec23692fb0d762aa423584db275e54b42c787bd273a54dc7158001139e25ec4eb918511422652a9bcaa900c6136c6cc80a1068a46047f1553592f226e44c99533a13e26f2a98c00129aa273c4bd909f13294ebe554846b00c6136c6cc86bb2a5a14ec3de8acf1a19363e9d78d8ea95b532c0834eed81063bb297dc23b08da5424554846b00c6019426d94aca5ef4d4497592f725f552b6a96858f0b5a16cc7a48eef1e02187400994ad19a954be13586e4aa5b51cc2a0552b80f601f403c92acaa5328e4518898f1382549e390888caa4b06244e7552394623bdc51f5521841e0d0aa87ca33148e2644a8789aaaa3f28cc5239303147554764bc8303135d546e2c48fd4aa331c8424d52a1948e276495089aaaa2f2e1c5235515970e268aa89d4732522372c0409328aa23279c4de8a351206262a688d4b3221a34427cfc9d914763e7c4c8550b9fde4f5aa84c23b0142542c554846b08da018c26d8d9928e61dfc2a086732a11542e050823b2a1611b2a87c6fd1951543636c877eaa172aa4235940b00c6136c7f1860f0c1a51cc780935d0a82335439e95098f6e2052a83c9cf231e33b44e855058dfa540e3c49162aa03261c4f18903137153fe170837d275653f63bf81bf1a1953ee4819122a9f3271c4e889cb20d6274aa7bc9e507f626ea88dd4f513ae272488d89caa9eb3e3c4f8857b140153cea788a06a97b52f450d54f18b9228e2a77c31d062e0e2406b4d998b663d246cc4d359a6a22e25d4c7d30bea2ea2a76cee50fc553ae77287e3079627644ca8db7138953a63f183cb132a34144e254e7a88e2e542808490a9cb39ec9934d719472286c6b889fc881b0f2c2068994a9c74da454f92eaa9c34da454f436b86d61dfa7ccc7d31f31537e4e3840113b5536e40194db280153764a991610691536e39594cea9b3157ca6bc4ff0921530ea618a449b1f363c63a89d2a987530c52354d593a6000c4d254d3815600e27c1cf8313b153464eb85c91391533e4e8840113c9532e0ce94caa5b34b6452254cd832a1592a65c1950b613ffe7ff8a0ea99329143c08a46a98f51dc8619439a872275a0b3c1671b31443625d910ca21712ec88554c585c20de418b54c393da2cb44e142558ee20e6412a83fb0a46277a977ca3513f23e6c9778498a98316bc2d9860d1b95311e50a8ab512d92d4e4b289811f462772207c9e5188e2622206c3d513890e760138b5284ab0e641ce83fb081a103c12a88a711da29fa6f9c9cb136a277c1fd8df2a97f26c45f689baa77b281c50091c713dd4cc699893bd148552f62e48a00a97727544c68a3713d2240c4df485390a6076a132c26513654d5e9ab8986a9030b6c4df545f95763124709423ba8be4fbca40823aa9731e4417f54b78c9a52d211dc23b0d7952d60528038a67b2864505933d137d09961fd89dc8477099411d86bca57f1f5c875423ba8be4fbc96a945f27de4e34050860d0c12372c2d9947308da1fdc5bd87f102d6166c4058d9926ba11ac36192bf0efe08140328e1104de0e1415b823b012152665029499141952ce37082af0dcd52c64e78cd11371517ea2f82650d7952be4e88c3313754ab60069061177a003c9568b1ca95b1b94041826aa9571cf479f54a9a8fa01eaa53c07f0e9552963f387e30f9a4612a51c73d04b61b8aa50c14d00f11636176858c84cb2e4c3228265155211aca0586e11fc6018c39c819926b90fce1f98ef2a92f3f9403343f38c8a2e4c444860f10162f1c37182ab157509963228b9317a211bc1f980650dce3d241328f6ca8c71d04102868ea8bf02849fc949708b2) (ReplayFast.packedGroup 6 0x1df417886e711ae3a8c1308019240e239c528940c8f5b169c1dd8261240e2f42278c4f1002a11342278bdf0f5a16b28f8c6910d7e47c459f90d8a5cb0e0ca56520f82a64ca475a806111393696abb89a89b1f16548a44bdf8fee16cc7a4877f074e3ad23d6c4f1089a113c36087ad002a02846d28bdf0c1a183c00894c11e02018c30484590d2211c4a4585670f6e48949ca8d7097bf36942f484f1089a113c36087ad0896005c00a80a125ca483c22c847100c636645ef86bb292a4da4aac938097bf4da49c0806500c64b2c34886bf03c64d1ca778d8f041e1a3c38b8bdea6a34cfcaa84bdf97be20126c7d33f1b1e543a972d3690bd24a9490792d725ca1aec97f9380a5cb1a4400b8015293a4b2c22c92e5267e4da423891f100c6019417081e31ca6508296bc6070c160042907c44d002a483a950d39d23e2275c5238a1b0f3e00028f8d39d267e4d4495091f125ae53529a8c7690cae3de2977c60b258f163ca2952a58a061d22907c4590d2216cc7a49473291e3c0475a92a50f7a0184a8593511da64e9c9ce95309b4b13c422685b302923d242f4844f0d821eb405084590d2241cc907860d0c120044ab98da50d7653d46b892c71ada4e5a963d4f51ae24b1c3e492eea58f53d46b892cb267e4ae26d2c44f08964cfca7a86bf00961d04912868f0f6e1ee43bf820f22960b4417193912aee55d46d292c6aaef28344c78a311e0a25caabad2cb257155ce227844b08b21a44234933f0efe019c1719389273a1aec9738657272555b69dc89e6a92b0e048a153c9889e112c00b84590d2233bca4a520f89e211342f4844f0d821eb422c86912792483c965933f089e1164348877f05c64e04ab69550aae317244d95551947e27f4aa88a30aadb3bdc9888c9eaa171aec97b549d889e112c00b90d92a154f26278844d0b6605247a485e9089e1b043d6844b002e116434893c919de00442818607292b436497b5371a6e228c28d5ce2b2acd3bde77b91aaa793113c22584590d2211a4033920f2713096435f877f074e513c14882a92711483e35d920e9def3bdc654898aa6fb27e44c589a5141200244b74f7180c63dc23d6c4f1089a1eb42d6530ba67e4fcc984949c8f5b13c4226801526161eb42d98f4926f94ec69f9957297bf3d947a88bdf28014b3e2c389ee8f5b13c422680a11e921eb430694950021380e70189ce8f5b13c422685b3261600547808063089e1b047a480a108b24b3c9f9844f0896005c34884710d7a1b0cab986070022081434782a90f5a009c9e8927527911eb610284592ada55c43d685671dba0d342b093b101f64ad2ab9d36f1cf655c63d5956ca9b7536c3ff556f8dda554638d8efca6174c2c278844f089a16ccaa887f6aadb28f451786ed2939486e3fb8469243555ae4d28a0913ce31544b7530b89e211342278f4908964c2c30680110d7a4ceea3186c2a61f0a94148530b89e2113422786c10bd2028422c869125c24c3c361930b24ea55ac99d530ba59e4b849858cef2ad74f44ab3556987c60ecaab3cc7518214c3e278844d089e1b04987556585561a3aab1c9bf080e27a2ab0c9e32abf2eac4dc555b83ae3422a9ec2592a7a0a42532ca6506bf0d6c1af897caaa30e9c3bf5389854a1a3a996c2112a8d30464f38add975626f2360cf49221a52cc00844f1a81613c49c48c1104761b0405086910bd238848a985b31e9205241d383a9265a1fc440d87b70f721dfc8398635270e2b3c0e285e306862b74303800f056e0ae4aa8955f0f9e556aaafca411f360cec3ac5551a6c25544aac955b947627fc28887190eb155669b08feeaaa33fbc5204add8d2211b49b0845916f6433c8a5803f2a92554456e87710f9e27fc8e38a1ca61b4c345195551942a27dc288857109412b767f789ff143a28cc23d8adcaa9328d452089f9142e0cec5d0532d847613c49c48e210b6605243608e9308d54c3e2f484590d22483e970930f06761ffc9a0879d146a2f7451544f1a71208ec36080a10fee13c49ed955105de483a278c4591c42454c7a495490c1a4cb417784f1001d55267108f490bd255241778e5d0766098c0e4800f09fe140c303868f2a174b74970950aaa9338848a98459265b1a4445c888311b61e349965389a71a5564608823b0142555caa483e907ce1fc4033881b0f6e133c9c45549814208ecaab95592a92028411d95571552454caaa86452a5555663fb938d014208ec72595592a935524304955310fe556c00c555d87621b9aaadc4590d2235cc4455559814208ec7258aa922a616cca9586451b47368c3735557985e16ac46f4da78efa16ac6d34e4b85de392a8b9c2f1074a01ec8b955558b660ea437348df85de237aaa9c60f05e2054487e93dc9823304435e55518b5a16bc267814900cd51964de840713cd304611d80a118222e4c44c946505de09a4007954f829e0eeaa32cc110c8a08eca32954b08da5536447877ea8cb304411d88990c8a2e4c3608691273a11b4554846b1fc6454c7a486e711ae220c01d80390762009ca32554b85e21dfaaa4cb9301420fcc39a8b95091d333e31c8cce982308ec948815125a23042aa3c4ff0a061a3a608c45918214d161778649268a082c007554587ce1fdaaa1c2ef26715506169953fa13e25e2a9ec235056d0d5646b8883007600e403d887d00fa01e41aa8a6aa8cb))) (q (q (ReplayFast.packedGroup 6 0x1d4aab9cc0d13f555a6a6d90c30bea277a06fc0df1d0155960798038aac753b490381ceaab3359443f555181a64ec2a98c1470b5d548ea8787c7147227044f5872122b9543e40187ff0e4241227accf591489542e26f85acaa13558c52254eda40e16baa70d4e113f9538e2609152a9c317244f753dda7ba2af26d1cda31519530e1d684b70b69514e20e841b001d2a6e1788a9a914312f422b86e10a022282a06c2b30e954fbe2db87dea763481c2a253a78b5e16b40a484b100cd4e260a88abd20a20ed42da920702f213442f343db801a0f6a89cc2e922714bee6098564a5df00448b08306a3e3106c00640938a7e024c2a25187a0a2481a6d1c4b700f9360625b80108f5b01948c344f1948627a468289a68667343c1dc82ad04d908ee14583f6814313c426d86cb04760ccc23885d30baa1aec55485b70142116434885b50f5a46046c08ef3102e206499f87b90e2e19ec1a48da30ec247c44c78a311c5e27aa8f8ceb3130e273c4f182191371368e99f94e12a453606365823b0d76012c27884db08e2175455483330b6a1eb48c0853d0a6e11ac00a8153031a04b403f808122b2005c80f92390ba616dc05084591b0229d438b881d0f860d346d18e2b29fe50326d1d45325f24bbc3c492f51465360635d86910e924e9c86c91f129fe36023d6c6cb047613c426d847122b22aa419985b508d6005c2e992070a7a407c35d85b7014211643488da319de4e24a3b933f21b20d549ce873f25c21f7ca91423b89e2136c9f780a1066649c411d43558022053c2da423b89e208ec2e993e884771b2c19984f109b616dc0508691203e0d5411d8015089a16d40b6918102a62c949b792fb14ea1c5c36187ad24ea531ca6152fb89b6407c22685b502da460400a8153164a116434893b086ab2aa4a7186cb066613c426d901f0a6e15749b780a1240e14f4a3b84590b6a054497d877d089e19241aa52fb8d22515c9d85097a5f628ca365d0970d95538e199914697a32f4410954219ffa5082784cf091f0537fe4c18a15142e26d40fa8dfea95b009c51b87a5137d527628889eea9171dbc3e79548a2e70f8c17194eea12f0ccc27884db0b6e028422c86910baa14f490385d30d7a45cc40b88190f721c5c80f92392916542400a844d0b6a054c040807f0e8e2a74140827f063e4e74a4e8a1b13fa28e484b8a30a93b30a498189e51e72268aa45c6bd066613c426d901f247245cc05088190e2e174c903853d0d2251dc9ce8459155245642da8da319de4b0c99f92e70cae27d45098ba114554bde0f0831aa2e71af419984f109b6407c91c85d30baa1164348917304760054226844f0b6a054c04088a125ed45ce35e833309e2136c80f92390ba6028422c869125ee481c8b98261153951de42d82e304fe55a2977d4ed298e4bbca3b51738ba6481c8b9877d0c9a41440a8952aa2e7515c13085a909764e448289173076d50be01e80390ac54bbe1e289d89dff16d49c8905105e24a0a533c2810dcd0fce9b083f286670ccc365d3e909e111bea1789ee87e728ec4c88a4114ce270a199c4f10ba614dc23783f30c1618242d285e909b61164348901f08d645649778561002a1dfca59881d25c21f0c199810507124e7477f95672ac21e844d886cb13810fce27884db27de0fcaa04c9811412281484f899aa2173e545004e87938e272464989d087e713c426d8471221618349cd860f014211bc27885a70bd2136c2db84590d2214dc2ea853d28121aec1f9846b22b2012c00a80110efe1d043478f3d20e607ac1558edb025a522c9b48e87293a1e2454f549d93fa286c766c9eb287225ca743c98713ea278c4b58ecd1d0d522e99f82e3076e4e741de8ef70fce28c2a04d10b09e2481c29e846f0c1e183405085a70b4a136c2db948b2a12004435f94ab292a0e1c0f0831f077a4bac9c98789281152569ce94e2a91741443be945720a20b8c9ce846b002209641db83bd28134cfc3f392eaa21713c426d910b27df174c23853c9a76a54c4950cde313361e3c4d0510b89e2136c2388eed09e2136c80f846f08b21a4429e920727de005c22794090d76442c95290d9279253fc950510b89e2481c9f7846f28121aec025844f0a7a14dc2f4845914ea2a74885871704c218740ce8193025a20743e1834d281a2d947159453a98e28744ff89ed287725d4a1cc57118a15036a068a47146626ac4c88af913b15036a068f790f3e286c36589f0a81b4e740009438a81313c490385b70d224b74777940925ce4bacaa48d3326194fbe27885a701424fbaa04c4f10b4a29d4372826104754fbe11d939120a20bc477353ed85020ada9cac9c712fe27dc4d888fb13b511be278846f27d14cde15795648f57503c3d592cf8afa4b3a987c60d0c1e4894008530b8e823cf25e8c2ab261d2b461f38ad088df2f44237844b09e216dc22c86910a6e174c9f68027266e39ec9855337a88e5022866ca43147a34cc5174bd189e2136c5e884709c6b4de471a8a0a97a311bc27885a5089e52cc96b910b0022183c9b78a9d0bd216dc34892070ba6098477187ad05c2530c99b8e2c8f5b4fcc3d68a43135243344f547ada7e653aa237c4f1014208ec3d693ef09b611bc2d3943b240e4e4482882f108b21a445e8539185de09741dd4bd180f64fac9c347ad89e2028411d943b0b4a16dc22c95570f5a) (ReplayFast.packedGroup 6 0xb9c06592f7240d5a7648584b709295a6e40b88131d4e41fab4cd501139d52c6a588a32ad2b0cec38c8a40ad273ba4a95429d85c21af41be90472d2659cc3bf96950e1e325c05095512d2e193c0e281bf15f60a749d5842701a2041ab4bc2e10efe12dc22a8d7b23ba2cfab4ac2e11dd23b8ca0596950f6e150c06594b500762beab4ac817102642cc39d968aad275a4c34896952d2e4baab4ad6952d2f163ca035695a5ce4b749869549031227fc50e871917415a4e170837d1dd259fc771940b2a5655ec065920703c24eaab47d06b1315547e64189daa08f4374b399047148e1afc9a89673148e1c844eb968f19a22702823d0dd2ce6547c519872113ea411c35f967314665a3ca5856738d7a59dc3db9619902e59cc409961921760ad49775691a96a3432a8fc6910312547c7ba8a0ead1f1af477482e10efe192ca9592870202304c2488afb0b6a020411a932928315a364e5919d138d5a2e2138f3122c22beab44c189141e23bc4ff5525aa4a276286ec69121ba5a1e5188a0d1ae3286c2b489fd08ca35c288dd04713e9437696590dd1392271c4e784652235437696590dd0865589e0069626a1bb4b2c86e4bb5976a277286ec6fd22c61f3486e5685839a02cc9d54c93a9ea06244fa8c93140943b606883890b2a43b2b41c58f2ced5a064bf89db17e62662ae0d5c1062d10ce4e79311086559f64e589c92cfa271ab3bd6770abd59fe1be8ee905c253fc3bf91450c9652d26a8c79d2b663542649ca1325ea324ab3ec5f511d559ee6108a2c91f7277447d89c8acf3005408256778aba304c8ee472b94121cac507539597424e5247dc9b311f62602b3ac5d31c3d59ce4099673102d59a6b348542ace7478483f51dd8b5a47742da5671a662282c6138a42a57b28dc98992bcacdf36d4a50d4a10b5d59b61fd9004abff02fcaff566b81d20ca2b34d3290b69599e27e84c0accb285c83c896eacc706bc4b747ab804e1eaab30c5d32c21597e5288e35264d597671187f69d4f0204753565b884a206225bc081002a12dc0a985b4acb30a2c0b58066949f009c52756579366264c43a895cacab5614ac1c4b50dc113262649582aca7268431b89a2aca32ab43f6964f83c25312b26c50109fa115c03e564b810201fc3a35423851e0c728f0c50123c1390e0138e42a82f508ca0b56498976241ab0dc817056a586ab23c4bb1d4159164e783c513c52d36a6e80f705c22d32553caa705020fd2596c9e3165a26e2b21c191033604cab20cd17185158fe006800f0dfa21f210ec6fd04392ace25a8ab29b87009c6e1563d8846563c03c559f940e53c4acf563b94be45e2b1cc16b07e958de26885b4ac6b25dc0fa89a2ac6716bc2a28197265158c61789186abaf12ecaeb562f88564e32b16c5f7159158ae4a295af126158a650091a31435589e007801110f95886b1089f4a30f169c8c35625802a1302b11d53b147d58865158a051926284ab0fca07140246744f74c31a6ba0044618561d884a2052b0dc42720c15866304819b032e4bec2da5617a6d22a7ca6893112a761bd48b191a313b95856210871100f5087e1e5821eac274e34b08c5af26521512360c64b097a1b026dcc1511b722a6aaa8c0612aa1583e1858ee2ac1b0e1409a823f063d582e3f387e10f9a5342b04c6091025495650d94bd24aa277ab03c42326860044b02c00d11cd580e07a80388d5f203c35785b4852b1c948c182950ea9580637f883b00360c047d386550a6557fe05c802aabfb174c3fa87f107ca3ff426e84d32bf751cc2a255f58c6e57d2310d5eb0ea6188443a55f995221764afbc3ff0fe957d657a802b0cad57c62a095f10a7d57ce7548540abe33aa494855ef84c22a6aaf6c5d7243a1fcaaf5c7d30ffd57a62398b7eabcf054403e46cb8d9614faaf2c4bd00f5578e14582870489578625a921cabbf2a443fb55dd93ca430c4e851b38e1a09f416491e50dce13f43a546fb82921bec8d9543583c250d2aedc7f7271e033454851c9a3924492aecc77f06f2157464b84530c9e06fc56d55d7920e48faaead1e9240d574ead49206aba309a40e555cf82de05c418c55cd83122832ae5c189143556660f181bf03765662ae4c2ef0771571e15683b4ab8b028427055c384b20ecaae0c1cd15ed56fe00980d6ab7b325caa555bb906e568aadccaad0b4a169cada55b78826277aadac3e704c2515c3be83b8ab6717d44f84d519aa227e2ad8cd3314692ec61758bb099f333e44ca55af811e022449c847b093d56b61018952ab571c5c8614c1f8a5e14b405f8c1eab530f840f082e3062d569e4ed858113b9569603e84c0a4ff005c325927eab47010c25055a18c9612f4483559f93a2567659e89e4ab3712d461753898b92239a8d4c2f1271246a40065599a36612d437351b385c646cc03355979ffa1fd2acac14f20a253b2ac9c15105e24e2459d83bb2b23182c133800c8e2319341778710ab1f0bc49c4558d883a106c1ed558b967a275291fd207247d5626022822eab0f022c04684409063003441844e589ca19aaac2cffd0fed242e325890a83e707cc3999182ab07132c32b5581806a00cc337557f955a48fa661c4b509c11b2e348845919861b2a491c27f12451c1e23387070cad2b5e4c38ad7137155f61b8837312b155ee0658544aaf33a0433555779392430c4ee55759f36)) (q (ReplayFast.packedGroup 6 0xa7635e829d085612142e987b70a8216bc29f816901422a44a89451d9396277c80289668857437414e86bd08562a5440d8817056a0fe438b86910d7e59cc4348de52d3610a48c5817d0322065cb5f85b70bb23df47478de30a3a281c5158a151fd627da28ecde3077a14741c59437139e278c802896aa86f4b0ca7a961f2d6e3a5cb62851912cd14766f187c30b32043c28e8de329ea27d45028a1308f6144463080b3193a00fc24f451d877a4b0ca7a82170c6e50dcb5b96c50a3222cc47c89f108ca144432e81d10a3a56eab62cf772d8718dc8a688ab126226c41a7966b2af340ac7269578ad6f276c8a689dea86f4b0cb0f4e8fa9ea268c4cd89a1133a45344cc48698d7a0a7440d8e1f0d7a0e0414e881b102e109c54a85d71d1e41fcb5b84fd10d13a3e55685d9056a1ceca188a911efa3a3c4a9800d20fa0a2ca1b56c193be27746448960ad7f206c54a87f10d9e16c2b5ec9e3213e25f2b5dca13133a260c84f8a16ad73268437689a4ad6f3354a1a56b3934225dc7178996acfb40148894c9d993a1f0aa1ac0152cce16d286ec42b053a1af440d8817152a472483f84fd0b5a175c8048ffd21ba5314b4d50dd853a1af4215881b23922a5440b907f09fa16b4804923d2d360df42b950098bae2ab47fe828d0fe5389e08091449adf27bc3c9899888575acc713829d0d7a35bc21596ab2cee16dc55685670f7a1edc2c9900888571af46b796b326c2389cb5596770b6e159c2c9943521ba59f42159434ad6b26ac4c88f0512e95ace35e86bf0702389c14e8d6f202659dc2b387b71c3e16dc5569009a0125ac64f189cf134228cc808896aa0135a3480489d12d5f268c4b689e5299e4012b46c9ab13fe283c4ba95e388ca507a804c04920124bce4e3919d9332537c4b1900513b540263908efd0dd61fcc7a695e29adf402496e8d6f13a228ec9798f989adf53d496e86911ade060ea7a8721233a587cad984650a22060c86189caab67271cad995eaacfb00044e856699322427c520442ba1ba000421589c912f6271c4af84651e0a1de46fa5435939e26845198de300054c364ff8fff1ab943763c8878f1335389e3488e270d7e50d4ab489d1147626ec5838a149c4f4c344f289d114761f4c20086bf21ba389c99a5569a6c255a44e78a3325ea1f4c5c35569a9ea4d84ab48d6f943a27fc6b78a0eaad31c84b4695498e422a22a1ac6bd070e0a74b5596770bae176455685931ffa50d2986c6bf0d224374ab4969525ce4b7498695490dda58bc8ce90c32cf958be77e89feaad31afc86e95692013273c5198f652012284aab4c29d0d7a4724b2883870d2258bcab4967cac5f18dc17089ff141e57047fe84b50b5955a696e872121864672a10ccc32b09467639089db233a277a86ec2e10d7a0a74b3b877f0f6e472470f8c970bae176455681e12841432614691e921920c5a77cd2dd1df236364e589d91b1a274a77cd2dd1df243748618990a1bb43748618a32a1bb430c86e4ca58dda329286ed24f14813be696e93772ad227b214ec29d147228ac3c486fd1df22742844ca3921122742864c0a901ad2a6605c8a98a11353cc5fb4ef9a2c62792732c97f2d1e260a6ffd2c31bfd371e4bc8d2b12b133d61a8836912b923be84489968857265486489aa853b1af447796830d2233d451889fd14361e8c8ce829d19ea26a46e389c10d7a4e7447790dd13ae0b544f5834f077e1c5c40988190f6e5abc2158e650a85371e67a89fd14361e8c5188691233a33d447790dd0e2e1c6440c8a3f084a109cb5790610ba250c425d85170926141267ac6bd11de437414e939d19ea26846148ef90b6e1edc2d78dc72c253be64e78c29010e16dc37580a10a7d33d647790dd053a4e7437e962f258659a43489395138e26544e28ef907aa2064b5785b719e95abe8da9612ac5f1bf435e88ef21ba0a749ce962f2cd3087c4e5562f8d221e8c9ca89c7233a1c5c38c88131032274c3db8425084e37e4b1784bb2cd1437686e96ad946227f452390ad1435437686e8a3314265a7c68c50ddaa4a0a749ce939491df23bcb3990dcad4f003443e56878d225a1c9f0d39d08664e745da86fd23a64e5637e821e976b2ed44e448efa72a4f844775395853a4e749eb93e127294f5eb5393d726a2062498848ef8d7a1a4447796ab8b5e16b460993d2a72b36d4348939511de35466da85ad0efe304c3268565250e00e2477cd512d0e5384649931111de283ab54c35115f15a9e99f93d72d4b327c9a856a38e42291ab4fc7211465529e2da8907015e054ca09c081294d4f8635e85b7053a4e743488d512cee164ca758f5193ae291c4b989eb13523d44802539585d60bb4a95504789be1c526a8d6871dca324c5078da91465318e5e893e106952e869ca8dfe853b411c35e86bf070e2e84b4f829d0a7e58cc3db8816853b411c14e86bf17421af41c3969f1aa24cfc9b496730d2216dca098c6325d5504e4fa89b91426504c51656a180f201f403d8c30ad270b9476a877f038a578a6a8c6bd1dd20e1cb39955125ee5a7403c88db00fa01ec43e88732c2258fc3c487cd27dd2e8635e86bf053a411c34893612d264da4b4192e7261a5a8419d8d511742572ab50c9ff143a5a545d056938d7a0e1cb49969f9552502c05085ad08d21c5429e91e8ad271af4b4183872aa25a74b4992f7aaf6) (q (ReplayFast.packedGroup 6 0x16b42d788d501564bea8ced1c90b6e1fb43f4852f266a02cc9248318909f08740c188fb2cee159c2c996b1109e46744e889c912be26544e38721017a119477e852f0dd616dc2d685af0fee4dec97d519d909e060cb3b85932d5e4a5c10e815d11f6060cb3b8593109e5ac4950879d00020e048ce87211dfa1bac99a813f07f210043a28bb111c546de7e891b6a66b192c6da84bd24fe1dfc2ec94a6827f1c843ce813ea52f23ec0c196770b26213c9b08f092a924a5a427c8fb02ba060cb3b85932d62159c4ec968d200e16dc7c18db5109e35420c1c8fb2b3a4b740c189d1299e1f4c99a41838e42060c97a95eb139d57762fa915cab3b23ecace415d82ba57742c99676adab28acb65ca35239a27daaeec8fb2d860cec96e95dd11f65b0c19d92dd2ada430c4e589d320d6271ab61ca1d2ce728ec77c8a40aaf35b0c51d4ef9a0d627fa310c4010a390fceadd85ae82bb0fcc0ae86210b5e16b4add96ab06fa0b84a7f93ab0efe077422a864e8c4305741f9862106fa0b842d785ad0efe56ec22a864f037e0c6a310c8fb25ba188419d8a89139631c44e94c47988e26ea310ca1d13b225d44f68b4b138505761f9821d0c4216bc2d68cd51b1a01848c081530aca02040ae462191f65ac496e914d06763be431090c30dda279a77cc9d12daa272a310d2dd229a59cc86189e512c2265c4ef86930a3218826c6c72b0fee05ac1f7472b89a61c4a1f9c21d07e623ec14e872b1df20e24b6580f126c255e46c656cb87121fb4556965105c21f1418b831903be047c8a25579aaf25672b5fc78f18c1567697190969df31cac1f9821d0fda23ec77c959d262e0cecb5f96b7ad6e273ab5fd6e1262f28cc51d8a412d2a1bb4b174ef98fda176477c96bf262e55e619d9578ad7f0df4170877f0632325c06b5579a5ba2a22a6fca0118e2282277cd2e7146628745078a3b13b229047ff969529be270cb288ef8a9bf1e3c60c514d941e27644d587932af11caea6f85b711f60a74950914d20260e0c96e87c50ace425c19d872b2b665b2c28c96bf13a2273c0c1c69303055b2e50a8bcb0306284ab5fd5eb0a5a119497a5097a12e283a8a6c5b711f65afc8a693c92cee4b72b5fc8fb2d62537c2db829d07021f142b3968d06765adc19d96bf0f3a5abab5fd0c32c33279c8e689daaaf325d44d590af13d9537e47d829d29be4d849e4838b01e24ddcabc96e113a227244e789cb132a43ac4d65579a5424b9c6f2936126ee287462d8a0ea9bf16dc47d9377254255e4b3b88fb2c325ac21f9c8fb043a0a741f991c51ee61f043df83811c3e16dc8a6c5672d624f249a4968c87e708741f98e1ea00f25d480389aa87e723ec14e83f3110a4d84b6593c8a12f28cc50e8a3b229a27fa395ca070e562814349961e87e708742eb88fb053a5afc6328ffd0fe61bac9b09377179e425c1f9833b10023bf4a6f56dfa6c24bb46c693612d2a2a24b61ca330d260fcab5fc5b72d7d5ad6b5a8a32ad7f23ec14e96b10f7e58662b3968d06765864b5bc9d3239a271ab0cc33b11f65b7aabcd36125924c5cb398f090a3a146499a853112ea02f44d553179392272c98b89d912be26b42fa856e91f7087414e881b0f8223ec8e4837d2d3523ee10e881b11f60a747b987bf2c321662837c30312b123ee10e829d10361efcb0c85670f820d3454a8817056a0fe438b96e7085205f40cb96bf0bb23df41de906f0716421c47d8bcf1bca4b0c98f96b72af232bc4c156b7ad6e278aabcccaf2d86261a837d2a11bca4b0cabc851d132a41bc4d65579a5423794961851d2af25b8c4d75579a0de256c5a58996a0df2c64837966b12da258448c896b0c6e1a4cabc451d8a3a2672b74c9dd133640144b256e7843a206cb4d4cb3945a32cc4c548fba58623ec50356e593be25844cb8d2b135d5b8e4c9900512b9395672a8a00adc30cecb6fd36115115b7634e869f12fd5b6e2038c9aadb3124458956d797ce285ab6ac9d30bea331a851c35321455b4e83d835912b55b460e6831ea15f0efc85756cf81860c62b66d4b314e21b9ab65c38b0f8159ce4ee8a0f133640444b2422d83ea08b2b2ccea7103158e64b083fb12b9567e13289b313ba25941ac93a393ba095c4b251c586fa1f02857c2d5205100261b4800896970fec5a5507b869e0d4c4b04b4b85b641ea219ca0513362be44c0421da59608744eb8a0d13d610cc5a589a906fa0e1c1c489c1131e2fa68578972969727ac4eb8b4b12e60e2c1c1940496970efc16a834d17d110ce10e89eb146228344eb829d0f8a2ed44b984331696474c8e289c0969708744f5829d0f8a159c5068a31176a25cc21981af2ce62d2c4fe51d386b20fec16d93a2976b28e434985931ae110ce4eb89a9077e0b5450692cb2051087696584332596567c5da821d230a474a8e2c2e12c7259642da87ad09a247ac8e285e6843b2ed42e492cb04392ed69658bb49fd727741328feb13655b263e68c26ad8f0f54a5256c59a7a2652ae6d5cd1409346e4f68d1b13555966add831906364d1cb2c5673853a1f142c996ab2c730b842d7877f2b76024418c94ff03c258e2addc0a702d2035aacec37d05c20c640bb80d7002a4a1c080874509222bec1588081085d346e68d8974a86f276c65b8960a1bb23ac4fe4feb86b2095a747cb3d13b921a64e8959d147110ae5198cb31321) (ReplayFast.packedGroup 6 0x1dd4857c5e927791026b28840913a217a44f290af2df328ec96e8412a15f42bc50a519793ee473451550af8c1e183450389d113ca42bc4b6845d1472206c5de856905ea28acb738a3521661cf44dd881507f6255c153931f07161f044fb86910a2211949a781cd232d5b9e65889f6ad0f23ac95f53e192ea4dee55a89c29bc7003400896f888135944204875d0eda4b743d1860d0c1e272c50089df077e378cb4392549bc7277cb7d8a008813594420496e68a471c849bd89ac8813594429185e90812378c7cc8a1c9bc73e6447589fe8813594429193e10bd218343078de30812286c4ef9687903649f45098bcb2d0e26d485996ff942e5bf686e89f0ad0f206c93e890313060e2ca7a89f10a2211949a781cd21ba285c39e881512ae0a9c8cbc245007e128286ec7192399102620488eb13b510262cf8408a06b14642b491968813146417a84090706437440d8f7329ea1afc5f692bf084a080c81a8348a57f0034008800f111543761c18a312d0e2ed43e24409a1ba206c95f918d0812448c4dc89790606334c1fc86ed102a1cf4a884409a23e15a416a83fb1206582c48e889711ba261c87586930fae102295fc38b0f8253d43489605257e1b14b10834f07f60b54b05911f11d622ac49888f1081314647ab83bf0f260b5417f82fd2bfe07440ec8408ac0b23ac4d852bf8f260b5495f8a2d0fae18a295fc8eb257e27e26f1d65127c2183c30685230bd258146f156fba052259ab02c81b05ea58144ef851d24fa0fe41fd8815136a1cf47b096baac0b206cb028961161a3b1c4d78f6121665bb6b5e89e6ac0b206cb028f612dda42bc4b55605a59258141a796f586ca2572b02c79305aa2c648578519123258e44ae8dbb05aa11fc23e92ae9bc727ac85789728a4717a42918f99141d148e9f08a0d0bd25bd4087881b0c1e18346f18a05293a1254b7b8a092c0a1fc43858a9108e2056c485852321660034b7cc00f11cd148e50088f5115e27744d993bd077e0b542918525105b0d3c4a182ff03a220b2b02c60f0c1a175c2ec85a5155a11c454894ab28f6242cb0256f78d261c647f456f5903627741df82f52dd63d845a956f38e3228227b0c3811ec15bc61df9028addf119477b56ed877e0b548148bf312b15bae13296e8adcf272c743c9c90ad217a474353e185ea4f82b71c015002e0bca9f0c7db27c15b862098a0ead5f148c3bd56958fb6585a05fc793017e172c298568b8f263d5cb358aa31fa202fc298566b8e02076457a565182ba58fe51b8a1913f611ec5058d41145d316e3c78c5a808f1e4c02340258f260092857c793215d522e47d948aa76f1fe49db4b4da4ce2d32908c01324212cae1b88b2aac2b16246284e278026389aaa1c2f12a8551ae2e9946a9f67022c7d94797884a1e5a342c19f0d0956d638695b483e71e740f9542b891650aa9efc69f27bd4d36325934c9b0b009c6c251ad870a46b2904c055241146fe17691bea1cf0c8487356018e6a5824322888916e2204c30989570d1e2aec15686e92666134c8e152af8f460ca407580e9255d316e3809600808f0d94023402596820092314c7a718b5057e314815e983f1e4c60f42558ef2095283ad32920e957d63c895f4a91f523c29f5305a43a4c129d9c7672765582e3d3966a8df71bec033548b8ff2522a8d4c1512351531e3fc94c6ab3b1e7c5c355598fb6582a97fc79318c12d361c28b4c9e3b1fe497f4e518f1a394254fcf1d153d48469088158a5731e3495c555386ae3232420c79f1081213e2b4884e9c4f0bb471342958d260a52aa1c77d2a8539ce3e48e7286670b8c1995367832a4d9a7e0c0271f8151aea358d50a55b00449564fb3803a3eca3cbc7410f2d32163248c84a4f7458493d468580fe1a128fec06523f93cb63088f2c952f1e4454b4f298f063ca2826c2e320993afe17a8ebe9d6344a47584d69804e35a210ec79d043940a63c99028aa270044b1f54a7856a5a2a0f9c69903e51c1e3c487069eaf1e3c7ab547780ca51daa2cc53d2a2550ae323942aa87f192ca1f5309804e4c22a18c7a520b931562bf8c54a3af005c8eb51df8c12477a9bdc7a122b9301e2ba8c069b57009c6d54d1d804e347224bc79f092d39061ca8e409e33083c78c4825804e20929adc73d2c294cd63319694a603554c55e52e9a86236d25d2c7cd17494a5e0cf9458a4830b949805209851e49028cec7851a7131663248c589b9315c46e450e78f424822363c7a10d8d13a601384e89fb3009c8734fb5841e3f623d7c0270f5d2b9e0138ae694d7009c5354f09872a3c226a8c5d30a7d296e17a8a5a929f13fc9ad4167831a059a47dc7f925d10156147805488932a8c41d8a7d0892208a43cc08b011a110a427c7931f691cce5d881ff084a49a2255c5f7034e18b2224c72503ef07dc3364409907621e4411847d08922c0c255421d88121ccc4034183884e30c20aec21d11f605740c1884f23923ba4b3b85670f763544b5585b70fda1fa499a919d1392271c4e7887308ca0b9c4a7519d843a23ec0ae884f03063ba48e496771aa25aac3f687e9266a16dc9b0919d0b26159c92496ab0b6e59dc3dd85672a9227dc515955908ca1df44a7c94f0a5d49264ee8965293a42626a8d1c905c259fcb288d50a33b08740ae884f2392060cb3b87bb0ace3ba447d8a0f146627fc232919d1b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x10a117c9f1004b35c401592dd03024a84581856909ce26241b186ab004a11940eb8a971b6632ac1de9272804b262451d85f5223e15a44a28905117e0092022c1a70c61009635582c503ae0d8c28c8ce5004a08bc2a480b9017a011441a8837216a0b5c223934e89cf28ec2fa8569120a22fc96e92a1042e27dc28886a908ca146438185330942139c05c8043106a42d441181d115ed2c0e6b8802b25421ea42048b03233217d44758693161e324448e83631e9d324671981eb200203742b485190bea36ec23e847f05b202dc648804712f225641748383068d32461b182c503ae1464349856905b23394012968b045e02f46484b039ae200ac95087a9160610228ccd15513fd2c0e2b486930c6e1464587962b160645544ff900116fe38cc06e847d03d62b2c4d8906585d2317a6b8c02b25ba281c5028a0f0d261c84b0f40b785a6101c1a792ae805706043d48409103633b4afc939303021ea4204881b19da57e4015899d1346431c6ad8998805306bc07285690a321e8c32b800b0ade00a48c1845f016e58b2015c1810f52102440d8ced2bf21bac0158d7113bd3b4664b8fcc9ae327944f387191ab6276a015c02b2dfe2852015d3bb254200aa68ac6410ea61c644c542d9806a00c4832402ba5ce00acb738a34805715a428c80bf1682206c3d18cd31a2a1a4c76884650cb200ac2db852b0fea0ef449889f912fe57d40238aa105b2258c0f582ff07160d3c48d89b08057147cb15802a99db57b43f84181a5421ea420481811346266c4d089a9031226ac67690fd2ad258140c24ced8b9246620c0d2a10f5210241ca8ced030235c2676cced1ae328e45068a310d2635c2b1fd56921fa581e8309605884642ba676c7a9081233b44f1931126b63b2c69e535baad2349669290af2c4e43f69ad82f102a243f2857c14f11be5732692c4212686108c00896a699db4a848578ced13ca53cc69255cd80fe183cae5963c9e8710842118b0c99db1bf431b8ced1a2a3d0c4ef88ed125a15a42e495ff18c1572e25e8354a15f1ea420489dd140a2a1c3e48a092ad242ba9adc73d04ce4d6c32595b7897a1ba2857ca07150e1f2450487710d261bf431b8d1508b242baab4c60d221212ec39d8a8d0b6a1eb48239499875e1b92857ca01140e1e8c3d4840921d642bc40c958f0e2e1cf43358de308e6053c48588df11cd43ae2109606830343aca4c85c9030236dc4f141818b9206046db89e483030604ae550eb941e27b451985c91a4b0f5469244198f5a411a0c0c5690b921f1c20c818116a143a61788e8920a244fc058473185d20d14874834a88331f1c88a873111da24b45a88d19054243ac20c5559868a0d2c1c08212aa93200c3ff83f90e2e1c42a80c9df1b6e286a783d2e1141e291c7838c26a93701fc0a785af0b6a134474a87ad0bce0ee40bb91a92936130400b826ca93712f41348078a73f28044ee8a0d136610ec5075255ab96284a865d49b13814246ae68a0e94ef18dc53b50898f9a1f4c52350358312278a743c6eb190538161268249054a08525a6cb4b12e123be2d28aad0fd252aa204c4092c7d21a6b288a3c881305742f4840911de1da45a68a0713a22794b8189a30ec23a1ca788868969b38145a64f6190364492702c8ef0c6e1da40ae84091c0a17a49cf4e05aca63814743c81b23924b9a702c637140a28c44f187610ede0f148484def8c6e5402477c15d0bd2102447789d113ca5be450389a313ca27440ae85e90c1a183c5de8def084a45f4159881510365b2451c4def942a14642b489a313762ad4846896d1472206c8e48885146a28ac34886ed1bdd23be4778b4d93963a1c0ae48ef82ba17a4204908911de4b747028b4d2b6e28725a6c8ef02ba3bb470792dd169a2cfc06e851925ba17a42b4854c9c0b102484488ef25ba55a434e954913fd2d362f4955891df05742f4860d0c1e23bc40d8e05169a206c4ce927d1ec210949334b4d8bd21834307881b1c0a40d45a68f61a3920b841be923d0ae640243bf94ff0fea325c0ba80d6969b206c8e28f61169a1094b4350358a3217a42b490ca9c0b38144ce91c9142e5bf45094e058a324b0c81a91c924aa48f4b0289af13ce278c16d87d71c095abe4b58ab5137158162b485192c0a26f44dc89792ca31a4c3769440ac0b2ad44818958a4ab0e1c3e0869124aa1e3cb7d52558ad223acb028931115627e416d87d719e65abc23f8fe115962a8281ac8eb133123be0ae860f0c1a17a481a88ef143626a483087a30a3215a4b2848ef82ba17a481a878b24aa0574307860d0bd21e8cb8288eead931e2cb648b3d0dfa4c42b82c5190ad242345869651884a2f8459f48ef8f1623ba81ad651206a286a8e9d1d312e55946961878b24aa1e2c3e685190ef60b6cb02555999f226aa844c15d0bd210244ee8a0113361e8cb709089141a206c8e493bd94122814a4e96f6a11328144ee83c50f121bf4aac490f86fe243a204c40914162864b288a370bd223ac4fd48638d3a2a0a204d6510bd210243b493bd142a274484489e510c65c0e2098a3a90c71834307881b177a218c515560b8dd61d6a431c8bf13ca24143b482930eee0bd431e8dd30e7a42cc40a89bb07f20d3cb05931f0906085c43181fd221d42269de9088ac4353d4b10570194624c445fb53bd8c6e17a49de8a130c6e5bee47589f4a77b) (ReplayFast.packedGroup 6 0x46cc8f284bb281a092a5fdc2e919de0e04771864d16061d140a88101083a2cec587c957068d2c0e01c803b068d2bbe10b810f15de28c451c89a91196254448886370d265a8c4fe88d388ca15ec2888efd0dfe1c0457b84a103a2010c4698c1e95df164c85488ad0efe3b8c3268ea301ea05442b08b3b092122b617782f11d461ec625e87b115221fa482b47b18d8256e469b47078b26404c07d8cef0c0e2fd42b0452b8f62515a1ecc3f9276d0b6674d892281cf32ec4fb4029a5ba1ffa012c7a90812009401480e714260b6450b8aef2c510b6687e903f2ad245acae6927c81cf00a450082d9297a039c50d878b2dad0b660148a1501ce285c50e89df14021ea4204802514262f2c3c782d92db626d216cc6ed07ca18fc171837d19820c5a073c029143a285401287a9081249540738d6d0c961bea073c64d1b6500a645687a9081200940738aef267e2c3c0148a0713ba28145048b03130100a658788ad0f52102401280e715de2fec63e92cb0a564cfc97382e30ad20f641c482d900510f66295911b23460f641de8fdb062d0f66965852b0fce468a16cd1a31682446c5f385190d260b644f3896f1292262c4de83d707b22ad471785f30bee1c9453e87071545468e4f58a3f131e2c0e38c8e2e8a5726e44c393df145900a69658029146a28e4a798be680534b2c99f917316064b9c34995390a5600a28b9ca2b13c6261c516869f28812c0e965821b160614642b485312237588c2e4871913d638bc4c74bfb8f52102401280e705c60df448d92d3004a1ea420480e7083e2cfc06e837d12362c3c4568aef05c6343410980b3056649342f48bfb0f462c0a5fdc5691fc1086e10d8a30961f2c3c5fd5097883e2ec25fdc8ad27752c3e28c8025070e22b43d4840901ce2bbc96592e705c62c3c5da94f5063202cc29894f129c21a4cae04b0f8f52102401288ad01ce2bbc965933f077a2fec5878c7da8da28e2014c0290e321f9c51f4c27957a4e9c45c40298fce15a43498b4100512c3e4798b0f234627e2014c9eb12a227044b9835900512fee99f8bfb14612ed6515911b14612bbe17183e510361fcc3fa8e23155a40241418a9b29dd039e45692dd01ce42449708aef26fe28ca577c33b15dd039e07388ad0f52102401282e307ca49045da92db18fa2e3c61386eb147627b44c893351c5d31f600985d9155a077ca774c2781ce00943d4840907ca22b400992dd05c62e3c71194ef037639241fc943c976b039c01287a908120f941be8ed481cf22b401287a90812039c965933f103a42449708bb518fa309c8ae4c7d85c60df48a28d0d247a31f4454892319230c541dc4bb5a12215a440e92e71769039e45687a90812009417183e51922325c0739173029253bc4918e4907f2425aa1ec5f524e5425e9ad856925da5b7484b948b16a14d6e4ee8a05141e2824652898081cf22b4648864f0f52102401283e525ba0b8c97e81e1155a4e9c2f48eed1d365b0c724833b01cd4b6e96d8a32a4e70cec403517385c60ccc1dc806500c2248c8b94d1182a236e468885b483a71ffc3e381d2a3331074645c0fd167d074e4f581d3138122b63d48409004a0b8c64590fd1dc640fcb1f935b2ad245acae6800d2a26378c4568bbca2d743f40079343215d40fe40d91c899171ea4204802505c6324431a864b0c9a1bec965881d2a5642440a88569176a59fc91e915d19261724645903f1b72343c7768e89086140fe0a882e307c60c4425a80b11e2a16d2645cc8b0121324e49181e305162a6a5dad091070e1f0c2cc8bb5212e324c81f8a2a8df70b8c1f286fb2bde3a1401d807b00f200e48b55091a122281a5dacbb514614576a948a469b6709a400982e307ca392492083b902922a44a7794452b31344625a83e295b31c548238ad8914312f468888a1296650f48a346fb955a2e3c38586fa9ae3183cb1e4c918f5210246b6802497f717243f34b0f93fa41ac51f4b03843628e254bc891132120ae87e9109215e49f23d8c5a9076d1c0e34e884c8d5f43f488490af177918164a9801122c2448c89c87b089cf1abc3744497a1fa44248578b0c888f414413641218f26291c0908974857b0f547d1422f88060af422041f38a2207ca10ec2e9068507ce81e875883a7291c97c915c8303183c211881681bf173c2e6903c816f0f54221402b99de26ca012c7a9081200ac96e8025134626744cd89a1135614642b490170bea36ec23e847f0ad21464349889b1242400471980dd03d62b2c4c982e920ca0d1c4bb8e9f03e607bc30280de804b00ac96e92a10f5210246b88025146628ac45d89011282284c4f192f52d3e02dc4c3869f0ad214642a481ef08fe15a424b821d0ffe3a0453e87730a3e074c7e840b7942615a428c8941117628ac800854901ba11fc23e80b713720ba41c0834501cf0fe440340259ae200ac96e92a1004a27944ef89ed114e23b44968c25030225f434985690bea14646dd847d08fe59ac672968b017e40040f981ef00a629f4073882a830300944ef89e51ae215a401589ed0bea14646dd847d08fe1ea4204892d114e400471980dd159607ac83289ae804b35c4015818125420094459893911f2285450e86370d261c841178efd0dd61bfc3808bfb05af15ec23285110d2618dc57b8d410942074423b8c1f0b6e172c7e887f7107620dc1de8823016a)) (q (ReplayFast.packedGroup 6 0x19a46a042d78c6e27fc232934f03b2255448a88cf1dfa1bac37f82d691a7234c7cc89c891a752bc69d8721114623a449489c7132a273c31b88d2a32b465457d51a3938e41c44bd519592ae2cfa662c95324d12c8e0158b2326ee05742f48cc5262d453622a85b2998b0cecb6a879d1fdd2c8e015815d0bd20094591967f0d7e33141c180f0998b33144ec8a0f13560b54b5a4cc5a5424d2400089c51737271cb0a895e96470094015815d0c16181c1c08b230aae56b41a383490efa0bac176842f055a0ad4adb807a96470e04012802b02ba181c2f492d7040633145cd8ee905c22c8c771810116052e6e95096b1229a468c5cd8a07232a27228d1c9c513ca46563e98b88973746543ce8b9b170d4656a67896d134640144e84b9b8fa6228c474892913a2271c4ca895f0e4215ec1b280bd1735331607d890f0ac20ab415a8c1317ea1ba262dd6dd13121adc4fb433784da0eda0e4c5b5232a16ba015c02b03924b2c19b45e3a34628ca289d09f13550cde9c08bb527ae0cecb6541c9805656f419b931706765b540e48c7d0a264b6c5e78e05111a4ab486e897e8a270cecb6a879d18b6144a0e4c02b004a56f419b93170bc607245e7833b2daa3314b0c833b20b64ab64fc90711315416e37690dd1f4338bc4bf4cc5979e278c4c3907113e91566b318f9b0c61144e01285932b7a5aac2eb85d9155a144c90e80d708e61562289d2e70676331428996ca998b28ac4fa869d1f4115662c9804927a61594082807f03360edc9c89477054609f410a905a839333bc1c091430ab207245efc6070c16155c4a990648ab315645fa845320ca07fc03e41c98702450c67782e90b2601242b2810322c214d42568455243a01f40ff81c924d20ee43db85a91c3d14d62d685050bae145a19bc02b004a2f7c19b85350bd2182c082856108e64d849738ad9147628cc99a85128a6b157c29a8bef020a16d42d7808123290cde5ef802b004a4ac419b8cc5147627b49568a32a73328d44d2937f99a6262a982d09f1311331619d85e90d7e38143e2837d26923314978424f8dd61fac12752f193f258544b7433799de15742298ea30392157c17486bf1d361efc3e287ed066e0eca958c02505d22f7c01583810f8a1a448a192d70aba11cc9588a07141e308450452b1a5624c5a96bc6070c164e628a1c2e90836450a958c33b0aba3a6caec84730b6e3e8465b8c212d9532de4d289f9196e25ba7d0d67b14552f7e015802517be36cc7d052ad9322290499a924ea5530d3c1ab8976a34759a44d5511b932654fc4de4fa1a6c21afc98b87c506760d341c48e0518fa316c203855f01ba302cb1a832c98fb3e844de4bdf8056009498b870726c242a42f18bdf18fa114c62d855ca0271fdc270921c98fb1df498b93610c9e072462d8c7c9f4326e44dd90dd13613816b0c89e298170d3c6054dad93721bb44de4c7d8aba157c74d849101f21fb4041843107652f7e012838b01e21c1c854877f17be316e2f48ad897bf0bbc751855d0abe3a6c228848701f245842eb8aad260a1fa42da82c9075a54f256cd273209249cc66394649143101c6d6487f92fa3e844f347b197be1fdc258921c8a6b15742af845102432fbc2da402b804a00ac1718ee90efe3b8c37d952b2b2605446888b3b0c16381400690ff04ce2a6c1f183e1096a2b64372402b804a04845038a052122283c3908c5b18fa260443f888d0055048601287b10fb6048429a864b0c9a54acac981511676381497888a11b723a5455e4e05883610749564d1b851607a229ac7b10fb6009429a85931a3522862f4911a8a6b04843d887db004a228480985351c0945ae14681e89d37157460985ac914304843d887db114214d6375853525e104863d887db103a009474d877d0c9619345fd952b02a22cec5fa81210b2645ac3058557001a02c413392b101b545ae01296ab1d2a36e2090cbfb0fb642a42ae85e9223626ac09089eca2374d843ed95229d371ec43ed80251d36346e68d893322354576b468a32a2730aa4125511baa9654aa68dc7db097a228437584191b6a16cc96b814904ce1ba415a903f07660b4429a8d1aa07f0a3c1fb5013aa56564c0a88b3b092215742b0860b22c2099c9998a9b1fb70a3c56c4e9b8f621f6c40e90ab004938161348c2f0dc612ec609874b056a555c2ae4aef89ba11c23d8d2a1004a2bbc3d88a3113d628e44d488cb12a224448ae898f2d460d8c6d98973017a15fc5cd89fc9b670ba480980fb07063e94303945322891ec63d8887f99861df443f815119822cec1dc95911b7121fe326864b0efa3a8c01d887b11aa21fc43e807d007201ec03c88b50f760d1ca3c47b198b6330c3bf82d12d6a1ec417882ef227221ec43f887d116a223262dccc30b2622b43bf8ee30c9a3a8c07a81511982157c59d959115352bbe9508025042e2bbc63e8a3113d628e44d488cb12a224444b996a3017a0d942bf80471737119477e852f0b962e6c62d4c7d98fa330eafc8cec99831fb490e84b522a531f60128c7d0c9a192c024846d19821eec75181511676025c5fa8cc30ac2157454d819d04ce4582660c64d0c961df45fd8cc102a22cec04b8cc3153636e41da82a304fa182c954824499871fb490e87eb19853306751803b00f61edc9344c7d97f61dfc17788ad0f6e1eec0248e050546079c030870d28ae) (q (ReplayFast.packedGroup 6 0xadc14487f30f6e04b4a5793d72bba58d4a6f8a0eabbb5ae4af796c0aa9f2ab429584570b522b44a27c74921b1511e569852b004a2ab43bf9543248e513c67785d7243a522caf691d706aa11cc12c94470d121c5c15482910dd6553aa23c25929ea16dc15282910dd6553ca238a0f2bb31c6c5045447ab821c6ca2355c193f23504516554faa9e25f44cb89e3213e279aaa7ce2b2d7657d4aee962f2bb1082e344820b0382553c9054ad3ac32491c0258abd004a33bc3bf8e1f0b5e570416882e315a61edc0a492a70f7203643fb81310dd64f5e9eb94af2c6a1c6c50754af93ce3b3ca5756358e365ad29ebd40927ae3b3ca5796b50f9e5aec5df95f48a57175c90e8aad0bb22a44130852aac5b2674b14c87512cd587e4ee89df13da26bc8718960ab831dfc2d685af2b82550ab0cc77f2afe2b4cafcc70d0fed571e1c08e98a48f009492386452ad234fc2eb8abcaad31924323870911aa21f4ab7888aa48f009435d95c70bb233bc3bf82d105de0bc417195691a6e491caf6caad08a216a43438ad10e91491e01286bb06aa081434487171c0a57bc9508e2b2bea57649238a012bba283a923d5ed0c724734b1789f10f9e491aafac9b11dfa26e2af7ce2b1b5a576437695ed942e577452055d9942657745194d37952234daae3c6bb157a56c42d685af2b8311440a795b98d163cc434355b18d76123c5729568ab5b005c6da93daab3313f427c8686ab231a24280868aaad3123c01d868aaaaf108c2108f432c4e4184418953f8dfa38baa9ed6d32de924ee211842107f206147a18605177a24ec4185539946626440048974a0cb450c8b09064a2870e048a1552b93da28cc5438a46a6071a4c981552985a63522a91d5bb077153866d98972976b2ed4a7054f3948e28c44f5898f194a28fa5fdcbfb22e153c6a1e8a9b05de01eaa70c18913c9428651c8a31214226a2a5ecc83131139464d18e5114692e361788b8ca95f4df4516548b85c6343c1d9814902a2248ca775449941e511e9868a32a7330a340f3423b80fe020c1578f3107760ecc123814904754e5e50e90cb9386432c4d552fb957a098c12c93a700f54b5e93e92bf177a41ac45c52558ee61f3c5048cb313494196174838120ca255c1a250cb9a5625d2851d06b1379412692a8a14a06b0b4c8514db392da06244b54bfba092101c81a4bc3a06a27925dac33b09352d9e4e190cb13752bd6570814f2b1e237c03c4ae180fe0204ae545738f4a2f0a0aed33f22e50096012802b0c120574a5785730e0e2b84ab495bd25ae2bd417193910efe04146d98b1325f6514c28085b5037e2e541d195bb06392bd6012802b0c1205742b994af0e0e2b84b5587ad01060b2cab495bd25ae2bd462d8c7d176a4cfc2db8bfb0b2604145b38b12a5af0094015860902ba52bc5709569176a15cc63e95bd267e1c1cb5585b70d224b5ca23888d29162fec609848707123b542da83a329cd4b5e2c987b7020a58242808b1297f7511c5b3c47317f62d9c4f289a314723dfea248a3497f727745048a0d2892266a5b3c8f323de27e257ac0830c12234c4468049020a2c4c97d92990a0216d4a298813172a0eb43dd877f038a092a570c025005618240ae94af0e0e15ccb5592ef084243f45ca92e718fa2ed438b82af2daa37143d286930bce13445b392d68e0f02045618423215e592a2b9c025005618240ae94af05d2493467787070e2e2bd42b9931117be2fecab4933f176a4e5cb0c8ae127312fee304841f102e49347988bf512361eeca234bdf8102526a57ac025005618240ae87070092493438b94af083e563c40b92cb07022f7c5fd8bb12286040c8b0933f2daa368c7bf87ad0f6e0b2c12681cd176a1a4c57a54af8c12206c54a8cc3102e060420f907f15be13f496b548b8c12511c446855f090e580a8d8c9a3236226aaa3cc9c305a65ad2484c8c312122524552546d917624044a08aa4a8a700f401c856491a30d4c46846f5877a1bd2587c0fb07062c3c7d25445ac2e3d42a20c79d29b547d6171877f00e200f40a88d110c1647d400680b1062250f6ae383b8a81b07d45824db388aa114c96b4c91975625e243fc9e510fe26ba2b9c2e31b660df42b994ff124656ec64853d7935e25844be89e3132e3c161698f04a62328344b989a91462263c00489fc9ccf278c69989e68deb4b2c3f18e672c461bd498852d7a7a616d275dca3913d62704b6d8a3e80e30bbc0384bdf97be0e0417490650aca4bec1a281ff0b6a10744ab81511d752f7e1c0914317be4b5a9ddca2b2b6228e25efc38122862f7a291c5232092200a7cfcb2313de15fc4b14b238af616244b2488d8aba157c60981208a47331c60842d792f6273c44689ac80570b5c591802b0a463e7a9c8c38901e1148e5919361005605742f48522a56327647c1900691a70e2c07842d785ae234c16b802b02ba17a459193612a45234e51d8a472d1228ca334c9dd12ca0d644d942d780560b5c0ae8b2326c217a42918a0f13da25d44ff81af0afe2e8a09fc401027d0b5e015815d1e262c8c9b085e9004a164c1c580f121520b5c56c931685af1a44087821726c20b5c2918a0f13fe14442bd8cbb0c6216dc0d1866915221fac066960c8cd30284a1045238a4634ec4e24523a95e34ec29142d7a6c24a844698f831476283c4f689c313fe26ac51982d7221e) (ReplayFast.packedGroup 6 0x16dc30585e91c564e7ca4584731f22442a874c19d033e43a2a45c4bd12164fa47a451ab8fc61bf49b144f3a7ae093c012908b09e601fc776944725722e3494544f3a5c200946b693d7049e17a49e6860b0d0a46ac2794447888e0eea152c2a9054a1a22a27ca33196227faa23c2ab055e1a229ebc24f004a020caa384ff0a061a1c35d877f19de01ca9d3c9a1142626e4695896a9e074b2c99f92e10fc253ca684cd091e054e1638d89f8a6e73fe45195345a13e25fa923ce13097a3a828aec6fd1dbd31060a88c41157924ce4998a0c9e0f3a542d74e9380c63a4a499c569143513ce9ea8f06849f009427980831266191c324864500fa054455e85b509a2093c65bc7ad0bce09b40bc8a9a849f13cc49980250c92191c03e81510b6a13e427e84a3157a13442db86450efa18d40418081049e2ab490e8a9b1d0609fc6768431250e46a435d86770f7253d48e8834701e6457465b8eff8f3e5aea65bd4f522d64d6c65b90151ff202f44b0896f194a256265bd3a7196e1bb477f51a98d1a0d0419a820701620c5c3e280b30ace45ae950935b0a621464b5d4ad389762b4a87dc2ef159e009269fc6390e363bfa694d33f25c24f549c087df26a12b4e39b8ae8926724cc5694c9d89fa13e462c4bdf84ba0ee2569c24f09e6552c3bf94c300f913ce0128bdf0c8a13cc5698151188358dc69f4bdf993a009487d86bb17be45ac1778017004a35b4694934503d201943d68c40a2d7009487d86bb17be327417780251ada34a4007934522d6226287dc24f17be0bbc64e8025257234a66b6949a97bf093c9c280251ada093c5ef8d2922fe32742da85af09a21eb474a84c121f611446a6944e9a53009464e824f2352053c0a883af1a5236d420c8a9ca353009464e824f0b6a16bc26884bd0832179c9998177235201e4694d4531a512f7e64e824f004a4ae4923908b029e00946b68bdf0b6a1144aa15247829e491a95cd5b912ae2b7c3445247804a35b42d785b51d2a134425e85e7150205dc178943d235132760129247049e00949688c9ca2ff0ad43a44eff8f9e1b2269bc6390d913276aa58c9d0efe33bc1d685af0b6a176469b933908a2513c15a8d4d85621a3a69bc3ab1a6e479403c90fe993b2a043bf891f075a17642da8d3708a2422a10dc21b14252b9608481b503412a0601d803d0d15247e2d685af029e56e4228803c8deb3a541db453589122a02279d569004909669b98a30849f009412784f304b2563c20c9147093614d45c986f48a6b009412782592b1e126c8a384f3083214d437ac9330f5a4ce4945845709a2179c6e2933704d914d6ac78af5113211c6008800f28a50966012824f09e6175c90e8259091a15946a6849b08e109662eb82590c8a34fc24d4259955a175c2958cef0efe34fc177954304b24a2c77f954f211513ce55e85af04b2126e323864928a509663bf8cef05de4a2c9e9424f804a0964127877d0c8e192403e81512b1e2af48288aac849f0964012824f0b6e126c23892cb288d11c6012849b010602042eb84710efe0bbc17895432c9a12246c0853489372e4c2958418849f09640128abd123e178c03e846d049e1c3c24d86f509e613e427083e322fd1bd69c0935125c2009457286f52915126e0128259123e4e049a8870f25c2178c2368abd00fa550c24d84f309f213842d8814900ce097437a83b289374e049a8933f25c2009464e8e2b09364ae480a4f03995627e224dcf03093638122f1c083010236042d6424f804a096448f8abd2a8601f4236824f09e613e480985b10bc60f948bfd2412915178e0408e2303661bac73085e30d7619f4025917f0fea1edc3dc8135043a52bc9eb8e2b199e4b941698f0313854b964cc901523993c0e4da85f51e05333e4d082d31371178eac882011cba08345e783bd0fd61f041a685e3141e27fc4d58a41132228cc2328cce8bc738ac71186eb29be40547fd92550bc64b9476f898a8bc74bd4aaf424f957a096403e802515ca093c1f2948a849f09640408abd004a247caa1807d193a04342f18ae5009611b4aee87170cf613f427b85b12026052473086eb036645fc3fa87b7025a52bc9eb87730eee093a8bfc3e7075245faaeec25901022af4012891f2a8601f464e810d1c56178c572804b0d1e39741de921d07d212b40d980d90a0a13643f887b7025a52bcb0f8ecf25ca54e650789ff2a7226aa972c71b29bd32761068c591c4a0d0c27e92e48bc7009455e825900fa2b94025846d123e0204ac895990d0e315c72e85b10e2e13dc715810d077a0f941f490131cc206cc3f58c9d069a178ca6fce05274e446c203925510014e9e97a8afe923f2af439b8db50e2201f212cc02504b2563cab48259123e10642db92cb274e511e99f96a527014e9eac7802515ea22640088d28a1171a2c34382b30e91247e48f848f08a216b248fc259288e4cfc40e802529be4e9c677877f0b5e018416882e32116053c9538e610022577402591d727ae247c64e55dd8d76081434554df804a550c3bf5447ab1e009457a8db51a51303e607945e9a53123ca2f87391bc62c748308d292c4d09660128259248f191456985d71a7e55a2569c025157a55a212ccad30a560094556877f2a860bbc16885d90bae34fc923921d2916036467785b7009611c4a23954f0cfa19e422883550b6a01fc12c92a70366)))) (q (q (ReplayFast.packedGroup 6 0x205c3048b8d261b121464b877f1aca02a4057925f0b6e5252972c78d29d1497ea6085449907320c4bf4ba1a9f24bac62d95110dde2e844c48c8313c92e869618c5b174149663068b6ea1271bbc60647e18fc21bbc7958a171e0f417c4c54eff8e1e028259cc60d16713a462ba869f212539969c9933f1d2239944c44e919d22334c9904e91946a427c4d1450b8e72142a741c7372c8d398624795b89c63081c1c0900d1c6133b64e2897b13a645dc4eb4cb7938e1adc4bd4c93ab321144adc479b95de028225bd25f1a190cde2da85ad02da12da10dc025049e086c307842303023bcc40d92d1029e108c307807f088e0b8c2d78f070f5a0cda10dc24f004a086c19082e9083e33b4649801502a232dc5c683b50c1a3a44302881b24b643f41be879a99db107c3248e25041a496448d86890f722052649c24f0436107c1748321004a324c77f860d0c0a496c3dc92249927086c190824f004a33b430686050e8201ec10786f58c8e1a2210dc24f004a3a0c2f486090c1a1bd435d916b1cc200541788151001a324ca1e842121fa48941de881b0f721e6c18d80b30186446c10d91f10442495697889e6a3e327ac4fe961512e545ae00b800f091e1d046244e61849e3a0c304810d004a1bd435d804b0d2218342f48e61084243f403d92250c8e206c3db87b91ada4c6c98894af1a12446e4ee89ef21f758544b24d09a67e4b2c73a9363196234244bf81d71331398600889531bc6589c95f803d178e32c445c46f5849e3a0c3068609004a082c37a8015001a1d042108dbd971a0aac694c48f0d19082e32482ef001e4d0c3a0820a8deb093c741860d004a1bd440d8a810842489237ac24f1d061824086860d004a2a043a0842100f63b6440a864708a21a24a238d6d040a012c37a8dbd1a511bd637a85b29b7b05247308d4d20e636f2540c0112416589c95f8a810e2e47343844e83804a32dc74192d11dfd3c0eae781b29dff009465b824f1d2a3bfc32386730e12239c03e8a9520c24e246344eff996e00941278e951dfe004455d9627257e1c5c39a92889dff093c012873f00fa14d454a9146996f00941278e950026054455e800d0b6a1cfc25d84ad152a32da74ac42123753a0e87d8cec9ca71f9c35cc98f0d7227f26dec7bb025535360a48e61036604b2694c5991b7933b6127802509e6191c384803d007601ec03e96270d1a1c5c8e6888a89e72a0421592b923760042215c73f09121a1a127c025049e13cc32386490c8a10ac0a7819f26a91e6e7498e9529c510ae01284f3049e394c33b956908561e6c30391f1237d1e6e01284f31ca655a435d867708564744322824f1dda53d49ee85b726b61e6c7bc8eff26191e6e279877d004a1914ab48649049e3bb42db86bb0cee47442f48d29155a0f9c54d8e8319da1ee41a380f32a724d6ca7a8aff22d61cac05e92e513491cae4b1956f12dd10ae0128e5309e655a40a886bb0c8a19243be8635049e49540418eed287a0ef4395842b07ca4e049a887a10f3626ca450c85f137110ae6a6842b13da46344d5472b877a009427995690cea1aec322824f0bd23c0c1f2921d07ce4e7c395915307f22b549ad87b70ac203d49e6935b15fe201c80a911b1fe91cae01284f32ad205443be90510cea1aec3228647049e17a49cf915309821cac7498ced0f6e158407a88a1141e4f36a3c89aa91432bfc45090151fea576488dd2f12c6a0b4c88d48a19c0a446c45092f0a73f2ab474a52558862111a8d4cad522a5394e01284f30c8a1924323877d049e17a48d484730cfe13fc01e920b0c3a05442ad8555287a02c43e283bd01660c440ba834d01b62c3c1c58e5308571db46a68a0f085626aa729d2a124aa40549b982ff2a82394a92ad255148227fc8e68a32a4ab4954ab351a9804a13cc32286490c8e1df4127939f0106181c281807d0d1a05449ee84470b6e10c4103833519261f0440e87ed23514e7e9cf895722fe1a329cfd39f24161a3403d82ab17194e7e95282af171a01ea9aac07f00f20bc422350e9943a3f6e6bb89fe969f27ac20389c08f6313fc281868689e70094968802509e6552c9eb824f0bd233bc3d8807f0c16053c0cf80791c562d3c3a490e921b211cc22894f51e9216dc7ed9448969f14ac5a750e989e633bc12793d70f62182c71580250bd2422c23994f51fb628747ff85489fb7559c3e78e53ab822822456ca330d5227fa3d8c0250efe552c127910b0f62330c30e87b711591ec6012824f2a964ce49e6861d251650ac99b87b115a20edc5568e5324391ec6aa585a70b561ec457784569ca712c42d944f3804a4b442794d4d8f4254d2279c0251ada4f5c12784f30d221aec6a68fdb273e053c8748079097a3d2420c86e1014219e44854d4d804a13cc35d8d6d27aa093c2f492e1267e1c3c9c080a126a23534305868526a9353601293d7049e18749e68d4d0aaa122ca284d4d804a4f5c12793371a9a2e3403d84570b56394c1db4fdb91321ce413386e90b5612f47ed94f0a73f2c3455d906110621c5ca898c82a6ab4b849ea8e2b29e64d549b1939f135626944cb8ca512ed4e7ea7992e1267e2a14ab389ec9a9b45fc6a6510b8c3a4a2cadc44f3a7ae093c01284f322161874adc92b92b264a2a885c4f3004a35b4127814f033e43a454084bd1e923a541da82e9103a1efc2b384bd1e92) (ReplayFast.packedGroup 6 0xd348b189cb135a2ae44af5023853a0e1c5d0807f032e49a4a76969304292e86753842912ae408a32fc01910361824306860f101e202c32f859514d241145d08997138a2fdc2db853f23a72aa4a9650458b2a28e4830940507161f1451889fd0a225bdc51f8cfb2a5a1754903907304b608e48a5425b84b60b2415b4c29aa0e1f3461483fb263e2a1cb4c4c29937626e47908978974330a453485950bd233ec9ce904513962e844e350458b2a33ec8b186eb2a261bf4822947d1e7e192c43e920727b139b60628542985330a4a7c4a698b2a452406883892baa29a2614d33f0e1e29a49ce916294d316541c48a6901421f125d0cd770b6e54b232fc0190c12206c2f48ba10cbe474c4eb465f8cbe24ee8c286fd12d6459c4dc465f8cbe272c4e889ad138e32f44af465f8cbe540c4b5465fa2ce197a426c7891425197e0d789b1136a14442bc8630812f025cb4c86370f121bf432f432f93ae27041fd924a812f26244e882191375006604b832f0032121442690b307021f0414e860d0c1e41844a991611bf2589c57d878927290066197914d012e060466190fd0032205c40a91090d5e17a4304871722264afc93e83cf8d3a0f3a00cc09700e243f40c0832f229a0fe449d8813247e1cec7d08605001a444c00892ef030a34ac00c493b8bd218243068605177a444c93e8cbd257d2136197914d012e1214426893b102e204c1fc87170e7a10a40cb85af249616dc61489e513b6278c3498e6c98534e7461486fd1bfd24ee242832f229a025c306860f1276205439e8df920c2448c5869167222524ee197914d07f21214426893b2497275c9e189ea927717a4990893b174327944b089df13b632f44d7493b812e2044307842926420cbc7538957055a0a9c024893b109a492c5d086fd1cc92e860248485109a4e74990832f012e2e843e082450d2207340f3828d294618d432c8e6497430124242884d273a4c8419780970f7a091c0e681e7051a528c31a8ba11cca1a4c32c524b890a4e7467d86e50dd62e9429f85b720b2483e4eb89eb23a7474c4e050599bfe2e0e4e28087132d24ee326947d0efe312c5d2924b037a416429f484da64212141978097070e31943e18691053a18343078495241e205438b873d20c24afca898c0c865f025c426832121660cbc0c0841f22121812197c097109a59fc8598f89090a0cbc40b91090c1e37e48308b0d1062444c1e58fa2865f59fc85984271276204c14e873b0f820034197950d231124ee21383f90c1a37e4586967d0309213604b92d70302330c87e8b8327261a4449d88152212125c38b8831058a213495f493b9706025c96b8cc312764c34409493b8c121834961893a9707025c96b90fd1986060491e8b83102a442424b871720c220c469295131c5d2e0e87e8181261a2e0c409530d8e2e1cecaab4b8387f218347a1911310623b3c5c152d7a5ae4c329c9c7bf0f8216541c6530da61a165435f87bea61b0e3463b52d7a642025c96b930ca6431824b41530d902e2054884860f0e7a2c345de883129f637e296bcea7092a025c35f87bf241e204c974873d281610a48c596332866065c29c934ca41f3ba4307881108520ab490792d725cb2aa45d286e4a5af242cabd807aa41f481c2d28c4b0a721b943be828d2845431641882e30efe18d482f465fa2c6272c32f89ac9bff087cb624ba5955245443744097812e0204041860d102e204cb3a8adf0e2e13f496385ad0b6e481c5d2841f267e37fc7d090c4a29b165485450c5aada4bac69e93229f430e1cad44dffacea4eec99f956d19db316c9738dff15063e844fa4ba5812e1834b3a881309fa16d409b80810106205c56f92c70e2e0fe4b4d829d238a1f041c08c5b19da4bac5d29322812f025c3a388132c12183c008800d001e4b5a5c8c4291022065c2da81c9002a005c22a8b909ccb25ac4dc89cf1696284a5d0c96d142a27445a589ba8cbf25ec82f89c68b572a7c3f287892c8908ee8a880a0812f01fc04b8813102a5824210842512ae12149b4823b0b2a42a45db85ab210e5164a02853f0b6e4b9211dc2a7084a10841fc8ba10efe4c3424292eb1cca53e432f823a9743108421282a7261a121431a85e929f245345d095110e324ee4850c96d2c2a27da32fd5110e324ee44b68ecf04ad025e32f809697bb001c6a8465f8b2a1efc85486be8b571efc5bd8eff0a85025e04b877f00fe1c5c15a8f3105520abc990939f102e182477084950b560ba459f83490702316c676933f273a087c85045ab80921dfc9cf88170c124bac5ee8e6505c60bbc991807b0e1e4e4c32f80a1209e115c3de85ab048a48041db465fa73e4cfc973878d0092091c0e681e7240201841db80d50b4e151422c865e9ccb18249cf92eb00924cfc38793930f124f341c38c65048a02840f0830f27612f7611d82e31cc908ee62d92eb29f22e84a8886ef277218fca5e409780fe1c5c15a8f3105520abc990939f0e1e205c304877d218a2f740248097229a461c1d983bb0b5608ec63295c507c508ee15482b50476433c0508544a29b182497593930f12012499f877d00fe4f341c38245037e078403d920f240e45329e6c60929f2087c9754bdd812e2f729cfc5d32bfa1fd400390cf0a892f7662d877d0c6a17a45d092eb230e0ecc1dd870f1cca4e4c1f185ab09c211645ee9254a643)) (q (ReplayFast.packedGroup 6 0x6440d848104b603f41c087bb06fa07941f882cf0bd21834307880b19f654b42db92070ba2312c3be864b22b222042a1800d014a318c3758b831a7a16364ad961513310b3e00c881b012e0df49ce884b0702079462d87bb04b6120416784592816360c6da87170b6e1634b638f9d1cd2278a2c6d6531d662682167c2cf0032206c04b848107e2150c8278ea91f9a16d436c86d30dbe20641488425059903f608a825b012e212c00c881b090220ac3e280fd0c1a203c4058221092a59fc2c68aa90a6e360c2d9888111520bb48a2458d87e24e740f2890b11020bb48a28343014a15142db920717a21bac82c40fd8032025c40d81150902096c41587c510961634060967f2ac6019403085172d3a124ca25888105da3f348a291dd01fa1b64b2d9160910321ec43e8881110621cc471836f15f1030600c80971036120412d882b0f8a163442580c105c24bdc7718b028b1b502c29b8db48183025c00c881b0902096c41580490e66558c03280610a2e5a74249944b117e408c2c680c100f122fe2138425198920ae35f82210539096e00c881b012e12042ca83830f8a1afc14e860d0c1e203c4058cfb29ba54b4101825b240d1206190841f21fa01c488488be82bb0d8c4ac4115803255b404b881b267e1c3c08a859514d20e0c3e2882b2645045600c956d012e206c08a932302ba0e041108481249a107c17495bd2c965182240c019103655b408a9323267e4da454242218c1a183c40794dd04060d241a182ed1dc105761ea933f02ba3944110937e822b025c170837d0efe325c08a81c5007611542408203089e55443f096972ba616b23f0c60d0c1e0042240c213056642e48a28ee1103104561be82e115f612041a140978032206c04b8115124e1f84304923908e628e451f89c10f4a27f434e8cf28fc3006440d8097022a1f84493d0fd00e2251449d90608fc3006440d92eb022b025c08a860915da006440d8707124e163c4468e9b14d216dc3f04927a1fa01c449d91608fc34e7499f87e12336279a3f0c7e1146a268c3e48bea8fc334f49b6465f8896502a24bc78d1ce5045604b801910360454ab68071092e203c40689271e85045604b8019103604542ca865f21fa01c44a28b390fc20e2c8a58b571277183439d89278976575c2da864b2bcd1f8600c881b012e0454534865f00e22ae41ea92c318b624ec3f08a2b22ba26223f0c81b00e2251487e8fad124e1bf43f08cd312fd249e6928987221207d41fc910e8fc311ec37e892710621f845474ab9928a43f455c81850c96183439d95d696af00340088036967306cc0b79202928b0204ae649278c6e50c232fca69267e4c8c1ea865f124e28d232fca6926461c3c99f85950cbe0e2c3e2882b814214fc3f0c5b71a79197e99f8fad02ba334cb47897e822b4b0c04b80191036012432f811521fa01c410a87e11056268c4b68a1513761abca9e8c28905743f496189452da620ac4b189f113320394169832907f2442485792be90572514b6990fd1056256c4b586fd1a7a16dc54795cd222520ae87e8b391056284c4ce84230dfa34f493e85b7151d2ce696180e516721bf46928ccf1a92442259cc0e50b1206bc34e90fd16720b4c69e8b57065216dc1fc8a8f260242bc008802d10aa037a59cc589035e1a74470889b1242037a55cd0fd1ae2220c0c281511671251687e899313721bf469e85b7151e22feae686048fc30b8c7d083870efe481c93487b7047614fa08ac01910364cfc08a88bf120a25144b68a1513ee28ac0d785890ab31aa406fc51119ee18c43198c390bee037a08ac01910364cfc96187e1022a5b4c99183d50ab227e4493c7c921b5156634e8511124e25bc50b85890d3a0b4c8358c0d01ca156438b8fdf0651045600c87e10cbe4b0c04b8fa1240e0e1c40d933f00922ae44b189f113f227d40d783590aea039438c8693022a2a843aa80b303d60ae42a087b704952ae640d933f184e41ac55c896e984f383450b4ab98b121a747d0920720d6303438b85590bd2309ca768819074649023f0c9b1214626d232fd2c3012e006440d8ecf18b62ae43f0893b0cbe25b450a89a30d5e30a607295288cbf006462d881b0cbe30a44ac8983130e25fc4bb80e50dfa0b4c1948c0d07f2393a614c2c519da30a44cc8f2113e933b64ad8f2112d530a60fa8fd69277264c4dc89790dfa412a32fd0fd0c1a183c692860524fa4afc32f88308fc3006440d8ab9273a4c8c973933f22e639441ea893b19a61f243f0897e9573025c00c881b05c61dfc55c90fd00e23b8c6b88ced18522ef2676c60d1a2201f2614c60524fa431495f4ab98032316c40d933f1572262461d89f695734cfc31a893b0e3233b249dc9bd142e3c1c4fc465f8c6e417a04bc0970cbe0a742ca87c50716006440d8a69210e501461489e513c63c844be40978cbe5a0c04b45f38d263aca04bc0191036025c90742cfa9da481caf94097812e278c04b89e513b61a744e289af13be258449688ed114e1e2437e8cbd181a17dc2f98725108a0b3a04bc0190092197c40d893b012e2ae440c8717208a4e7410f89d122ae271a89cc015002e0bcc771504590320a741c3902300fe592c9348ee90429408e40c829d1bfe442427e85b519aa46226ffccc51e6244e255cc93b25860a74811939d1572065c2d785b71bfd2ae66f283f91742) (q (ReplayFast.packedGroup 6 0x4493e8b0d257e444c99f9061110e215401681af0ab11ae600c92d101fa025c35c8d510a7e150c99f85b7111629a41c580c50fce2fac94b8b9b11b52fae98794549737183494b8f43157334f444147e7a73a169c2db933f0c1e18342f480fd00321ee4407880b230e482c3be9447076e0ef43f38a1b1aee27f2445c53f0b4e481c2a1801911161aec1c387bf209e203cb18488b871a0c2c1f0943d15711ae6307860d003216543dd87bd04e3087c3a08ab8843f37b4905418385c6216c1f0827f077103f607e8019155209c42ca85370a763d240c185ad0c1a4e6c10f87c1090a3bfa10fc0490d7245ac2f4881b0f6e4cfcadc91f10efa34349ce821f22c62e6a0c1c0fd1552006413885370b2a4b449ed8a8d2736060a138c7c30f8a206c77f418380324b44554853722a62ae43a0842100f64c3c3db8ed881fb09c400c8097030601244458c2701fa1aec37c87c117d6206c03f9369267e49a463187170d021dfc90785ab0b6e15142d78ea9061e093415c8c9713c6276c3548754992f39943aa86a9136227c44b18b4b138d318e40c8197039216d4614c4511db12fa603f8819032e07242da80170c8e114486c40fd979e222c0c18271012e03f42d696330946205c40c881b0e2e4da499f8be9181a276a5f4ce651a5e26f450b89d3169625ba07ec271012e060c2db85d3267e03f49b485ab13d503f607e89c1131e2fa44eb40fda67e03f25f5c019012e309cb0885d50ba22faa613c73f2cb12fae61887412376204c15887b70d1a4ae45e8c647091d222e0c185e904e2222c6a88bd10a7d222e00c81830092183430786b922d617a4138888b2aa238047808ab900f62fac40d95fc97d700643238741184e1edc91282b10d1e11445f54c278c8e324c5f5c5b317a316dc5c1d33f26d216ac8f8488b80321834307916b0bd2025c445800d17d61214912933f07f2492c5e88b8297d7206c9ce933f17a2087e4e2821f13d52f4699f939d23e24bc410f8e731329222e55c82f324a601ea138c18304e2222c00c80490c1a183c35c92d117a235b4700864700f62ae25e8c0971e2a183c306801917a20bc40a8800d016250f43a0842101922054828910697a3006496881e50ace183c55c87410842489403d881b0f6e191c6498ed9288e0a942398bd11ed615125e8d39d0e1e4cfc5e785b7240e0a441de8e5295cb27d467f896a9573183c30685e91571222e3e1853f101e461c17882e3209d1ae635d86f90f82202c6628205238213ce34683318c8e253a138c0970306012419884f300324b445e782711ada3804323870923ce222c471887d073f0b1428886ed0eb509c600c92d1012e558c415881b0f6e1ae41384183812e00642ca81830df23a74307804b20e6452a138c81b0e1e3a540f28271084620341cf920b0c8e01f2138d33f04e120ae00c8e9524b2060440b93431882589c0088831275a0612279c0191d2a1aec3e0881b24d2080435c803b09e6191c21585d5123d1ae600a82f102a258f40858abd0a7202c2279c03b0c8e13cc211814f15c90cc60c180190df2354429f85b7066235b470086470c920cde38488db1a6621f2198c53f0b6e2f3c6a8933f209e563c1fc93151cce34f44ce88e1113624844ad8999035e162406f4183812e00642ca8a690df2354499f804b0306590c138c8190e2e249a0c1cb392295025e00c8a8f012e191439a8aaf1f9a33bc70984bd1e3e241c85992071036360cafd4097812e00640c18aa904e20cc4306860f27360cdc03185d11fc654b49ae87bb11010cde235915926161f82198caa90cbe502c32383371af61dfc40b83310f721a2a138caa900322a3c1908cef0c8e4564a0585d10c1a183c8a9807b0c09060e1be83810706006435c82710f76496444081830bd2183c55c41838032220492c9563102e0194030818284e3006454781e51aa214fc2a1904f0ba23aa417680a504e21834307800d0da71094a2d4271802a07240418271059a1c3c9e246b986fa0e0c1908019083e0ba435c87bb24b2060444086048d73354429f904f230e563a04bc019012e1ae43698aa928b220ac29b92910b5a3d2454688a917a24e6c3e095b9101e3cd2415c7c516f63bfa369c019012e1ae402486d3105618343078bd10f82203c40594dd041e3a2ca904bd18c1e18342f487b711022ae68898b0d2c2a4afa440c425244920ae00c8a8f245a22043e0881b0e1e22fc166882b05c255447009697160520ae1f889452ac51b4e00c87c50a8620ac369860d0c1e3b848ca904e951f0bac567494584e24e2a33dc67b2311249e5e795750ea61d54b599357213e217245fc20724d1220600c86bb0f6e496440b8485102635ec9958427294e586c0068880905700643e28e9d0a861b4c82782e12d2e2b3c58146d385da3f340528677068d1ae620f8cef05d219241a2925b1152111a04bc0190b2a3e2453486f90f8a206c9ce870f014214fc2db8097282e418a33dcd81193a5692240d22d0e7e19ec9478c30812f006420f8cef05d2461c33988188033006430492390b1e025cb41841f19de114ca7342cf93d6263c4eb90031351096e1df843c84432be44be411591520d2a07ed3690b5503061749186803303f400c881b022a286c4fe8571147211ec04b825b059e0e0411080c0859f28e44fe869d0d71045600c881b25d603f604b81151096) (ReplayFast.packedGroup 6 0x290a2acc5ad010601fc6e596108253006409485d30d2216dc73d93f3264e4332240c7411b8104a61cf85ad1552006434880971cf604a4240871709e758cc40c4481a7e64cfc9939572825300641cf85ad1552024c2d780971aa24354b0996330b36029c09481691b1a020440c80650ce612046eb84c0873f006473d860d0bd213cc1cf85b70ba620ac5e7855911171d041028689110f2f44346439f89e6006473d860d0c1e221c323848f0ab21d041cf868d12ae524a2acc60f0c1a00646ee92bf2c4e1ab42ac439f8032025ca35859b0c1a221c323848f09e6183c8b5874100f61a340628205041e497c0258bcf254e051c839812b069a222c4fd8a3d145e26341cf89e891172f3c73d87b2910f13cc00c8e7b0c1e183404b803b2b721f84649844b036251cc049868921aa08149c18bcf261113ce00c85e90d2213cc441c5b70ba620ae73d93090deb27ec6bb8a1889e71a4400c8e7b09e6156600c8ddd0c1a183c2ac44f38c1a183c8b58097003213cc323823b291e01ec689854489e7025c27980190c1a1b0c38794630142123c22895fa89e7025c00c946b267603f64a7844b08a251cc86a409781fa025a1afc60d0c1e2aea15cc6470a6a004204bc2b9012e0d7c0508aa918e61c3a1afc01905723a5437a84f30b6e174c6e0873f219a31040e4814f22d60d7a279c01905723a5404b85ad0b5e2af4251814f0fce370438b873f22d613cc45c47e78fce1dfc32486732b4a206426992c08fcf0bbc44746f585723a5400c86470a6a00440c0814f066e16ba15cc60d012e006436182b92736028411d90a528c61f8215cc097003239ec307860d0d220ae46ee85599b7e589a15cc0190c1e18348b58421244a0cdc15c807b02a2497c689853e857300642109225066e024c04b86c3040a1d0473d8f130d22191ca3184510b6620843bf901307621bac15b82b90ab21ae69f393268cbf30e44cc4559987227ea19bc5d31041025e04b833704e33a54a058aa904e10cde04b8459003218343078e2104164e6cadc864722a20cdc8a9807b10fa235c90586a710161fc49f5442b8b5a2af42ac43318c8e10aa04bc09706623a54190924d083e0ba439f95950c0913ceb138ae320c10cc604b8e9500320cc42e98d510b5e43542d68abd0126166c0a78129024e36042798559ab3219246d144f38416589c0c28cc5275d0cc600c8e7b012e0cc21afcd3520c10cc600c8dc10e7e3a54410818122460f6c8308d1f1619087e52e87ae812f183c3068019012e0c8430287411102083c41086890d1a0cc46a840978032087c6a890d50b3604a404b421f803239ec306860f0416208410f87410fc200347979060812f00642cd80970ba6024c2e9860d0c1e082c00c8545018a049c1af821f102237fc5f5435f9e26202c905807b0c8e324c3449013040a1bac5e7835f13d2278c4f3897d132e075c636435f89e60d7c3c1948486bf13cc2ac863906bd156651e89f90f2a262a279ca2f13ea1e544c3435f865e26344bc835f14d50cf667889f4865f19647e081d7134d025e306860f0416208410f87411bba1f8493e8b0d001a589c5ab8cc5165621ea016c32f13d5006600c802d0c12163c5769239091a122c8bd881b012e0d543228735155e3bcca1480ad204a0fe4216833d12ae4ae4a3e91c12c261bac2db84f313d6270495482ce89e71a4427989c5135e278c4be96a9132d13ce69e8559187625da1aad1dd098207240319180812f00643049239091612342c792d106aa3104751402d8032025c01686450e6a0d5432f860d0c1e13cc55d939b266e2e94371465f8e6a19147798c2725d2123c5e38687190a0ac486c44f3805a0d5400c8aaf0e6a1914306860f189645ac55d854528e602a4af24355803203f655787350c8a01c487e82f11276384c3f095ca807718343078e60805b00ec01680fd012e006435c83550cbe502c00a80170c8e1dfc8eb838705e50d5607e802d0d7200ec554809700321834307939b2b720cdc8ac92912a5a018c3dd935d0e8213ca01dc02d155203f400c86b900763a54a0582718c8e10ac1aa403b81fa00b435c827100324b44554860d0c1e4e6c19b915300751ae63dc80a1000e1c3a01dc7bf2b72202c323803b0d190cde2e885d322b21c3c05095b884e30064968802d01fa16543dd87bd0a6e49640c0827127b500b601680fd012e006419b8d510a7e150c99f870f0b6e481c35c8a69071603141f886f5159e071c0de8291059a020c03f916a8deb0bcc3bf864711c62ae446d46b9866e14fc2e885431d3a00b407e809700321ae461386f5209e3aa400a81c88deb0c2c065877f159e191cb5046b9866e14fc2db8d51005a17a45c145ab840a1a3219bc02d01fa025c00c85950f761ef492c8485267e13cc3a083370b6e16ac3079633102d16ae891927d161a444c5a58df889e7496440988150c1e10a415884f325710cde9b485ab241d00b600c92d101fa025c35c8e95005a354429f8543267e16dc19b8a69071603145e7882b04221ee437a89eb13fa30ec4c746f59cce249c69e87170dea220a19bc6b9005a14fc2a185b71aa24cfc07e809700320cdc1c3904f273a563c1fc93a52dca466c3f34855835a10fa3f3cd3d1349156669e8998866f4b441c68d6d0196191c19b402d80323a5496880fd0ace16543dd9259030259d44098c412c4e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x278a5a6c05523f52cae39e8dc09593018c0308ea10e2a12f4a544aab884a49da49dc9bf169a286248fc4f908a20722337d64b0cdd054e03184b100f2054a487c4212b85223e97d90f08f931f243644883969627a2383d5851ffa47ea33dca3f0c7228c22acc6a713410f3670887f6873f1e0c3539326824f296499340fd8efe025e323864900f5006600c81270cf6275404b85b70ba6290c3e6839e812f025c00c8127146e28bc2ac808113f60f3407e87e714321c1c38b8d5a8e0f0f342d7866f832e20622acc019024e28bc33d89d5079a03f42ac866f148616dc3e686fd27e61f7a33dc127079a03f400c923f21fa1c1c33d869bac0a0f6a337cdb52816584219bc6ad264d049e1e680fd066e1e0433781271dd2220c9834127866e1e043378019024e4d62337c3cd01fa48fc87e87070cf6581a19bc3cd012e1a6c33783372cee159c71b80fd079a025c77488832cee159c51c8dab1455220e2e9966f0ab11de60a685b48e0f1cec25d8ae912751a6e1e680970cde049c3bc96770ace1a6c38b8e370e0d1f9e6da85af0922065458941cf839e16ba3bcc0191cf638dc04b866f024e1a6c38b870793ee28e435985110ea61bf4515469b8cde006409383cd1b81049e04b83cd053a03f42e985af0b5a156425a81432cde05340338a910c9a1fdc1de828705162aa43bf884b0a8a14fc16881c314ba03540939263048e421a337c0fd079a48fc33d866f012e00643bc869b0e0e1cecb02916100225b64a72477981fa0f3491f867b012e1c1c39d960517791c1e07e83cd247e223c33dc5d30e1a5512337c337079a03f487e873d00fe0064b04855910410cde00c8e7b1c6e0cda2acc5d32cc236d4a054337803239ec04b833713ed11d63b18bec879b00643048e7b012e183424a931301fa11d44fd8ddd146e286487e873d08f61a7428889d5093e126422c890b0ab2208485994bb042e0f3404992070b4a312c79f81e10c9a015466f88d6879b26fc16d89e907f6290c4a688c7134e4d645fb8a5b0b9a173c1e68aa3106e0ca407280428ab3174c86a8d51121651cc2cd84b5018a033c03d8a91292d11d600c86091cf6025c2f48a5908ea4c9c3b1878313ea471c509452586f60d1223ac9f714561e0c19bc6b3264d048623d80e51c3611d471d87750ef21494391866f20f2101456440fd812e006409089fb147a28dc07e8e0d148503f609080fd012e00642e985af0b5a304c9928e9b0aca16445f781950fce174c2d685af02921ae4926841f1c92523475490d4824303f404b8019066e174c33d81212cee159c2ac4121866e174c33d80fd012e00644108dc10e0e205c20f907f15be513427e85650b22048233dc0191cf60cdc2e9867a89e7012c095449ba6b2126a19bc4f3012e03f42d68c130b5e006419b8e9b0aca16440ca916117de13f46e0924d0fcf2aa4b304337803203f42d6809715520cda35cc3a915561fda33dc0970ab113ce00c84f3104203f42d680831b9601fcb088421102d156652c930889e7020c07e85ad1b9601fc04b80191aa258442b3842125f6392452c86b8893739ec10f442b85de003c13193430765082e212890e81fb18242f480970032296444180fd0c1e182404b801908564a440c0820a86bf1fc43fa95fd04e3388c813420b94b239ec105418199aa3ad4b2e8f0081fb006404b8a590c1217a44418019012e29643048e7b0856116407e93f3264e4fc207ec019012e09c40c0835f0856113c327826314b2182473d8e4901f910ae04b80190c120cde19b932486bf183c30687e1001e193a19bc09314b239ec35c4331a01e1fd2138c60f0c1a182494b8421268637745de927d001a2e9c95f420ba6124c920c0c019012e29643048e7b0efe0b8c07ec6b92649025e07e80970c123bcc19b87350c8a182474a95d7158649ea094c6090106123461392870cf503f604b8609025203f439f8741030217542e88c310416065c0cd943503922c9400b928a841706042e98019012e1824938418181fa04a404b86090b5a16bc5549611225a065424d8b250abe122c01e85912cce01943bf82e52ac503f6094809701fa182459581810662502cb30888e83031824595801924f612042e985588253025c07e860900323a5413881290e7e310424d820b0ba60d7c410818086bf1cfc15c81b1181d082e2d7891f029e082a094c6091d2a00645618dc12416174c21540fd803203f42e980970c1216dc3488dc10cf243342ae8567261103f604b86090b5a16bc55480fd025219e4a6696128253182427940fd8c1216bc2d680191d2a2af40a78d8128a61f9c007873f1b81025e094809701fa3bcc19bd2e928163bccb1987351026006419b40fd8c1a183c8b581290c8a1cd4625835f012e00645cd848f01fa005425e8f71248d2e6e99d95b881fb123c22580fd1aa119ce1b087ae8253006409485d3012e16dc73d8019267e43349f993690ce62a7c55c4b838d6627d25abc819184e2d5c32392b896af20642148c27056234a2595c08118c52b8e40c8ae3084a081c90584f90d192b8e2148c271115223e409801910410e7e5178e7f148504a604b839f0252006473d85ad1552024c447963324e12ae63538a3094d7191c3248078911f16b455485af00324354b308d8d014e020403284c1002e191c228877f05e629bc415cbcf1e964e0a339d3270fbe) (ReplayFast.packedGroup 6 0x1f8665889fa8f6b020c2a3807f22d601ea306c4250c190f06ac3903d15460f0421e438f802a191c1c7868e8c1b18344dc860f8d4e2b9a306c35b2339182632286e323ca1fa4a98438f88a2462215bc547007646ec212801914a2282c4ee89b306b638d43d740d9858a562201dc0190c1a183c01d8de30fc2254c006800f007a0adc0128bc71172589c3c780d920c24e245f340d9856e206c306860f0076003c3f0800d007a00640128953178e086c01b91610c1249f41c78afb048645844a98afb030a00346f185b70bb2322483980d922260e0c095438f856e206c01d87e10c1e1834006800f12a600f400c8025178e22e410d8429102a1c5c95f91cd2c4d0ade01d860d0c1e377415b8bbd00320b3e3da8de2856f00ec6ee82b70fc2183c306800d001e00646f1860924fa15a48b082cf101620448fc88c115cd0b3e307860d0032378c304927d0ad2482c3488ae6856f183c3068ddd0032378c304927d22462c341ad8b468077182400c803b056e0e3ca7a82ce871f006401288ef1112206c322873d21fa183c3068609041e3cf434487b9091e3f3492d84bd2b422b24a5990471b310b3e16780190bd2182401d90fd056e00944778889103633cc1c787cd211a344e2e48da913c50e3e4e594d11aee271a167ccf300760adc00c802519e223bc444881b21fa18242f48a1b13d6275c4e0898f0f4e0fec1ab838f11de00640128889103633c4322873d21fa183c30695b9059e1e6c6b2890b28bd33ce01d82b70032009467888ef1112206c87e89c913ba28344c08cf30b2e266c1b18af9140933ce00c82b7004a00ec477888913ba33c44c090fd1392206c50683c5214e26ca678c6450d76142a477c019004a191439e860d0c1223ba676ca5915cd29861708aae856f0adc52c8a61007643f43048019056e102466aca5115cd298601d90fd0c12006415b840914a2298215bc03b0c8a182439e860d056e208444488ef85620ab45e3919f0dd10ade01d8645056e23bc348850b1dae2632477c019056e182401d89e914a223bc01d820f0e7a13ac64bc4730032325c50548ef8032282c32285e9137e4384477898d28c630662398c9691df43f44ea83fb0e7a0a4c1818c19134e23bc8e44c97945e31766a089fa98330fec48688c7058a0c0c85383571812269c1e09655003e2bca5f0c01914c329845274b6b8f0a38dc6b489f685e72724acf8a0c8077183430480190076009444082f2963f260440d8c64959b3cdc4f1488181fa2f3a179c03b05e6279c51686090032086c4e980250c1a27e407e898b058a22044d28c390dd64cfc40d87f10fe60fac5564881858a0efc1b18af9087a28fc1fc881b24490bce00c860929ea00ec00c80250c12183410d82f3110217a45664ad187f22242566c5970e8203f43698acd142632c44f84acd95a2276c4f184650f1e2b32568cad125961e3c40d89f5130e4d5c4dc8c390dd61fcc1de891295a31f5c568898713720d5c1fd82db0f4e14643bd83271f2218d458f4ad195a232c44d84ad18c72146460c46d38da6271a445c5691395220607e8ad1103622044454ad195a226644fa89db138e25fc5b589fc95a31b4c65897011341222e4458999268a27d2445c88b2d7a265a445c6d3196226844c389b90deb0fec18146d39962273a179c0190076009430686091412281437682f28b2f0df4170925a85e727744f7851101fa09c6320898084df1e9c88740fd8d76222a01dc03b14b200ec304801901fa10242108a0b146e286451e931314a217a413740fd8c1200ec00c8a5119e100ee00c82b70c1227a401d80fd13aa17a413892b705c2083c212834306f625c4b0a89fa84e328f4517863914164de450c85190fae29442f48c5d137e2f8413842b785e60ada1c7c4731f210bce348860d0c121acc35a888b12fd0ade00c860914a24c9c00c8e3484e30b8436940fd8e821084171881510422d240a880fc84df14646dd847d08fe25344638fe1154203740f58acb1ad626fa120c7b5142900ee00c860914a22b4401d8d13081100ee00c86090c1a17a401d85b70dea0904348888b179d09069508e428077182456880190076208444092bb14b64aec9b48a51267e0e74b38403b95a200ec120880f04871fd413887f080771824306888b0c1e1d0456880190bd200ec02585970efe191c247868d041e0e3c121914b19d9090e0d981712cb900ee30686090c1e45ac3a0877d19aa00ec107801505e5090630686090c1e45ac3a08ad100321b0c1028cd5048208143bf80970c8e1fdc70884c10b66051c1f782c927d9090636182050e8217a4711907304820adc141826e84831b0c348859714a20904121925b2296325c99e4cd58efa1a3c2478451002a16cc6cc8eb52cb92b46304801915a21d045288cf295a3108400c860914a220544108ad119aa4c94689ca57192d2b4655685a715a13446a07821e99e74c94678ca59149d335666a84210c1a182467880151b7933c630686090c1e45ac66a888b009600642cb85e900f6025c3448c93041e16cc0868d4d19db2f3cb2f89fb13d258544b84cd58d220064304965f198b27ec51e8a2f1962282a64bd40f264d312e03f80831de6191495c4c31923e16d2607c26d10652fae211881897a31a549df4209884a0824175834a974f24847a7891c974b255c80f868e973725ac4c3935711fe)) (q (ReplayFast.packedGroup 6 0xd5410f8ba08f0b00642ce96768ef3581400c80f916261f9c24886d98f5a411c93f421f829a00ec01c812708e20d54b02801926623bcc322852b25d24b3ca19821e8c3350cc77486d90ef2514a1aac3550c13296400c8e3508134b3c9934355807600e4093814d081211c400c8ef30c8a14ac974819b0abe159ca198d10829b00ec093803908e205340d8c19b032e30c4589414d807600e40938471172a1d1c0a6913122062c4c71291bf2515053601c8127172a00ec3a381b111de11c430487850f6a0d540e48b13029a19fc9458619043d1ed630487850072049c5ca803b0e8e23bc238848b164a03e4339460991de00643da4471801a11c2204d57f0e1a09841f38a9b153a102472594528363049c01c803b188210240d885e3824e00ec01c8c4124e2102621193430022514a0d8c127007200ec5ca87470362053c2da891f164a040c01d8039024e2e543a381b1029e16d448f855d0ace2c9407c80191692503c33941b1a2c206c458941278032182409385e308121cd43228a4b097659243748c2d192e1a3a525c609024e00ec00c85e3081200e4322852b1de60f6c974873513aa50cc4d389bf13d24adc3228a5b05b637ec0f58a4a91af1c9456b46af83820842295cef30e6a19142138aba824f182401c803b0032049c167869b0e7612ec5748a8d0b6a1eb40a4815100ce1abc46b42cf971a0f6c57084230a562faa093c609007200ec0938605059d1abe3258ab28c0b0c8420f910915ea1812167c1270c1200ec16784e78e763702167c2cf08460064093803914a241848918d1f1e850b3e093803b0c122bd400c803909ce1abc88482ce824f18245698785024d2e3639d8be1102514ae0a788df0a5601e436d8b8c8a5714acb0c41278076182400c8a510072139c0934be189762a34abf87e904c21b92569c03900760064569873b21d6378c570814f11be330c03c8abd198236e42954ad3807600e400c8beb1032204c6f184bb151a16d43f4949889cf3bcc39a86450846204c55d84bb15a659242734bd5937a0b6c4e94ba1a662049a5c1c9fd239a28c25b5c6491a192b8e40c842715c62a325abc6a71372347c4f14b478e8e49325a0c4c71fe12cae13f826c85870b0c3798754898b3f2c5a087550ea6131481e4ad783f6460a292c2e10a490aee38f82ba8a4b03dc2924ac99c0626e2531c6d313a5223e44789e69183047c3d946b58d661ad44bf4881835e258a07ec00d01f9183e7d984a0865f0bbc197807c8c13006466285e3823e0064b2f438fa4ba0cbe00c85e327d20ae215bced71ed22632120ca3d13f64734517411f91822f5207ec011001e4afc9449626807300ec00c8039004a086c8dd8741055a2a5440980fd023e191462593330dd21edc20c84d30e2a157c2d780612301047e01c803b01fa0064012807f0e82086c8dd82b1071e204c54a842501060d540e4855f26521edc2c987bb257201243be8649174234349659617262103f601d807f003200e40128741043646ec158838f010603f42478bc681fb020c00c8039004a1d0401d91bb056201fc10d838f06aa072403f932901061d048dd8813152a10948b580fd16ae220403d804b0f7202bc83a8d0d05e64c4468494ae81c3362451e403981c227a400c80392662282c52185c9007649c4210958a80730384120803b056e286400c807f010600e4b2d84250e7a3cc48df91890c121144589855d01f6167201cc0e1145e00ec15b8a190482183c5318a370c6e296414e80191c6a1cf45ca92e9102601fc041967709221674589812301ea047c0928039174251f44c686eb0e1a1fac769832e94c728bc00c873d172a0ac45058bc70fc311cc62e460f81c2183c51747ab946e43744fd460f947a00643f08a0a890311cc6a0424181c200ec15b8a190032282c03f80830842183c40c89a713d23cc412082e90696037407d8c5512e1090601d8e95295a038415b8a3709022862070c03b04821cf40708dc08c13020c1aa820900f5038601d82410e7a596c0708a590c1215f400c8a4e8c13006471a89dd14f626ca070c03b04821cf407080192376312c40982ad25d21a44304807b1dd21eaa52ec9c9139e35044e3424191de09046768be091df006496742418482038403f8083007600648dd8741084a0ac41c783550abe159c3da8ae711831a9c5c1488f93b632c44f147b593ba26cc4f7835b16b1090615b803b003229445008241003228043c291bb084a277c75289b481c30384210803b24e1038601d807f01060064307940f01c21ed49268f3112360d3469c47b581c2006401d860f281e297469c448188422e5438b8083007643f46208e9500fe4b9c52c866b08e62c4c2ae810518fa381435e8123024a3fcc6ff898b20b62b5a070c0190076183c74a8a07133603844ee42b78032151c15b84810f6a102487e92de8f6b006401d82b70902151c52893311c7238dc59593311472362451a4481856e00ec240460d86b6298a15bc0190a8e294415b860d0f6a2dac20447b5856e1ed451b888f0d3a27ea447d0fd0a8e28f495e89fa8c1f0b8c1f2860e8f6b0adc52b860d0a8e006466a450d8a1a07ca307c88f121e2ab2306c0191416151c15b8a5117c10ade00c854714a20adc30689e30c1e27a2306c0190a8e1d0401d91bb056201fc74a838f056e0ab44098a510c1a28bc3da8609147a) (ReplayFast.packedGroup 6 0x1be401244cd8702133412789ed070e26ac4e182d3141e0e2c4ba96f113b113361c3838b145226ac4ba90d3141d048634e812085b3270c4f6897506b203942a382d9099a2d2c4ec44cd92ea06bc1f2824f0ba61fdc266852b070e2a5a295c2e3063244f4069828d00cd133612783e50ba61fdc4ba84dd24da151216cc3f91f060b8c7248b4907ca093c0a481510ba64e7c35c87f70b5a2a441418eed0e260b6426e83170f7614fa256c1c70efa356437184d30dd111c61ea8cae88670f543c682f50d4653ac00c89cc8833163c8e9912a810f2734043899e87e3070c3be95910d121ce43678f49001d0e3e405880d03410dd639d873509210cc62e985ef1399072e0e585e900324f441988ad914890cc60e585e900324f4456c833086bf4b84ab3424193be15b44ee41cb8bd200641af824103950d7e9e88aff146509069e886a71eb1072e2f4801927a23d640e58e3500324f4412085e918ea0cc21aad37329610cc600c8a92848309044de432f941e3dd451941cb83960cbc00c881f0ba60d7a197ca43138227ac9f98ab914f50bce3af9566848328f453d89e6839717a400c93d10396291c63a8a3e8397006440f85e90ba657f419892d50fea354486a86eb077a48742b380b315aa3d242d99153074e0ea475485911dda0ae47738649048207340e582011055090608f832f27a209041799574865f26e451788b113410bce6368c751489090680a8a5b05f5087e506869125964cfc33d8a3117ca27f20d8c35912e1049e39e965a81fb107c40b40e18022003400788b8807725f41ba896080731d04409401981c200ec00c802501fa1cd440986451de6049c10d8039043e42048c581b10b5e157c12087b70d1106c600c80e1007200ec01280fd024e087c0d842cf88662722120c7ad083230b4371421f8c8a14ac25d8b932a163a0a0d8c12700324b2c070803b004a03f439a881304363bcc9748645007206c48c58429091e06445e386870d761edc3dc90d900e6012c0998013038206e417986e315b61bac6f28da50b9241620e4ca0d139226cc10c89808363006410d8c270049054e35d8c64828f5074a77412988a2123a07ec0fd0e2e049c0708019043604a40a394d0825300640708127267e03f438b821b26d204a410f81479c0a4cfc9659163170628fa094d2cb039103f607080fd007620642138081003200945f48c6281fb0064070821b004a00e401d81b101fa20340a3812924f503f60708019004a00e401d8b6f10261c5c07e41478032038410d8039036210a44068127004a00ec8a382b902a616dc2d68147193a4caa0a9c12701c24cfc00c92cb04364da40a981c98fbe28320a9c01901c2009401c81270076451c15c84cd29ea4cfc10d81b108522034965824118b2051c3d691eb02a64fdc282807d095a16a42f38177113a02c406e834101e61a3435d9311233655aa0a9c00d0392054c8c441478e1e006410d85af0b5a4ca40a9807d095a051c033832f29fe0fc4167432f8032086c01286bb15c50b3e166894482a700340a984c084830064070821b024e4da410f8025007200ec8a382b9036210a42478c3109f24fdc99491890b5a477400987ad23d622741678383070209049888bf713410b3e0708019004a0d1c3418fcc84834cfc965834d07060e049be919b2621087e4e78da913ad06c60708019004a00e401d88190e2e1cfc07e412780320384012803b10362a5440b8735024e06c401d80e11036205c0938197084e0fe400c8025152a1cd438b8b6f043600e470f8b91039216d42db8aad0bb2402400a84a307d653bc3f982d10dd60534b5b8e05043e16643df87c30d221aec1a6936b255a1f5c69b421f87120c7c059821f0ebe1d843c786c91459087ea7a821f18c2284a10fd4f50a62146477e89f0829b28244e48a050fae34ba093c01901c2009401d8a950e6a1c5c40d8b6f007203f2070c14d0032282c0938a430b9203844ea87cd2662345c5174127829a038400c8a0b024e087c12084bb1832477a120c21f01c20534093803900760f6c1208a2f02062c4c239801918ba282a120c3db13aa26fc1208b1323be03e40cd84bd12e22e5430c89e92cda269a120c473048252b451b8a2f14b218dc63c8241172a4ba4248424187b600645058ef3033628bc3f08b12843f0384093803b043e0d541c78471071e0d5404084f9065d087e0a6803b024e00e41ed81b1172a1c5c12040e1803205345058127007200ec10f82cf2662290c30280e0859f107c926801914160b3c4f485e309fa14042d685b516262ab406e80fb12e256eca3b87788bc70ba492683db168e139e8818304843f053401c803b043e178c273869a8bc7087c0a6803b1b82178c39f93c0843f0534093803900760b3c51e8a2f0c122c4c3c287ab07b603744f480191416087c4b88bef23b216d42d784ad155a060c3bc478581ba27a400c8a0b0846053c07c8b4912e21de662a89a68c130b3c51e87ab091a122c1ed858b829e0722238cb1301f61e12094c081091a04a425691de871f02042468129095a2f021aad1e11d4e2e52197ced123110536304814d024e00e4821848d0e7e2c4c197929b06821e62197c12700760534246855d0ace006471a8039184e19cc10fc48d1626020407a832f071d053610f8355029a00ec01c812708e200643bc87b50b162a2c4b247b58032))) (q (q (ReplayFast.packedGroup 6 0x1e7c2a8411bad0a046a62ec9eb18ba270264bc64914d6025c03e920a991f286c2de8a1098fb343405284b698f30b841be8eed1c1e45f459f820d2d2200547704c63a48616bc2d9855709f61eb2630ca4725f230ca62eca4725f2301c5d54c15808206bc60a4c559382289c53d8a1a98834a0c9c3807927b64e82471c2e30efe2b3c32388e2984326cc6108a0e984f0cbc8054c219686280a60cc9eb138230465238b43144d302e509878f14012ffe2ff8f9097d73ffc00c851897d311948d74be587720ecc0cb90fe97c30fe41d98bde97070f145064519970614645004bdf9f063c24a414bc19e5627025d0cec114212e564fe846514612e4623286b125252e364db840713c12e0e28c8e3c96ff259c64a89de968f3c245ad4b138f422002330c53b27e908c63f79516831b414489f83b482e305c40c681b2842b17bc4db41d180ee02b640e8fbc80ef163c55d881b03a21f144698b170702085403b85db0ba61fb4056877d0c8a191c32491590a8652d4a3f8aed091a17a430d8e8925624ddc54940ad8b1e1dfc05687b10c3606742b0848b08d6150c054904e815b163c91c8aed091602b4235904e80ef07444698abb1036163c3e28381042a012458b912b1bc22aa45698231107a112c246846b00c6019406a80770152186c03f82cb0cc2091a549d56718221e844d789ad0e362f8a41ec5610aba0674549423184622c4c235915910792c4e031806501aa004c0f34ad9952e476256bd43d086108560e888d30b1e2c5c3e2838104292ace544948310010cc64c9895d135e40444d642158b1e2aca0e8cabb1036163c3dc86bb042a46b40e880fb1f62336c55084ff1d3a3544839861b09de10b411c834883a31a4440d858f03a237ac8958de108b22a8406780c501ba019c26e84691d462b5c1988a33147626ac52087910dda457a56bc07107990cc619d936116262dfa0e8c81b26c21a442c781d10ac2157407a80f90bd22b5c56c833096272c4c4f189a1168e26e2589cb1318192dfe4cc89db13622d1e2038c0a96275ae43768dad28ca302c4f34331946627fc1988a3a95af01845488ad70142354256bc06115223c9c30d84fb2b6a2b5a198c51114824cd47f441d180ca206c9b086910b1e11cc609901f03a21bc48958d5101661fa41988b1325ce2b6c51d93350cd52c4ea3d945708a63a8a56dd36106762b6c571c7cf0fa2288a56dc7ff10022b6c2f789e095b7101ca328e6b136d2a661778bde8663019480f912b0fd2163c6a88c1308e6206c9b0869115323d1456b833b0662279c61089e486631ffc861833095af44e4a3d8ea2953337944f68a33135627644e18791077e0d3c17f42158d762aec3dc881b0b1e2a648958a8b1aa216dc6f587ed0fd23e840f0949f298a1df410a8aed0ac217a4778847318261b849bb8ad71e1627b467089fe95af25d44b68b7f12d5085654c912b1bd61aec2c78a8b15761ee43f6949f0efa0784a6280492d263e8474e86911036145403f819d042a48e4122847323664ddc9b08ad706763c2c544833095af28ec52091ef13852a6635d8abb0f722a8454c8ad705c22b6c6f587ed293d2b6e2c78abb10361ee435d8aa10202040c56d855d05c237840698ae31ffa2bfea4f806695c70b8426e846901422e3c581861b1762020c7074adba03e112c5cc803d0bb613740418bb1171e10ba56bc6bb15422a640808ad72472407c03185db01aa378256bc58f15522b4c35d8aa11532040c55d87b9103617a4778861b01062b6c2a085b70bb61fa4235915914ea33bc9bb8ad713fe33fc4ba4ad78676510456b4adb8202012406a806300c211ac8ac82cb002e079c122833f0efd2b5ea67880495a72dec2e98f6a9543163c5504abb8b1e3ef43e1914d0d760e1c1c08ab395162a64550d03b15d92a662c78a93152f02040ce8b9924712a4e8ec81050a820054546c5db08d52a2e2a1904f014a005457694d70ac129ee07287a70aea350a298c90b19d656820e8c5951cd900fe5198a0f007e074452243378dfe341a0e8c5810f220cda01fc531065e28cc4568a0f0f22255448a88cf0a2229ec2508a3b007e32ac57b86ff0e021dd405f8a990a6500fe01f879112aa245446781cd03ae07440ec899108b6270c54586570eea02fc2998f5715312a2e4aa8915119e1bac37e86ff148e307c2db8fd10fee20dc1de9035008529ee507879112aa245446786630c6e457cb35802515ee1bfc51481d10b72307a42cc6eb22bd0bde1de87910a6614b417b85b710b232aa090c7a50af2048252dcdc91451292e293859520aa2f124a2ca050b72287a48fc29b144e16e450648ef901e323a45cc055245d22c635d87c090570ef408947e78c8a1aec71847e18df2081c92186bb024649a23ebd33f1cb11ed6acc84c08f5b067430b47ab8efa115a30bc617003218723ccc7f30f0b137c2f04779946e2a8451e45198a36146450846b985365292353d04914391a6e0ee81ff049119ee4ff906b147518665078a290b723bec8744007aaa2034c03180071ffa1eec18c460981a60e242ca92050269181650e8efb11d5179e6e48a1c8bc716b47a4910a8b53146c514402b941e0cbc2d4802b0bc628a2015c991141e28cc45689ff00562e4c32290711a821c5c23986e30dc21a3c99b84bd2866254a2f1ca330f1e2ffa2d4c9ff0a6315ec50744cd899a) (ReplayFast.packedGroup 6 0x31444fb466d8d2619b2473c2e307721eec3a1c53f0a8213743a1425d828e2e3c40382e307ca019403082830a56238c3dd8d5122b21dfa0a3c8071036186417183e5150248340a38deb0bba098413f825d062e239c1be893f0efe3a2400384530c8e48e477d92ed25e22b6c77c8a1c828f051c0dd827f11aa035c44e480787ca1fd44a9880700322a062e9824e92a70f943f987f509be0b8c00988d51efa019c82680a723f9235603081771139201e1f287f30fea137c171920d050637ac033814702ee06ec44e461985c60f941c49127062e0c6410d80cd0186238c13f80670c321fcc26f87f48c330b8c1f283890632030c18b91270436033447181bb11ce09fc033881b0c32201c46a8efb1c5624fc03f826d152212cc32586e10e2e1ffc40287d1171924fe1718155287a10c468748e780fa01ec03c800c91ab0b8c1c4831901860334893821b0b26235403e80790c3650ba46ac2e30efe382432580f902aa0cca403c81b05c60f941c48317224e086c18c80cd0186238c403859311aa248a471c2e307ca24fa46ad2410df223547719316900f206c1c483e5224e086c5148a0f0b720b8c18c80b3143a4b8cb5f8a328c33206c17183e50712449c10d831711c6201c30c48bd8a22464a403c2e307ca0e2418c80cd062e449c10d80c311ce09fc03381bb1606206c4718efb1246450c136864b1522576c25986e10e2e22f468783f9100b201c3b38804917b22f4292815491cf0b8c1f28e49077210740aa48e3a722064411f804a800f206c1f289ed000e0e24893821b13ba236e4f085b90bde08f2003c81b13da258446d800713c217bc3e888e70b6e2e3c471895306fa26bc54087a100c6018471180d310b655240f14a81903627b43d087d10bde3fec3ff495385c60f9418b83191c02248c069893fa4423922471c2e307ca0e1c920949f063214ac06580d30e1641340aa807f032e09b4724400787ca206c4f6896111b60b8c2e98b8f000e0e1c03b83190a56032c38588e2800f206c4f6896111b6174c5c782e3159a254c49f87bb000e380454888e391c655b249fc5d3171e206c4f683e516f6354406580d309ba238c49f49538ba62e3c171877f22a244aa49fc52b15220df443f48e7903627b44b085ef19fe276a46dc21b13ba27842f7887d13b522d6491831690fb16e467f456f93e2258c4f7856f136121ee3c4902e90e706bc6744867a722064448b8239009520c62f784128ce327d437689f887b7398c502403dac4e00341ed87830079061614482ca81c31c2cac1403d97a62bd201bc51b10e900463d18670801f1f4468b400da57e20c493e800d177a1a740078b1d0bea1c84541876f2b39003e0068bbd106249f400c8dc9127d0036007800d00221444418803d12a621f4354803710f61aecad8868d0e121c5c7f44037906249f401b8185163a006449f85eb01c1061601b883124fa17d4070d615161900de0078011001a219c4739113006e21cc58e4037842e00dc0c28011001e003401e887d12a62f1c070403790620044007800d006e45848ca90ec90e7003c008800d10ce239c418927d116a31c468c87092a9a236a433c00f001a0044288883124fa149c8c988670032093c58e88730bea1e7c45a95ea9063003c006801117a640944738da50b264afc889851115021a446d586bb10fa20c42328fd49b57003c0068011257e40944738bd3004a24fc28d85b91aba21f2540cda50b26444c95f800f0022003481288e717a62a04012893f0b72347c5864a81801a003c5404da5801e4d926d1c5eb1569306638b8ff2982317ac4754bd3a57e159c008800f001a3a8c2b8927c81c3427c0704b9583ae089a57ad3270022003c0068bd29537018413091e484eb161c9934225844a101c21f844104ea08bc2888631236e18ca446c88d183200941278f51226e22344b98a0d0afe263c4fe8a31172a313a446c9c1111a263c4f58973148e101c448488d911a0e1c9a9488d911a28e435d8cfc911b223440e90a8911b198c4e089eb148e25cc62e81af1ea2304475d8663138226a44f5834f080e2a6c5ae888c953710b43058af4911b368c446906104ce2a6c82781051541223627f888c9b4715742b0860b0c0e2fbc8b08515287936362a18d8989b6378262ecc5d1435361e50785c9148d2b965ca8f33144d1e162ad819d2b71118643a89628577388c3c2400593ea14446409601145a054c4c38ccb12d616e47cf8bcf1faa2b943198005057611842f885ed035651b2002c6f3000932062dc8ccb190227d4519896b0bde33fa640c5b90f1e146c6658f9f190216e46658f9f12c627fc2f7862d035e276a6c0c20d18f935ee2f78cba9ae3163c1c4860901a242da0c8c38905c213bc7d281911e0535ae5018a27123e1fbc6d443138d760b845b683131c6135a68ea868a9acf1df41f1885b0e860ee4a1e86d5253935664e18a1d141e15bc4ba45e78bce28a26a6c5891a3d352602a81790c96136c2268a6700cd34e649e801912a934d63e58d349a6f17d42f58d35938600644db4d298c1a361a692c9bb13864d843908d669a3f144484c4d178bfe5672688c521226534262ca860914d23a348a48d0789b61792679c0610bc933b63228d6c99d7278c50f8b431371338652385ef144d335664a8964998b598c4f34cc3a3861b8262ecc5d12e533063c48e58993b)) (q (ReplayFast.packedGroup 6 0x27d4348911f23261424255850f0c6e147c296845f2cd61e8c2244e3d9cbe02fc10d85df000e16dc7338e89215653d428c8be91c7a268a5f4d0ab06424b0c1c582d317d224c447888ab13ee27cc4ed89f116860d3c4ff911f0f8227d434890f9232618b42878509207a39a446b8435003e1c046734be98f262fa450988eb14553a2672f80bf0436177c741c0070b6e39b458c88750a3639ce4f08d4d13e539b665d89629cd3519c9574e678d7622c43df838b0b32086c2ef88b10716397c05f80070b6e398c73387a11cd2101c11e4e699cd22ebc735c99f10ea25a2734c7711005399e514851b2859398e5b88e631ccb108c210803c9cc72dc440b92250c2600f272fc21b0b6e397c730c9ef140635545004e5f817e16dc855846e817f086c2db80bf13ba280c2f58a012156390e4f78ceb9a9a259205fc5e90436177c00385b719d6204c07e88170e2e0ad4211803d09c61cfc39d80bf1eaa1e4c28c94f51f0214b423289f30bd627c205fce43215602fc28d89e113e6394e6a68968817f595c05f8b1992b6265c6a68998817f1e4c169907b10ea02fc58c896112d2258c4b6896f123223642f8869d0a1933ae10d85df000e3bec6758a29135642ac728d0d312e9393e6a689ec99d7086c2ef80070b6e17bc6754e438ace42a47cf4ceb9df6267c4f9857b19d63e1c4b495e31bb533ae4f989e10a2233ac1c5887312d133ae4f9857b0f86164c67595e312d138f64cc88eb13390326064807891a30b4c4684e3b9b6a2af403c4e398e8a38c67718078846308c451c4de3941e378c5014e1f84d257220c7c18f02f51e162b087850ab9386e4ba871b12dd384e996803c9c130a340f14e038f6256e2700c97512d2016c4b34ded8c8a1cd44038bc69b23191404187371b21378ea4e892e9bbb17bc4ff4ddb946617bc50f4d6b9ad6287a6ebd49d0c55372e343964d21153706945868f1b56255a6dfca451432016c5124dbd8d1256443a44db98b7226da6d5c19f1bb53696322803d1926421203ec11f149d01ee3be82e505ce4ce203cc07900fa01ec01e4d679d6e4c9a0a1c1430b65021e99f94170b7a021a5c9cb3b0976181c2d6816d0e6e19145c989071522411a68bc7d30fb22874687c019142133fe77d8f4699d3259c4c189f11402002450942999436284464782991339337e4b586ab12b1314e50f86ab1309313651886ab131d30b64c78e591309309e8e5881897a72aa42d68f490c2e443426e8e82977b44ac6f0877f15522dfea3992b30b650a861bd8fa482bf17bc72f82a102bd2c7626d81790bc92c361bc95a91bd62e3a581c7d30fb2239e4f6801913c1201e61686e88c331ab413a45e18c26184401e44d797be2d82150c7ff0542200a199c9c3136a38ac397425d93160e044de4235884e00f20a3c9e1130a2fcc50f40ffad5e284a06bcea7102a140c40b400787ca0b8c40380d70026005400380cb063222743dd8065018f11ac2a140a5810610c2003c25d07f2201c0a386630df6035c009881b0c320b8c1f28b0d2b76031c05283b9287a0ccc2f0806715222e3c26884d70efe1b6c4738007086202047448bf501fd001e1f28619100e206c06b86fb028e001c12e83f9161a029400995bb0666031c5488b8f0b6e0b8c1dc85e100ce134426b86630efe1b6c473854706fa2becb3f8317046a2c5c2b38b03145228cc6138bc49607238c2f789691a3e27ca558c46512c5239e3318efb0c2a4b7496485191562239c8cc919516021412199c2e307ca0ee419980610bc1051e0a382e301ae1dfc37d80130c320f945818b0d016656ec06383b90bc20ccc5488645171e25b45038a2b144216dc2bf8c528bc3019414185e1171d2c3637d80d700260b8c1f2889d00ca01842f087069607097406b86fb100e206c17183e50196337c2c78077085a53fc49184310772020c0558c4c828f1bec06b88071036186417183e5028e277c50e8a1514262ac40658d65063219141c38a17194a260a558ca111df62ac257ac37d06312ac69648a010b722dfa43bc3f91689051e403881b0df63bec06b861905c60f94003825d07f2051c51489750a4206bc2ba887722da283a43bc57501960c641be937a8df7035c00a8013100e206c1278a81157a454cabd86fb1c41097606b801305c60f945a480a728ee22720a3cefb05c60974558837d0632051c43b4ab1968a25a450190e3136d097600a801305c6032c66f8319113a0df4032828d04fe060c5f2814b0862020c25f86e518e2092e4b78a23247626f20a3c2e3168a25a45018a2121c626dc1be834116da0c5c18c89232a45035e30c82e307ca051c5c7824b04ba0c6406b95bb1c462ac41dc495396862872473cefb0a324b249f088e7140626cc72a805a91cf239c5a289b691cf438c5a2896884bb201c125821b028e2e3c40d82e307ca0e1c1be825d29de018c0308d670efd238e390880484bb0b8c1f2828d1246078c72483b917ca238c00b81bf032e018c71184310dd2020c25f424b84ba051c5c788e704962e3c4a9871315b7137429f49539522034c2a0424b900e09f430c82e307ca1eec3db83170a5601240dd89230e1609b4155824a91cf201c12e8147171e206c17183e51c920ee41fc819711ce0c6429591210e16134c26e85ad225635442f48eed0c3a1edc21892a509fe3b545818ed925ba49ccb61493f92da) (q (ReplayFast.packedGroup 6 0xf6c7174e6d8d6e41c2734c9dd14160434504871b0eba430c63a89c90436357e2f78a02912b22545054ceb9036205c40a964b182f140c30b4895821a4ef450345df9a9a06bc2d0863084e317bc663426b940227bc0128a031b92281a086c10d259508a617182e71eda113403c41c983922772086c2290bbe4a847fe87f3140a27bc354949d0dd6277413882290bbe4a847fe89dd224a3df44f781770b6e0e1c18c8c650f860b840868a01199633aa114c5df0eba305c95082291406357c40d8a0f13ba177c60b92a1000e27247fe89ef140a1aa4a4e875d0dd6430c38b82710e1a001c32286bb0a164904343826b0dd2359422888949abf001c4e489dd1036283cac295ab155a1914ad08fe51cd108a611489dd1036283c3ae92a1000e104c4e44c8b8d76234a60bc81b141e1d743af8025140e305c50145df8bbe4a8260bc229170d177e965870b1abe0094501875f000e305c64589810bbe283c2f78f0a8bbf0e1c4ee89ef0ebe206c3f88c650fe61f0c2db85df1816164c6754c8b982e26cc96589dd000e27246af8903140d305e6a992cb0e16277400389c91abe0194325864d00f239b460b881b09a242cc922873b294e322c01e4e6d941e10048f94e699aca01e26afd2cb0eba4a8400389c913ba357c25a8ad51406206c11496e09abf1c2c4ee8007139219143ae875f0dc21c5c39a8d5f141d399e3b2875f0731397ea78943d038e394617880789c7b0dfc9464e39802e19247554dffa2d227b2272c6930e4613943a940a5810202926acc2e30771335648f87de98430b8c66a8aaf18413356171808304ce50f41d9841b056a2fbc66a831d063201c43bf8d5903c63824325858f00ca3cfc10d84be9adf1b8c37484d3097d356604182e300e21dfc2b081e31c12192c8fa8065097e3cfa66ac2e3287a099c1d9841b17de108405395bb0b1e3b8c5768071270d30861718cd5062e0c6449183b30772065c610803c99ab0b8c1be8d59124609a418e877f0c9601e4a5a80a7076a335401e8bf51b5533560408cd5086135661d983b90892065c5f7803d19ab184485d87bb0abd31e627c86e89843029c0b495bb02aa163c303967f23b5153e2a4854f0bd63b0260fc3e30622150426d854294ef106c8824953819e05e42a04227858a1aac113485f891a1ec491c4499a0e227b21f9c5b91452149c4d589750afe16dc1f986bb070e2c5c18989ff009214442d585af27a611cc4ff8527065e22b424c45ab8c0e182c2aa8dff0b5600f21f9c85f07e61aec2cc8b1687e7001ca7f8c7907e5238e0408083085d217e5f5885f143900ae4ff89ab0a4e27b428888d727221a4435d8991146632c43208a410dd600aa46bc9ed1a9a25d242fcd5905b23bea302c9ff1476217c50780250c0923562dc8a2890bf28744ff8a3b0d3a14442ca885f147611ec2b88e6e90bf28746a88a5a8fc329bc9214793997627d2114c81b0bde283a086c5470d764b0c1c385670f6e472489282290bbe49047be817711aa05cc2ee831f05ce166428c823f025603740868edb0336205c77d854c8bbf16dc35d8547000e3ff42ed85df1f0258822efc5470a321aec96185df13de271c4fb89b10f1e29da2efc6bb0bbe281c45e8a208bbf151c8aa8e608a3f1dd428d8a2713e6217c50f450f8f4a235a237c87b13e908f665d80bf93fa27d40c489f6806f086c2db85df000e02fc40d80371336267c4d585ef1976266201bc23d0436177c05f881b0b6e00dc287846f0a3e278465f89688a3f086c2db85df017e08f401b881b0a1e11bc28d88751cd9143e7288a2888df17bc4b485ef1ce500de11e80370436177c05f881b0b6e0e2c2c980f10df21a442378ddb0a3e17bc45b893d11fa27cc2878a208a3f1e4c5148de913fd11be10d846f007f00fc4ff446f8d2211bc45b893d11fa27cc5108a1f0a1f1c842bd84650c6e3bf438086ff183e2bdc0db8e3288df1f44073879d11c63fbca8783f92a920ba471c423d806e086c2ef80bf1036280c50787d10bde08f41c585930df22e24503423d8436280c2ef80bf1036283c2db85ef08dd00de10d85df017e206c00385b71df6146411e92c9285a143c01b8cd513b900de77d8e6b2c521e7c3978b4507f200dc190840708bd00de43a803707023a64390896c8a1f4b244ad8c95132d08f611e821b0bbe02fc40d8efb0b6e1f8428f850f1421147e6bb851f13b51f864da8d771361147e4f989b1168627fa224c3b90766065c218423d847a086c2ef80bf103616dc17491430fc2398496e8efb08924b743628efb142228743ea8fee8893147c2248a208a3f23ac4f988a513fd08f610d85df017e206c2db823d05d2450c730851f0fc30e2c3f0451f9df64b7428f8f95239e23ac4ff87210e5d147e5108a15089335544fb423d8436177c05f881b0892086c2ef80bf10361fa411e89b7137a349419986bb0c8a1c5c370868709a2470a11ec21b0b6e02fc2ef881b1df608f45088d7713e508f610d85b7017e177c40d8efb0a1e08f45a18fda8a1f254c4ef450992b629ec4cf445f93be26bc7638960889330844ee4037936e264c01b895c817f086c2ef84492156397c05f8e828893112435d88b10f7e0e2c2cc44499cbe086c2248a21142a22f44fb4449a9ea086c28c8e3d1cbe02fc2ef80070b6e32ec49888f1115627cc4ed89b11ade26644f883810f82) (ReplayFast.packedGroup 6 0x3aa45198605213e2642302c07707161be430247738032230c2e985270b1e16543db8bc513fe41ac51d92d1157519ee3b9801926ee086c2938a810b1e165455e83cf0f9e19ec5e243cf948225bc50b8a3513f20cec2fa83ce95031dcc00c92e126ee2a04003821b0a7e2dec22c92911d522b8c03b838b0df218143e78a2d142e28d485689f895c72b8c3b7875f16de28b44c581d70d5619725b7c75f0f9e264451986ed0d563bda571c9a50f9e26aa55ec77300324ddc10d92e11502001caf8877300324ddc10d92e125a2230c540858f0f6e2aee17880790c8e1dfc30e844b250656b47a48e028c3b01e4323801921aa372c2288b7e85e300640a882f1157a420c776861d236a111a461c0191502086c5ee87f50b2a48748d4939e8ee73b6c5718abb1036230c01c85e90ee6288c4f08f0f0d762bcc3df89690ace06bc318851113e51dce76d8abb0faa2b8c4f387731036230c01c85e925e11dce5718abb1036230c3b987d513ce205438b8ffb15e70e2c45847739db62b8c55d881b11863e74003877307f2107c5b787d5134a26f44f38a17145a0d3cb3289f91f361aa48c98a09229a262c162843d077a2bcc3f94b6f9db62b8c55d881b118600e420f85e91f3a288c50889b71e1e22c435d838b0f7e2e842b38d7e8073205c5b78039084600f2787c985000e2fa64cf909f143d2aee7878fdb147d25266088a169187409c5718a351db6206c81289bd13ce001c4d28a2d205e262c8138ae3146a3b6c40d9025137a230c5048a23000e2fa450b90ab1f65230e76d8007134a2b8c4f3834f1186252440d8a2d205e262c8a68abb12de285c09089f8a05f0b140fa869f069e2e52813c7d51442287c86e89f297d31f544de8edb000e2694571881b0ee216e42b485eb17d2092a812c2e9083e03f440a85032c961d1c8fc82af10660eec1f480ab02a92b8e5718a410faa28a2811c99705a6381a7fdc9f91cda262a46dcffb13dd0bde81188db20462f3c81285b9128a27cc4cf8985171a15ec232918d058a0bdc21e5025979e40944d88215197540968128b43143d40969549027204a2d0c4cf502796862612812d02513e637745ce5025858a401c2bd846505ed408e01f89aaa02721ec50248a18ed21e844d888a11381381e70389e6a0171e94a8c500990365802803c40708793ffe46a8e4e9ff739b44c04ab19f3e043443a852d156225aa7f8cbc313d53faea70897482bb3fac4b0815d12b53fae7f5836906ca25f27f5c99706de25da68ac10d141e281c3ce942690bb41dc42e8d149fd3401483742bb8576090a7f2c3db0ea53f864b58d4d13e93f7e48f8b189fb71f545134e578dde395a7ebc73b0e7a00f27e5c9eb12e635344fe4fc184860aec7a54eb79d6e268246ac8d5141d35ee2dc8d7a9f5b16e458c4f43940e3d0c7d64fb9ada641ec4cb4fb392de288c86989a49f5b25b45108fb913453e7640d8e629f275bac4e44f83a00e27627bac2e105ce4a2c6054f71894e48627b7d61512cd3dae4f6879f13bd3da632288890e6a364c0cf861701ae336427f8c589eb31e8c3bd4f578b12257a7aacefb22653d4651587a3142537363c88dcc9e9f163c41e4ee1868a0d0c770801304253d2e3f98e111bf537a6293810d0b7237a27a1ca210a36281a79fc9650a3625a241ec55d0ac220f40ce91d90a853cf64ef89b51306285448189ca9e6f26d429089b69e6328742908a289e5f146c6fac4650af637d2795c2d306a25032793c9b7143e26144cf89691e0a280a783c99b13ba3c1c4c04f21933e146c4cd4ce999d22672783cbf313913c0e4b0899700122772780c9e108022732058c0b100f129ae7b78a6a86630cc44e14eff902a067c4094ef993b20b544d54ef192fa25dc4bd901112b13b9eb5a8a0e9db748c44e987d9144516a62d48a0e9daf26f44f38b43144513ce27985989da328542ff8a209d7740c450f4a6f8d7629ba32fc2c513321adc32f4eb7933232c44cd4e359a622602558cab112c935a68be90d715f532e64e789c7189e25ea605cd690d0d29261ac843e84530b94114410d821a38d21e1c3c302720e623ccc7990fe91e4e7c080fe821b04343c789f5021a1e4c605856b0f1e292451980191f02251465c4a49a59604343c792a1000e3d943af879316a2302a3c9c10d0f1e1d7495092cb000e273c75b8a3313c620c450f87931eca1d7c20985e910021c5c7fc864523923ba46b28a49097a01e23c9c0251bb625143c94eb7821a1e3c96592a113c6206c665896b0032287c745810c800b006450f881b0009377e85d90b31bbe00f275ac2c50802190a752c99d1eaa17d400c89aa9d47247c6708cba9c53122c7144ea1927e279274dc5ef2acd3a664bf8e8b8b723532440c88113b53a263ae875f1c593a0e3ae87630a9d39a683f8a95033e185a6fdc7f11f261fca5c3c2e505ce01e25c1c75d0ebe2e1a526c0cd14992c8e0618a4d86f60c62086ca4d02192c7e3b2875d1bf5043608692a0912b35544f7410d941604344e48007259504360868e69141e225450587631d1227bc00c8a03164625944ee8b1f062647145a9881b17052c7e4ee8feb04ca28344488b1e96472c8c4b28a010b3217ac5cb8e829d1304347348a0f0032280c5059391110a280440d89ef123e3552086c9dd112a282c08686910d7627bc1ed8c3b13013a0e55a89b29cdf))))) (q (q (q (ReplayFast.packedGroup 6 0x274c49489c912be228c47489950e3615fc8e6804682cf0bc403d80190302093cb5881670a6a5ba465892f28a6b25bc80289a485e33fd47024167a802100438d8e0481e701ec00c8181049e1db4b58407b81e6025c5568181004a059c1f5807b0efa5b3c384407b812e2ab40b383eb030200940798ed500321dfc6b2807b27d20bc42c9928b0aba16943d542f18302009404b8aad02ce0fac1788abc879b27c4509956f142d0bc61708c431646077c30e416783020064127867b02ce1ed43a4946f0e920bc438d8e05079a273c97a8412879b1c6c8e695b285e33de43cf956f13e1059e0c080250032093c33d816719161d2400c82f082cf2f7c05581670f4216ac4de41678c0a2902079c10f00320604127834d07160e0c1c48bdf015603cc4f689d91322400c4d540f38f4226b4a8e8e9e8157043400084c12769025e0558181004a006412786d3151e025c079804b1f9a1dfc35d820700f229bcac884510bc5025e36980ab0302009400c824f01e61dfc170809681e70e0c00c877d0e1203cc1a28773068d025e3698181004a2a3c00c824f1f9a059c04b85ad0f62178a04bc3cd012d059e3698181004a2a3c7e680790efe02ac3da83830032093c3cd853502ce1edc1214167a6361eb42d7816726cd1ed61c180250b26322c07d8a7310ce03c4025931b0cea3f32369c0190302093c0558ae3004a322c3da86058c0a1b4c4e4488f93da264461d89fe8c0b513c4478bcf0c0a1c6c6588aba8f6b02ac0c0802515c6322c00c824f17be164c33d8a4113ce26f44c587b506ae2d82571c181157b19ec00c824f05e21d223dacbd50b560b6c4e7956f138d16ae4dc956f1361130687a89d285e338ac5ef814da1ea51ba055c181004a130455e9137070e1aec0558019049e0bc400a807b0f6a0bd402485990b5616b42b284a308e62f7c0a68a0f07e600aa0a6cae32bb20532571c3552b82350487a87a113612af600c818115271d24302935b1f3e2f3c54989e326e62aee838898695271cac540956f13152a062328c4e8c0b276c4fa89f9194a25fa055c181004a0bc42608019002a01ec3da824f0cf602ac2d785e90c091d263a48a0e8f6b004c00c824f06fa1ed463e80ab0d76318c58b47b580322cfc57d8773a36a2e12260c2f10302009400c824f2d6213042d98f490b5a02bc05587730f6a3c6462f876da7921db47738f0725e63e7c3958465189e3bc23dac5990f6a230e1c086f88ee717a40c08019049e2f7c7c1867b1525130600c8181049e0bc400a8025079a599c26084fb09f216bc05585650f6a1aec34682070ee51ed69e495390f3e33a23b9c1810032093c33d8bdf0a3a432c2fa8a92879b134c1e646058c0a1b4c5498749a89e2902369ca0f13665764668460593a61b4c4e442f185e218147118dd10fed1c26323864900f11bee0318e232b0918161788181004a00641278d990c0a187692980788c0b0bc40c080250032093c6cc8ace879f3c4c2d642f18032060401282f1012e12c403c83cf0fee093c3028e1085e30f3c3fb83bd00320604012824f0d760bc430e96b127920574b5c876d1e0e1bb4659461d879e060401280190c390bc61e78181004a1aec348801905e21876ac284b100f2181603d8ace879f060401280190dd6134c04b86910d761c4c711828f0fea1ee486482f183020064127810d2d6254e478396ef25e5025e04b8c29192e1ed2144c48b1db1025e27e87492cce01fc04b8c928303174c178818121aa51cc37d87f709a635442ca82891d5218144614289830235442ca804905e212143db85d30df61fdc86a947309a61c4c14687bb0512093437584a322560064abd913b1daa310c30e92db2af234fc1e746fb830235442ca80490ba60bc486a9473090a1eec3db912b00321fac12a86fb2af6561418684b10efe01e40e28acf049235a4b6f46fb8ba651cc75488c31c221816841962484ab05d4145831507dd060617885d325222aa47a485ad0302174c178945916f62aa42d684851bc23d2430b84ff0a06006447184e30bd24a442ca88a90f761edc09b86050a4e19ec3d88ed90efa454464b83450fee02641de82551482285c5df89bc84ab00642b3859f0cf62a4c69c89d9178a4f8412a89c28c0b0bc42e9801913ce27b430294591bc21bea302c01913da279c2e9912b0df50bc600c82f113ce27b430286fb98e2277a302c2f113ce1bec4cb80772d790bc62e986fb003219ec17889a5148218142ca853f0e1201dc4c58363157626f4a3282d316c11c261788019148219ec50b85f51e3a174c30285950a7e4a440a78b7b018a0bc400c92d10e1201e49ed8cef08963bb470192a521b11816178801914821bec30296630ace163c50b8f9b0bea18c2302c5d32be10bc637d85d30ee6163c2ca860521aa230c2e9801305e1230e06a90cf2cb9181646187730f6e163c30285d3003219ec9488151029e2aa42d685e91dda185c95284ff1e3a4b4476c80788ee718142e986fb003219ec29f8b7b08b24a44754877315022aec55e8077155216b42f48f1c957b4b6c3c886ed22be4b3255dc38319de08ec3e24a818e362684927897700ee4c8a3b9c5d30a7e4a440a786fb02a2181438d80190cf64b449ed8c410bd2191c2258cef1c061aec3b98977249e26823b9cc91213e31d43d089b88c0b1bec2e9801913561dcc29f8b7b2522) (ReplayFast.packedGroup 6 0x271c4e786a908ca149c086915f195627440e68807002e1b0477184bd1b6a1c345778d911e92185c24587aa900f2e1c293846d2392271c4e784650af60f3c54887eb063a0334573895f13aa4bf465c47778a4e00945318645138e273c3548465021a228c47489950eee1bac3868ca90cae25ec85a86bb19e2201c6fc877f1e920fc425e80988eef26544e38a63139e1aa42328527021a228c47487f70d820ef47ba934f0eee406485a4f75877a265429380250c8a27144e3857b0a2200644e786a908ca075c5c28bdf1d2e568a1e7d585284212d41e74f578d521c040ea8caa8b03160403e47758c8a273c4e4810d0eea146c3bf8657139a2e1c37584bd09161b049f487aa9e77273c79d8fd913a93cee00c89cd1812273a791d67f008d302640d887b13ad219600c937683fb21940fe44c78e021bfc3a68c09098e2a925a0c6ab058a30242638b41108a0cdc3204f19833a49ba789c6ef1f7d3c3e2c786169e0f206c40a46778cee1dfa06fc57101bd20b63c8882c957b0a9455e4c818a4e32025dac7c71769373e3c88dce9def006481246b9821a1ae2090c3590241074e3fc81d29ba3316c6e84c478a8e311a778c5750c613b9e1a7900689cb18dc2724da5802e369264ec5f51939148e99785229d9f032ca3a407d8f5201f2238c36308e119b631b866c968f0c845a3466f833219ba755cb872d213a7e0868f2295c71cd45714247848e1af2452c79f1149133600c84cc9b2b1f346ca4bff8f3e2ffa728c7d3177d38c62c38ba29947052c9aa4a778d2659aa526c2e1149918663c186188e5f1e7c397450f8d26143a176c2e914ed0a8617082a082b31cd465140cb85d6056203cc0cb00f105160a280788297052c03c4101820201e2062c0c500f1030e061807882a3054403c40af815e01e2054c0a900f1029e053807882b30bb403c4099813201e200ac01502b1055600a81548027004c0ac4e2780260552082c0130209041e00981069c330a94701c31305cd37464c4896d13ee2dcc4f24dcb92c22564181895e824f020c03f8617024d370651385eb143508c69a08ce1046136c62f585111aaa18c42de8c929b4728a45108057142135a68b38d689b3316f46aa4d69939a2c8c4af85211b45359623d8e188c3f1a7430f4d3f8ffe3e649e34d3796be28825a7cb4f148d1816302899299d3278428d89dc99ab34f44f04cb39e76157264bc10d0a59324e4f581af12e52b16606951e82132b140844c9193e6258c91989b0988f4b0c62394bf0a9a2fb4072896298fb3b3c4b0897d06ba26ba638c90313bd318e4f88963156a26c2627ca0d27462722620cd651c6130a62ff89b5080e277a5f0c10d19a92f564e88a21106227925e0d2a3140d2e864e090df14352e167e6884b00f1201e25d8737100e56425b7c4bb1b212c8e7ab89c68e8b1d145d88078961f422477289d6960b0bbc7284ae38c8a241c6f64adf8efa0d1c0e29144957b03ec1c1804b1c4e064498d4abb819e17542a04aad809635c48764a9381a24ff2541c0fb154129be2ca87c492872aa46c190a50dc1221e31b8dcc909b03ec1c182e9009604ca3dac77307ce0ffc6f587f08ee71fd42ee8f7c82670d1409981312c86033c0d9476d8b2a011c2e98b7b019e577a384c1d70f22250a30ec6450e6a22246c98f691dfe1084709861709f62ba22adc5950f8510ee40d87be81eb1c2433a80f50ac10a961c185931f5e29cc24682a5033e10ec3be8b0e854b1d14152443b8b2629cc2468faf033e2c3c56f82eb05da3702164c36f1f6d0a96945855b1c490a1e0cf92b884fb009405d80f3172633c401e424781e61afa0c0c9f91506285a0a6c84d143503ce04b80f3008e006499f870f03021a44050814d03ce0cec60680be83cf28cc3c48a46829b0064023933f0cf605340f386a727de44aa0f3d4cb2ce5060602380f3012e00640568180829b011c0a641818032011ca9b86a6829b28c40238019148e4d0433d8fef25f2011c51c8019148e17a4af49238812f011c00c86bb012e207463240d58efa36c4384409781e616ac04b80490b1e1aec023867b087638e4127801918ba38e4024933f029a091c151920103ce018406a877d04fa11245f08181272e2a144ef8ff51a31035699f801918ba4e74755868b002a112c06a93ef0a8909f600c80831c561df43238be1091e4e5c6be868c829b053416580830552221c152414d84fa006471582c9050e36f43be844917c205349cb424f8d760e04127443b812e03cc2d581eb040e163c02380190cf6187462e876d132e10ec4d5476d8032011c2c7867b0da61874715876d12c22f644ef476d80320b4c4a58b0514951b4e7dc895d13260d944d7461d93822f044c98a85135d18164cb8407135510ee21d899c8bc734dc4da40978d76025c3df45ab8b2a16961c586f88177164c07c80ba81e703cc1c58025008e006425bc81d11610b9e35d8381151e0124127c45b17ae0a140f34181932e40544d5899524262672079c0f3008e0064127810d288903ce01286bb18ca025e023807b80322072023c181012e2ab403d804707d603cc0f0838725fa0c7c173926a85e30df41708a8f096e1dfc33b91d082cf0b947ba40f38302006403d8a92808f01ec04b85b7030203cc0238019099a283c4ba89ab065e159ca0f404781e6085c03d80190302093cb5882f102ce)) (q (ReplayFast.packedGroup 6 0x266a685c019133e1f0c40d89a919eb16f46a64cb9932e256c4cc8cb90032267c2f594389973256c4c98997180e26aa302c95b132e1fe4302889112ed031e8ec9679018d32de19d880482d305a40ca4c9982ea0eda64bc90300b932365f9805c99131decaa082d31379300e15a944297832fcc4c44b93843201725c2cea70852255c3a0868e96ef258c644899896df1f6c0868a3517822f9a591ccf512b60d744c94b1b8d762dda542c7f9132e3dac0014a5d8c8a33ba4ebc5e92471274e54289928817102c73e49c989b645624cac37b20cd25ee0a880b092bf13fc27c85ac91171e7c73c477786421e5c796477598b204041a086470d1d18263be90948b07255c34644c18c16181c01e44338f3e4ea216bc48b0195077e06885950c12426a0cac1df032a389a0efd4d3032a05520b1c1df06390586806834280bb0b5c02e89ad11160a9470187771392271c4e7846500ba0b5c4d6888b054a257c2c18cb8815758047b4405d8eee27240868161139e271c232857b00ba0b5c05589c70a221aec4bd89cf0eee27240b189d9003227348c98b911396461437689d72012274a0b1c9c5080e1e8416b80ab0d7613043bb810d1392271c4e784650af61a440b0865d1c1614b48c78775139502ae5918161015626549c888850712272c3e289c70ace1444219881b02c510ce3bb89c9103a006445e89cc8157222c21989d705ae164c3df881b13b21e841908bdf1916271417a8777015619145a189cd01762e4cadc847314b9222e3bb89c9021a05844e5888b138e32644e74433938a058421948378c8a2e123bbc9c516de2c6c16b87771f120a944ca89cf138e272c0b089c5106e206c6d789d88eef2c6c4ca8161138a300c4eb87771a09300e16b85ab12f62c6c4ca8c0313b2206c4e7909f13a6580430e4c03938a26b416b85ab12f60b1458d89951dce0ef43b68c9696370b5c58d8b23177b16ac5564b6f92be05846b2416382c62762591c9c712be05846a689c496370b5c5b78bbd0a7644dc65b897b0366257c22c89c716462c6a5dec2d706fa06cc024895f16de0b8418c93ab05162ef42b38c030d7649d48798bd69807271c288845912f632dc7ea4bbd86fa4eac1708319051644dc0f180170c4e362423541b386fa16ac098c59501a2012c09886091a1603dc0d94b6f85ae2dbc5de88a30a89189e1be82e1041a189a5dec37d138e14442c789cb0ace0b840b0853906324eac1459207232227325b7c2d71146150a593c36f1919228e1708a8f0efe191c03c462786862bec2c0c19b020d132e774807886d7151429f81658b2a08aa0b0c581139216dc16b88a313b2058431385cd0b76275c4e680470c8a059438684cb135a212c1b58b6f1b6a12f4a968f491e1d132e45189d902c2189c2dd89cd0b0227242e689d7090a05943f5876d12be011c16b8645138a16dc6038bbd139505962c089c905ae228c4ec81610c4e17344eb85bb139a011c322877f138a132c26185b70d821fdcac280cb077a26544d6816512f63b7c4e7416593b20b5c35d85ab03a23ae20b0c5b705ae056c2e785bf02c205944eb89cd008e27143228a910efe1b040658b87135a2f7c5938994914716044e485b7003227342de89d710361fc43fa9209139617ac4e388a30b2a257ca1c89c491d31adc32048a385ae16044e48019139a16f44eb881b138e16dc3f887f52412272c2f589c51ed258546cd82428c4f27144e385811392144460188a30c4e0112451c8a3125223a40f989ce8c4f1fe42c089c905ae2c8c31385710b56272c4bd804b054a35c416289ad17be4aa42204c038e4e300c65b91a2980717e428882d70b56257c5918c028b0316e42e48580808b17ec02241f38d52144481e81f30eb61ca442283369b3f367c3fb4df9970e1dfa55ec5931579325e5a189cc9813068c2774ae782022a8216bc9d1139e325c16b8019139a3b845738c09138e0e0400c89cd0f86163c6fc4ae785ae00644e689cf18122b9a6b2cd4d138d2b9e4e28ee1192e273c57380770b1e20dc3e1838713292b9e16b8ee1138e26b4573895f13a21e9400c89cd139650542908d649e4745ec91c4ee1938a25ec16b8c9713a2271c35f8f3b0f7e3ef42ca89cb1d22257a45cc7731172449276dc459151536467768e0f1dc135d61c0935285af276464b89d1139e18dca9286930e42275c6ba89cd0ba60b5c6c889cb00ee44ac7918459132a463c9a74d9193a2273c85689c685af325c4e289d1135a0b5c6c880771d73257c4e58c07980e2efa6bac9d90fa227443908d74992f00944e689c9139e271c75c85b9192e272275cc57b138d325e232851b192d2b9e6c889cd07163ae4573881b2156156c4e389cb117a272275ccd91139a275c2de89c513a2273c8c28837132a1e248af89c708b2372479789cb1d1a27226fccdc913952b9e4ec8d91139a2b9c4e84d9187160064012859526a632a62ca85d323a6354261bca6900492b9e7a28a638bde21963ce8d3e906f275c3bb8a86900f219476d477793ae2c3c00c8eb88b0327344eb89c7139e1aa44518929100e26542c089d5106e32ac0ec85c7186e273c4ca89c70d5220dc65581d90b6e228c4948fd10eed20de2db89cf114624a438085cb1fa20cdc3bbc8370eed16062938581138d201e2db89cd14c6275c29388070dd61b0423683ce900f298c4eb89cd0b6e) (q (ReplayFast.packedGroup 6 0x25fc4fa89db17e62664665889112c50016050851307b6206c0c580f519962c547a7800513c6279c65889dc800b028438b85131e0e2a541ed85e11036342c0c58eff01ea2c545c286470efa0ac49ff8c490d7617a4348824316d601e440d8ccb21f6206c665800524aa1bb4698424381421c5c2898f07152a0f6c2f0881b1a16062c77f80f5162a2e143be8c4905624ffc35d8ccb18fa0fe434887bd048620f48fe889d077a10f49ab82c50e9a38d258ac48b0cea37e2121c7bd061647643bf86750ac103d605087170a263c1c54a83db1036342c30886bb03163bfc6f2824315ce163c2ed87c3069a0e3407a8ba50a8602cc58a89772d7230744cb4b158142017438b8f0707f21a4462c83bf087a1d3458a4c5993c6279c3768b15962a4d5c61c4b158f2252e418083bf03ae25f2573c81b008e3f021edc6bb0316028438b851310363bfc54a86910c2e2b9c1ed8ac793f225fc4fa86711afa26621edc5130e2e028440d8eff152a185c0c58ac70d22028435d804707b6288c4c28a1f1f76267a1edc18b0d7654d405085130e2e3c1c40d8eff152a17a40c586bb0c2e0f6c33d8c5909fe012c1fc87a71912261c66789a106a22c541a887a70a420ca419380dd03d61a3c32386490ef604342ca8b39018a04b258ac7171629322634880a10a261c5c783881b1dfe2a542f4818b0d76185c1ed87a70a4219ec27f83f91b8e262c4d2835105a6322458acb1527fd32263c887a7031619ec6444dc78f4e148431c8dc712ee373e3c88cb49b8f18e437685111b9e23a44cb4d7d8c72373a62cc0a10a261c5c40d8eff152a17a40c586bb0c2e0f6c57387171e0e0fe46be8c59274d35f64d2898b137a0d44169966498b31c5c78383f918b2371c4bb4c59808e427c5c8c99f12b629ec4c94ae790362b1e00380d687b7012c4f88a1713063fdc50986ed172228041ed86099ede277a1edca13130643b484f899c83171c5c28980a110363bfc7838a95008e587420f85e1007a017427f818b07063e245f5870f0d7631643048ac707b627c450b89831fee284c50086ed17212b1e51189f3143e32c450143dba9ea1c3c35d810d07b625fc4fa89db13de2fcc2dc8999158e34321edc70f0d761a44288919307b6260432089dc8e1f02840238de30a221c3c4a4c7192de62524511470f944228548c98a0683171c5c050881b2c3a2a542f085e9008e1c3c35d83810f86159c6f18ae71d41038e071818a95cf1c64511909d142d1c3e05087171e0e107c1fc870f15ce01744f18fe913412b9e54a881b2c3a17845b2859911461afa44fca2b0e3228b2387c0a10e2e2a5440d961d1e0e107c02e85e10bd21afc38788a3048616dcb409255113e25f46a68958913f227c5f98d4d12b5227e84f89968e1f206c023859916ca3f02289ca411c9e4dcc37686bb0d22223a08bc9910a26163c4ff85111322012c6b88975107a01042c4889e81432b9c00c81170e362b9c00c8a4126e628fc38780a1267e35f42db953b2256285c29f85f50b2a3b869788ff49afb1e246be4ae795ce369e6d38a3e95cf2b9c99f86bb1dc230b69ce8c2d1e4b3bb49b88be98b7a2fa2787c9e10b7a27aa776d39d17ce4dc2770cae70d763b7e76f898f130a21ec4c34edfa67e19ec6cd89fd183a27aa6cdcd9b0b7a278460e89f29b373b7c6cd89e29dbf3b7c7708d4d08de27ca770c96b10f625a276fc04b1d3e077e1c481de9c9f4cd451d4ae79496091c7278ae71455393e38c8da69bc727dc38c89f89b4f28b443d8a229afb19ec3ef4ae790f62882525ca390e3228fa08bca4126e6291c08b8f251a65045e08b8691003229049b980f31322011c0f38a47267e19ec9af86390cb2556c0e68c432029045e573801913fe03cc4c880470e1e02844e18d7d0a8a14fc0598567149616544ba804106ba045a6bec019008e4e02573c01926e616dc00c8a41008e34cc52348a3914653fa497c83710960064554846b28162b9c0328eef1dda54ba3cdc2e91dc61e6a485d6a3147120ae98393be8f3733bc4258e3b02a20bb42d99083007a46d46d344bb89f61ba2042c4bb0ace163c2c982cf010a1e6c1978511125d02164f7896321a602144cc80b310562bd23cdc10d1e66378a25dc7db0b1e35aa1f8ce4f13fd0b3e3ed858f1b0e0fc4a9d871b059e0a6c10d805d0fb6361c668957087e31f6c2c7859307e20a6c10d805d004a361c2db810d097655c43d082f1000112ee2c780250f3612ec39c84c11b6a20da3cdc58f004a1e6c41b848b121512ee322868905121a1c106855529423ed21f8c7db05363ae410d805d1b0e0094701957108221e841f890f52a750fc614d821b00ba55c420887a1004a1aec3e385b70c8a33c43bf84c10b5e16b4b7184bb096a02bc01e83f11afa51c275cc0251cfb20740a942f18c8a1dfc5c38167097a122c3cd87aa859f1f6c2c7829b004a164c70182cf05e220748e242cf8b9226044b2899b06d21f6c48f821b059d2afe55f943d0b5e16cc27d803c957f053c55f4e799d5206326d7c9e72232265a163cd4d13f10a5e7bf89a284e71d4c3ad8273052e0b1a473c5eb0bea239a6cdc87b13c12bd61708af49b132f7c5894d0b9026205421085e0997318144cb895b134e264c954897725022662302c38d197226746858605135535963d080009a17256c4cb89990032267c685858f1f5a) (ReplayFast.packedGroup 6 0x39fa078cb050efd021e33d8005010e2cc407887c10f8a0a5c00c881b267e159c48f810d064a25944ee8d4d13dd0c963ef8ae485831a1c246855f1032066c95c4297800a021c598811781421d22043c3250676045c00c8087123e0b0414b933f1d6e155428f8ab08aab283469e89dc864b0e1c19d8019022e3b7a043c117067600641608243000a1c5c1448fbd064a1df43248339014e52d403c8aed101e1ddc0c6805d0aaa021c64989a918022702043d39d010d15566d789ea8673163c6f089c90a850c96002833b0582090c38b82890d0e1a241928aed0c2617843bf8fb5040a2e1c1c643258b1e0cec12180050e2e0a24a28805d0d1207ac08b801905820a5c1a6867b01ba0ce42aa94b504020e342c1832513d625f43778d9a864b0c944e089b719ea26c2192c3fb0649160e4ae9639064b0b6c19245558b1e090c0028717051237849fc85428a6b08644ac45138dde365219dc117052e00140508a47103a3ef40868d8717cd045e14b82430142001438b833b06fa0e1c21589ff179a4dcc08b8748885710ec40d8a951e0e3bfc5b885550b050cee0028243067610ec7ce858f15cd0cee00280a1052e26ac9b986ed0c7227fc456909f132207446988a0e85830a5c00280a107160e242c982c1087626ac4c882c7a13e28ca160c389014219ec160952b13550b061c58389052e00641608f2512f90b061c58389052e096414b801907120e2c160898517d23bb214bc0a1000a29044f3801914460a5c1c4859308760b0451f4297814229044f382430e2e19ec4b78297134a0b1c51f8f071f3a0fe417bd00500b90b1e00c8f0d05ed0a5e4b780a1148200644f38717070e262c162864307f23c1c6d342438142001438b8e4f052e292c40d8a951e0e1f041fc82430e320b1c19d8d0b0bc20174b0e8ba5170a0e1c29a433b84861c6450b80a11c9e090c38c82c7198a25bc38b829714962a542f48f9b1de10b1e12180a11c9e0a5c0028a4b10361efc00c85930b2a25246f142438142393c38b829714962a542f4800510361efc00c8a21058e16541218f8d1bc50b1e0508e4f052e0014525881b0e2e3c1c1fc87c112da2e9416383870e990b1e4b680a11c9e00645108717052e292c40d82c71dee342c4dd8a7b14290b1e0508e4f0e2e0a5c5258f0707f24c6214bc2970142393c00c842b0cf62e9428980a11c9e1c6400c8005058e25bc1c4939114de25244fc42c78142393c5d280190e3210ac1634297974a02847278019085628d4510833b12da0a5c0d78a150aea2c8219dcba50142393c00c842b0cf6341451a86ef0142393c00c80050cf6431c1c48a6f1d3d0a5e14b8ba50142393c00c87190dde10ac33d8d05218e36546b689d0852f1bbc38c80a11c9e0064002867b06760a5c1c38b311d3d0a5e5d280a11c9e0064215829686772e940508e4f003210ac002867b0cbe1c644c48ba50142393c00c842b0cf61c3c2898ba50e320df419d8b9313751c3e38c80a11c9e0064510800516621c160868828867702847278717174a1c644b6833b15a2206219dc6ef0e3202847278019085619ec5b7833b0fc9197e9c885139a0a431a215cf0d0b7a1c64510436d9a0a125c786433b8c22178438b8d0b101e1df45d2881b14962b0c00c83bd07aa0ed4487842b218e448444e42c18cf60db416090c712b6265c8dc8c8b0cbe25da160c5bd021e2c6433d85bd05820bde4d28d0513cd0b063c68be681eb01e468640a18ff2001405080f5058257642ca8cfc85831c6c29380a1147e1fe433d96231b524dca15ec6470c9201e207ac7f91c3603d47fa425d8d6e0b043828c3881eb1c6c05087f9000a207407a898b04ba40548e294651121097638d80f51316028415e8a3e81eb1fe4050881d0e3628fc19d8005042e054c80a91152bb23ef43e08a17180e0972050c04701420bdc2f7871b1dc1028602382f7000a02842f78ff50e3619ec537838315b9028602382f70e3657642dc80a1142e35549c240a1808e0cec050871b0e1d028602382f72bb23fd438d87f91c36598c8b74005800a3fd4002871b000a0cec05087a10ff61e7c4de8a17054a4bc2050c00506761aec28980f50142011c17b87f926e6012c2f783db03be40543c894d510fa285c76b838305d219dc43b834290fb19ec1528adc8a270284023800505ee0cec2908513142e0f6c387c2a51dad0bde38d8a2281eb0014aec80f5000a1fe419d80a1008e1e843fd879f0e36285c51189f9137a0a9443e8e1a81eb00143fc80f505ee4052289c71b00090f6e51185ef24a90bde050800700ba0014023871b144620c47fa418b9c461e6207ac00506761aecaec871b13161fe49b989f9001225bc17a80a1008e03d415282f681eb0014aec80a1008e1c6c5118a171f36464a002c0a10e2e144c40d8a951e0e3bfc1fc818b000a03d430b83db142a26ec7538007218e34ac4b6870f000e431c51a914d260a227a1edc0a1000a1c6407a8a17008e288c6e48de281eb001428980a10e2e2e9440d8d0b00ba062c44f80f52156332c86383db17812e964f3871913c92e1638c898b120626f23a6c89113110f6e38c951081eb028438b85131e0e2a542f082a70562206c68580050d22012435f807715ce0e1c12281cd01ea090eb798a0681eb378c44f92e715ed001605087170a263c1c1fc881b0d760f6c685805d000a)))) (q (q (ReplayFast.packedGroup 6 0x27fc09a8a1d0ae20964b0a8efb079e0b2453082d8879f27fc4c889ed2c2a17a435b85d3111e16b43758aa9079d11e64c8818712ea27fc51981d71bfd061e0c389c308f22ab44d5899113fe1adc4f682c515a209640c389c308f22ab44d58595026a38ac50e89ff0c8a28cc3c88947000201742638a291dd62b9e0788add8a8214fc067889f9522486a263c6450b2a174c55d876d0efe35445489555089a2c1223cca0f026a061c71589c313fe28742888a33232628a410d805d17be27fc4c886b713da0d5c4aa88cf122a2d1c6a0888f1cda07c423c84c688db227c772418793fe061c4f6851104b2264456e8a4714662b9c2db88d5043623a437586c108da283c4c887f7079e0ef44d58ef916152b9e0c38135143a283c086832f865e382a56ec9ff0a221adc4f68a330dfa1902164ca1d1476009452d41878cbe1afc12c804b03be27b44c889ab146619146778c8c826b061c1648a0f026a0a94352c6bf0cbd04d64e1804b030e0b245078d71135627fc4c886a5148e27b435b82c5026a2b4651d8a3303ea0d445ca4135932227b416282591ae226ac4e18351026a0174520cbdf04b504d632285930f6a5144038848b24722ecc605819d0f722ce470981351132215e0678a908d4b012c0c382c9141e35c44d587db128e270a2d4c11d1541127659e805c8593149c0c3899104b227b455e89c306ae0b2446a821b004a0bc402e8ef913560efc7c242c984b2149c08689ff0af628cc197852d10ae16a410d802505e24ed20c3c187132225d44ff85890d6e14441978fd4830f26444ff8975008216242c781870ac2037416489ec830f12740c3848b01962abc12c418792ea27fc4c88a3b0d4a061a24ec58f1482127491c8561033a47646c6449d948226445e48a3312ea27fc020849d2256176c2e88a4b8aaa291a24ec47313fe25d42c4849c94832904063c58f247215840ce80c6948326445e4897513fe061e0208589030d2746062854093930a04372494793da291c4c88a3303ae251a4a4c6e30dce13f425f48d78e2e02846618686915b0ecc20e841b0079227e10d87ee8e1f276c5a189b08c7f38ac3ff4613880e2c4a24ccb8d1a6d096652082590932291c0028a3310f628a4079899113fe1aac849455590f628a224cca0f008e126451d85550c26264403b863e8c27290451d8047000a184c31fca1d1e623bec8e389fe8c2728ec31f8a3b0d3e085c2ca804b1fe6270c5418fb109de3a748394555893228ec0238a0f000a25d42aa807713fe28747988f548933283c30989ff0d76264434880050931184e023800513da15540e885ab13fe287477d943a85530a145eb82a9117d15564c8861313fd096612c93170a4e235400289ff0aaa1c3c46b45558a4e1552387c9ff19162644309ce6d13d9096652092c504b10db650f896b14f626e2137c08300fe185c74a42598032011c523424392ea15d49f04117952a0a1c7834087943628046d48a12800b1c5c0028243010e045c309826f003209644f88c8f13be0db44ce870f1a9a259a1b6c9df14360b1e33d836c84b31c5c0028243010e045c309826f00320b1c44f8a3f13fa289c288870f04b2464c2d58a0c8e1f0e24537870e913f0b1c12181170c26006444f89f913e61bbc72c810d0f1a16ac5568998913f1c5c12181170032184c002808704de227c1638d99115a1c3a44fc9e113b63c3c6aa42c7913e1c5c0028243010e045c309826f00323244163874913c10b1e08b80190c26021c38b8005048609bc24b82c70e1d125e4fe8dc11d990b1e44f8243022e184c00c8c911292288c4db8969058e35a44c28a1f0f12125a4a4c717000a090c04381170c2609bc44f80190e92324244fc717000a090c04381170c2609bc00c80a10ec62fac79b889f0a4227844f98a27144622b44b482c71ad2261424bc4971cea267c1de838701aa35b2456ca230dde27cc28885ab11d2261244fca171436323c5f3426f952a10ec783881b0bd20fe40cf8617010613fc3d880d70d1a192400381eb04222bcc137487d8ace27cc4b48c5113c121de5098791133909be2b3826f0eef27c44b38c5113bd09be2b3877712c22574137895a8eef1ddc4cb943913311dde69589af18a226c2309c1170486001438b8335010e184c08b80190e1d1d364618b1b040e0a142cc877d0246317a387c91f0e1e1d345118d55142d1d3648f810d17ce286c6aa8a268e1f27e44f78c6913f9184e08b8019010e090c00287170cbe0cd430989db12c627c44f989fd0aea06bc5b446138e2e00141218117066a197c02482850032021c387861312ce25a43a4c5711b611c3e4f3811700323b7c99f8c2c866b2a54783881b084a067c3e0803d066a13fc34646138b12144438b80050486197c02482850032021c0d782c7130626142c1c5eb0c610b1e2888717058a23a4321933f07f23c1a08bc087014200144f689ff143a14442b881170b06184c32f8975035e0b1c8e2881d008e3bec31842c7814226441638a408cbf0e0c5374613814227fc2c189910096045c4f68a411386184c4ba81df058f0b1c80a461386ae021c0508a1d0ae230522c1c117014227fc043851113da090c2d58975035e03cc22dca1d1df63bc2142c45b1636081c1c08bd70efa0d0c14290f28aab287428fca2911aa355219dc4ff15290c963be86490c8e01e45b542978b7a) (ReplayFast.packedGroup 6 0x24f42bd85b904450226498806900d6013c036804d00a213a46a7836912a21a7c10b808d011e022443c89191d2208b449c892d1a9a16dc6f087590bce034caef800490f3012c0ef422d86de24b2044c92110f2085c025893100d201ac027806d009a01442748d4f0d3e02242b8893909de08b449244ef8b2a3ec4277819316710226034806b009e01b4026805109d2353c34f962b0b2a24c4034806b009e01b4026805109d2353c1b489510d3e0224047892d2066127c22c84730de2158466d811d124a1f0c795881b12a921e6498806900d6013c036804d00a213a46a7869f1232162474889390b1e227a2b5c10d1f8e24d2266c5ef1fdd0da6034806b009e01b4026805109d2353c34f8369205a25521b4c36912421f6c10b87f91a7216f41118931009613321b4c217126201a4035804f00da013402884e91a9e1a7c116892510f20da449a8abd0ad50da6034806b009e01b4026805109d2353c34f893106d224e42b895ae86d301a4035804f00da013402884e91a9e1a7c116892510f20da4045808f15063ebc29f85e90b6e18ba43cc06900d6013c036804d00a213a46a7869f06d224c417a808b123221e449a8589113f40cc76d962a90f302f481c436989d2022404585672c56164c2c78919126a0da46f3422d80d201ac027806d009a01442748d4f011a02241a8822c8ad724e42b595ae837b06f40f247578dde1d5a242c48512991b2e496850b87aa21e2274c485129a142c027806d00a201ac026806912120014046808f0eae1bb44a0448589d212122f3c3bd10f224b22aacecb0fbd142e2858951011a01b4035806900a20134047804f28da1bf4355875a8a17142c4a0451f8032207a285c645125a147c1b183570a15147e28f894d125a1aac046808b0aaa001c494844110f210041de8d39011a023cb05808b011e1fdc3f985b7103600fc2f7862e8aab1aac10b8ba68a3f3f64496450b924a354c49044e986e224b2266c57b0b1215c449a89191a1224e2242c04f00a201a4035806d009a13a4a36445b8c8a122c347855d1e32158216cc6450d1e49bc1a341e7aaca02c209aca33007e2dc4522403f826a00fc16c81e70b561aec89b87bf12ea07444f6881d035e27fc288845b04b335445548ad283cf28cc2428a3b05b2096401f81e713fe179c0158d51155216b42d9952d1dde0524574889f02a1079e5238555148e1bf40f38a3b0d2618dc16c803f005640da242ca3b05b200fc09a81d100ee079c5198637090a00ac3654485826a0b64519807714950b6601f8135141e133451488d514663cbc4ff418787160344833914914d2150c4a98d06807f00fc2ca897513da06bc16c89ff0b1e04d412c85110c8a061c3dd83811386116c015877f07e6291c8b38bd313b2151407884bd16fd0fce3da8484830f0b6409a825919e200fc2ca897513da061c4d583650d7601242938bc50b1e22fc93489c31c5607ac5ec4187826a0b6435d803f0b2a01242c7838702a6096440e8cf10c8a001c45f877f030e2e1c01583f287e31bf461c42d9807e16544ba82d90ace149c5e289ff1476296c01583f1039f17a49c681ce87e331444f642d9807e28ec4ff8527178a296c01f83f104b222e400385950a4e2f142b3802b1dd20b641708ee300f22bd42a287eb125d0fc601f859512ea27b451d89ff0a4e2f1446789551b9228a40158259103a0fc409089c287e30b848e2884b1dc61dfc03c823b0a8900fe01f89ab13fe0fc42c98a1d0a3e04d4015802504361aec12c86450a161dfc5c383f3897a3d246d243f1935627fc507813512ea3ffc0128eb907e60fc255fcabf097a2c1253fc6371425211e48688c714fd14c67af8210850f1ec414345178f462792197c2f5164625e41a9895885730b8448b90b91f4900ae00c813501e600ac19785950ba6079c51985ab1476291c37e915f08b21a4c15c93610c6e481c2988b4700e2211a197c0190056174c90382b90b6e28cc4ba8a47138627b437e813522ce27647d08d3d135500ae1978019026a0094266821b13b20ae42db8bdf13da25d4507900500561662197c019026a283c08685b704fa0cbc50e42b9803204d451982b90d7600942e98a4703ce1bf428b82e9108f2c3c9f74517803228cc09a82b90d7600942e98a470dfa174428b80f31096481c2938a3b13fe16dc771877f08d62f042a18339178a124c8ab8d770e2e17a414e884704c2054483292ab01612f0600c813507020ae435d80250ba614e49a94ba59dc601e215cc019026a03cc5d28019026a009410d84cd0c8a142c1038ad10d164fa424582b9287e38f42cc4ba5803204d41c085d3103a1f025cac15107712e169ed8e210b652dc630c89fe96df3d2430b85ac96d3532452289ff04eb1acc13a486f948a27fc30c8a32908715042a18d4908d50f7eafb87f081b3210c029886f107203641ef414382f205d40a184bd016127364c2899f1d7e27325a3c0c50a852c8600b864d12912c662e987f695a3032c3bf4ab382a216ccaf08abe88f311e43ff494784362aca447c6a71d763b442ff8189144d20266ed85ef19c2062451044c78fde086c5874479900230a45c643cf935e309458942c99df638ac40442439bd60f9c17482611dc633bc1dc864d014e150a0c3ca1d1df63cc41214135826a291c4c88a3317921bf4447413593da11e44d5818712ea)) (q (ReplayFast.packedGroup 6 0x461c0a18f488b172c14040858b033e053c1dd8c871945050e0a783b520a212d446f814300cd209e3ce90d1068d082e07d820b104d23760a885b291b3286496c85eb0032289246ace4d108a2df245acc0713c521ae5d589de90ab22d43714853807e3beca874847862a0c4412643d387a6215232bc99d0a42267a1aec86b140d0cbe53f8a1484ef119457b865704ee214a195c32f0656258c4b5895908f618dc82e432b85a603941958cbd03ea25fa196c0e506ba0cb2026c04d108d036602680d884e70134139402f809a00bc7b841f3805e01340f948cf809a00bc5a04337809a0cda0afc02f02bd0896017804d04490486026812090a7013442943c1805e0f02262c02f09891436017804d0a19037e026802f01bd20b6017882c913f00bc026903c912b013401795fe827b00bc026813c909300bc85a4845809a3a020d2c02f009a069241dc02f1f4d20be0268fd0890700bc241401f805e007a077c02f009a03ba411c02f105d1f9e01788228edb00bc0268a7c8eaf00bc02688488d970134017884480a7013402946b3809a2a8a350c04d10751a660268aca8bcf3fc43538c071fd51606603895a8ad7239c4ef455398660172198cca906611546a80899c8a97159c52891491d59142e61784d1164113fe1a38581068513a657d917d084e041a242d48113a910ae37484fb1add0fc60ca8560825f030cb01812e806b580c2af403383e207ec4c440318f8e34d2017c02f121a23c42c386b3180900be478802f11f200c401a85710066245400c88fd0a4217ac2a54033805e23e42b88031006a3272017c90107e22414019802f11da23c4354842b054a322c472955311b910ae48088f10d5210ac46c44498b92131c6d4442b8b1230121f8c48508921e94472890109d2237434c83f1069a0df47f388e087e31214224879d122a006447e83f111f210ac59788f50b723cbc47844e9890a112421583f111f21e944728f87006a0e045978f9f11e2144469688f4890b243401384850ec223c43509580890b243413a88f088571214215890d11e2161c60244858856243435088f0885710ac48a879d08932404019803516f21a5c478442b9202006440d88fd10f6244220ac4ff11de12421f8c3f111fa14843d18031006a17ac2a943f1803224542fa87a3006200d42a8857111e10f2e2dc8a0086d339ac501433b8966019a111c07f010222b422441179b5225aa046c08d1381023e8d58c9e80db251c23c406b85464e64371406980d61aec39a8cf10c8a2c6c344820100d216ac0368019123e191439a868708e6088c08b8019011e2254501408f8ff22faca7a808f021a191439a868708e600642a48f8118f61194160c5eb13e5088ea7a8a1b1b82270450687a71f21045e50887cb010d023e3b387a7136602366d489b880d71aec322873500da33c458d8689040201a400c806b18aa01ac35d87350c8a2c6c34481eb19e208040348019011a278450889b722ce017472d8d6d133d023603586bb0e6a191458d868919e20804034808d0bc626bc4da85bd1b2d023603586bb0c8a1cd46788b1b0d120804034808d14f6277a046c06b0d761cd43228b1b0d1233c410080690b7a29ec045cd4d13e102262c489f080d71aec39a864516361a1c239868919e20804034806d003201ac4b0896712d225cc2de80891a0a256a044c95d0f4e25a42908473226e159c2a7406b80d625a43e5897280d701ac50d8dc1138203942ba8d7e80db1a1c19d811680d71dc43b387cb142225a42ba854e80d3191439a8687003210ac14485e124c23bcc1608ac3085a164c02e9433123e00b43e683cb1a063f7a028c5e12269013e17487e6803b013400e802f15490136046893900d201ac027806d009a01442748d4f0112372449840899a72142c111894d0bce022449e80470ba60fcc04589190eda1654654921d0fd62dec56e959b018902260468939011224642ba83688113179c111894d011224741c5859507e2255420a808e87e3088c4a685e70b2a022448e881b2151023e034806b009e01b4026805109d240b46a7408b811a24e4045808f090902362748223129a022448e808d070e0e2c490891907e2254403b80250ad624f21f8c089123a088c4a6808d070e24841a686ca811b088c4a68089123a0234036806b00d20144026804f0bce2cc403b869112a224c41f8946c8bcf13a4111894d126a009449e85b9113e24c2285c95100d201ac027806d009a01442748d4f03122502274c4e90a16179c49a450b925a142c3fc8089123a088c4a686bb0b56074448c89390092301c15489248bcf13a4044891d0446253437c856700da01ac0348051009a013ca36893108ca1aa481944e98a16022448e8223129a0234045834d070224b427489248a17022448e8223129a1aec045808f12aa34e4285895110362bcc6328919124215ac7de8939090b1214778450b925a179c111894d011224741a683870a1624822f3c9311a7225542de85e70eae24d444fc08b011e15ec31947578446253469c8089123a1aec2d58b311232012449c8a7b050a24922f3c08d00da01ac0348051009a023c02787170e6a1d5c48445838c922d1a274c4070881088e1118783128112162f585f51a710da6045808f0b0508b63e7880284474074111932680b3016406542238d6624c2044c48509d224c40448935004a) (q (ReplayFast.packedGroup 6 0xc24324810d0c8e01e43be93f313d2013406a84a70a3e25c408680791ffa0c740f187070b6e23647568c948a3f04342ed8bfc894f04349f9830901aa09fc324864700f250640f08deb17f9035632386490efa0decab292430649013605789e91432191451e8649021a191c03c877d137e147c06a89d507ca449c462938f069a26340f1892328ee2e541fc804c81ab02bc08689bf1432191451e86490c8e01e43be83fb0a9604dc2a680d5063a4e3c1a6898d1c122c64026ca250952129c026454d815e26fc1fd87650ebe0ef41cc454b815e043446c8a190c92191c03c877d0ec61d7405880dd0ce63ff42ed854b0a9919ce06e810d0eba03541a68b808a3f02bc4df89e914321914324810d0c8e01e43be89710a3e02c4085819b194619ca28fc0af13d21924086864700f2147c4ea83e5028a231406a839103c237ac03391f70fed147e057893a84ff0c24324810d0c8e01e49f980af13d209fc2a285410b2225c42359151035e018c91787f7171e0ef44ea851f137e0fec524451f8c8e19243be810101621a0c28f815684ff0434324864700f21df42ed85d30bba37ac7fe91fd01aa0c7413f81e111060e4408080b10d06055c419881e8d07192432381010efa065c0cc834b0d061592441c10d22b21bc2184d3f3015e128c086877f05c62e1c47a888306120c3c47e8a1902ce07846f588f891fb151c05793f30efe0b8447a88d911060c3c1848b8705c6128c08687630eba23e46f581e123ae39ec58048f9821a1514ac29597089647a403386fb1bda207a47acb87094604342ed84690a8a14fc3d580d11fa5220e3bf8b8711061a2c239848b015e28643b1875d11b239ec2a44883a7e63ff4441831f0efe02bc0f589e9069a0b844df82e3163e2752441c0af0efe0b844df82e313aa2e1c25193f3021a03444b888f51106286247ac10d09161eac29d883c91e35174ae14581932616044ce48ef8c2e00f4a08881691cf017420090111b950aa66de8ef515d903ae07580af0552521c5e7810d0d22239c03b887713ea1a742888a2b0b5608044b58049049e26e4476c9e3116a06bc01f8ef100323e02473c7910d522662472c9e9080228643af8b5085530aa407548c18bd217bc6398a248553047c08682a900ee2f3a154c691021a230447285950d262f3c024838718ca206c01f88e70d52276c4f889f7180e0aa44d848e78d52258a472c8c10d2210ec3e28b17172e00fc1c48acd11ce239466f48e78d56260a472c6ab180e25e2460c8c11425238645a89b891831a444f1800700ba1d745e78c6510362ea451940eb8d2204341f0878927e64e7407589b9179e0e1c5988a6f029a25ac3c481ed27e521be0a681ed916a29ec01f8019143d03ae9f9939d179e1e24086869113ea197c024837d0d3a0aa4515404d8eca1d74193832903da07c407480eb00991e5646c8ab48ce72d2c4ea45e78d6e27c22c5c6b7192227c224bc96d144229ec4dd43e194621aa44fe433d8a8e125a100c2011c7102be0579306846b109411a4163aafa2d62057c783015e058c1f0859f1f02284c2db8d7713e9058e3c1810d015e37ac9f385db1ffa16dc3d489e3067a17a408f85e70b16034437885910aba157c2259603170e058a2c5c78313c6261c1b887a9023e162a2f3c783021a4f9c8d6896b1d8a478a19ec783067902be3c193e7021a02bc8ff896b13c63b141b985b58f5223022c5cec50f6502be1f0859f0f063e0405744558ff25a7c7fc8a5d145502be3c180af0dd60f8452a878313c6284c9f387630eba350c06e87a913ea047c5f687950f6628ac4c3835b16da26e20f3c1a7113d02be9f383e10b3e1e0c08689e3015e16847c091ff1fc102be3c193e7021a278c5c780af1592079c9f38d530f524f9c2a5878314260fe408689f5023e024c22c8d730f6628ac1a692750649079e8ff896b035e38c44fa40af87c2167c057878327ce1fdc4f183bd03ce561215bc7a9056e1eca0f3c78327ce1ea4086845508d22e1c4fa811f0b0e32844b580d10f660d341b8835b0636261c4dc81dd03cd11569f38783021a15140688fc512d502be3c193e70fee0fb41de8b8f139e1ea43b2875f026e055c0098015032a01fc0cc8197015e1154a4484f115920e62278cd531e6a20641a583790d02084a22ac9cf0eca1d7c7b2839887c34c1c3c18a1f021a4f9cafe80190f52207a1afc1511709072e0028f62828701fc0a78143002e162c0e582e3088e067c2da84550efd072e2c58143002e053c1af87db0ba6011c2d7868503950d7e2c58143002e053c03f83e109e2179c2f48685003238ac1af803e8bcf01fc0a7858b07c213c400c92e1273a050c2d785b50b6e115467785551c5600fc51f92f9169e08b2278c4c1186248e21f0c58b0286053c03f83e1098216bc2da8c310b6e1154677807f09820064970939d164a157407c85670ce613c22c5c14315c212f43258f49240e0984a2b828f21790f860a18017029e01fc1f082e9083a111a1f0c01907c1126e2db855487c3126c9b78a4511b2290ca849170824b049408e85428287053c0a185af0ba62c14a76905100320f842c5841d033601c43bf80b10c8a14e4062855f10de179c5b343e1829e050c2d785d329da006458290510b16098411183e1273a0ef420e819b0b6e00fc03880b10a7203145ed888c8287162c582819f033a) (ReplayFast.packedGroup 6 0x3fe9f9810d0ba6128c05785ad0bd20064522804d170628da026c0af009a521c02680ff021a4e741b687b70b2a0fcc2bc83da87e70fcc023436d809a03fc2c186bb05ca1c4c162939d01d6128c086836d0f86206c01f854b0a221d6438b80050c8a1604370458393ea1e444cc454ba73a0434569854b07b61e442f789f52c2a25aa1b6c04d01fe128c9ce87b906da1df435d8583071a16142a680050a121c4c17280eb0ca63a1c3f9471393c61a0e3c889968ca74e7408683bd0ca60174807921d0bb614fa329c2e50ca61e4437696b28ca7429c4f14585821a1dcc3da89531522299c1f74583821a4e745ee858307b50db607f804d021a4e743dc8bdd07b60db42c1c3830af315e43c889f512d6194c4f145799332256c329899686db03fc026939d0d760db41c6454d934a1e44516436d821a1dfc56786470b06031417cd1590bb61502092c7351e3d0136086836d01fe1aec026812511461edc086858f0a9a0be42bc454d821a57f445c922f0dd61a0a1b6c0af024a27ec02689710ace4fcc4f4836d12e231444f4436d815e043425188c1148a00641b68a2481ab0774a0c404d824a04342ca93f301fe02bc092810d0b2a1644251854d0d8603442c2804d0efe0b8c5c388f50a8a112c7fe958515c60e14389404d821a04942c8859501aa01322c2ca45103e1fd41f288e513a9153608680d10b090d7e1708994824b03fc08681250a9a0d7c06891490b0b176c6f58ffd0d860e161c291a486bf049407f80af06be286458a8561250a03fc09280af06be28640868b15107a15321afc1250a8e3ab42c285470a9a049407f80af0fba0b8c1f287950cee0d7c6df8115883e04545ba4795815e04944df854712e21d8c3ca47dd815e0494251854d0f0a28942c2875d1a851e4e03c85408f0b04342e9952c8b0b02bc092897101fe037407289bf16da1b0a1afc10d0ba635446778aaf0c92191c1af454da7e6049607f84a3021a1aec092854d0b0a16360d98aac8b0b0434192858511461dfc5c3848b0f5611a40634585821a228c192851f1ada483a2bcc03f029a1d8c2c2878912e627f497c8579174116164b589b913ea4bd4788454d824a1f0c07f86bb021a0c9402584a31036077c2c288a30a9a00fc77d80071d11161608688a30efe161441e412581fe1aec08687b906fa0e2409295fd117248bc3758683107a16347144683894e00140758683181a258a341c68313e229ec4f9468381d63032329d61506db16846a64125871203fc35d80eb0ce6049213fc51111d904961c4897301fe27f435d898f13d628c4075865281ff03ac13f80ff024a0db43e29137071219cc4b9898f13d628c44fe86538a22190432991688ce71e244c389e313ea144432087dd1735147e3c489b910de25aa1b6c27f01fe04941b682f386fa04342c7814d0b2a0cf400c803f05e61e24470896a86db043413f85950092049407f836d0a3e006419e8597117d0cf6086858f029a165419e878912d607b44dc451f84fe1f0407f881c86db03fc092827f0f820434451881d05f304342c7814d0b2a159c3b18019067a1e243c942f3903a471462e412581fe4e72039c073159d03fe13f82f901fe04940e142e5930e1e444bb41c3821a070c43b82a90f8214241c6836d07e603ca154c8770a12206c01f83090f2222d44b541c380ee0e345984125821a09fc07f82f909461654537843b0f7e00fc179851f0ce6176c2e98deb07b617bc172877f10be1e14245846b168e04940e1947b055119ce0868595225615043fb811d0ac2122c062846b159e0bbc708451f821a16543f4912b0a82429408e848b0ac10bce086827f0b2a1efc07f82f905e6147c2c0c7e91d922a4228fc27f05f203fc0868595087600fc43b85f505ca16ac2c084a30a3e0bcc3ae875f0dc214e638b847885e704342ca843b007e21dc2fa875d05e511563fb82911bd50b9601f875d0ebe0b921edc99f0f22287a07fc27f021a03fc1c48a6e85cb1914ab340ff88aa09fc2c6877f02ce09fc22a858d0efe2e1c17c82e51816112c003805d021a1d7407f854501a60c2c18687c12bbe206c0028a89007d03fe13f84550b1a1dfc08680ff061614e43e240ff821a176c7fe84a304fe153422a858d0efe2e1c17c82e51816112c239800701d61d8c2a185670d06206c3dd87e9007e3bec18f88d701fe19ccb6686ed07b51a0e08688b9245e1bac00285b701d61d8c339856b1d06022e04589668ce73034631458d821a1df43248647064a01e42c685db1bd611ac8fe87bb0a85163608685410a8a1eec85287f08b03020c3bf80732b211536003810d0ba6011c2d6851f0c8a3ba466c445584fe001c251810d00ee08042a684550ba603cc2d6864519b1115613f810d000e0be4632881b00ee11522a6c27f18ca206c0868077000e0be425184550a3f174c5b74455807e1d7467f42f984fe043432f82f9000e228c632927516da012440d88e318060a1217cc27f151e043432f84a30eba147c17c8fbd0b1e206c569803f0a961e444f1898713ea287c418805d08aa39b22a5c99712b626644cf85ef2c290be6086827f0cbe2a3c28f82f9132e3a942c6451f8092093a17cc10d0f22278c32f896b130e27d48b482f9173514264dc879113250db61b687910a11129e4d7895d0bc658544d843098b02265a13fc27f015e521a13fc27f015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e162088d36894b42cc40984a5102d0fbe3f887f302f238441f78281227225223b2c7ab16091d8e041807f0c2d1d760bb83ed06311d563c48dc9143d1bce2f589688c0b26c44b1916713b5152e7cc805c89ff17a42d88efa87e70fcc62383978ae2258a179c9c10f1a264a10ccad9154102be4fe878913e9015e1798972809b4cfc0028c0c805f00bc02b804d015e4e7410c84ff06fa0e5c4b986050032289c4fe85890a9627aa302c6050a1103ae40e8b2e80af00bc9ce821909fe0b84057804d072e03ac3c4896b00ae16163c480191d8627d46a689e280af1e24284939d021a00fc02b814d0efe0ce42c28ee9174913fe4dc878913811296252873b04690bae17584fe8d07032c080914484330864017939c89472a5c5504219815e00bc10c8397009a043428484a3070e1a0c3c489e312d627d4379858f26a600642c4854b143d1a0e057802f0432128c1c386828de738740a64683805e27ac1cb897313fa013428480af0b12181400c854b144d19ae26d8653a03e031a302c10d26a6163cb56458593ea3c4c516454d8ec61e344ad854d1339128e4c78789130d086610c802f13d608643c489e2867b30344fb4219805e02bc02680eb0432001419e8a3922ee28d219ec0eb043202bc0028584863b1d847f9850885e71e244b54219872e00bc057804d01d6128c3b082f30a12086460c86e484330c843af900b007e006419e939d042e04343758219146238bc38b86e90efa192c32680791c120c7402a854084334e7410b810d0f1225ac10c81ed00ba05349048c208a1328ac3c48a3885e700bc0578509042e248c162939d021a1df4325864d00f20c7468683bd1226017460f87bd05e51426017939d015e085c1908397009a35b402e9403042e0c843c686051ada2e4a1cbc02f015e0134071413d846a2034407850481c74e7408680d101c616542a0854309b645643bf82e3071229bc534836d0bca47ac0b9960c81c704349ce83890d7e29ba017c04d015e00bc071813d0d060b940868713072e206c3da8f8900ba142484389030cd50e5e05780e3009a04f401f86530de628acb4f83968de71e44a0d4683815e038c09e810d0b2a1d7c03b90a910ee206c01f865316a119ae3c88a2a827b04342ca8bb710f203fc8a440e3815e00bc026876301c60fe409e8653007e206c78388170e7a17a42f088770cd61e4442f466b809a02bc01780e3027a194c01f83f91036205c783873d0bc221dc2f4876314561f744b54653815e0434017871307f201343ae875f0ff211d4203850905d23a146f5879b07b617bc3298a2b2d3e1ffa329c75d0ebe1e44a8a447580ba3d942008682827b0fe408680071172017440d803f1e12533c7b28f4d22f9038e08680af005e0134251875d0ebe038c45c881b007e2d7c09e43f38aea311a09ec00700ba04343ae875f13ca4edc418858f0f0a2882071c04d0ca602bc07182c1021a00bc026813d07e60e5c01f8f07102e1cf42f08868872f1d743af880085831c5c3908f07007d04f623a80ae81c702bc3ae875f058202bc3ae875f01c60434057802f0ee61ed41f9804d094604f42ef8a9100aa05d41cb86e90c96495a1cbc3bd00ba1d943af83968bbf27248e5413d821a204409e88688a9b3a9447b44a5a82610ba23ac75d0ebe0b0640d80e396be00fa017c0af009a043402385df10361e5467583f90582038c375922f0cd615341ed96b900ba1bb437988bb145600bc4f142c1821a16545db914d1f121534172850927be194a071c04d015e177c3ca81f709c633ac1fc881b008e21a4003805d1d4e2d942b3886f015e159c002804d01d60f0c07182c11ab617ac51040e381c63a821e1cc0d13e1038e075847513e622ac4ed89f912c612940d787550eca1d7c07183c3113d21be5158a131f0211d44fa48698ec60f6c43b85eb10d21e44515896b226627d2434c76310bf256c4d187dda266160a3cac0af0bbe206c026810d00ee1de635f8fbc8e5b1bb44f1466b821a1fcc90b87f08bbf02bc2ef872d000e011c02680eb007e1d745ea805d021a163c00287610cd611cc2ae85e91f311cb6057803f008e01343ae875f099a0f6a329ca2b0f22268a2efc0af008e3bec026803f0ebe3c72254d0bd0c3507de7348cea827b3c8c576402f8ebe00bc44940f58ae211d2057c0af01ea521a017c4a5095203ac3b0875d027604f409c802f0e5a07da2bcc6110abd03fe0688deb0fda0e1207ac0af01ea4fcc07f8a25009a28dc0868579235a28646e489fa8af302bc4f480af12e203fc51289fb1dba152e28885de851b45442a240f5815e0a344f48579131a28bc0268a3701ea21a43be898d27e60434425864b00f234341bd89710a960ef47d1454b8fee382418e40f5851a02bc2bc877d131a013451b810d0ca61c642a58a3d0722193432580f4851b02bc4f485790efa26349f9804d146e03ac251810d0ec2176c6f58ffd0ef226fc66b8923051a3fcc38b87190dca28f23bcc0af021a4fcc2ed8ffd0b6e15e43be899512e235344fd45799aa604349f985791bd602bc0268a37131a128c32987170e3228f445c86e10fd62a442a580d307223b4a329c0af137e013451b80eb0b0b1d847f94579815e26fc4c680af009a28dc0fa80eb09461d843ae8ff30ef21c5c483454b815e04343b1914913f6159c2c88a1911b22fb21b6c06519e5) (ReplayFast.packedGroup 6 0x336005898506de0d8c4b48879133d024601f805d00be26dc4f08091027e2882048c03f1e020174005898513c20b14048825b133d02460048a03001626140d9809080bf278401f80091406002c4c28321080e017c1ed8aad012322444b4405f801600fc190898513c20d5c24c87a1143e101c6528a230c8a0b140048a0300be37ac3868891087a25a41de8aad139a2a6c130889917ca0b340de845480bf002c01f898513c20d5c20389e10016261401f8a1f194a288c16280091406224421e8969077a165476495de801300fc0058985001226dc048805f0b6e0464003805d0822069c4f08891214e25a41de83890fee577c38680cd1da504863d0840a8233287c3c785b701be002c4db8985133e0d444f08b8d058a2eac311844081bf002c62989b7130a287c3b78f45000e267c4f081d7058a3b9c1de8d9e80bf287c02f87710231017e01f8091001226dc3d0852701be001c02e81210a32278402f87850b264e4458a855d0bd2104a0d3ca1f144600148e689f28243287c08ccdf513e5037e01f8009171a037c4db800b130a267c1a882d30a4e14645b085931e4d037e00489b7001626144cf803f143e1e3c3d089cd093227846528a230c8a2eac43a85e91df625a42c98d7901e10246513852708da247c6d48a1e8013149c0048d6a810b0214a03401d97f23082004c01d007e0024433800700ba278402fc96900163ad44c240538afe2a02004c01d133e27cc293800b130a287c0048abd12d1007650f878f007e002c4c288b714223bec3cf89f308ca1ac42888c75144600744cf81d713c20d8c88f805f0172190419b88490cb9007650f8a11215a2984510400b93e6007402980910b6e287c005881b00d204640028efc808b2a3c127400b93c200fc0058a030122171c2e58a1f116e011405ac5f90bf607ca022c9e100a61aec02288d312d206bc0058a030af62e8a022c03f0016280c2bd801d0a22287c354846513c202442e385cb021a085c45b8a111df61e7c63a8a2301be02d44cf8007008a07cc7a2884081bf014c0278f011e8a2d4205ac57b0a22278445b89b7171a0b4c1a7822521de183a029c01d143e2884349863713c2002c501810d012216dc10b88b713e6119428885cb0b8e15ec06f881b007e1c8477e86eb0e020cdc3fb8053077a20e457b8d41094238cc0db8477008609dc05a87e681bf007450f800b1406119408680910b6e21643f8401d8016247c048400b801625a42d58a2113e6287c00e803f215a06245088077144d0076005896900ea287c34889f3229a206c51386fd181a002c4b48075143e453440d8a270dfa02442e785cd13c227cc34885ab144216dc10b88b70e2e00143928723012a284400e85f7113e30e204ad12b1bc22a844a18d83296d0076288857108f618c424f81a7008620e43ab400b821e02544f980df1442002c1c38b2f0f862844437803f003a1c5c40985e910f900766ad8a1e8017287c06f8a21012a27cc4cf800b07022cbc508886f007e00746718d5a8233287c37586fd0fe2289a00ec3f9083e0bdc4f0400b87b6267c50f89f301be288434b86370b12043c04885b7042e22dc4db85110432284400e84c91ae6116400580b30a89002e1a982d300160c040d5865504e500760d78511136e0d4c34b86370b12043c7608a77099233dc318822f035204642fb801c81bf02544f9810f02a61aec1738fbd13c226dc5088c07007e01a450f8a23000a473204ac10f01be267c1c38049012a048435d927517ae0a9c45f4121812a037c4cf89f3012216dc50f8a210c6e1a5c0908a11058e289c3c484e928320734722854489d3288406f899f021e27cc04a812114220b1c5138a1f0c6e0b846d18863000a3b8c03c81ff09d1048650f8a21012216dc03b912b144e11649814095821e02442db80950242284410cd12b04323782090c9f3012a28844db88b702422782163c81b10de00fa04ac9b701be267c1c389f30d762cc45088095144e001c40d805d007e39444f04095943e1aa445b86fd012a278206fc10f05ea037c51082e710d228444f089b7180e00fc40d8069058e289a06fc8691422287c45b869310de00fc40d8a2713c21bf40d780df13e521be50f90ad13e521a604885b700ee163c8958de1144e116405988691442287c3c886fd22bd21a646186f9136e0d348ba89e0812321bc501809113e645344348968812321bc5018a1f0122289c03b881b142200fc77d89e11b2e25a42d589f3215a2882048ca1f0dfa024466a899e9127163c89588779d3a1792048c86f14060e1c4f9809100ee2cc44f08d4d12d2077c74680d11b1e08fc26d85e502f20c7a048ca1110ee024451380071036017401f8efb13c2220e3cf84128123278450f86fd10de280c0488a210b5625a44f986a9116e02560d780de812321bc50189f310ee0e1c50f8637215a00fc40d8a2713c21e245f3886314461c5c44187c51a9a25a40ef80d1047e025418f809105c6254c553488390de280c4f989e10b2a394a43bc86f140627cc1c38a1f165e22c45088a2110ee289c45c8a23000a1bb48ab4877943e42b401f86fd1aee455c2f48c6690df39cc4b48a1f0f1e27cc2bd846510de288464591ae90df287c8aa8a110b26350465d84731c8d21a66a689e090bf11cc64e449994421e7424c47dd8e4239b2252c0fd09491e566c982871111)) (q (ReplayFast.packedGroup 6 0x31a02fc59503e201d42d580bb06a603cc771877f0476017a1a9c04d046102ee0f885ab009a08c40f8807513fa16ac348804d14725ab43be8a3112164d042ca80f301762df4239855d258e33ec49594b286032d8c7d741f183e20c047c441f1931e28c40268a47138207c4a938a38865b02946b741f193822ab44d4898f06a228c49fd939d009a291c3d08595119627ac5a794f3058a4f2c3228ee701e20f4411381eb03e2116c50d8603119d0c06026881c85f33a8c50642f7897e1b9216cc7a5194d09de15586ae825f04bc3258d6c84e718dc7f941b98372084a12fc41f0e21041608296791d55013602689fd0032002c139801904be0bdc026866313fa28c43548511058e1d4c04ac58f00321bac99f80950e761cf401e85e1094648e48958a8b18262fd41b68ee91ada3db204ad33f0dd6006404a82770b1e0b6217bc91f1f950b1e00287170032163c04a836d208e0b1c16cc4db09a22a2c2a186e11dd2192c03c42c7800a1c5c00c8277912645644a1404d947227f451886a904ee013214fc7411f7a178433c923884ef097c4b989fd00d2263c0208a310d521624288849f08e62f1c0f58b2713d5097e4f589fd0032097c086891f141a15ec572425f84be28e413b89fd0d3a013213bc25f04ee0a6e14d83390c961934062429b8536250c2518fd685370064449912b00ca134482386e129661cec2f0803d01f22bb213bc9fd04be28e400c800b04e7370450d8521238d097e4fe851104be16ac2ca898f009628c45e681df1352427c51f86450e6a250c32086eb02b214fc00c84d110ed097e4fe8a0d0af6006448f810d15c909763b1881884b701fc2118446849f31ac35041ab843619146fc86d91b6904c673689f080f701ec00587cb1f021e2437e87df03fa06ac03d800b0f963bec2b58f81150e3a9435586fd0cb61f6c2f4829b191e170c2e2825b0e2e20641fc824f195e0d341ab836f0bc604c4379424f80f6002c2fe860103fa06ac77d856b077a0f141eb822500ba1a842f182e30d961e9c834829f049d096e0fe81ab2a7e15aa127c32d0de508be0b5819482d305a457a4225877a0f1457a805d02d3107c5ba8169167d07f603d800b0bd607f43ed809083fb01ec7c0807b001607f42d08efb00d234cc11241fd80f63bec0348225000a1f6c7c0933f0c721f2205bc6bb070248b410388c3117e01242ca81230e9a20341a4407b816e1f6c03d41f3837a28520d5c1bd130502de0d586c5000a02dc02e87cd03e615ac8b18761005e1b220dbc82303f906ae2f48225035606dc6c98efa836f06ac0de80b700ba06dc2b58019007e10041e287c1069a0f74657896715e6260a0d5c1bd0fb606ac35340b783e606dc2b585e9045e006401f80b7044a01c471d85b725ea1e2464f40b7845e006401f821b0f7e1f041a681bd10a206bc12785e3238a0e044ce8983058a02da127c71b0f8e184a117c5e91df600e440b8813084623bc39d8225037a285470689f0844b06f450b41f38dfa284c0dec5f50bd600fc00c800a836f06ac01f81b70dfa4bd20dbc03f0bea3bec348856b0bd206dc14e86bb130630ec4f841b7807e17d477d87db0bd206dc0388e3b0b6e1a9c0d38550836f3bec01f85f50fb61a9c07981a72d7506ae2b581ab00ba006400585bd1b2a1bf47c041ab8032002c2f585e9102e204c21188ef0e76285c37787db029a39620d4c0391df5069e17186bb04361dfc11d82bd064a1ef42a141a5958a30344bf418b8ba6577c0a48abf20ad056e13094571292470c25c84a90ab9051e2438e3e8267031417c8b4682334f9ca4340f78bb637ac2e9921d24222a6206fc5db1bd6174c12f8b2081b30dfcab283468123286c50986a710f6343a02fc64d168d002e50f800b130a017c4f082c50122288c0028d228123002c0048091144e206c06c88b90f6a267c0a3805c81b3002c4c289e1058a00240488a271036037c3f987f50f321c340bb80d9133e001c57a8ed300ba26dc1c483fb0c8625a206cc091144e002440d80df0fea1e640b6815b0fe61bac501800b130a278402f8a1f116e075c1b18d8b077e0f4402e8b75136e339465588d101b1037e005898513c20244513805f143e0ef406f86eb0e163ff44cf81d706c6362a06fc00b130a27840048091144e206c6fd8ad502b2288406f899f000e0174481967f136d037e50f80090122289c40d8dfb15aa056451086370fe216dc1de89e100be002c4c282f501be26dc07b8ddf0a320da207bc6bf1ee5037e1b182c51fe610f41fc82c0813b062c3f9409193c2002c4c28a1f058a1bf402f8c3913e5017e0058c52801300fc0058985143e0024501805f0fde3d1400389e118a6267c0eb80911442549c4db86a5023102467a280070cf61ed43af800b14ba037c6f587e90fda098444c850b059a079422a405f943e017c51389e1150e267c4f985110016012c01f8a1f00be289c0c48a2118a600245018985116e02445088efb1a320274393825d0b1a06944b44091943e1bf40058c53130a22dc6b8809112d10336393876c812316240208511093e303412e809d08e613b44eb81a480bf002c62980091406261450f89e100be26dc0668091000e267c0eb80f7023325a45b989f281ef0ba401f80091406002c4c28a1f0b2a197c1c1884d142227cc02586bf213e15c409986771446037407b885f05b1) (ReplayFast.packedGroup 6 0xcc224cc9af12f20b144c98527197636e423bc21b08df29044d6445d87160e244c987bf0b2a164c4d989b5000626dc6dc8d548007043400c821b138638ac00189ac88571f6c2158b67003221ec4db442b93621aa437e89af00621f6c43d800b0032207461d897902a6274a208c9a70fb23734517403baafa00ea1eec98500322642193c1fb08060c9a1e4c0191442281c1e485b903e6039a1e4ca07003a28e440d90ab0b260ca635f843a84f31cf42f041ed9cf215040f68542847b00f430d855f23b22fbc2a08543163a50f20f6c4db0bca05b456041ab93be276c6e489e482d32f0c4f6801907ba002a097c2691c963a4c59041298f3a1f1c7f740a1ab3204a204dc6490c8e030c5b5408f81360ca2046c79f1ed626741e48982810f01ac3708185049901ce4ce8a13150e277a00ec08f0032002c3e585c90f1611bcb2085110af605a404780190016104400e83870f9609e468980730b2617243c58633034604bc5fc924080e71f2c2e480871a9a11ba00ec169011e09e420880730142006400587cb0b921e2c3ed8d130d7e4e4463e8087011a459400e805c82d3023c03d80190016172465d846e82bf3cbc4f841179b922662089c7a70a9d021e2e4811680e705a429380730142023c00c800b0f9617243ed84a7010e36a40f6896a80e701cc0478069047901ce0478019001606ac22e808f02be0064005873500e61ee40894073811e1cd4050815f08560a24343894f00e63bca236c82913cd117604785c90f1658047318a9e885702840b4815f0f8a0e340b38aaf04f1057e047801900161f2c2e4878b02bd05a6047801900161f2c2e4878b08ba05a435d87b90aaa1cd42364169811e05a4050801904f201a439a86451de61a1c34487b108ee0a242f09447085511de12e853088bb05a422e808e82d3023c00c800b02d201a40d5416988ee023c0b4880f101a028400c800b0f9617243c580730aa9121e7658e5880e71914625868900e631ba23bc08f02d2203400c800b0f9617243c586bb0f721554236c64502271f2c2e4878b02261f7cb208313077a1bac1718854872b069437e89f51cda261a0b4c08f072a00e40b44395833e2bcc050808f08da108401e84fb08ee1bac1ca4477811e006400587cb0a4e3a7a236c19f1d4e185cb008ecb000a2f3c0d2445d8032002c3e5852711123b2c74f41698b921e2c0b444558f2e178216bc73f0e8244c401e9103060a0b5c2b244498b2e178422482350e7e1102224c37d05c2386459f8d8122f9110611a8433891a1dd42b241698032002c3e5964081430284047801900161f2c2e4878b02261f7c1de86eb0822165c621816914e22a7c39a8f668823023c00c800b022621ec9b140a1811e028400c846f00150286050807b21c9102e28b89de87bb21ec4f143138f9646ac72c40a1811e0c4c00c800b0f96146c2e485271a26028455883688627023c2c980fb0706149c7c38abd14e610547d74279811e08f600c800b03571f2c2e4878b0aa9028604780190816002a047c03f0a4e1f6c2e480a1098e1e2c047415f8c8a1552050c23d0a4e1f6c0d5815f05c201ec01f84c704f21ffc55780a084f300fc2e4879f1f2908f601f87db0a4e172413c8025001617bc11e427982be09e43ed808502be149c3ed8313098e17243c5835585e2155213cc1ab02be1f6c29384c70b921e2c2aa864519de3ac402e41ab8a4e009400583dd007d057e0d5800b007e1f6c450887b007e17243c587db0a4e131c3f18c9f04f227d445d89b90af6057a0d5c1ab0fb6149c22441ab8a4e086c02e87db035611744d041ab807e086c02e89b9186617a401281ab06a9102e112811287bb17042f780e70bde1f2c5c443d7acf24a6212bc3590a4e0fec12b8009200a0da474589f507ae27dc0a9881b07b72d0c01f43d785b61f64293810d0a360b621e8c5b9011616e428d81bd197615ba1cac1591d950da64cc899b1bd22682118cf9f046226644cd8f211bee2682118c23105f33e7c4b1896512d63cfc6fb4231877e0e546f290291f25087e0b781b480bf25744d891331375013638b887100090026026805f13fa002417c40bb85c2506462181752b7e00b68a08c1a8013017c012804d001202ec016821b00ba291c98882a50866286a05dc025070212da016c00905c2017c012804d148e2abc9a8400980be01344e080bb0012164c1b4821b18c20172004ca3100be28344e08009131e25cc78289a901760134523859906d200941789350801327f402f804d05f2017c10f8009009a086c73e802c843f02ec2c9805f143628344fe85112326289c10d8230817702ec004821f0b4a263a10fc05f043e086c1b4c04d13fa017c17c421f843e085c0268a4713821e8402f810d00ba0bd4000421f801202ec4e089a907121f141b48a2700be086c02e804d042e087c1788c6086d3013402f89fd0b3e0be2004c05f141a27f42bd805f141a013401280090a3628c44fe891f1ab907c63948b1281770134446405f809a02ec0f8805f015b1aec056405f83e2163c02f804d111a27ac626898f0b1e017c4b98a31009a27f440e8b7316ca4fea082c55d0ac206740824353a92201e2118c9c1009a291c583805c83e3013497c805f23e102ee026823114720134b56858f017607c435f8cfc83e3163c6ba40bb809a28e4b56805f1462291c10c85d12bd2))) (q (q (ReplayFast.packedGroup 6 0x131a0c2c00719de013c55e821b05d22abc29780710c9606143dd81010fe637ec1f48ad501b602c41d183a9069630fc372451799de086c17485170a621fa402a809d0f321b54829453185d214c41ef8aaf0f7614ba298c04f157a001c10d8531098f3e74263803e8a6319ec003821b001614a47a1803f0f3a133228bccef009e086c17487c10fd6145c56f81851c4606541dc943d2539145e40d803f000e013c10d82e9155e131e2649408830b01c43258682809f086c1c0914309da001c01b804f0a52131c1ef85170f6e14c446980490aa2577c3fb8061030a2d522a8c3e720fa2d522a7c54f007d14c62768037009e14a410d84c707be145c3db803f000e450c1c082e90b3214c4174812324d20d0474282cb16a9145e2768037009e14a428b821b098e00fc174852f1df653d429880dd001616e465d805b13e1153e3e893b68a63002c3e8838107b20d12297ccef00e2192c08094d91d9d14a640d83df04f5145e0278a070436002c01f87d11abe2e22027c3810436002c0278e19040e571c48d83f9007e2d142648a0089db002400e8a050dfa086c00587cb17c1131e005803f0bde131c5048cc7140d131e01f800b0bde00143e88d01098d13a639796ba8993149c00e8009000e002c26482a506d213a4869800a89d31cac4b544c9800a002c39783cc898f17bc2dc80e687371dfc227836a857f011c13d8efb25ba19ec3d48fef04a109ee40d8ef684a701744ea4251807e29120eac2530eda1acc37b825103aa0afc13d425387fa094c1cd409f85d233bc55786490c8e328c08092790695023e04f808e89830b847fe8a4d15fd12deb018bb2895b03449c744a38f6a1fa425144a78fee128e5cf82611bd50cce2db853f123d002e4f9800b0666289224fc48d0ee903de2ee80f6893305ac71344778e6a19345578c85038e31e4256425b8332096a237c37b169256ec462445d85d222b4117c22f077510ae15a819f0a0600f21f7cb370f250f5652f9326871714b429780b32da214a2199c619143d0cc6202876c85f70ecc1dd83e903290bce17482af05660bb41d9822f06950bbe11783b284fb0bbcae842159cae28f20c5c1430d822c140a883bb2106099c01e415b8f6a174c0c58b051565017e32287948007000c0ad403181ae07da001c27d1386206c10a805f137600c44bc800312ba26c435f8e911f7a26d213ec05f0ff209f417d89c1042a174c10a805f0006086417942fb80be44ba10ac9af1366000c4ae857f00be00946dc8d1f1361017e0188979000625744d889b900be014c4d9405f936200c44bc86b7135e0bcc10a800312ba163c216805f187658544e08dad0bd220f444886451de6122ca288bde85e7000c2534215842a26cc018897913721aac4d7800312ba26c425396150b1e17a461d855f1b5a14545574215937200c44bc800312ba014c4d840319362000c4ae89af035e00c44da85750bc62e8a0c5c5d303161fac3604031806208544e18069000a26c44de91cd137108564d787f900621aec0e889b3003a2704001895d042a264c4d88d4d0b6e36e40238cf1098229e49e985ae842b000c4ae80310d7607444d989b90afe02f44d884650a5e36e410d89ad17be4012018c03102b7270402fc42b137100c601880770bc64b0c02f87711e6e0064a8789c280bf00c403b85e3006201dc4da800300bd00c64d889b3004a36e44d780031a9a2572001c003132600c44d7400380062ab400189b901a208540ad87b90d22165437c89bb0c6e45242a180ff08b23acc4e04031842a056c3dc80030b2a00c437c89b9136226ec21589c1103601dc4e190ad136900c60ad89b905e600c44e0415b800616540ad87c485e725e410a89b92a660bd48c682c510360bec35580030b2a26c435f85110c8a1d6438b8a9b1bd62b9a018c031150d08560018595176e264c8a689790f860d344d787bf042a27045ee82c50d7e26e484f89bd0f6a19143b983ef05f648247b442158062000c2ca8bb7132626bc54389b8800726cc17982150f86164c4d885e3136a23ac4dd8af3136600744e08511136a464c0058047000647244c94215936600744e0881b042a009413ecd25136d08564d9801d1382206c4e189b10a2215ec13e8db9042a18aa13ec9b3003a27044d7881b1372086c02389ad066209f41788979132637948c68d9c8663270c72089b485e726e44d9801d13820cc440d82f3135e0e2c4bc838913260d340eb86ab066626b41df8d8b0dd63d2a199c9b3003a2704198881b05e626dc1c589b10a2211748c986bf1f3a26d2198c9b305e60e2c1c4834d1386085424c89b085f726bc237899285e726bc1c58979058a0e244c9834d003211da0adc38902b6270417982fb093e16dc4d7838913260f5401887e285f70e244c989af02b6270401889b707aa0bcc588415b8b2a1efc0ad85d30661056e1c48993071625e42ca87bf0876270c4dc95330946056c38b87211376191434482770dc5056e2ca87bf0712264c1c58979087626e4a9984a3136e056c19985950f7e1fb41de838b12f20e244c981d7069a2fc405982fa82b7165421d89b70712264c1c58979137254cc3fb85b7096e34943fb80df0bb637ac2ca843b0c8a1dfc0ad96e308d62d1a25bc9b7136a35544d844a38b2a160224fc5950f7e006440e83318b2a150400c8389008e160436080c500e2) (ReplayFast.packedGroup 6 0x163c216823c82b7002c01f87d10b7a0894184412f960a003c062824301620db40cd812f15ad05360788645001e03dc211941281fb163c6c640c185c63b8c00780711ada132c058819b018203dc07e82610742227207ecd590dca47dc1f140f79fae43fa060c6df1ab20f8c26884cf0a8900a60078019028610c401482ad1ab20f8c25a8fe2805301c40a18019001e029421890ff005216bc2d984bd01e2090c3228143001e086430b4029803200fc038815b00121f1c2db92072b42397c8948bf8801f0ba400780290032050c01f80c11dc61e6c41b884b0ba6481c0a8800920a20bb43e383f9007a2cec5a886a6818300a400782e9008e03041be838301ee39e407e9051240e48da07ec029008e0024174800f0efe03041c1837d01ee39e419c91290cf60524454834b038a054424d839a81ef03041be8029008e002489483830cf60ba4007877f003200fc0a183f9083600f407b81491d520ce403d849b0a820e6c4af87bd02a2315c65b40f7808e0024894867b030903061748029001e1dfc07b8b31047644ac0608675048d0306007802902864b1c91c841b018103de0148047001203dc33d82e9001e1dfc0a180fd0c92191c45181512252053420d800d030b126c841414d85d2548422340fd81ee00a4174800f0efe050c56f80fd07f208740e2864f237a091c32f40fd8052011c004801925ba01ec8b8803e81ef03cc014c2e90052107c07b83812286425c1a280fd088e065408ac06102d6303a07ec00b01fa0024014841f05d203dc1c08345212e571c77184c929a62dd41de80af0b7a349a083c7e3015f05342848755015d03f6014841f01ee571c007881b0f6a09ea07bc029083e003c17480fd01ee041c40d8f0705f637ac3da850304b60f9c487800c820f03dc07e8029083e0ba41b6810702f204bc8be8b3f032a0eec1558213155e111a083c41f05d220cc5ba816d032a0d2c1558213155e09b207bc0fd0052107c00782e901ee0db408392d1022a04bc5ba866f02da389a097c17907ed0456014841f05d245f40f28b3e820f392c326826915e103f6014841f05d2061407e810704be392c46f82691fae05ac9558b3f207e04ba083c00f00520ba407e8ee3030a107c3bf8243155e59fc73c8de10a8a049c8ac82131d26045207ec029083e003c17481070efe03f40f68101089e44aa0f6c1ed29a622a4227904083db0eec82884471c2a097207ec029001e0ba43bf8185083e2cfc1a283831cf207b46f085450f76113c07e88151946305a083c029083e0ba496881070696082472e873102d619bc71341078052061420f800f05d2079448d917d070639e41178de1020d08beb25819d249907960e0822f1cb9061620f800f10363c1c17d85290f6a0a7c39f8c170f5a38943424029805200240078185000e07a40058a5d000a00fc0f284e8848716544e841e98b560b9a0f2c00f05d207a43bf81850c8e29742c7810115da15843428f8a830b00a4004800b007e1f4400782e903ca163c15f81851bd60f647424185801e00a400482e903d207942c782bf1dc61dfc0c295df0fee03241464185801e07942c78029001207a417482bf0f6a1edc3dd859500923bec2b3803f0486451406e81848487001c8a1855083cb00a4004800f03ca01dc15f800f03ca00a400481e905d21dfc005803f0fa209f42ed9159048509f600782e91dc6450c03b8541296a0b320f2c029001207a40078007001600fc3e882e903ca1afc32f82911dc609f42978deb0a823aa4a5a82ed059b0f64aac4291801e0ba43bf80070c9e113c54582be84fb0f9c3868261052223c416641318262260a0f4d2d1001e00a4004800b007e1f440f4807725ba3bec28b41e9899a003c1748029001203dc003803f001607a42f7852b13ca28ac298898883d309f468d95f903d114c6002924f146914ae005803f0fa21e7428b427d8c9a09f228bd5491fdd133617492d289930ba47718071020100a601487db001600fc00788091fe220742de8f891b6606bc264906d2091132600780290fb620742c78fbd1aea1afa179c3e30a5504a601f800b0bde04a2112cd0502d100a60058029044a44a472c42258fb6003c40e8153114506160058e0100b6277cb0a89f0809f0014397402994ba3b2a007c18505d22abc11280290012086c027801d1402002c004801d140e003c01f404f8052002400e89dd00520024112803f003a086c48f804f0052089410d8085810a0022112c0290012007410d891f13ba007400587cb021a34143f182251335061601480090436007450487050015013e6db899a80530bcc003804f2812061417980050cf6086c264827b007e3bec01444c985e6061410d82e925a2132440d841f102a0bec12d8c168993132401f42fb903603f2179c18514ba212c179821b00160bec1fc841f007e131e5a2815e85f7001c10d8f07007e3bec96e82fb099a131c10e44cd809e086c17482130106099c22e8345098f0e0c3908f4285f7358c00542f3843606144258a5d009e0ba438b82f30426131c1a582fb0db61dfa263c21b098d0bce20d82f2898f0fe420f803f1df620121e5c5b92235057e5098a010796057a230c51b0bde32ec23089988747192c36a81450771061602782e907462abc0c286bf0a2d0e8e0278abd000e086c005867b074609ec01f934909990e8e003804f0436)) (q (ReplayFast.packedGroup 6 0x5ba060c58f1d3a018c325844d0896031ca5985610aba2aec65980f90a06186a053c0a500e201ac01480c100ce03f4053814d02df2c1466680f0829b01c405280c100ce03f4053806b0e2e003c0018ee30c9611a425982e322561d940a394b31fc608ac6f5803d0016002407c87cb15da17a413c803f21ce1ffa053c0a71dc6192c259955c81830294038858f00520984060853f1bc2053408ec77d160a1134a2b40c18052163c05280c907ce098403280c120a22c1454e85e4818300a42c780a501920f9c130806500e20e9c06085e4819309841d983b70efa2c14a2b8a9d08a20fc2052c58f00d600a4366816f0da21b3c904877f1ada03c41db80a500ce2a4400480c90b6e04743b2854309163aa414d803f23621f1c112411d8b1e112c2ae85a706d903262c7853f1bc2112c75485610aba047413c9352814b01846e2874280d700a40078711014a09840f2800b01921df41718b0500d6163c04386eb02de019c74e844b018e033c5f88deb001206769ce8e5882df137c56d40878dc229d42598e9d00cd01ae05280c907620e9458282e30efa00a438881e504ce098400780870dc229d42598451097201ac033800d1d3a165408484a7001201ec0ce8615034205cc0b78544833b002c00487cb0092003c00188150f761edc165824d1db201cc65c92c3031b0cac24b4087814a03241d883a5160a1df4014871103ca099c007818d001a021c22581ed1e0e128c54886150a8a06740b78109034107b60648b05010e112c05282e304c207b42a2853f0b2a08ac031871483db02941309046810f029437580290e2207940f68087045f002410ece590015021e0648b05014a1b5c13087ab08d2019c133818d001a0ec41d282e30efa00a438881e50016003c78387b5094613fc01f8e2b0c2a1f440ce8109009206840b785410f761edc04391d72a1d07b605280c9074a2c141718029001e4e743da84a3055206762ca8adc831b029436b80c907620e9458280290e220794005800f031a3c1c251870b09fe185401f8e2b279e1f44244950e831b029436b80c9160a1df4014871103ca003c00180091b063c6c3b28819091200fc715888f17f505e66c181078a7e3af426f84d10dc1032601487111dc61dfc0f683b5020e05e43c9853f22b23a4c01487110efe191400781071dc6090c05281790432124c2a094b5019214fc8ac84d503da1b7c0f282671e0e18540da8505034200320bcc0290e22041c0f680a5001e1dfc32286df03ca002c2c792c302f23c1c01f84ff0fa2543a0bcc0290e223b8c0f68179031a02c20bcc58f001201ec0148711014a0794005877f0c8a003c2b38ee3020e090c06e810b033a206401f80090f96003c96180031a8e21aa083c02903da0ed41de87110efe191405281e5001609842db81791bd6019c00487cb043a03f4083421d814a00a41308deb03da3b8c0c6c4cb031907b6052800f00521c443bf86451dc607940058261028a029c1d48067113a03f410e8deb09b6002403d85430f96159c2ca81ec843b00a4388877f0c8a003c77180a7014a09840a2806701fa0ea444e86d503ca002c12185410fee159c004807b0f9607b60398521188d07961338261028648fc903803d09f6420c46e83b11dc502960148711014a03043be95b7160903067718151077502960148711014a03040a6cee3014e0eea060c0c1014a00a43be82e3160a1ba4226853f0b2a08ac7548c98818302940148dc50182053454885e4829b1c445cf86e307c648743be864b014e0632052c14d014a030626f84d10dc90296014814d1b8a029407891e51b0617942a240a58052019c3be8e850bca0532014c00f00520eb41d781971dc601c40a880a7028a03dc0a680c1030a2a442ed80a505ed030601483af00e20eb477180a7001e065c07b814d028a054406085e5095e47dc372414da5ca1512060c00f00520eb4771807102a200243bf8645000604bc01f936110122fea014c0710052003c0608ee30c960eac0a6842d01ee1ba422884b9247204bc30d414d8052002c1fc800f029a061477d803f1c562eba0a6c0c11dc60eac32580290016003c00487cb029a1ba438b80f70846056e01f8e2b08f10536060802900160fe425c812f001e38ac01f80090f9601ec401412f8846108400640c1818200a400583f9001e2c140788645029a1b7c1dc815b03da00240978e93084612fc27d81e483db03c4322800b030a153a0adcb0501e2053436f83b902b61ed490e87ed099e44aa0adc58f160a03c40a686df07720304014812f1d2610842f091c30ab905360788645160a0304014800b001e056c21181850012053440781e58b7a002c00487cb00060794a5a80c5044a2bb44ce8ea50cae23dc4ad41e5801600243e5863501620ce40858595168e116411289a30be626820a6c02902b606142118421007a053407886450c6a2c14060800f1a16204c27a81e50772098436a81ed0b6e002400587cb044a268c08bc117133907b600580090f96090c08580b10b7a032403384e108b214ec3df86911d664d8c68189a083cb056c0c28423029a2c14060800f07421b9481f80550192090c08580b0830b206c3da415b829a03c4582800f014a04bcada8deb02b600f40cd934d01922a44aef83a10dc9056e156943d07fe1b92097c00f014a03c43228b05018200a4004812f02b6) (q (ReplayFast.packedGroup 6 0x37d4509406ba0e60e3478a80db09e61f0a015c00f000600fc3d0821b001600a6006867b1d35008e006867b000a003c30980028023086c005800f000627741ed800d004600240039409001e000c01180091f3a28043d3881b29ea086c7a9800b15e639546a3400d801a00442764023803a086c809800a8023003410d800b002201ac01f87d1001e000c3d080290056008c03987f7006e01b2039c023001a086c005801100d600fc3e8800f00061e84015807301e21914a874073a43a192c2598d210efd01b6a8787ff0c8a226438b80f104222ee2035c81b1a16030413c881680471ea42f4806b00460942035c00d043617bc0054011801a086c005800f000601cc00885b707be206c01f87d1175600862dc89dc802301cc006821b0056002c0078011006e1fdc1ef921d103600fc71587d100da543c38b86450dc21aec3e884b3095e01b4247804c802301cc015800d0436003c00180110042206c02a8f9702b10086039800d0436002c0078003007e2e74006821b001600fc3e8800f1c560044015802913ba277c4f285690c8a22645ff806d08e61c5c035401180e6003410d802b000e002c00780111336267460889988023008440d87f31bf60ef4261801080e7003410d85e91df6008e54a881b0182205a008c0030042206c00889dd140a1c244c040218cc60292008c6630a32002c62d80a500061e9401088bb13c6284c4c3856903ea4bfc88780b907f210142018ce3002207bc4224021800618dc0108023021e01cc4ef897d0ad244446698d7f109e1c040bf407385a61e941a78709130615a4427832721f22bf4365889f066e339a011c00305a6043436982ff08be02f481789588043008c010934e805700a41ff8a9101f200ac3bf4055940e28541e48ec712d900ae548805507be05b41ff800f00e61b441db82b5018203dc09780810a061404015412f8d9e2c14006814b0e9503de006821b001601cc548805507be05b41ff86d1076e030401f87d107f21c5c00782c881831cec097407395220154006802907fe03e410d800f00e603040528815152a0eac25d812e818301cc582800f00520ffc006805507be00dc548816d01ee03e410d868f08a21ba413383ab1e0e0302039cb05001e00a41ff800d00aa0f7c01b8a9102da03dc07c8d0b177201ca07bc27718de0eda039c00d0436003c039405580520ffc54880f9001a0504582814500aa020c07b414582822c14006821b1036003c367814500e6052e2458aef0f550516007800d0436206c38b800b007e1f4400187a100d9050601483ff152204763bf80f98efa0e8a02ac029001a015413380f101ef206c10d800f018201cc245806a80e7002c01f85ef00e6002a060c03f00160294035847329ea222c0af40a59df6002c01f80738fa2000c3d0950e80ab003410d800b103600fc3e8800f00061e8454883ff005204346b784a90dd211443bf82d100aa0edc0a093d3007a146477d82930ef601b4401956117561c9c20b88a713ba277c3b6900101d2120a02ac21b001600fc3e8800f00061e8402a807f1b56214c035d0d90d0d0156005803f0fa2000c3d089570d1e214c015c55d0aca164c28a4029801a086c00780170c9a09a401483ff1522392c70f816d02820f7c40d80f7065900a6006821b04d2002c28587f1103600fc2f7800d0436002c134850b0fe2206c01f87d1001e000c3d09548801b01c4014800d01e202940a8806b02963f5c005803f0fa2003c32292c30a7100a600680291dc6192c1d8802b0dce113402a8dc51ce101560068ee30762192c01586e7089a12cc03880f905c60dac00580a500d61c5c00785e5030a0152015c00d1dc60ec417180290dd601cc6e284df15224e7400485b70bca327c01540738dd601cc5488ee305c64e7403880a500d608bc0a18c171c75029e00c821c80e701ac367800d014a1c5c00790570282002c7eb8055807e38ac77d8d62801b01ac014816f1dc60b8c00686d1076e0a3c02a83ff00e611a438a40738a8a14fc0ba8164801b00a4035816f1dc601c40068073023a150c2a280c1014e1ed208ec469023a019a060c0f9001600243e580a500f6003c771806b0e2e14dc2f284b30eca140424a87350181031e2a0854308d21792039c071005201ac0b780f90016003477182e3014a003c1158595018e002403d80730f960514130806708d214fc2db939d029a1cd41128eae829b1c5c01f80030f4e074a0a2c64b076e1b9c578844d0a7d03e60f28a9c80e7029477182e3133a00a42ca80c7001201ac0058c8f00e61f2c39a8224818f1ed456e80a78fda37ac13083b680e700fc0528efb001e38ac035871723420022006c02900d605bc77182e300e200340ba817703161fdc004800b0b7a029a006c02900d605bc006844d0dba37142a2400d80c200a4035816f1dc60b8c3258071014a003c00186e7296607941d2800b018e1654024800d030a05647eb873b00124b0c24a87cb00f61eac151853702f6064c40b82cb0f761edc1268cb9031a01ca006c0a5001e00a4035816f0c96031c2ca810900e21b9c0f28ee3074a52cc38b803f1c56185477d800d0fee074a006c53702e61d940d085010019031e038802900d605bc32586e703ca018477182e30a8216dc6f580a6818318fc01f40a7a73a0024189800a814b01ac014800f00e2029405380c1028a) (ReplayFast.packedGroup 6 0x206c6ef8005005604b60038f4a8237002462d82c70729042e00c800b132e05a4004881b0ef23fb486989dc81ef0df4025819101ee046c00c810b025a02e208dc9db007e046c096c6bf1661046e4ee80251af6002a07bc041000e017407b811b027e00fa08dc04b032225644bf80190016042c67a800881ef012c0c880410f5203dc4b187dd04a2006408580b9058e0b14381410b86fa206c63b40f7858a001c02e87a9112223fc1fc8401077a0f148be8251188600240dc82b31e0d010602580f7021601044d1410b93122794003805d077e0d8c7d1840f181225b2020c0f713ee26244f2804b03220df44b68dd106de06bc2c48041023503de4c489e5000e0174a7b86bf058a001c02e83030c86268c9c8896c81c7278c6ed8412815b135c01f409180321a8c0054037800e017400182db217e1b1c7ee8df2806325dc70b8996801b0c840188011001a260c01b914d1036024201bc9df000e01741fd89f10032259c2c481af06b202b4004881b16ba1dca008c019000e163c0088077006e08641b680a5208e05dc29e85e51516134477484cb0c963db201bc077053500c601b803080e7163c59790ab070e01cc3358a8a806f163c01b8077065101ce2c78541225616a410c40378032002c004806b001216f401b406b8032002c4f386ef00e500de004800700ba4cfc6ca4031942e0064190800700ba277c0148009191e144a014c007103600c2006c2170642001c02e800d18e200462c786bf08762cc414d80a5071a583c265400d801a4f7c4f3400d992e001e003801100520034ab6402393be15ac4f289611a22276a007c1bb1655001e07b8023001a001401b80290d260f0c011800d01c603cc07b800b000e33040044007800e008c00680e301e6002c29080f7000a00dc33d800f0006455c2c1806b133103de011800d000a00dc0088dd300521bb4349818081c7003400880231ba6003c01492c30cf6000c071933f008e001c00596bb2d7214846e740e3801a001401b80231c5e038c004818910f60f72071c00d004600dc014800f000638bc4c1867b008e001c005897705ca1484035c2d305b100de0088023001a28d437689f70d52004400680050679008e0088a2b0f52008c128803700d6002400680051d96455c4fa406b805200340078003103628b450993df130e45344fa827f12d500de0148011001a19ec0078003021a281400e8009000e4b9c5098ccf0c5100a6006800500520044007800318b6038c01b89e504e625f201bc00d00d60024023800b001e000c1ed802900d6002400880370b1e0ca2071c00d005200440078003145a261c9ef8a2a80d700340028029002219ec00780030fb601ac00c800b01c628b44c38a2b1cae1a7c18e40e3801a3b2c3c480a700d70034008800f000600fc9b08bb525b500de006800500520044007806b01c600740048007071a31dc40d803681c726045028e6f13b901ae10d800b021a003433d806b0012007472b8a0880d700340148007281200a40078011001a19ec003810d0436002c28d800525ce000c01b83c9204603dc4bb8057ad7238bc4d040378436002c008802918b600340078003007e17bc5ce887e805300dc03b8011001a03cc00580091d9600a40718e58805300dc03b800d01e6002c004802900d6161402b406b806e01dc004800d01e601aa01bc037140a004450389ef0d2e003400280f9a93a3f9201bc21b00160434008800d25ce19ec00780030a3600740048007006e28d44d280f78f4a32d201bc00d000a00448cb801d001200dc003821b0016003c00180f7103642ac3fa83bd06d2002c81a82f881ef086c00580f184e200fa05ccf9f0012247c00e924880571bac42e4011802200ac375800d0cf6003c0018ecb0012011c3f980050016206c01f85ef234d0046006802b1d9600243758011243a176c3f8800f0006206c01f87a10cf600140238d61001500ae05c802b001a001449340c185a620b205cc007001e00ac0088aad05c602e440e80c10016050c0d3877f25a23ef415e8647021625ea060c0b90053003c001803f0f4200a205cc02b001e0044556800700120b8c00c800b01720034002800f000601ec06d80c10dde092c50b40c18b7a022c29080c10b16069206dcacd13b6424c4f340c192b229ec4c140b98efe0af4052402b802200342d5802b000e44dc00485670b1e025c056c07b001616f404040739982278a015c02b00e602e40568010817300ac004800d0032002c8948486814b163c07e86530a850206315862d0a222202039c00d012e003c00180110b5600ac004800d0a9a01ae243800a80570044007800d0cf6011c03b80050056206c0ad402b801a011c00880770b561aec3df856700561ddc00885ab001e000c0068047001629ec01cc00512d625bc8e68962805717a40d4401180220074004802b1f3a206ca7a80390bd201ac01b88b115e61fd43f8834d077a1bac00e8009000e086c086800d001e000c00585b90a3658b447b807312b625ac169852d0ca20bf2039c00b0b72146c47b824b12b625ac31c92ff0a5a225432c406b8056004400e8009103600e42f48f9d29ea4b44137800d000e086c005851b021a003c0018211013a0fa4839806b179e012c56385b9188a02cc039812d02561ef403687a71f2211cc605868d14d6305a039c5b90bd2146c06e8d4500db))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c008803f17be06841e74015802a207201bc03f000e2f7c63e8036802b00240828039000e017400c800b002a0e1c1be80110c0a1d2479e401580720054084858f015d042600387c50d7e07840ee81090a86150455484db208e4f8a084c30f174902be00c800b007200242de800700ba1f3405740158012006400585bd000e01743e68039002a163c057c0af2c81005600c81050072001c0a2821f01a604c4621831700221df45c38109002a05e40a9c38f1fad04c60698019000e4d1c18683f51dc644ec1408b2100f104160038389020a04c40ef8a6f0b2a03442ad881b009608fc0a2c31f268e210a098c10d020a0064098881b1996449428c94f50b6e39840a281bd1eee3e020a2c1050262206c1c487c10d22332ca7a80190a3200e491e800700160f240af8dc90f4622ac4fa81531b7611fc23e8159028a3c1c7eb85250006351c34c866c82b322ac3d1881b0032002c252881300063f5c0be8d470a1e03a446a41458ec6067c40881450079054e082881b007248f46658389000e1c5c1608c671dfe1d8c4778145885213ec26080650e16472a098c10d000e017400c818c824306b40f34105800e017401f87d3007230dc00585ef010a3c2a07fd14d01fe363a04bc04f0015021601c8c370016219c027d2dd007e17bc003854a8073001c0278039010a051435d8105199605cc152881b012e000c01f800b0f4217bc7a34105809e00e404281450d76001409881051036013c01c8085028a04c435d809700163e7c09041458e2e001432282891bf104c62c780772922228c052883d091601e204bc2f1008d021601c804f000e017404b8ccb054a021204bc097009e001c02e81310cf6011c0a28bcf02a602741de8ffd0986381407081591c860624023800b1d1625ac8e6896e82b3002c2f885ed0b7216fc4a285a3115e26040ea8a0882a7011c005800700ba206c702814b926e00fa0a2c04f0072001c02e81531c06021640d8084826300e4003805d0262380c0348085810a000a098c039009e025c7cf82f10016041440d8121807e17bc0c2410580720bc40059601007e32042f7911a812f00e402780770b1e05cc04b814b0c8a29843bf883d0cfa059a04bc04f012e206c01f803900ee05cc02380e3801617bc070cbcf034a19c4288875926ae1bb492a4097807205cc2c78b2f16ca0562042ccd1007d00e60278039000e1ea44ef8085012e094440d80ab000a04c204bc097010a00e44ef813114c2001204bc00700ba00e44ef8401009e02144c18d171166000c09081f1012e259c1c4817313e2179c0868a0129ea39b438b80050e4e19143b68a131686002c0708ffd08ca3d5c417838a812f277c0038eb500b9021601c8085009e054c40d803f13be001c02e83cd012e057c00581771c56104a04bccf10c8a1aec1008153103600fc003805d1e8205dc3bf8e2b028a430a042c04f02a6206c01f91370ace1aec01c817304021ddc2f48f41012e174c3228c411b6a2e1a027c0390012007402789f1140201ec0b98608809f013c35d804b01c6064404288a30891021602786910d76012c0718191034e0df4004800700ba1f34042881d16ca2cbc167835481c7013c35d8691000e017400487cd020a207466580e3034e59042db81a905e25a520d4c0070831038e001803f0f42001c02e87cd00160a5c0714105809e1aec0258009003a001c08281df039104160048019001616f402786bb0d22001c02e87cd020a1ee4b0086730aa9041602786bb18fa02dc2c78b150209013e004801d000e01749c881a9009e0e1c598959e83534e441be91c51662112440e404fa72200240278019001606840d4846d0c8a059c55741a9959a069e339800883430024001800700ba459c29a4193801216f4003849c816f002400e800700ba0994627404f80120074003805d103a1efc7de82cf021a3a3a01cc00700ba00e408680b7009e0636004891f003a3a3a027c5470072013c96480b7001606f40c2d11b0b720202027c039016e002c00387a9009e1e7c3d382510006206c7b98af301561a44002818d1c09013e05b800b0072013c4ed88bd13b9013e0278af3007202dc0058185179e00140c6c8db031722f40c4c6711905026e3be809a830b013c0de800700ba02ac0c0c413007d013e0de800700ba206c01f8d3b10360b84557803f016e013c005417f8f3e001c02e81bd1a7505de5308046807300e405bc019007e1e7c00381bd0a8e017405b8a611a7502de00c803f000e001402394c6807302dc0018039000e01740bb88b9103605ee583803e82ef02dc003805d00161f640b98547001216f428f9640816f00e432281730a8e0b843138c40807305cc3d480390f3e1e9c128800302e6151c05b88a282e706cc5de4039807205be2ba83968073059406e803916da228a01cc1650006039401c416d8fb20f1437785bd0fc905966a1800a82b7115416b844110310566052830b029b0af43bf414b8b1e191422d8df881d701dc07540b78d760e044588049016e202c14241458c8a001c38b804d01423c7a0a1cc330005050601f87d308024eda09fcd65007d04be09781f3214101be0378008825f001c02e812f1306267408d8966825f0064005800700ba37244bf89631332046e1df8fa2817300640d5800a8057012c01584ef0ef2206c08d402b8032010462d8abd0172) (ReplayFast.packedGroup 6 0xfc80b861e808300444ce8ea50032195c8e340298e2632b2011c00700ba00e403d8023229a00a401f92dd103a32a47a08f98805300e4011806b2299008e003805d0102017c0118019001600a402087771b9214843d187d9110e27d2020c03907021f04348801900f617a40de8f81094a48ac0204023807201ec008800700ba00fc96e80230fa6013c00585d3039e34fa014c05f0032002c40d8028810300e403d8011134600e4037805f00f627940f9893e80f700440f4406f800e01748a685ab03e601ec035c00700ba0064005881b00dd00e6008800700ba00e40358f890102021400c800b1036002404489a313120d8c57c8a2a811300242de800700ba2cf400480110f1a045a042c03900d63e24040800702820172040c011000e01744f289df081615ac0b4800910360212035c03900d6020405c840b13ca06f4008800700ba021600080f513b5020603581bd002200e4097800700ba01ee01f92dd1f3101ae008800700ba26744b389df0236260a01cc039008f001c008805d008e267491389de808f001c02e803f0fa600440de879f000211d44014039800e017400c800b002200e47c4881b001216f475840398072006400380470c8a049c39a8aaf08ee02ac092881b0f6e2aa4083404780225aec0de804680bf05bc044896680730064008865f00be206c004806b000a00e406d816f053101ae00c80070c8a049c39a8aaf08ee1a1c050812480bf197c02f87bf0ace00e419a873f046a445c023c00501c100e600c800b005302040044023804600fc0048d750b1e01ec003805d082605a2011c03f26c223ec1c080ea8023004401180390052009400580470b72247c5038a0900d6332c40d80f080d727bca7a851914023d4c5f64047807200a40128023008e4e444428e61003a002440d8096808f1a440238011005200e4012800b005e0014003805d1c0a052c01c8029004a002c011801110360f246658e611822285c86e8a12808f0044011802900720094005802f021a00144f789db0ce2011c40d8ccb03ee53d44f884e3037a12ac87084c4808f00e401480250016008c003805d007e02146ee8142805f04343eb80088053008c1c481df14de16540688a69009608fc07f8187063e2e1c4a980c68047004401c800700ba00a41c3802301e6002c00a802f00ee002404a806b0b7a3652017c029002203cc0058039000a011c01785ed0be2022c2dc89450b7e281c4f78a09115e1a5c286408b807200440238e4300520044079800b00723e7c023802f0bd204341c38023002a4b9c002801d0012206c54a911718ca0274b2582b50d222c2405d81cd0a36022c3388d5d1a9a25aa045cc0d0cb227d2023c9e513b627744f389e30dda23ca017c02900720e1c0118015002203cc7cf802f10363194348800b000a011c2db85b90fe252748584047802200147cf802900720e1c011801501e600bc40d8c650d2203e40238cbb0ce1011e6068cbf12c500be004891f003a375a00ac0eb0029008e01480110cf600e40038023007e4b74a6d81fd1e82011c0044023802200e400c800b004600bc004807b0b7a3c5c0d7862d0aea0222017c0110052001401c80190016008c1c3881b18ca1f0c34885670b3248bc3758041037a00bc49f4041800a0f0a017d2e7042e19ec17a800700ba06f429087a31b7611ec23e88ab13f227d40178dd505ba0b7c41188610cb20b0c0ed40378032002a014c02900120074008867b0072001c0028c5b263a022c01f881d006e163c5b28d89000500de02080290116207401c80070012004401b837d05c204a48e28d9105390106045801100720104976408b8072022c02081f30261022e01480090032002c01c801d0022316c98e8105005200242de8039028a03dc0458022828b00a40048547010237242ba8962820b002400c800b000e051402e4029802219ec01c800700ba011c082800318fa0b6c0b380290a8e0104006810d02e633a47034173800e017416d83fb1be2011c00589811d3225620b3c007020a000c00880050cf6362401f41098b6e3532082c011008e00e40038109103600fc082804125ba2f52082c011008e002c084881b0209042601c86bf2389041600880390cf6001c531803e805f00bc69740a5807e2f7c9b08b28802300e400880250016029428d85b9020a3e7c084815f93b635744f14109807204140088025001604240b380a5021a057c1e8416785f2002a0afc003000e017428d82db0fb2095c02087a51bde1dea052c011020a00e401281090006002c3d489dd12ca27bc5a18251014a353205bc009016e007433441598bde00fa084c37d000e017401c8011004a002c3ec810d020a005405280af1036590400440af8f86377c2cc40a58b6e3d8448f4015804a002c01f80150bde0f2a00ac025001600fc2f7800700ba1f6400a886501cd005650389dd0f3a104a008c1050072004400a80771dd21afcb3f80a51662583c03c4015800e017400888b9103600fc3e9803925ba00541708ee31a7e17a47a0940b0996435200ac00700ba00fc3e9803917be4eda008c011002a041405780090032002c03d8039000e0174098810916ca051600186051b920032098d0a113c904262b380818b7a01ec04040af8012004403d800700ba1f3401c803f25ba34fa008c015000e017400487cd020a00e42c78b2f16ca)) (q (ReplayFast.packedGroup 6 0x15200ac0150cc60004008801b007e206c0108c770d7e0e342c9843a804300fc00d802f00560054331802500163e7c02689dd19d200840af404d8022001c000805d0056005433180250462002a01fc0070056005433180250022002420686b8805f206c855401b800e017401580150cc6009400587d90002029200ac02b002200540128a071e86002c2dc83c902b2039a00ac02b021a006c00a800100060044003813f00b9005600d802b005e580440d8009003a00544ee402f8032002c0158011000e013c017401b8056043400880070002000c02e805317be322c7cf86d32d625ba401f88a7132e276c4b08465017a50dc29990350036171c41d83c7049d00fe003805d00220004001802b00a600fc5ef8c8b2dd25ac43e9804d113626644ad8d4d1756172c2e380b4809b001c02e8011000200ac029803f17be322cb7496b10d7640144b1800100061e84003805d218612040264053805600040348053191602da029c01900560044003804f90363f02015c011000e01740158b03132e013c4f2805300ee1aec00481d1081a00647878d0280a700ac00889970002000c003805d12fa0d44029800915f2278a029c053002200ac4cb804f13ca206cb0096ec80a7000400180110056265c4be8351000e0174581858f1bca02b2027c5470002000c003805d0cc600347e4803e8057151c00080030056198c006804f00ee2074039404f800e017400080030056151c331800d007e1f4c1fd858f002237949548b60805700040018011000e017401589a3009e01dc64580090da645944ad404f802226640008003000e01749548cb912ee00c400490a7077a014c322877f2272013c0678a912bbe037c0544053800a39b2018c0010006001c02e83fb00221034657402b8022001c0008de5000601741df834f005600c44c394b90166013e2c780010022001c19c80fd0a86376423540318002000c1a7800700ba0efc1fd858f002237943d4807700124e743e68b6101220942015c0010006001c37a805c80471e9461140158002000c003805d07f6004400e899b08e22602000c0010a4e00c4012800b0b72008c00887a9002a2af4230802b04a1005601180010a4e00c4012800b0b72001c02e87d9002a164c7d7804f0bd200fc073879d0e420c0200ac001003a002401183810a4e00c40128011000e005440d806a8097204cb0e85e08063008c0008e19054a0044018899912ee2684029895a808b002c00c82508063001c02e80110002008c1528e1902ba0b54018896112d636744ac4031800e017416a80230022000429382a51c32057408680bd05fe0efc4f189db1e0625f2000c0230022001c02e80010062266c4ee8a07077e0a9470c8b528063008c018815b00620004008800700ba268c4f283bf008a25b40d7836500ae103a022c0230cbe013c35f40318002008c003803f0062533c022865f070603ac35f40458022001c98c4031807e008c008800700ba01ec152815d008a002420680311736239c110404580460a9403d803f0b1e0114025800501c5012e2c78645155e2b44245845b067e1582022c01104b1000602580450cc6004402b899b0002277202bc0230022013c00c800b00ee002404a819c8003000428880230cc60114025804f0032259402b881b123e21ca02bc0230cc60044022804b009e00641c08007140a015c035c12d015e0aea02bc009123e3ce2027c38101f6164c5398faf082a1f0a025c0450702008c331800700ba00fc075879d13ba0094418800a808b008c00880010cc6001c02e8c5b0096011401f879d1a2a163c2778a8b08b21c8428890c312c2546c4be40458cc6008c008802b8056042a000c0010cc61ea43ce8251008a008c008802b13b501160008767004600444cc89ef13b601dc022800880030044003805d13de000400487cd1332276c022ca8713e9000601180770b1e198c1948011000e017401f87d3000211d45af403980ae265a011c023007209ac022802300720094008801d0012013c96e83c910361e8c09689f10dd623cc7a8404f804600e4022800700ba013c4f281f307920602027c0230072009400585b90a32013c03689f0809f007400480230072009400585b9000e0174027810d00221ea40de85691822276c88f8f9904a2206c09688ab0dd627d414a84ab232629dc00f4045804600e4012800b0a32013c022896113ba008443a40458046013c086800700ba01144b38a0106ca0202022c00700ba013c0118039004a002c3ec851905aa04340228a0706ba3d62022c023009e00e4012800b0a3216e443a82f88073008c01c8a01037a446c0118039009e001c022806b15e62604502909f01562822022c023007228040de89dd000e017401f8f7b082500e6011810d0022001c0428383011200fc04586bb040e230c3a68045024600e41a4867f0a02123c1fc828722fe4ba4263800a811700fc008800700ba02340004089803a002400880070032002c40d80ab0f822bcc00296bb0d22062c702408580461664461801d0012004400380850032002c40d80ab0b725aec45e8b76810b0434008800700ba00fc0008a850f3e1882040c2d512ce4a544ef404f804600444cd899d009e006400585b91aaa2662027c0111d4a26744cb800700ba220c01f403987021aec3f04023802200e403d80810046267475289990082) (q (ReplayFast.packedGroup 6 0x5ce078817305c205b452f9275179e1dfc464832482e70b840b6927514be2f3c527416f884a08d424680250d1d026e324864705c20decab29243013505b622a9043103246ec273803c82d32984078416781ea1eba0b2c5bb0b7e227a090c5110c623ea409040f181e201120b0c60d00ba0d5c039415f8c9208340b0415d922e0ac415040878c96021a0acc0650e0d004e2cf801282ab167c0aa41578b3e12fa0a8c59f02ad002e2d9800a829f16b4005414b8b5e002a0a4c1510015051e2e8800a828b175400541438bb2002a0a0c149001504fe0a7800a8263174c005412f8962002a096c5d7001504a6305800a824b181c0054123896a002a08fc7db000a2a1a08dc80729b504665968032822f029471640d98196036208ac37b0571044e03281828223370c02b410b8c96051a083c647177104161bc869a81ff1df411440fd8f2229da075c37f01d503e6120806c81ef48d403440f581e20d9c3c3827513b503ae07d80ea81e716c400540f1933203be9f3827481d7081c92183490efa032c2458bb908561592071c77d0c92083c32380e281cf015c71b8a3881cb4b3c03e40e382020d2a000c00120410386000841081bf000495a40db8002046206bc00111b1031e00088c0817b000410540bb8002121205cc0011eb902de000811e816b000493840af80025632056c001295902ae00095088127000404940a580024d2a050c00127a1027600093f2812f00049ba409580024f92048c00126dd023e00093b2811b000495b408b80024c4a044c001156d02160008236810300047e1407b80023b7203bc001072101d6000839280e700044c6406f8002231a036c00113d101ae000881e80d3000451e405d800226fa02bc0011485015600089fa80a700042cd404f80022862026c0010b39011e0008a0a808b00044d34041800225c201fc001146d00e600086bc80670004517403180021b0a017c00114b100ae30c89b080333ba400c837905c23b8c08084cb01620d1418c81971b4100a65328bd0804b178487b88188007000c8ff402393c61ab44ed402193c618644ed401d80020d844df81b113d1006e08684088023107c1748019002201fc00d834b04120aac10783b30776306c0b5815480370004008808327e6107c00c800508ba0abc131924d0036040407d8cef0aae113c00e83330aaa00049f98973104a27aa00ec00100324fcc010800a8037004400c8083083e1174157801c80230ba400c841f0046006c64380108037111c00d82ee8047107c17480190696008c10381ff088e19bc60d811502a9008e174841f06961dfc0e282130d020032010c005042a290a00ec7632499006e223826d00c20652008d2ab002100560008e7a80230ecc24c83ba800f000441040058002001c00587cb000900360009492800f000400c8b690f8e001a004c37312e9001e000800594862ae498480011486161c4fe40039d1a136c2568111235a0f8c8f64001801a00544ef800512c215d4000800301ca1e9c2b5800700ba1ea4619825100320592002c015001a277c0008003000e01740bd800d13b6006400680050022002440d8af3229a04b44f289dd186a278a004c00d0022265c003805d00123c3c5fb400d800a005400080030f520094128801b0042043c0148009003a28042d5800d1429008600d8011002a001c02e800100060fec28e401b80021ea401282510032002c0de852100560fcc015800700ba000400183fb00420d3c3d38b5b0f5200941288019001614840088015000a3794011802f00621dec333806f003500c6086878d229a206c004402f8002000c3d381bd000a00440038de5004615242b48571005e160c3bd402f86ba01d434889f713ea19945be402b800e0174000800307f600841a787a716b607ac3d4802504a200640058521037a00140088de500461aec01585ab021a1dec31a868b08e63e3c2a4402b8f520094128800500d21aec003805d0002000c1fd8021069e1e9c5ad81eb0032002c2908d2b00223794011896f02da002421d8567022611cc34581c3119900a600a89670022005400c800510364534579812d13e228045e58a13065e1bac698402580420004001800700ba0efc1fd8015004a00a474b8966805300ac2fd85f9004a0004001800700ba0fec010834f0f4200446f28029077e52e4047810f01de430a015c0010006001c2a940298002000c003805d002a2c1c5094025800205fa011c00700ba1ea43ec87d3008900860088015133a000400287a90042094400c800b172226642889193133616ac02089a2804300040018011002a26743d38ea5000e33e2002c015008e0084003805d002200540008003000a265c4be89e306a22be484f800913ce206c30e40058042004400a800100064aa401189770062002440d861d000a00e2011c011000e017400080190006002c3ec83bf214e0b9401180090b7a53a2011c019001600544c185210002000c3d3898700220b9401080071bca206c30e898b0c724402010c0210022001c02e800113462794a7b830313110086008800700020064005866300420024843878d032605a2010c00100061e94331800700ba006400587d9002200546f2881b01ae23bc0be8eff210e1c5c01092a91206260c4c38897004637f407481f9006621142b940218f4a277c01489e280370054000800303e6) (ReplayFast.packedGroup 6 0x11a441f8099016203b40be8151006e023a007c06d00560b841a6804106de01cc08d800f1ffa019c0698318801f0d34015806d00820dbc039811b1bd60b8403c83190a820f94129800f006e024c0294079869a00ac036804106de01cc08d8deb00b603745b682e100f2067c3fb80632bbe01a401f803309a61364017808b0efe1fd41a284530279022e38c882704a101e61f28255069a00ac036804106de01cc02d80dd16da046c17080dd068a43cc02fc04900720932007c06d06de01cc01982510802017c027800f025d017e1288b45011d016e01582e100aa016c01b815500e61dfc02f91ad0136013c00a808b007e14846ab405f8056016c0aa8073016e00dc03682e1069a012402f816d012600e439980791dc6069a02fc02b02aa01cc01b8055009e017c2908199223a02220ccc34d00560584170811b1bd60d1c1a1819b237a014c3c9416183fe0baa0aac06d00560b8410b836f00822a4c1af828b03c606fc3bf405b806601b401582e1069a016c027800f0efe04bc039832515be0dbc07d8040825f04c401582e1069a46b4024810307ca3ff4097854501aa2aa42348101029e0d1c1018128825f0b8412a80af026e04bc03c410380d61fd2007c02b00aa01b4170834d0126034c068804100920dbc039811b1bd6040c1f28b0d1daa0c5caef819f209a003c0aa411b87d6593a081c06d04a200ac04980d100820dbc03980d305c20d3408195df033e01a42f7819902c20d0c4718c03020e025c08d416183d60584044419985c22db41a3803f03d6058634b8c2a820701b4015809301a201041b7807304a20b841a68ffd04aa058409b807902062db41a3803f03d61a5c6158ee300d1040e039825105c2040c0cc834324ce07ac044803d0d2e30ac085806883330d04a12842e826f07fc09b8bb082c30b8429d846907de1d140ff8137868e09140cd82a7085d024e170834d27560c6414583e51ffa0fb46f58bf10a821514020846906de01cc06a8745020219840a880b080b70944036802b0a8e1e7c04785ff00b6017c041817e811f151c036834d011e0344020836f00e60344098805301262aa4057800b2b521d0c5c7408f8262151c01582e1069a0c640ac854507ca3ff455484dd0016053c0cc8c170ec64914047402b805604dc0da8250826f00ac09b801d02c246b4027808d002a06c46a38036826f00740b080d1037637ac2a281c11ffa11a45c380dd069a0c6c0ee80b1026e0ef40d6805d0176094c19181b504a200dc3ec8398838300740b091ad01a206ec6f58545155200540d8834d035a419c3fb8b8709ba112c0da802b00ce09440278055006e148471181bd97da2b8c01f41bb87d60e12015c02b004106d600e8161235a0d340d681b3069a00740d68161235a013c720825283671fe45ef81b1005627143e98b8a8363035c2b5835b0bc506b61f2912680570d6c01589b880430084036416182c2299403641ab8be21db20d4c4030661069e0348177007e30f402a40a98152306a0d2c0b90ef506865548544833f2e1c9148078833b16e402a857b0a36357401940cd8e5203320cbc6e10246019a0cac51100a9064e02b80050fbd06460a0814a831b048c0a7418b80d2035c63a40cb8196040455585e10ac902f605e8fb08313022c6ea804e82f3336ca6b8fb082db05e40b641879aaa013a0c2d01104a5060e861825283032efc027417f8826094a0bdcbed007d01fe53d804e801f01fc0078222825304a4092803c82e7146c0b4c5b902d105be036900517e60104075807282d337d402a41638b221594754848b06a5054e5a8804e815f053ca34800a811f09440368253080204c43fb83bd00d21514554800b026e023c0638253080208b2050c64928a1020e17483e5132901860488097014233bc05786470c92038c651803c805b0ba4016404d87ca0b8c575402d94e603ec5368cee804b05a407880250dd600b4025817702ba1094933802f00c255f4932404b884a499c03f808305c200dc39e947d0efe192c080868306960aac72486e502ae018c26881510fee0c44058402582d203c4012802da67e001c6ef40258bc21bac170801300c205dc01287470a0213dc27e804b009a1dfc2ae807b0ce200b46f5958509c211a429d864f01aa058a016c67100f605dc03086eb07d600b40b1404d821a05dc0178f9f264d012e2808177005e03ec7d885630ace293a012c6eb002605dc2f080251f620392012c04b0dd6004c170815306f200b43f683ed20fa01343bf80390092211c93481050a8a0094225864e809b0b8402695bf01a901363bf864f08a60134659402d86f20b843fb94c506321d740ee81e11bd600b20a9c17700c219c403d816280c31cb44f340138bc20b8401b8ddf00263b8c42584cb020202c42788565032e08d420f880d09f205440308c268027377c170803702de1cec7eb880d060a1494081834506f206e4109846f002e19340e086e702ae018c0da801302a505be2f08819046a4934170884b0efe192c08085650abe13e402685df184e0454061838482d305cc0b4816f02ee05e452f839f145905e611a873f08aa10ca0b7c0f102d205cc0bb8027046a1cfc01b86ed02de2db433880dd0b0e350c24f8a1282df1bb4078816902e605dc11a873f07f2278c4c38371112225ac04d816f14be0ada0b9c16902e605de03486ed0065)))) (q (q (ReplayFast.packedGroup 6 0x13247718f35069601d410180cb0bc20dd4926405385d205b2015c001001e03c401b80db002a00940368055009e035c2888dc9007e09bc029802b0c6200dc3ea80690c8a1cd454d8deb14ba01745578b0500e2013c0d181af00822b7402c901b08961b8442b854480b3191439a8bc7010a1a1c10882391afe0374095853b019e0cec22b405381e20d3406f83630112246a015c0d70066198c137802b05d22974677841f00d21924323909f088e534c044834a8057013c046805d05a600dc2908511006601bc2938bad0c6206bc0d28aaf160a111473b8473178e07ac887894b086a03a40604025816e003c06d80f5277d008637f8462803305041da4001826a000400c8025004200cc007806d04a600ac4188097008a01b41298bf300e603ac8088040805717bc015402180420004012802700a620c44e34053801e03ba016c84b00b21dfa015c7d1022d00960008019001e0094015804100da0614022402b80320004029802582622fc47d58aa9015d00060008134802733bc32480128003016c00081770055000600c80530b22009401380010fa2200c1fc805f19de3ec4539802d253d017e00087d1004a558430c870e80a7003c07a80db00f61eba012c5ef0001004e677809f0c8e106c20e810124c21592000c1350032003c09880250252016c09285e90026018403487cf0ffe200c00083f900a602aa02dc06b0f69004e00987cf13f218645164013801e006409880250bd2004c2b3807b0a8214fc081921d08d2031405081790a45014e0718cee804b00940a5814f0b223aa40d04013801e004a00cc091026a01ac02f805b026237ac2ee80190ee60a0402987d11ac2361438b87fd23ca191469f405b80be01ac09a8091001e016c3b987f1152205d40b58545155213fc032817f00d9019600a801280b70054007805a80bf01ac09a80150122003c3da805b8316004e07a801280a701b412980d70825012e2a28aa9001500965dd814e80270e742ac87b2801f003c00980251ffa176c02591ff016e488a026c5070bda18c2012c0251bd6004c007804b01a20d7c0dd86b500424efc694878313e9012e007801300f616d2012c0b70026003c01291ff24c9009605b8013001e488a00cc01913ce22944ef40198032285c8ad89ca80332d1445294008027003c0368019004a22e402683bd07ca1fb43f58055009600dc009804f14c2014a009c2e1155e004a025c25304a210043e9815304a247fc05180408027012c009404d8032009402a835f00820b840368ee302121fdcaef90a501a61512012c01900da01342db8deb07d60d7c012404d80d20064170804d01a22fc4027805520d600fc04d877e809b0154020801905c201b401c80b7034e05b406b9614807305dc128802b839600aa00cc019117201b40358039009a16dc6f585db0fd200dc02a81871d1a1644554846b089652ac659404d81a222e45f8804f009a0fac3f580550a8a03fc01b8aaf00a7372401f404d8fee00dc0688bf1009e148406b8055002a14440268053170e1514554844b0379014e02a86eb095a23a4039404d80aa00dc0688bf1009e1484026817a807301b401c85b7004b00940204039803201b4007803904a601741fd8041035e2d74aef87f701a615148a890a508961504029877f00b617a42b28bef031e145202dc0550a2201ec318403987ca0b8c5c795df0e160bcc069807710b6077408e401982ee01b400c8deb007203440dd8073058a2f3c61c80548073010400c85b700da00966a680548033006412880b902ee01a4036800f0df6009401b91ff009e148404687d500ba01bc02a80b720d600fc60687170e3e1c7401c83bd07ca3ff405d825309860fec02d8e670ef5016e09d813907821db201cc0d10fee151401c84dd214a112c033808523d101368ff80d105c601342568159229e00c471c81e2804b0064128803700ba010403f806d008206bc007802516ba006412881770fee015405b81a7181a1c5c01c877f05c62e1c144848b00b6518c018405b8bc249448c588188073454415e85448057015405b8c0c804b1bec02e806d07f20fec12983e505c62e3c1d9877f0506019c8fb80b7057a069a00cc05d00da00645a18130803301a43e7805d00da060400c806d23fe017420380a500d208b45a18c9b018e052c01f8bef0abe2aa40b18544803301a402e806d080e02942f4822c801f0d34015800f00b6022c01d808f00b60d34015800f011600ec04182e10efe18d403282f5004a05b405b80190e8a499c77182cb01ee017c0e680791a960dcc4b54019801e022c01d802b00b6012404185db069a0b840b68039020a00dc20f8427084a0064058926901520d0494c40d585c2077409b40b180c60b8406a854508d204043a280b127ea0542041c05b0bb60d34015800f011600ec170877f020601ac3f891f7062a0af4041409387ca040a047c5db00a605841f7408b80b6176c01582e1069a2a4c068835f011607742a284692aca02c40b8812b04660362045c02b15260b84068834d29f9020e024803900be0924101907c80f331b44f1405b801e00ac170834d1ffa0d7c18c831701a6019c0f0803a801f00ac170834d00b603740078a9306be0a2c03c914f068d01e600780d100560d7c549828b1bd62fc402783ed1ffa020c087805b01ba0b8419082f5042e07741bb854510da) (ReplayFast.packedGroup 6 0x4c9a024c04506f2081c5b680eb020e012406a810080f301141508917041a255c06193f480bb00dc2de805c801701140058a92808b01f4027806d00f2011203ec0f5004101e608f80328003000401b400587f2001201fc02f00a900e601a803f0aee00e2033c145028e019a03bc03310f6013a032d0bb1a16399413c8064800300cc37e80590b7a00040c940758002039a002c005171500460008010801b00040064073800247b2038c005211d01be0008fea80d700047f84069800202fa032c0010169018e00083e080c30004848405f800224ca02ec0052c81016e000811080b3000404e40578002025202ac0012611014e002811680a300044e0404f8002015a026c00113d5001e0008006808700044b940418002283201fc001147100f60008a46807300044fe40358002286a016c00114610096000898e8043000404e80b7277d007e000882a803700bc66440058002001200ad2cf0029006635a93be802b295c527400b82ba06e448b40018036002c0008036801f003c1ad95a6801f15f44d9400180020674023400b8016025c00a81350032358c00d800b012e005403681350306003c03580388033002c00d8097002a01b400781350bd217bc86182530032007c0a18190803f4874007806b1ef90066096818c8017006c0078645002a00cc036806b026a000400f880517c60fe4055825305d200843ff87d100321ce439b803d027e0ed41dd921d0dba04b40054021808e1dac0b48038803f00940078645002a006c019806d00d604d400085e90bde00b401087d30032094c01a801e805b006c09a85ef00da003c03584010072094a010c5ef01ae011c40080a5007201141299005008203ac0104025802a006c09a806b001e00942f7806d17c633b41294015803600cc0008047001e04d438b8721009a0054022803f00da037c040836500aa01cc04480410af613ac07584730122013c06b8f90802b04d4035800f00361c5c390803f0c8a00640228001008e01b40868043002900663e887d3005a094a00ac00f003604d4390803f0c8a1c5c000804700da2eac02e805107f2100412982e902e62a6c00a83e90031014600d806d026a2eac02e8001008e200c3b5809102d2006c007806b007205bc1294043808a1ca4393806f0bde1fec2fd87fd007203343658253106a0efc8028ebf008610f421f83d307821d3c3a8862508ce128402a404d801e006c09a806d00d60094390803f1686298402e403987be00d60a1812d243a3df2016ca9b002a050c1ef4025a24a050c0968ffd1ef9006e00080e4801f00e40078a570002006a007c001001e04d4012857d00f9003e0358001001e00b401a400f8002388c01a83e505c6024c26f8067169a52443bf800f0c8e030a01ac10d259e059a016c3e50fe500ae1ad89c2804f0d6c5994025804e5764abb402184a601141df82d5161601ca00fc7390e6e00f409f80f302461b3c90f40159522065a007d5bf2b764132000c01f004a00cc00a803f0c6e003c00080f100da008412982d5006e1f6406d802b06c60d940398041017a0622015c025002a007c007800101e201b40108253077e00cc01b80db005a00ac6ef8c7f006a16447d88cdb02f2160413c84531826241c0434035808206bc037805500f601340d78d4d02ca110a015c03f0c6e00aa016c025002a00bc0d3402b85aa1f640c4401f804a0054007800101e201b40108253077e00cc01b80db01be017405683fb003e00ac027913917023a5c06e8041176616442bc8490805700fc12980ad0c6e1f647ad401f80d205dc03683fb006600fc1df806f005e1c6463f843d07a613947e7889e802b003c00080f1004a01b4010801f01be0d8c0ad807301ae02dc02a801500a214440bb84390c61007e0008021004a00cc036800f01e2007c31a8769017218f431d87350056056c093803503ae089c0f5802c806b035c0278663006e02245e38473002a39da015c25301e20efc029866300de017489c90a71bfa06dc0158098803f0094007800101e2008406d801f006901461038050803f01b412983bf00a6056c3318033006e2fcc0448051003d014e1fe902a803f00cc16a806d077e0bf40ec8c7f032a02dc034817701ae01b4037801f0eb61d4c21b871d02ca18ba00fc06902ee035c036806f087a0f4c00f875300aa005438e8120806b0094007800101e201b40108253077e00dc02e83fb1d2e010412983bf05aa036c17f80b300a62fc437880350bb645646ec405384a6013c046852101c101460ad87350c8a049c016c02d178d00d63788a8d17e100ae55786450e6a00dc0e38c8523ca1ba403184f902ad0086000802b00c21ed40388051004216442c0805300b22e642258611006901662c884b70aba09e453a40538b221ed42c080711f562d1c74e8deb0fda042c73280c880430004015806100a2009402a80b700da003c078803700f6010402c80ad00ba00cc01f863701b6008407e81af0a2201bc02d804d0d66017c0d481fb221d01460298aaf0e6a2c145618289020e00c4102805107ad018601280b7034e00940008033001e03c4034909f00e602e40bb80b70056036c028807b00c101462c880510e82081408380a102665142030c0f100da01540378041006e303438e871f035e14440108cdd00bf016c31886b30355016e2df90c080b3107c67782e900e2)) (q (ReplayFast.packedGroup 4 0xfe0a680448077026c0224031a9220112015cd6d0089009e29280448047044c0224021a4ea011200ec2e30089005e76580591cb1004e022815d0252004a007c00314be2d5c8bc40098012003c010804d06e6010a00aca572c75003e0078021004a002602c805d0011003e007802100a2008c08c86fd0042014402c80a70011003e0728045016e0b8402c800307a90026010834d001200ec532800f002a1ad400b804505c201e200ac0210012003c34a8015002f01fc52740158042002400b8a64801f011401080090076299406882e1004a0d34686803102be01f2004c0450042003c00e8059001249d45b688e3180602dc0248d6680130024035837300dd003e0138021002a014405b8119001e3ca2013c021002a00ac0408021002a014c0154015808a005404d80eb040e49d45b680b711c6300c347939b004e0114549835f00e6410200ac03f0029006e00d8060807f0114170800314be00fa013ca5300a9008e013802280f33e940ae88e31c1e03ec59a8078810306cc0104051809a0d6c0284053808a008400e8a65000616447468b87089615742f48052805700ac4f6407fa42a15b407c83711301002600489ec804b01341b8802480fb01f400bc045004200ec08a815d0542005c4718e0f01f60c1a001c003008901f652f87810d2a) (q (ReplayFast.packedGroup 3 0x160278003816e000c0024007803a00ac01f80310c8e052400a400580f60152001c00700c6001c0018051003d000e00380590006003c00580070012003401e804100b2004401a805f0bfe001403a4011800e0024006803d005a03ac68e8068801f001c001805900b6001c0048013259e01d2001c059000e000c005c025277d000e0038009003a000c0058038800b0014010400d8022107c0138fd70019001e07280070f02003c5328018802b008c033804a801f001c004801d001d001e0038009001700ec6774007802a001c004800b0052006c03280168053002c017803719920182005c78100120074001800b0051) (ReplayFast.packedGroup 1 0x601dc00180050066002c0008007000a000c12980090065002e038804680135414036400180060014000800300ad))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466968 : (runProg 6 (evenMask 217) (s2466968,get4 s2466968 0) p2466968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h56 h64 h96 h100 h105 h112 h114 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2466968 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3233 u64 64) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z4113,Z928,Z928⟩,Z1538,Z2395⟩,⟨⟨(R u71 Z312 71),Z3866,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1091 70),Z1768,Z2633⟩,⟨⟨Z516,(R Z3965 u114 114),Z516,Z516⟩,(R Z1293 u154 154),(R u71 Z2003 71),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1410,Z2237,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,Z4134,Z963,Z963⟩,Z1575,(R u48 Z2437 48)⟩,⟨⟨(R u1 Z377 1),Z3910,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1130 7),(R Z1825 u164 164),Z2655⟩,⟨⟨Z560,Z3983,Z560,Z560⟩,Z1322,(R u57 Z2076 57),(R u56 Z2811 56)⟩,⟨⟨Z735,(R Z4056 u114 114),Z735,Z735⟩,Z1456,Z2278,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z161,Z3376,Z161,Z161⟩,⟨Z995,Z4161,Z995,Z995⟩,(R (R Z1612 u64 64) u160 160),(R u57 Z2502 57)⟩,⟨⟨Z443,Z3928,Z443,Z443⟩,(R u56 Z1176 56),(R Z1901 u69 69),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z609,(R Z4001 u114 114),Z609,Z609⟩,Z1365,(R (R Z2166 u105 105) u122 122),Z2850⟩,⟨⟨(R u65 Z830 65),Z4075,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1483,Z2335,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1039,Z1704,(R Z2567 u178 178)⟩,⟨⟨Z480,Z3947,Z480,Z480⟩,(R u121 Z1246 121),Z1952,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z648 6),(R Z4019 u96 96),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1385,(R (R Z2220 u105 105) u123 123),(R u57 Z2916 57)⟩,⟨⟨Z882,(R Z4093 u96 96),Z882,Z882⟩,Z1512,(R Z2377 u112 112),(R (R Z3180 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3237 u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4118,Z935,Z935⟩,Z1543,Z2420⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3897,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1099 70),Z1784,(R Z2642 u123 123)⟩,⟨⟨Z524,Z3969,Z524,Z524⟩,Z1297,(R u56 (R u48 Z2019 48) 56),Z2771⟩,⟨⟨(R u7 Z706 7),Z4042,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u48 Z2241 48),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3320,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z974 u148 148),Z4139,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1581 u96 96),(R u48 Z2450 48)⟩,⟨⟨(R u65 Z402 65),(R Z3914 u96 96),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1146 71),Z1869,(R u56 Z2659 56)⟩,⟨⟨Z569,Z3987,Z569,Z569⟩,(R Z1345 u155 155),Z2126,(R u56 Z2815 56)⟩,⟨⟨Z751,Z4061,Z751,Z751⟩,Z1462,Z2311,Z3052⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3385,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1001,(R Z1661 u161 161),(R u121 Z2529 121)⟩,⟨⟨Z454,Z3934,Z454,Z454⟩,Z1190,(R u6 Z1923 6),(R Z2721 u181 181)⟩,⟨⟨Z616,Z4005,Z616,Z616⟩,(R Z1373 u123 123),(R Z2191 u171 171),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z837 65),Z4079,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,(R u48 Z2341 48),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1048,Z1724,Z2613⟩,⟨⟨Z490,Z3951,Z490,Z490⟩,(R u121 Z1255 121),(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4023,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u48 Z2224 48),(R u57 Z2920 57)⟩,⟨⟨(R Z897 u114 114),(R Z4099 u96 96),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1517,Z2382,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3257,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z4123,Z945,Z945⟩,Z1547,Z2425⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1105,(R Z1795 u100 100),Z2647⟩,⟨⟨Z532,Z3975,Z532,Z532⟩,Z1307,(R u56 (R u48 Z2028 48) 56),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u96 96),Z2253,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,(R Z4151 u114 114),Z979,Z979⟩,(R Z1585 u96 96),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨(R Z417 u105 105),Z3918,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1153 71),Z1883,Z2663⟩,⟨⟨Z577,(R Z3991 u100 100),Z577,Z577⟩,Z1350,(R Z2140 u170 170),Z2823⟩,⟨⟨Z760,(R Z4065 u100 100),Z760,Z760⟩,Z1471,(R Z2326 u125 125),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1013,(R u65 Z1679 65),Z2557⟩,⟨⟨Z463,Z3938,Z463,Z463⟩,Z1216,(R u70 Z1940 70),Z2730⟩,⟨⟨Z625,Z4011,Z625,Z625⟩,Z1377,(R Z2195 u171 171),(R u56 Z2869 56)⟩,⟨⟨Z854,Z4084,Z854,Z854⟩,Z1492,Z2360,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3610,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1056 u69 69),(R (R Z1745 u100 100) u114 114),(R Z2619 u179 179)⟩,⟨⟨Z498,(R Z3955 u100 100),Z498,Z498⟩,(R u121 Z1261 121),(R u71 Z1988 71),(R u56 Z2756 56)⟩,⟨⟨(R u70 Z673 70),Z4029,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,(R u48 Z2228 48),(R u57 Z2924 57)⟩,⟨⟨Z903,(R Z4103 u100 100),Z903,Z903⟩,(R Z1529 u96 96),(R u48 Z2386 48),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3263 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4129,Z952,Z952⟩,Z1555,(R Z2431 u112 112)⟩,⟨⟨Z368,Z3906,Z368,Z368⟩,(R u7 Z1124 7),(R Z1820 u164 164),Z2651⟩,⟨⟨(R Z552 u140 140),Z3979,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1318 u122 122),(R u57 Z2067 57),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z727 71),(R Z4051 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u157 157),(R (R Z2271 u100 100) u112 112),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z4156,Z987,Z987⟩,Z1604,(R u57 Z2493 57)⟩,⟨⟨Z431,Z3922,Z431,Z431⟩,Z1163,Z1890,Z2667⟩,⟨⟨Z590,Z3995,Z590,Z590⟩,Z1356,Z2156,Z2845⟩,⟨⟨(R u65 Z821 65),(R Z4070 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R u48 Z2330 48),Z3096⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1032,Z1693,(R Z2563 u178 178)⟩,⟨⟨Z472,Z3943,Z472,Z472⟩,(R u57 Z1226 57),(R u70 Z1947 70),Z2738⟩,⟨⟨(R Z631 u69 69),Z4015,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1381,Z2205,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z863,Z4089,Z863,Z863⟩,Z1497,Z2365,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3661,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),Z1751,Z2626⟩,⟨⟨Z507,Z3959,Z507,Z507⟩,Z1287,(R u71 Z1997 71),Z2761⟩,⟨⟨(R u70 Z679 70),Z4033,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,Z2232,(R u57 Z2928 57)⟩,⟨⟨Z913,(R Z4108 u100 100),Z913,Z913⟩,Z1534,(R u48 Z2390 48),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3234 u64 64) u191 191),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4114,Z929,Z929⟩,Z1539,Z2399⟩,⟨⟨(R u71 Z313 71),Z3868,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),Z1769,Z2636⟩,⟨⟨Z519,(R Z3966 u114 114),Z519,Z519⟩,(R Z1294 u154 154),(R u71 Z2004 71),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z695 7),Z4038,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,Z2238,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3317,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z965,Z4135,Z965,Z965⟩,Z1576,(R u48 Z2439 48)⟩,⟨⟨(R u1 Z383 1),Z3911,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),Z1852,Z2656⟩,⟨⟨Z562,Z3984,Z562,Z562⟩,Z1328,(R u57 Z2078 57),(R u56 Z2812 56)⟩,⟨⟨Z739,Z4057,Z739,Z739⟩,Z1457,Z2280,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z162,Z3378,Z162,Z162⟩,⟨Z996,Z4165,Z996,Z996⟩,(R (R Z1613 u64 64) u160 160),(R u57 Z2503 57)⟩,⟨⟨Z450,Z3929,Z450,Z450⟩,(R u56 Z1178 56),Z1905,(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨⟨Z610,(R Z4002 u114 114),Z610,Z610⟩,(R Z1370 u123 123),(R (R Z2167 u105 105) u122 122),(R Z2853 u120 120)⟩,⟨⟨(R u65 Z832 65),Z4076,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1484,Z2337,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1041,Z1705,Z2594⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,(R u121 Z1249 121),Z1958,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z650 6),(R Z4020 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1386,(R Z2221 u123 123),(R u57 Z2917 57)⟩,⟨⟨(R Z894 u114 114),(R (R Z4095 u96 96) u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1513,(R Z2378 u112 112),(R (R Z3181 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4120,Z937,Z937⟩,Z1544,Z2421⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3898,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1100 70),Z1786,(R Z2644 u123 123)⟩,⟨⟨Z525,Z3970,Z525,Z525⟩,Z1298,(R u48 Z2022 48),Z2787⟩,⟨⟨(R Z709 u143 143),Z4043,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1421,(R u48 Z2242 48),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3321,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z975 u148 148),(R Z4147 u114 114),(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1582 u96 96),(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R u65 Z405 65),(R Z3915 u100 100),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R Z1876 u5 5),(R u56 Z2660 56)⟩,⟨⟨Z574,Z3988,Z574,Z574⟩,(R Z1346 u155 155),Z2135,Z2817⟩,⟨⟨(R u48 Z752 48),Z4062,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1465,Z2317,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3386,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1002,(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨Z457,Z3935,Z457,Z457⟩,(R (R Z1213 u96 96) u120 120),(R u6 Z1925 6),(R Z2722 u181 181)⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,(R Z1374 u123 123),(R Z2192 u171 171),(R Z2857 u120 120)⟩,⟨⟨Z840,Z4080,Z840,Z840⟩,Z1488,(R u48 Z2342 48),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3546,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1051 u69 69),(R (R Z1742 u100 100) u114 114),(R Z2615 u179 179)⟩,⟨⟨Z493,Z3952,Z493,Z493⟩,(R u121 Z1257 121),(R u7 Z1976 7),Z2753⟩,⟨⟨(R u70 Z667 70),(R Z4025 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,Z2225,(R u57 Z2921 57)⟩,⟨⟨Z898,(R Z4100 u96 96),Z898,Z898⟩,Z1525,(R u48 Z2383 48),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3258 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,(R Z4125 u114 114),Z947,Z947⟩,Z1549,Z2427⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3903,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1110,(R Z1796 u100 100),(R u56 Z2648 56)⟩,⟨⟨Z534,Z3976,Z534,Z534⟩,Z1309,(R (R Z2061 u112 112) u120 120),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u71 Z721 71),Z4048,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1427 u96 96),Z2259,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R Z4152 u114 114),Z980,Z980⟩,Z1586,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z421,Z3919,Z421,Z421⟩,(R u71 Z1155 71),Z1884,(R u56 Z2664 56)⟩,⟨⟨Z578,(R Z3992 u100 100),Z578,Z578⟩,Z1351,(R Z2141 u170 170),Z2824⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4066,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1476 u125 125),(R (R Z2327 u105 105) u125 125),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3422,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1019,(R u65 Z1682 65),Z2559⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,(R u57 Z1220 57),(R u70 Z1941 70),Z2732⟩,⟨⟨(R Z627 u69 69),Z4012,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,(R Z2196 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z856,Z4085,Z856,Z856⟩,Z1493,Z2361,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),Z1746,Z2621⟩,⟨⟨Z503,(R Z3956 u100 100),Z503,Z503⟩,Z1263,(R u71 Z1991 71),(R u56 Z2757 56)⟩,⟨⟨(R u70 Z674 70),Z4030,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,(R u48 Z2229 48),(R u57 Z2925 57)⟩,⟨⟨Z905,(R Z4104 u100 100),Z905,Z905⟩,(R Z1530 u96 96),(R u48 Z2387 48),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3291,Z35,Z35⟩,⟨Z954,Z4130,Z954,Z954⟩,Z1571,(R Z2432 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3907,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R Z1821 u164 164),(R u56 Z2652 56)⟩,⟨⟨(R Z553 u140 140),Z3980,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1319 u122 122),(R u57 Z2070 57),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z729 71),Z4052,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1452 u157 157),(R (R Z2274 u100 100) u112 112),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4157,Z990,Z990⟩,(R Z1608 u160 160),(R u57 Z2496 57)⟩,⟨⟨Z433,(R Z3925 u114 114),Z433,Z433⟩,(R u56 Z1170 56),Z1892,Z2682⟩,⟨⟨Z596,Z3996,Z596,Z596⟩,Z1359,Z2158,Z2846⟩,⟨⟨(R u65 Z824 65),Z4071,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),(R u48 Z2331 48),Z3097⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3470,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1034,Z1696,(R Z2564 u178 178)⟩,⟨⟨Z473,Z3944,Z473,Z473⟩,(R u57 Z1229 57),(R u70 Z1949 70),Z2739⟩,⟨⟨Z633,Z4016,Z633,Z633⟩,Z1382,Z2214,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z866,(R (R Z4090 u96 96) u100 100),Z866,Z866⟩,Z1499,Z2372,Z3158⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1079 u150 150),Z1754,Z2627⟩,⟨⟨Z510,Z3960,Z510,Z510⟩,(R Z1290 u154 154),(R u71 Z1999 71),Z2762⟩,⟨⟨Z682,Z4034,Z682,Z682⟩,Z1404,(R u48 Z2234 48),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z916,(R Z4110 u100 100),Z916,Z916⟩,Z1535,(R u48 Z2392 48),Z3228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3235 u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,(R Z4116 u114 114),Z931,Z931⟩,Z1540,Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3895,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1095 70),Z1772,Z2639⟩,⟨⟨Z521,Z3967,Z521,Z521⟩,(R Z1295 u154 154),Z2005,(R u56 Z2768 56)⟩,⟨⟨(R u7 Z700 7),Z4039,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2239,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3318,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z966,Z4137,Z966,Z966⟩,Z1578,(R u48 Z2442 48)⟩,⟨⟨(R u65 Z396 65),Z3912,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z1860,Z2657⟩,⟨⟨Z563,Z3985,Z563,Z563⟩,(R Z1343 u155 155),(R u57 Z2080 57),(R u56 Z2813 56)⟩,⟨⟨(R u48 Z746 48),Z4058,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1459,Z2304,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨Z998,Z4166,Z998,Z998⟩,Z1640,(R u121 Z2525 121)⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R u56 Z1181 56),(R u6 Z1918 6),Z2700⟩,⟨⟨Z612,Z4003,Z612,Z612⟩,(R Z1371 u123 123),(R (R Z2168 u105 105) u122 122),(R Z2854 u120 120)⟩,⟨⟨(R u65 Z834 65),(R Z4077 u96 96),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1485,Z2339,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3505,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1043,Z1707,Z2607⟩,⟨⟨Z484,Z3949,Z484,Z484⟩,(R u121 Z1251 121),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),Z4021,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R (R Z2222 u105 105) u123 123),(R u57 Z2918 57)⟩,⟨⟨(R Z895 u114 114),(R Z4096 u96 96),(R Z895 u114 114),(R Z895 u114 114)⟩,Z1514,(R Z2379 u112 112),(R (R Z3182 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z4121,Z939,Z939⟩,Z1545,Z2422⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3900,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1102 70),Z1789,(R Z2645 u123 123)⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,Z1301,(R u56 Z2023 56),Z2788⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u96 96),Z2243,(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R Z976 u148 148),(R Z4148 u114 114),(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1583 u96 96),(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨(R u65 Z408 65),(R Z3916 u100 100),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),Z1880,Z2661⟩,⟨⟨Z575,(R Z3989 u96 96),Z575,Z575⟩,(R Z1347 u155 155),(R Z2138 u170 170),Z2819⟩,⟨⟨(R u48 Z755 48),Z4063,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1466,(R (R Z2323 u105 105) u125 125),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1003,(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,(R (R Z1214 u96 96) u120 120),(R u70 Z1935 70),Z2727⟩,⟨⟨Z619,Z4009,Z619,Z619⟩,Z1375,(R Z2193 u171 171),(R u56 Z2863 56)⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,Z1490,(R u48 Z2343 48),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3581,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1053 u69 69),(R (R Z1743 u100 100) u114 114),(R Z2616 u179 179)⟩,⟨⟨Z495,(R Z3953 u96 96),Z495,Z495⟩,(R u121 Z1258 121),(R u7 Z1977 7),(R u56 Z2754 56)⟩,⟨⟨(R u70 Z668 70),Z4026,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,Z2226,(R u57 Z2922 57)⟩,⟨⟨Z900,(R Z4101 u96 96),Z900,Z900⟩,Z1526,(R u48 Z2384 48),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3259 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z4126,Z950,Z950⟩,Z1550,(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3904,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R Z1797 u100 100),Z2649⟩,⟨⟨(R Z550 u140 140),Z3977,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1312,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u71 Z723 71),Z4049,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,Z2265,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4153,Z981,Z981⟩,Z1590,Z2488⟩,⟨⟨Z424,Z3920,Z424,Z424⟩,(R u71 Z1156 71),Z1886,(R u56 Z2665 56)⟩,⟨⟨Z579,Z3993,Z579,Z579⟩,Z1353,(R Z2143 u170 170),Z2843⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4067,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1477 u125 125),(R (R Z2328 u105 105) u125 125),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1022,(R u65 Z1685 65),Z2560⟩,⟨⟨Z468,Z3941,Z468,Z468⟩,(R u57 Z1223 57),(R u70 Z1944 70),Z2733⟩,⟨⟨(R Z628 u69 69),Z4013,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1379,Z2201,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z858,Z4087,Z858,Z858⟩,Z1494,Z2362,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3645,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),Z1748,Z2623⟩,⟨⟨Z504,Z3957,Z504,Z504⟩,Z1269,(R u71 Z1993 71),Z2758⟩,⟨⟨(R u70 Z676 70),Z4031,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u48 Z2230 48),(R u57 Z2926 57)⟩,⟨⟨Z907,(R (R Z4106 u100 100) u114 114),Z907,Z907⟩,(R Z1531 u96 96),(R u48 Z2388 48),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3314 u96 96) u112 112) u120 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z955,Z4131,Z955,Z955⟩,Z1572,(R Z2433 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3908,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R Z1823 u164 164),(R u56 Z2653 56)⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,(R Z1320 u122 122),(R u57 Z2072 57),(R u56 Z2809 56)⟩,⟨⟨(R u71 Z730 71),Z4053,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u157 157),(R (R Z2275 u100 100) u112 112),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z4159,Z992,Z992⟩,(R (R Z1609 u64 64) u160 160),(R u57 Z2497 57)⟩,⟨⟨Z437,(R Z3926 u114 114),Z437,Z437⟩,(R u56 Z1172 56),Z1895,(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨⟨Z599,Z3997,Z599,Z599⟩,Z1360,Z2161,Z2847⟩,⟨⟨(R u65 Z826 65),Z4072,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,(R u48 Z2332 48),Z3098⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1035,Z1698,(R Z2565 u178 178)⟩,⟨⟨Z474,Z3945,Z474,Z474⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2742⟩,⟨⟨(R u6 Z644 6),Z4017,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,(R (R Z2217 u105 105) u123 123),(R u57 Z2914 57)⟩,⟨⟨Z873,(R Z4091 u96 96),Z873,Z873⟩,Z1500,Z2374,Z3176⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3823,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1086 70),Z1760,Z2630⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,(R Z1291 u154 154),(R u71 Z2000 71),(R u56 Z2764 56)⟩,⟨⟨Z686,(R Z4035 u96 96),Z686,Z686⟩,Z1405,(R u48 Z2235 48),(R u121 Z2943 121)⟩,⟨⟨Z921,(R Z4111 u100 100),Z921,Z921⟩,Z1536,Z2393,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3236 u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4117,Z933,Z933⟩,Z1541,Z2419⟩,⟨⟨Z315,Z3896,Z315,Z315⟩,(R u70 Z1097 70),Z1783,(R Z2641 u123 123)⟩,⟨⟨Z522,Z3968,Z522,Z522⟩,Z1296,(R u48 Z2016 48),Z2770⟩,⟨⟨(R u7 Z703 7),(R Z4041 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,(R u48 Z2240 48),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3319,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u148 148),Z4138,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1579,(R u48 Z2448 48)⟩,⟨⟨(R u65 Z399 65),(R Z3913 u96 96),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z1866,(R u56 Z2658 56)⟩,⟨⟨Z568,Z3986,Z568,Z568⟩,(R Z1344 u155 155),Z2117,(R u56 Z2814 56)⟩,⟨⟨(R u48 Z749 48),Z4060,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1460,Z2306,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z164,Z3384,Z164,Z164⟩,⟨Z1000,Z4167,Z1000,Z1000⟩,(R u1 Z1644 1),(R u121 Z2528 121)⟩,⟨⟨Z453,Z3933,Z453,Z453⟩,Z1184,(R u6 Z1920 6),Z2707⟩,⟨⟨Z613,Z4004,Z613,Z613⟩,(R Z1372 u123 123),Z2170,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z835 65),(R Z4078 u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,(R u48 Z2340 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1045,Z1710,Z2610⟩,⟨⟨Z487,Z3950,Z487,Z487⟩,(R u121 Z1252 121),(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4022,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,Z2223,(R u57 Z2919 57)⟩,⟨⟨(R Z896 u114 114),(R Z4097 u96 96),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1516,(R Z2381 u112 112),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4122,Z942,Z942⟩,Z1546,Z2424⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1103 70),(R Z1794 u100 100),(R Z2646 u123 123)⟩,⟨⟨Z527,Z3974,Z527,Z527⟩,Z1303,(R u56 (R u48 Z2025 48) 56),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u96 96),Z2252,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3325,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u148 148),(R Z4150 u114 114),(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1584 u96 96),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R u65 Z411 65),Z3917,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),Z1881,Z2662⟩,⟨⟨Z576,(R Z3990 u96 96),Z576,Z576⟩,Z1349,(R Z2139 u170 170),Z2820⟩,⟨⟨(R u48 Z758 48),(R Z4064 u96 96),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1468,(R (R Z2325 u105 105) u125 125),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3413,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1004,(R u65 Z1676 65),(R Z2537 u114 114)⟩,⟨⟨Z460,Z3937,Z460,Z460⟩,(R (R Z1215 u96 96) u120 120),(R u70 Z1938 70),Z2729⟩,⟨⟨Z622,Z4010,Z622,Z622⟩,Z1376,(R Z2194 u171 171),(R u56 Z2866 56)⟩,⟨⟨Z847,(R Z4083 u114 114),Z847,Z847⟩,Z1491,(R u48 Z2345 48),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3603,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1055 u69 69),(R Z1744 u114 114),(R Z2618 u179 179)⟩,⟨⟨Z496,(R Z3954 u96 96),Z496,Z496⟩,(R u121 Z1260 121),(R u7 Z1978 7),(R u56 Z2755 56)⟩,⟨⟨(R u70 Z670 70),Z4027,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,Z2227,(R u57 Z2923 57)⟩,⟨⟨Z902,(R Z4102 u100 100),Z902,Z902⟩,(R Z1528 u96 96),(R u48 Z2385 48),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3260 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4127,Z951,Z951⟩,Z1553,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3905,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),Z1800,Z2650⟩,⟨⟨(R Z551 u140 140),Z3978,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1317 u122 122),(R (R (R Z2063 u100 100) u112 112) u120 120),Z2806⟩,⟨⟨(R u71 Z726 71),(R Z4050 u96 96),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u157 157),(R (R Z2270 u100 100) u112 112),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4155,Z986,Z986⟩,Z1595,(R u57 Z2490 57)⟩,⟨⟨Z425,Z3921,Z425,Z425⟩,Z1158,Z1889,(R u56 Z2666 56)⟩,⟨⟨Z580,Z3994,Z580,Z580⟩,Z1354,Z2154,Z2844⟩,⟨⟨(R u1 Z795 1),Z4068,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),Z2329,Z3095⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1027 u5 5),(R Z1687 u105 105),(R Z2562 u178 178)⟩,⟨⟨Z469,Z3942,Z469,Z469⟩,(R u57 Z1225 57),(R u70 Z1946 70),Z2736⟩,⟨⟨(R Z630 u69 69),Z4014,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1380,Z2203,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z860,Z4088,Z860,Z860⟩,Z1496,Z2363,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),Z1749,Z2624⟩,⟨⟨Z506,Z3958,Z506,Z506⟩,Z1286,(R u71 Z1994 71),Z2760⟩,⟨⟨(R u70 Z677 70),Z4032,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1399,Z2231,(R u57 Z2927 57)⟩,⟨⟨Z911,(R Z4107 u100 100),Z911,Z911⟩,(R Z1533 u96 96),(R u48 Z2389 48),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z958,(R Z4133 u114 114),Z958,Z958⟩,Z1573,(R u48 Z2436 48)⟩,⟨⟨(R u1 Z376 1),Z3909,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1129 7),(R Z1824 u164 164),(R u56 Z2654 56)⟩,⟨⟨Z557,Z3982,Z557,Z557⟩,(R Z1321 u122 122),(R u57 Z2074 57),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z732 71),Z4054,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,Z2276,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨Z993,Z4160,Z993,Z993⟩,(R (R Z1610 u64 64) u160 160),(R u57 Z2499 57)⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,Z1174,(R Z1900 u69 69),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨⟨(R Z602 u5 5),Z3998,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1362,(R (R Z2164 u105 105) u122 122),Z2849⟩,⟨⟨(R u65 Z828 65),Z4074,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1482,(R u48 Z2333 48),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3491,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1037,Z1701,(R Z2566 u178 178)⟩,⟨⟨Z478,Z3946,Z478,Z478⟩,(R u57 Z1235 57),(R u70 Z1951 70),Z2745⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1384,(R (R Z2219 u105 105) u123 123),(R u57 Z2915 57)⟩,⟨⟨Z876,(R Z4092 u96 96),Z876,Z876⟩,Z1505,(R Z2376 u112 112),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1089 70),Z1763,Z2632⟩,⟨⟨Z513,Z3962,Z513,Z513⟩,(R Z1292 u154 154),(R u71 Z2002 71),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z691 7),(R Z4036 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,(R u48 Z2236 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z926,(R Z4112 u100 100),Z926,Z926⟩,Z1537,Z2394,(R (R Z3232 u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466968 ok2466968)
