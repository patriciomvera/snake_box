import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2466176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722662957) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 16644087928) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 279256166205636650) (lf 14966972619)) (node (node (lf 385041) (lf 17249018041) (lf 385041) (lf 385041)) (node (lf 3837174995301750308872) (lf 15704662122) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823350956063) (lf 119311441764505)) (node (node (lf 7822230218758660702340) (lf 3178761) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 123710025195727)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (node (lf 270246767524872212) (lf 139654889193596) (lf 270246767524872212) (lf 270246767524872212)) (lf 128107132035209) (lf 60480119652422))) (node (node (node (lf 873787397950718084) (lf 1135037413930598572) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 12483354682) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026781) (lf 941365585509941392)) (node (node (lf 1187857) (lf 17181941996) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 119856968712216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 864796144299262110) (lf 9150593986187843240136)) (node (node (lf 711652314142883974) (lf 3178773) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226795) (lf 13422690376) (lf 12819226795) (lf 12819226795)) (lf 117111747289283) (lf 9371950412022486253726)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (lf 34088618967062) (lf 12175328519692063694914) (lf 66528037642341))) (node (node (node (lf 1237127) (lf 7449960495) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 15704580202) (lf 125905692565667) (lf 125905692565667)) (lf 95509714816837451367415836) (lf 51132995510293)) (node (node (lf 5570224147) (lf 141304358887647) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389105) (lf 414381199000682522)) (node (node (lf 119307280507029) (lf 3195173) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494582086001678942224) (lf 128657222615126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5302198343) (lf 827491)) (node (node (lf 4228112407) (lf 1106053) (lf 4228112407) (lf 4228112407)) (lf 35737953542169) (lf 5167996997) (lf 128108407095464))) (node (node (node (lf 368645) (lf 508967238281003088) (lf 368645) (lf 368645)) (node (lf 3154436131) (lf 12483436602) (lf 3154436131) (lf 3154436131)) (lf 139100905971869) (lf 47834326425623)) (node (node (lf 46732801187861) (lf 141303956119745) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 12839352759550854397980)) (node (node (lf 1269787) (lf 3309885) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 16913268860) (lf 417827) (lf 417827)) (lf 44535120437257) (lf 486445941139456036)) (node (node (lf 35736342749213) (lf 13422862408) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184553) (lf 1062963875027697860) (lf 130857723322538)))) (node (node (node (node (lf 548883) (lf 68726792429613) (lf 548883) (lf 548883)) (node (lf 3422855203) (lf 17046741118) (lf 3422855203) (lf 3422855203)) (lf 279255615845777434) (lf 16040845519)) (node (node (lf 647215) (lf 141303956185305) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 16644186232) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705583) (lf 136903762043081)) (node (node (lf 1677910035) (lf 3178765) (lf 1677910035) (lf 1677910035)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (lf 55530505150531) (lf 140202833862871)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524836) (lf 8560226109437932765320) (lf 60479716769830))) (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 13422878792) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 6107603027)) (node (node (lf 663569) (lf 16980476092) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 10201464856) (lf 58827831877675) (lf 58827831877675)) (lf 1144019321196232862) (lf 9150593986187708924056)) (node (node (lf 1253401) (lf 3211543) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 125907840344261) (lf 141302345490641)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 120410282221763) (lf 66527500738601))) (node (node (node (lf 40134926082057) (lf 8523735087) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 414377900465750036)) (node (node (lf 10134659219) (lf 17114718399) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 88520954912905) (lf 3195179) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 139652339056726) (lf 106114751783085) (lf 106114751783085)) (lf 98530627489893313900199942) (lf 876643)) (node (node (lf 10805829787) (lf 1187973) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 6241787981) (lf 59930565173323))) (node (node (node (lf 9887797121271134814212) (lf 508966138500743216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 13422960712) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 47834259308566)) (node (node (lf 86321931657363) (lf 1157564758855778496) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 1826911)) (node (node (lf 50029859659795) (lf 3350935) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (lf 468418346611146760) (lf 130307766132933)) (node (node (lf 10625612834976808796176) (lf 14362386518) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1116998273120764072) (lf 6376005711) (lf 1941613)))) (node (node (node (node (lf 1335429) (lf 139104127639781) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 1187975) (lf 6644097059) (lf 6644097059)) (lf 104466222637226) (lf 62127843434569)) (node (node (lf 1695889) (lf 2072701) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 17046839422) (lf 128105521160357) (lf 128105521160357)) (lf 96114251527134608856825886) (lf 123709622493337)) (node (node (lf 5838675991) (lf 3293453) (lf 5838675991) (lf 5838675991)) (node (lf 7449468967) (lf 138551351017536) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 122610245099727)) (node (node (lf 1946378261) (lf 3178845) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 1663051) (lf 7047258185))) (node (node (node (lf 1351813) (lf 62129856929839) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 5839151171)) (node (node (lf 1712273) (lf 8523726942) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292768064666533920) (lf 52233044189211)) (node (node (lf 18143619768329) (lf 3195163) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416622121) (lf 128657088397396) (lf 35737416622121) (lf 35737416622121)) (lf 8412634141899923931268) (lf 141302345441441)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (lf 8120639541) (lf 129206509461699) (lf 62129453998121))) (node (node (node (lf 110512261243017) (lf 139654017663182) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021037) (lf 118761551593620)) (node (node (lf 1220629) (lf 141304359002337) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 109963242962996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 122060489179290)) (node (node (lf 119309428007061) (lf 3178801) (lf 119309428007061) (lf 119309428007061)) (node (lf 864788446912544912) (lf 14630649946) (lf 864788446912544912) (lf 864788446912544912)) (lf 927851487757353094) (lf 7181459491)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 7315628109) (lf 495455339820105770))) (node (node (node (lf 1286277) (lf 6577340466) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 14362484822) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 14564384919)) (node (node (lf 117108525670547) (lf 3195139) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 15033909306) (lf 11879686309) (lf 11879686309)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 10404368998033204142098) (lf 3293509) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286629) (lf 136355146301546) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035271) (lf 129757943210180)) (node (node (lf 123708011454623) (lf 1835141) (lf 123708011454623) (lf 123708011454623)) (lf 1531963) (lf 7449731147) (lf 62129722712109)))) (node (node (node (node (lf 1597575) (lf 139104127639725) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 104466155389082) (lf 114912858317001)) (node (node (lf 1433759) (lf 8389361724) (lf 1433759) (lf 1433759)) (node (lf 128105521160329) (lf 105563317338136) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117039) (lf 136904298930377)) (node (node (lf 84023517438318590189256710) (lf 3244303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 119860189937736) (lf 11879702695) (lf 11879702695)) (lf 97926681115943859833552900) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (lf 4228276247) (lf 58829979607107) (lf 7584161833))) (node (node (node (lf 188423) (lf 69826572574799) (lf 188423) (lf 188423)) (node (lf 95119098552483) (lf 1835143) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810925) (lf 1744981)) (node (node (lf 3422724115) (lf 69826371108926) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421881) (lf 52232909905947)) (node (node (lf 252219172996694024) (lf 3211553) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (lf 1630279) (lf 1153045214564909216)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 1053955576194228418) (lf 128108474212521))) (node (node (node (lf 237585) (lf 62129856946257) (lf 237585) (lf 237585)) (node (lf 2751782947) (lf 11275477032) (lf 2751782947) (lf 2751782947)) (lf 139101174472885) (lf 118761551593620)) (node (node (lf 46732801122323) (lf 141304358772929) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 15033860148) (lf 4094009387) (lf 4094009387)) (lf 141300197630113) (lf 68725718605901)) (node (node (lf 7969822190145161576596) (lf 3326257) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 15302656100) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 55531981545509)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 15906480331) (lf 131407546245323))) (node (node (node (lf 1679517) (lf 17047683286) (lf 1679517) (lf 1679517)) (node (lf 2066251531580122365960) (lf 1835153) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4362592303) (lf 999917878962077846)) (node (node (lf 117110136316053) (lf 3293443) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 12913148743045081579550)) (node (node (lf 102814874558611) (lf 3227975) (lf 102814874558611) (lf 102814874558611)) (node (lf 270246767524986916) (lf 16912449648) (lf 270246767524986916) (lf 270246767524986916)) (lf 119310502109321) (lf 129757741613220)) (node (node (lf 123708011454617) (lf 15704563818) (lf 123708011454617) (lf 123708011454617)) (lf 33539064487979) (lf 14027448523) (lf 68726792478797))))) (node (node (node (node (node (lf 548869) (lf 68727060930637) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 279256166205636634) (lf 16040714443)) (node (node (lf 647185) (lf 16712016089) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 917521) (lf 101716705222823) (lf 101716705222823)) (lf 4228341807) (lf 123709622509769)) (node (node (lf 7822230220957683957892) (lf 3211529) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (lf 46734143692867) (lf 140202833862875)) (node (node (lf 120409073901723) (lf 3244363) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 128107668906121) (lf 60480119652390))) (node (node (node (lf 1089541) (lf 1067481769849749676) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 12885426183) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311931) (lf 1008921229322190992)) (node (node (lf 139273) (lf 140754468831420) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 15033630744) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1144019871287689390) (lf 9150593986187843240088)) (node (node (lf 963853893275631750) (lf 3195157) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (lf 125907840311491) (lf 123710025179345)) (node (node (lf 10805813403) (lf 3342687) (lf 10805813403) (lf 10805813403)) (lf 30789681332246) (lf 113813212455107) (lf 62129454227529))) (node (node (node (lf 1368199) (lf 69826438324303) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 917511) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 50583239802948)) (node (node (lf 3422773267) (lf 141304358887615) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389089) (lf 423388398255423514)) (node (node (lf 119307817394327) (lf 3227941) (lf 119307817394327) (lf 119307817394327)) (node (lf 91882494649641645491191824) (lf 14362214486) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5839069255) (lf 7181475939)) (node (node (lf 6375596055) (lf 139269) (lf 6375596055) (lf 6375596055)) (lf 66524816023605) (lf 6241755211) (lf 136355079848104))) (node (node (node (lf 368669) (lf 508967238281003056) (lf 368669) (lf 368669)) (node (lf 3154436131) (lf 12885426193) (lf 3154436131) (lf 3154436131)) (lf 7084401006900703232156) (lf 52232641372183)) (node (node (lf 83417800140907063963435012) (lf 1157564759124410592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 12839492372788973043740)) (node (node (lf 32437539397651) (lf 3211583) (lf 32437539397651) (lf 32437539397651)) (node (lf 417811) (lf 17047486590) (lf 417811) (lf 417811)) (lf 468418346611163204) (lf 468429893160960036)) (node (node (lf 35736342749209) (lf 14227767301) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 1695823) (lf 1071986469458493610)))) (node (node (node (node (lf 548899) (lf 110016382146554406048989228) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 139271) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 8781650092566125297862)) (node (node (lf 9961593105864873607174) (lf 141303956185273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 16912449553) (lf 101716705222821) (lf 101716705222821)) (lf 69823216705567) (lf 119311441666201)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 128655746220096) (lf 4228243499) (lf 4228243499)) (lf 55531042021443) (lf 123710025162911)) (node (node (lf 981886983818403986) (lf 3211601) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366442524820) (lf 8560262138234951729288) (lf 1908841))) (node (node (node (lf 565253) (lf 7584211051) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 14227767303) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 5704933443)) (node (node (lf 1187977) (lf 140754468831420) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 1794139)) (node (node (lf 18143619768341) (lf 3227927) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377215173) (lf 123710025113761)) (node (node (lf 12684894365) (lf 3162479) (lf 12684894365) (lf 12684894365)) (lf 4362543157) (lf 129206375243971) (lf 57731139051561))) (node (node (node (lf 79790579942186610048679940) (lf 110621361578709332567638062) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 16912449543) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 50583239688212)) (node (node (lf 10403094675) (lf 17114587327) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 14899962010)) (node (node (lf 101715631349909) (lf 3244331) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 15034171482) (lf 106114751783081) (lf 106114751783081)) (lf 113812943986883) (lf 811075)) (node (node (lf 10805829783) (lf 10200743941) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 7315529805) (lf 59930565173291))) (node (node (node (lf 1286289) (lf 811091) (lf 1286289) (lf 1286289)) (node (lf 92370185240710) (lf 14227767313) (lf 92370185240710) (lf 92370185240710)) (lf 9298010295745849426076) (lf 51682885550102)) (node (node (lf 99516071190675) (lf 1157563659344150720) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 138553766936676) (lf 33538661834789) (lf 33538661834789)) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 123705863954589) (lf 14630469637) (lf 123705863954589) (lf 123705863954589)) (lf 1116998273120764056) (lf 7449747535) (lf 62129722712165)))) (node (node (node (node (lf 1597573) (lf 130307900350669) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 10200743943) (lf 6644129827) (lf 6644129827)) (lf 104466222637210) (lf 62127843418185)) (node (node (lf 1302663) (lf 68726792364093) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405487) (lf 136903762026697)) (node (node (lf 2080563219) (lf 3326221) (lf 2080563219) (lf 2080563219)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 4093878299) (lf 3195229) (lf 4093878299) (lf 4093878299)) (lf 4228325415) (lf 50033081294923) (lf 7047258153))) (node (node (node (lf 1613957) (lf 8523751535) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 14630469639) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311925) (lf 5839151123)) (node (node (lf 1204243) (lf 8523726910) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 102265856147496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 292768064666468384) (lf 51133398278219)) (node (node (lf 18143619751945) (lf 3244315) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695688745) (lf 14227996756) (lf 62125695688745) (lf 62125695688745)) (lf 8412670170696942895236) (lf 141302345375905)) (node (node (lf 2214846491) (lf 3342703) (lf 2214846491) (lf 2214846491)) (lf 4362543145) (lf 129207314800843) (lf 66527500509225))) (node (node (node (lf 6198790635083801870468) (lf 139654017663150) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113757855876) (lf 10200743953) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021021) (lf 14497259668)) (node (node (lf 29138736029715) (lf 141304359002305) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 106115557105825) (lf 51133398294605)) (node (node (lf 101715631349897) (lf 3211569) (lf 101715631349897) (lf 101715631349897)) (node (lf 864788446912512144) (lf 136354072559706) (lf 864788446912512144) (lf 864788446912512144)) (lf 963880284776317062) (lf 1876069)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 3984911095072614334532) (lf 495455339819909162))) (node (node (node (lf 1417349) (lf 2089209) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 14630469649) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244527) (lf 14967038151)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 5570617411) (lf 69825364451359)) (node (node (lf 10404369013426501156891) (lf 3342661) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538930286613) (lf 138554169589866) (lf 33538930286613) (lf 33538930286613)) (lf 119311039013061) (lf 129757943210148)) (node (node (lf 106113677893785) (lf 15301640197) (lf 106113677893785) (lf 106113677893785)) (lf 34638710399027) (lf 6375989319) (lf 68726792478821)))) (node (node (node (node (lf 1335443) (lf 139104127590605) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 123709085573325)) (node (node (lf 1695903) (lf 68726725247036) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117023) (lf 123709622395033)) (node (node (lf 87421443301523) (lf 3260687) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 15034024008) (lf 12819243183) (lf 12819243183)) (lf 112713432342723) (lf 8265145767599913156766)) (node (node (lf 6241394717) (lf 3162463) (lf 6241394717) (lf 6241394717)) (lf 3422871575) (lf 12175256455500821782594) (lf 8121032777))) (node (node (node (lf 319495) (lf 69826572574767) (lf 319495) (lf 319495)) (node (lf 99517145063587) (lf 15301640199) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810909) (lf 51132995625029)) (node (node (lf 5570207763) (lf 17249067247) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 117659019165736) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421873) (lf 423388948615282762)) (node (node (lf 252219172996677640) (lf 3244321) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 62126769446957) (lf 119861129461846) (lf 62126769446957) (lf 62126769446957)) (lf 47833655337027) (lf 1153045214564843680)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 1053962173398221003) (lf 136904835670185))) (node (node (node (lf 368657) (lf 62129856946225) (lf 368657) (lf 368657)) (node (lf 3154452519) (lf 12080021521) (lf 3154452519) (lf 3154452519)) (lf 139101174472877) (lf 1761367)) (node (node (lf 29139004497941) (lf 141304224751841) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 7969822186296669536392) (lf 3178813) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 15705309290) (lf 3557187619) (lf 3557187619)) (lf 44535120453701) (lf 59930430971941)) (node (node (lf 14966841503) (lf 12885426181) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 14027432133) (lf 130307900137643))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325284) (lf 15301640209) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4362592287) (lf 123709622509781)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 12913288357382577569822)) (node (node (lf 120407060603027) (lf 3293511) (lf 120407060603027) (lf 120407060603027)) (node (lf 270246767524986900) (lf 17046683760) (lf 270246767524986900) (lf 270246767524986900)) (lf 128106595131529) (lf 7449894951)) (node (node (lf 7084274890716363292816) (lf 917509) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064487963) (lf 14966989007) (lf 68726792478765))))) (node (node (node (node (node (lf 286727) (lf 68727060930605) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 16912523388) (lf 2617548835) (lf 2617548835)) (lf 279256166205571098) (lf 14966972615)) (node (node (lf 385055) (lf 16712016057) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 1187952) (lf 128104984289447) (lf 128104984289447)) (lf 4228341791) (lf 136904298930391)) (node (node (lf 7822230220957885309060) (lf 3227913) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (lf 55530236715075) (lf 123710025195679)) (node (node (lf 120409073868947) (lf 3293515) (lf 120409073868947) (lf 120409073868947)) (lf 101716973625493) (lf 8560262142083443769540) (lf 57181181886502))) (node (node (node (lf 73733) (lf 1135037413930401964) (lf 73733) (lf 73733)) (node (lf 29140078338083) (lf 12886007872) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504365) (lf 1008921229187940496)) (node (node (lf 270353) (lf 17181941948) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 125354526933016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1144019871287689374) (lf 9150562459341049888920)) (node (node (lf 963857191877664902) (lf 3227925) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819226791) (lf 138551887888456) (lf 12819226791) (lf 12819226791)) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 10537361557) (lf 3178861) (lf 10537361557) (lf 10537361557)) (lf 34088618868758) (lf 120410416455883) (lf 62129454227497))) (node (node (node (lf 1630343) (lf 69826438324271) (lf 1630343) (lf 1630343)) (node (lf 99517413531813) (lf 1106032) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 50583239802900)) (node (node (lf 5570256915) (lf 141304358756543) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 11275206696) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744825) (lf 122610245001371)) (node (node (lf 119307280507017) (lf 3309861) (lf 119307280507017) (lf 119307280507017)) (node (lf 91882494649641645356941328) (lf 136353804124246) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5839052867) (lf 6778806339)) (node (node (lf 6375858207) (lf 1187845) (lf 6375858207) (lf 6375858207)) (lf 31339638497305) (lf 7315497035) (lf 1925227))) (node (node (node (lf 630813) (lf 508967238280806448) (lf 630813) (lf 630813)) (node (lf 319523) (lf 12886089792) (lf 319523) (lf 319523)) (lf 9298023808194401697964) (lf 51682885648454)) (node (node (lf 83418980732527781374738436) (lf 1157564759124410560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 12839492372788972978204)) (node (node (lf 50031738724379) (lf 3277119) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 128658162139236) (lf 3959840803) (lf 3959840803)) (lf 468414498119122952) (lf 486444291670442020)) (node (node (lf 35736342732825) (lf 14228168788) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 5436465227) (lf 129758144315562)))) (node (node (node (node (lf 9518817198302440767492) (lf 110016824881924623630434348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 1187847) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 1712209)) (node (node (lf 1302673) (lf 136904835801273) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 16912621692) (lf 97318121808009) (lf 97318121808009)) (lf 8523341871) (lf 123709622493385)) (node (node (lf 2080579607) (lf 3244301) (lf 2080579607) (lf 2080579607)) (node (lf 7449468971) (lf 12885819456) (lf 7449468971) (lf 7449468971)) (lf 46734412161093) (lf 140202833862863)) (node (node (lf 1286173) (lf 3244369) (lf 1286173) (lf 1286173)) (lf 101167217803412) (lf 8560262142083443769480) (lf 7584161893))) (node (node (node (lf 1122437) (lf 69826572574827) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 14228185172) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 5704933395)) (node (node (lf 1319057) (lf 2089087) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260913) (lf 52233044189267)) (node (node (lf 13745439023113) (lf 3277079) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 15034122324) (lf 1450033) (lf 1450033)) (lf 125908377247941) (lf 141302345490593)) (node (node (lf 12684861589) (lf 3244399) (lf 12684861589) (lf 12684861589)) (lf 3825639465) (lf 129207314784459) (lf 66528037642313))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485263) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6641602578041397330052) (lf 16912539772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 119311307415701)) (node (node (lf 10403111059) (lf 1153061708313116862) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 122060489179290)) (node (node (lf 119307817394325) (lf 3260715) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 125358956118106) (lf 106114751766697) (lf 106114751766697)) (lf 118210990497987) (lf 811043)) (node (node (lf 12819112095) (lf 10201636888) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 6241755205) (lf 61030076801067))) (node (node (node (lf 1417361) (lf 811059) (lf 1417361) (lf 1417361)) (node (lf 95668787273862) (lf 14228267092) (lf 95668787273862) (lf 95668787273862)) (lf 9298023808193998979228) (lf 14967054551)) (node (node (lf 117108257235091) (lf 3162371) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 5570601027) (lf 69825364451415)) (node (node (lf 50031738707987) (lf 3195205) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 139653278580836) (lf 33538661834773) (lf 33538661834773)) (lf 110514274869385) (lf 128108474179749)) (node (node (lf 106113677910169) (lf 14630821978) (lf 106113677910169) (lf 106113677910169)) (lf 1116994424494424216) (lf 5302214727) (lf 68727060930667)))) (node (node (node (node (lf 1204359) (lf 130307900350637) (lf 1204359) (lf 1204359)) (node (lf 3615787041520735256611) (lf 10201653272) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844155546) (lf 12396576851988690042896)) (node (node (lf 1433735) (lf 8389492828) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 98966247473176) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 5838659603) (lf 3162383) (lf 5838659603) (lf 5838659603)) (node (lf 4058562945784431853606) (lf 116561655005256) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 97926090784102505085681668) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3244381) (lf 6241361947) (lf 6241361947)) (lf 4228325399) (lf 58829979623499) (lf 8121098345))) (node (node (node (lf 1105927) (lf 7584211023) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311917) (lf 6107586627)) (node (node (lf 1543675923) (lf 8523595838) (lf 1543675923) (lf 1543675923)) (node (lf 10994736881380184383522) (lf 105564391079976) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 292768064398032928) (lf 51133398278171)) (node (node (lf 252219172996694036) (lf 3277083) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 62126769446959) (lf 136353669906516) (lf 62126769446959) (lf 62126769446959)) (lf 8412670172895966150788) (lf 1153045214564909264)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 4362543129) (lf 129207314768067) (lf 136904835899593))) (node (node (node (lf 7379382255801213173892) (lf 131407344681134) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 118761551593620)) (node (node (lf 46730922074131) (lf 141304358969569) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 117659824472116) (lf 3288703019) (lf 3288703019)) (lf 141300197728433) (lf 68725718605909)) (node (node (lf 6789122479188201341064) (lf 3244337) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446778294416) (lf 138553095848026) (lf 864788446778294416) (lf 864788446778294416)) (lf 963883583378350214) (lf 59930162520133)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 14027432139) (lf 486447590205374506))) (node (node (node (lf 1679493) (lf 2040023) (lf 1679493) (lf 1679493)) (node (lf 31339370061861) (lf 14630920282) (lf 31339370061861) (lf 31339370061861)) (lf 35738356244511) (lf 14967038103)) (node (node (lf 99516339658901) (lf 3227907) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 102815008792731) (lf 3162439) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638464533) (lf 139653681234026) (lf 31339638464533) (lf 31339638464533)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 123705863938201) (lf 15301910628) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399019) (lf 7449731143) (lf 59930565189709)))) (node (node (node (node (lf 1597587) (lf 139104127590573) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 12080701492) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026805) (lf 123709085573321)) (node (node (lf 1695919) (lf 68726725247036) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 118207768879251) (lf 3293455) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (lf 117111478853827) (lf 9371954918371161129118)) (node (node (lf 4093878293) (lf 3211615) (lf 4093878293) (lf 4093878293)) (lf 4228177943) (lf 12175328513094859710530) (lf 8121032745))) (node (node (node (lf 581639) (lf 8523735147) (lf 581639) (lf 581639)) (node (lf 125905424130211) (lf 15301927012) (lf 125905424130211) (lf 125905424130211)) (lf 95507501207548606221221916) (lf 51132995624981)) (node (node (lf 1812127763) (lf 17249067231) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421857) (lf 423388948615282714)) (node (node (lf 88520954929301) (lf 3277089) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 15034138710) (lf 62126769446953) (lf 62126769446953)) (lf 4899528771) (lf 9445746397715736690848)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 8120639513) (lf 1053962173398212802) (lf 136355080077512))) (node (node (node (lf 630801) (lf 62129856716849) (lf 630801) (lf 630801)) (node (lf 3154452519) (lf 12080783412) (lf 3154452519) (lf 3154452519)) (lf 139101174472861) (lf 52232641470535)) (node (node (lf 46731190542357) (lf 141304224751809) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 68725718556749)) (node (node (lf 7969822190145161576584) (lf 3195197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 1835120) (lf 3557187603) (lf 3557187603)) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 12885991488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 15906513101) (lf 131407411765419))) (node (node (node (lf 918828892453732484) (lf 17249018089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174991453258285064) (lf 15302008932) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 8523358271) (lf 119311441764553)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 12913288357382309134366)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (node (lf 252230719546621972) (lf 138555109113976) (lf 252230719546621972) (lf 252230719546621972)) (lf 128107668971721) (lf 6644359207)) (node (node (lf 8264866511433774596240) (lf 1089648) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576115755) (lf 16040730831) (lf 68727060930661))))) (node (node (node (node (node (lf 286739) (lf 68726792429645) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 17046683653) (lf 2885984291) (lf 2885984291)) (lf 270248416591036442) (lf 16040714439)) (node (node (lf 647199) (lf 16711884985) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 16643981329) (lf 101716168335497) (lf 101716168335497)) (lf 8523341883) (lf 123709622509721)) (node (node (lf 1237015) (lf 3293449) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 15033958464) (lf 7449485359) (lf 7449485359)) (lf 46734412128323) (lf 123710025162959)) (node (node (lf 837756402579759250) (lf 3342667) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996881045) (lf 7969930299079227113608) (lf 60480119423014))) (node (node (node (lf 172037) (lf 1135037413527748780) (lf 172037) (lf 172037)) (node (lf 55528357404707) (lf 13422362631) (lf 55528357404707) (lf 55528357404707)) (lf 33539064504349) (lf 5839167571)) (node (node (lf 401425) (lf 140754468831420) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 128653061865496) (lf 1400875) (lf 1400875)) (lf 1144019871287591070) (lf 9150593986187843141784)) (node (node (lf 963857191810515078) (lf 3277077) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (lf 117111747322053) (lf 123710025179297)) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (lf 34088216215574) (lf 129206509478091) (lf 66527500738633))) (node (node (node (lf 1122313) (lf 8523735119) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 16643981319) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 46734747664404)) (node (node (lf 3025491222364862709779) (lf 17114718431) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167022243) (lf 136350717116456) (lf 129205167022243) (lf 129205167022243)) (lf 106115691323553) (lf 14899962058)) (node (node (lf 119309428007063) (lf 3162411) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524526761) (lf 138552827412566) (lf 97318524526761) (lf 97318524526761)) (lf 5839118407) (lf 6778806307)) (node (node (lf 3468267126628559306774) (lf 1089553) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524279119913) (lf 5436448837) (lf 61030211084331))) (node (node (node (lf 630829) (lf 508967238012370992) (lf 630829) (lf 630829)) (node (lf 385063) (lf 13422362641) (lf 385063) (lf 385063)) (lf 9298023808194401697948) (lf 51682885648406)) (node (node (lf 83418980840616371454885892) (lf 1157564759124213952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315365933) (lf 105565599039546) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 12839492372788570325020)) (node (node (lf 32437673615379) (lf 3309887) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959840787) (lf 15301738596) (lf 3959840787) (lf 3959840787)) (lf 468418346611163144) (lf 486445941139210276)) (node (node (lf 10625473221738958618640) (lf 14362001413) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 864792845361676440) (lf 5436465223) (lf 130857655943338)))) (node (node (node (node (lf 1204357) (lf 110016824868412175078228012) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 1105937) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 62127843434573)) (node (node (lf 1433745) (lf 1153058409375531192) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 17046683665) (lf 128104984289445) (lf 128104984289445)) (lf 8523341855) (lf 136904298930389)) (node (node (lf 47830836387863) (lf 3260685) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 136352327729216) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 2214830107) (lf 3342673) (lf 2214830107) (lf 2214830107)) (lf 103366241058964) (lf 8560262142083443753096) (lf 8121032805))) (node (node (node (lf 1220741) (lf 62129856929871) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 14362001415) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 6107619411)) (node (node (lf 1450129) (lf 69826438225983) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292768064666533936) (lf 52233044189259)) (node (node (lf 31337759301653) (lf 3162395) (lf 31337759301653) (lf 31337759301653)) (node (lf 62125695688749) (lf 125358553464916) (lf 62125695688749) (lf 62125695688749)) (lf 7822338331541218279556) (lf 141302345441489)) (node (node (lf 846764701413228692) (lf 3285391) (lf 846764701413228692) (lf 846764701413228692)) (lf 3825639449) (lf 120410416439491) (lf 66528037642281))) (node (node (node (lf 79791760605864921497911300) (lf 140203773485231) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 17046683655) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 14497259716)) (node (node (lf 84672462880915) (lf 141304359002361) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944578930204834) (lf 105565196386356) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171361) (lf 14698496154)) (node (node (lf 119307280490633) (lf 3309867) (lf 119307280490633) (lf 119307280490633)) (node (lf 797232803100295312) (lf 128657491050586) (lf 797232803100295312) (lf 797232803100295312)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 7315497029) (lf 495455339820105802))) (node (node (node (lf 1679505) (lf 679987) (lf 1679505) (lf 1679505)) (node (lf 95668720124038) (lf 14362001425) (lf 95668720124038) (lf 95668720124038)) (lf 1564735) (lf 14564384967)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 6644342851) (lf 52232909938719)) (node (node (lf 10404224882845128286226) (lf 3227973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 15704391786) (lf 29140480991253) (lf 29140480991253)) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 123705863954585) (lf 1835013) (lf 123705863954585) (lf 123705863954585)) (lf 1116998273120665752) (lf 6375989323) (lf 62129722712141)))) (node (node (node (node (lf 1335431) (lf 139104127639757) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 103366643761306) (lf 12396716465226540220432)) (node (node (lf 1695879) (lf 8389492796) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 102264782405656) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117051) (lf 136903762026649)) (node (node (lf 5838725143) (lf 3211535) (lf 5838725143) (lf 5838725143)) (node (lf 11879702699) (lf 117661166649416) (lf 11879702699) (lf 11879702699)) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 4228276263) (lf 58829979639883) (lf 7584161865))) (node (node (node (lf 73735) (lf 7584210991) (lf 73735) (lf 73735)) (node (lf 88255274414894044026257412) (lf 1835015) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311901) (lf 6107586579)) (node (node (lf 1812111379) (lf 69826371108926) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 109962437656616) (lf 102816082665643) (lf 102816082665643)) (lf 292766964886405152) (lf 52232909905995)) (node (node (lf 252215324504653832) (lf 3178785) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 35737416605737) (lf 138552693194836) (lf 35737416605737) (lf 35737416605737)) (lf 8412670172896167501956) (lf 1013431976446263456)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (lf 8120705081) (lf 981897982156300482) (lf 136904835899561))) (node (node (node (lf 7379454313395251101828) (lf 139654017433774) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2751782947) (lf 11274616849) (lf 2751782947) (lf 2751782947)) (lf 106115557138589) (lf 14295793812)) (node (node (lf 46731190509587) (lf 141304358969537) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 119858847760436) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 51133398294557)) (node (node (lf 7969714099905612644488) (lf 3309873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434227) (lf 139652607492186) (lf 434227) (lf 434227)) (lf 963883583311200390) (lf 59930162520101)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 13758980293) (lf 495454789460115498))) (node (node (node (lf 1417373) (lf 2089175) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 1835025) (lf 26940786647049) (lf 26940786647049)) (lf 69823350956091) (lf 14430036119)) (node (node (lf 117108525703317) (lf 3260675) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 12483166266) (lf 12684992677) (lf 12684992677)) (lf 3615931174303144902723) (lf 69825364418591)) (node (node (lf 120407194837147) (lf 3211591) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661720085) (lf 16643981424) (lf 33538661720085) (lf 33538661720085)) (lf 128107668906181) (lf 127558718357668)) (node (node (lf 123708011454621) (lf 15704342533) (lf 123708011454621) (lf 123708011454621)) (lf 34638710399003) (lf 7449862223) (lf 59930565189677)))) (node (node (node (node (lf 1597603) (lf 1135037413930598604) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 35738222026797) (lf 123709085556937)) (node (node (lf 927837191354318982) (lf 141304224653501) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 117657945423896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 118208171548823) (lf 3326223) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 128656283091016) (lf 11745452199) (lf 11745452199)) (lf 125907571876035) (lf 9371954918370892693662)) (node (node (lf 6241361941) (lf 3277151) (lf 6241361941) (lf 6241361941)) (lf 34088618967078) (lf 12175328519692063703115) (lf 7047028777))) (node (node (node (lf 1122439) (lf 7449960527) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 15704342535) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899919622172) (lf 46734814781461)) (node (node (lf 3422740499) (lf 17249067199) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 15033761832) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744829) (lf 423388948615217178)) (node (node (lf 84122774184073) (lf 3178789) (lf 84122774184073) (lf 84122774184073)) (node (lf 91880723694654925561987088) (lf 125358687682646) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 47834058006599) (lf 1153045214162190496)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 35737953542185) (lf 1679437) (lf 136355080077480))) (node (node (node (lf 237573) (lf 62129722499121) (lf 237573) (lf 237573)) (node (lf 335911) (lf 12482723857) (lf 335911) (lf 335911)) (lf 139100905971885) (lf 52232641470487)) (node (node (lf 46732801155093) (lf 141304224555201) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 12080513076) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 68725718556701)) (node (node (lf 7969822190145161560200) (lf 3277117) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483379) (lf 16644833400) (lf 483379) (lf 483379)) (lf 44535120453641) (lf 486445941139456068)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 15906480325) (lf 130857723322570))) (node (node (node (lf 253969) (lf 17249018073) (lf 253969) (lf 253969)) (node (lf 3837174995301750325256) (lf 15704342545) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823350956079) (lf 136903762043093)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 102815008776339) (lf 3162443) (lf 102815008776339) (lf 102815008776339)) (node (lf 270245118056103956) (lf 139654620758136) (lf 270245118056103956) (lf 270245118056103956)) (lf 119311039013001) (lf 7449665575)) (node (node (lf 8265006124671624773776) (lf 16643981317) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 2287666513556575436826) (lf 13893198023) (lf 62129722662989))))))
set_option maxRecDepth 524288 in
private def p2466176 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3745dc4d198a2229b43478a789a2f113c5308d1586be21c2689c1110271344623e839e9a1f1d0c3f587a10ebd2f6e0f280db026923c64dc88f091e723cc2858bda978f2f1c0454d0d912e2a32685c1110cd1342617182dd096d33de08883a291f72a043a18a850fd620ac3c68271043e28344e280af015602843af87830f0221844318255040a13a42e3855b0bce0b7414d8d090752297411983d9127e25044a28a5511de23cc47d8cf711da240c4b8800d009e145406a81369a1309c450689c5015e02ac05087830f022184431825509d2171c2ad85e705360ea468488f311e2242c4b6800d00d214541ae80d70c5a0dec0d086449a130c0c50680a1122e254c4bb808b067e152423d81171a0f0d5c1d04d058fae1f442e2859a9a0720f46574d0181b60dea631c0df18c533fe43b8a7099fb10742584cfb889e229267cc67b14f133de50689c5014204240868bf299eb09543c14cf387860d6420e837899e329a43f58ce299df1ba43654ced921201a2675c6e90e7533a63f6889499cf189c672c0df0c89338e3d38cd899c311bc2084bbd91de2ef266fc5430cc93376219889899b7037c1bd4cd98a221d7a4bfc9b712fd119e27d85d70a691196233807708c9311622e8c4499ab335466bc81b1141335662c88a099a707dc39c4cd197f216da667cb590d0a2cfa662ccc5199e2adc3d28b1c999f1ec43d18ac0998b33145b34ccb9142206c40e8cca999b1ddc4fa4ccb80fa332622e88a4998f0f14024813a998b2c843d58ac499870f7c0fc815c998311641c54cbf8dd222d265ec6e9190532ee13482a099731fa43b84cb78a56196265ac255073d32ce01580250f36309a657c47d116532b64f18c6913cd32a618f826e990711f445a4c5581f2194a4b2c91b135e259213cc11104f125764dc895c97932f244c94c538e921e54623c5430f0109e613c8c5513fe0f2462749bb8bd2320a13ccc5513fe274c6238c53077a279c013802510ee281c09d81df18aa27fc1de89db021a017c4e1827913762454477893703d109e6014802508de0e7424389d70886138426f832d07a609e2629c9e710ee32b24cdc9b71335311e4f38ca9188e314a62bc4430711311e62a89ff077a276c4e98caf073a121c62389d7139e110c1e9838918ae0924658cc3913e532be459883313f532a662a8ca9140627bc4688cad940e27ec655c47d187d247e4d188ff811623fc48f4ca9912212ac4f3887711c931560888c54994f10a42014ca590de191a651c8471161328622788a8993f061420c4c9d8892229264dc53919331ba433c4c9788b20e2264ac7e9112d324e2958770992320cc647c7410f0132362a18c8b8e821e12644cc6913c53146014802718a1315e3c78c56990f0c9404f4c858a721e02641c5eb1161320620d841298ff149c327492f936e24ba63ec1db094d31ee45a85f7116531e60458171122e24c64dc893098ef20cc4584c7588b22292639c6650bea22c2638c839116109e613c89ce98df113c2094c6d8a5a195c635c3870ef131a6015802718c5319e12487b90ee531963a4878298c7189c3234c618846226262fc71118bb16cc3684c5b8a42193a62cc81d00f9315e61e89f298ab21d44f34c5390ee281a610c02b004e3082628c35906f9313e0148027189b0d5c1be4c4b892e2e8a623c79d0052009413e49bb938626ec45a88b30bee311a624c3d30711311e424808a988b116c03e4c438052009c1be4c418a56193a61fc833116530e63a08c38987b09241c44c3b8ffa27ca61cc02b00521d8a61bc52b0eed30d62a087809867234c4504c318a56163a617c811114530b60148025050130ae2a386650bee1e02614c91912f326d44bc4c278a861592612c83d1165308e31786eb0a8e1992610c6290c8d307e46c86830e121cf24a6c935135e253260ec35908520de260dc357075a0df260cc5110ec5305e3a08760982b200c4028068982718a44384c1186020aba607c7770ee6177c2974c0d858e1f9a605c7430fd61f42604c6470ec60344603c21f071d30163a187f30f9d300e0be81850306300c01082bb058201f42d2809e980705f40c185a90b5e01f415b809e98031764177807c97ff17643674bfd84be1e0a5fdc6c717f317644504bf7822e04545f94bf59546037c56c4bf384ca099c5cccb9900192fc620786d097df03443224bed843e1de25f5c0d106f92fa620981db0d952f9e0c286ca97cb14e43054be382220e825f0c5110c852f7e12f839e97bb1c6438b809e97b723c40064bd98ef21dc43db824c97af00341188bb697ab127420c4bd388a62ea25e8c7e10fce0bec2ec807c979f0c9410e4bcd909e1f825e5c84f109a027a5e4c9b912712f1e48b8bc580d22f0e479890a978320ac3c14bbf91de03645dec8ed00192eee2da87e4977300345dbc06911da26dc4844bb58f421d825d6cbad12292ece5d68946976314e427f4baf92fe2eb64db898897570bbc2084ba99032205c03e4ba78b662e9638b86c69747110c2094ba1890e22ca5cfc7fd173b10cc44b4b9b8a9616bc27f4b99811623c44dc8916972f245c0454b9589f61f7a5c9c23b07192e4607c8654971f03e41c64b8d84921dda5c5c79515bd2e1e5c38b8497131e545994b87970e0eec1db824915692e1e1d48389170b0ec41db8ace97072e0c5b4878d16ed2e0e3c7879516cd) (ReplayFast.packedGroup 6 0x300c3634e4f91be2cb2726cb3300a22cbc7248b391c9a2cdc2248d2f1066391a726cb391c9720cc3fe8e469c9321dc5944e478e821d844318783043e0cb4722c2550535390e43a8b289c8307240d181fc9c7f14a403e4e3d8a8638ca71dc1a3082538ce71987809c73218c10f832d053538de20d88969c6b18bc5954e3390d619a2718c51f0b1538be1248c569c5b14a43b84e2b883210440d38bd090430ea41d88ad30886136a40fc81f00f620824bac9b712e938a63b087670e8a1452713c74110661e0a712c7a51a99388e1af84870805388603c80771045387e45284a58d961b1c17d81a717f201f2251c4a50132128a70ec5430cd5386e088866a9c33123c70bc6f71169385619182ca9c27179c3324e1180f201ec2314e0f8f1e1e12706c38d071206b407f4e0b8e9221c2704caf508462c2a607cc0f1c0f00cc3bb4e0586be380e238839e9c0308f43b94c878086321a6ffc02f006619526fec67f0ca537ee524809e9bf321cc43b8b449bef069c3674df5936e24526f9c4fb0b7137c601780330cad26ae4db89aa9bdf20a45fe4ded86b20de26f5c5110ac537a63f988949bcf0cf44344d9f816202ac29c85431b3d37963c6875e9bc7150c6f0c25f0f0d30c63498c30983708bc60d4d758e821e4c6ba4ddf8e9220f45fe4ddd84921de26edc2490535376606f864a9baf1d043fe8cd89bab136c6e9c46f116537460908dcf819a104a6dcc8df150a36e45484dcd99be29a26e5c3571b9318bc6e3c74110e137163c68c909b8720cc3c04dc1809209f26dfc47d1a0d36f641488b298631ed46184dbb8c5e337a6dcccab14c930c605880ab186136de3768d469b6b1e5c6234db39a8e2a126d8c561050136be28086429b5b11dc4594dab88de30fa6bec7711afa1de26d4c35906f5369e3a18760873b0e743c34da587422fdc1cf49199232022a6d1c1111b43150c3344d9f8b0e29a26cec7fd0ebd366e3178d4e9b331fa43b94d97885222626cac8c70fbd364e12f83a29b2331dc5424d8f8ffa2252696c7411a59363642b87de9b1703e40af4d898fd222526c3c82b1b0b1d243c04d8386ae0de26c0c7e9114535e60688d789aff03cc1c74d7d84921f0a6bdc3e901f20fba6bcc5010ca935de1178c169aeb08bc3b14d73952235c63748c769adf1fa43af4c298a9230a40454d6d81be0df26b5c74117f935a643a8a889acf08bc1bc4d6588de22d26b1c41d0805358629c8664828f05440a380ce9abf189c66f4d5d94aa356e3138d4e9ab3353c52a4d57883622626aac25f1aa70cf413f4d518c4e199a6a7c1110ccd353619e88629a971c0c39d4d498c4e190a6a3c82d116135163a187eb0ec1350e28886469a831e9c60c4d3f8a02191a69ec41b115134ee31386449a730d7c69bc62710e134d641e88b09a3f16e43684d19907a1e0268bc111176f0d7c1d04b8f8a861e1247dc83d0f0523be540874311f629641178a5d1a322a243d488ef171e2edc1c18d1714ca116454687f31a621d7a68bca8111f6296468c8b8f176e345c25583ee9a2f106c1178a5d0e86347c1ea8a6508360ea410f8d17089e21bc5308471073e09cc2574bb791f62964477822f14ba087c5db8a5519e303e41c74bb791f629641178a5d043e0e3c67888fb14b22e3c47780d102222eda693c50f0ebd34863188bbc98131ba43634bb7875204dc0248a690d1a29e25c7c8fb14b208bc52e821f071223bc6788d19151223ec52c8a81083630245c78a8d0fe6226a5c7c21f045e29745c78a550e86113c5308d2114f21a34534838d01a2150c02487a90aca159c2e38bb69a4b11c41d04c09883623ec52c822f14ba33c44778d1915122a043a18c09089e29846908d37045e297410f85cd071a034407c8bb714a934863198d329813347c5404bb787a208bc52e8223045a28344e280a108b2299453c868d14d20124282813b001a07945db48ef9a322a2467888fb14b21ea41178a5d044608b410f8a8100d6272453686271a5629e44778d25071a0e2428880d1083629a4322869b14aa03fc1e880b31a6a2a3422c8d2714c923be54088fb14b208b4111822f14ba34646788a890f5229b469587430c4e087c50689c501420244037806b139234d45468d1714aa348469c838f181203fc285801d0166032c00685b911da23bc48480690dae1b3c53a4d219a563484322850b1a3534e6540821f11f629641168223045e297468c8a890f5233c43a18a6d0c4e34ac1d48d35151a113c530887106ce1164532841b1a2e29546938d379a1e2a12693c223045a28344e280a10a16190400688ed11de242403481e51a4d34d653c8a6d1a56189c3a18a0d138a028403589c90fe61d7c671850b14d21a6c52a8d1b0c8a1b7c034890911de23b400680b301fe0e3c20d8d1c9a670d9c4384d1782a2345c1c74cf199e229c2698c5010cad34be3f488a89a5b097c3c24cf98c5618b45dc4cf19a322a245408cf90e8629b453c8a850d0633c2695c7430fea34a6289875e9a4f12dc13b813a9a431d0c3af864b0c861fd46934d1991f629641178a5d043e34646904d278c56346a692c6270c8e348e068838c9a432a043a18d230ebe1eac53486930d1229b453886271a41348e3f58a849a432a043a1864701a20e3c20d8d1514c2113c68fca8d1a3b1fcc44b4d199a3229a434c8a789a3728344e280a101aa)) (q (ReplayFast.packedGroup 6 0x39145998e9506960cb432d84ab07e2218c43c8829119a1ba45ee886f1a9d25b64dc896c9c8b1374271841b0886077c5698dcf06ae0de472283a29d33235c3dd8e97911e1a645964e4d965e235c0288e4d06962ccc74a8e971c8f28b453689e51c8e20a44158b311c56305c163821f04de0a8274bcc030cb6235c7498b2f1c9a2ccc74a834b065a2cd425583f1051e21e462b8ad306ae0ec44318bdd915a28b45358a2b14da20a446686e917ba2cac31786670cca045c3bf8e71073d3a563f487fd1d0f3a1c59b4e4d91ae3a4c59a8051165e300c25583f114d628ac26e841b08862b4c1ab83b11c993a4e3dd8e918d3e223a743c449114d391610f8e449cab1fac5984e4d86f2087c14d825516660e8c713839f0e82045c738878291af300c32d83f113ca235c7448b351c9a136426a84131caa38bc569835707623a2c73f8a9d02220e841d188790f722ccc196865b095629ac51588ad11b21a8c7438e85051a3a3e6cc88629d17032c0d281029cab393426a8b3309b20cb46018e89166a196c46b83f1165e39541c58ad306ae0ec473f8a9d02220e841d18e8b10f13a3610c82509d1712ac5358a2b115a234c59b87fd1d0a218a73fc05102a9395672684d508262ccc6018e890cb6279406581a50206315c10f8879182e234c73f4e4d98063a2459a88d714da279472a8b2f0f7238bc569835707623a2c54e8111074609541518e4d1b9e077c26d4e8b8f72014415282a3043e08f4123837d06f2034420d8155082207cc18f82cb00fa204c7164e5598063a2432d88791d1629b446988d916662cdc72a87fd1c6d3a2e6018e890cb6014443c8a2d14da279446988bb16662cdc3fe8c171c8e087c415829b166238ac1638ca89d1323845964e879d0a219c719860d0a721632742ce710efe07143354e8384361042740c2cb0821399e028869f02b939761ab8e5d0549396e0888a9c9b9f011c0288a9d02220ef409c48d79806196c51688d71cb61ee45168a6d13ca3a0459b8dcf0836111c222807d0a5232543b848d79806196c5168e5b11ae399c59c4e818892373e26d8dcf0396049a718c2eb0821235e5978e31020e235c4698b3516662cdc3fe8c17043e0a7462b825515a60d5c1d883a29ccf2ccc59787411c62300c32d8a2d10662cb446f8b370ffa3a040918125003602641378e669d0301447234e319806196c5168e311cb713546e78e5b024d39fe3fe8b369c6338c4730cb391c7f23645964e319666300c32d8a2d10662cb446f8b371c621ff409281d90396391c2c085830e6d38c659984ab14d6278c028869b1c61326612a83a298072ca41388a6b13c628ac53689e5180632643a987b91c5e21d45698b3506ae0ec47308877167239d426e84df065a0d34599883310c6219c3f4860d1c7e2a7473288a3166d39961d888331cee0d5c459848f091a399273bc2650e9a1e0a71fc7b90d1601440f98e3f0b1d39d653689e508361124223844506f239d459b4e618ab239841968b3310ee2ce4419886310ce172c737cb3914d628ac45888b3137618540e2848d175939863dc8e2f15a60d5c43a8b35076239bc73b8e61166539ee29487749cc321d45368e61167220cc53689e511c61a0c45886e91cf6111c26b844500fa39f630f87369cf7136c0f88e79945a1a0c53684110cf214e42a78781013e1d241628b309cef1ee443a8b351c5e2b4c1d8835714da279446988d9166e395420d8447088a0de473ac07d043e14a444b8e738fd21dd2738c835106e25960458965092139be345805102b6057406884d906fa087c1524c9996522cbc64c887716722ccc736c8331cae2cdc22484dd1c970cb46c088629c8739042094c999c96300c5948e43193221dc59c8e69166539ae2d686c6975b2eb40454e69965e1d044198e2704aa399c19684d510c61fa43fe88a9166d399e5978a6d053a087c3b087fd166e398622488df1ca932665978b3310ee2ce44198c910a723264341858311c6391c2248d2e9cb30b1c2084c99967232644584e558826390426d4e538dd222c2725cb2f18062ca4345805102ba07b47298e55166e2ccc5948e4b10ee2ce2729c68b00a2057426c84ab14d6278c5998877167238c641987410ab209c472387ff1002389c648825504ce14e414d821f0ec6140427485150b0e25bc30689b510ce255419f4c03965209c45168a6b13c628ac53689e5020e300c3a987b91c5e2b4c1ab8877167221d459a8e5307620e841d1848f091a09541328e31153a396459b8e61065a2ccc732c83310c6219c40289bb0116245c4dc8e639216250460a823501b60df2730c4dd053a397e20d8e5d843e0de2718c7b9023e1a2c028811d05460a841a5823d013e00842a78e309ca71ee47178ad306ae041c7298a9d075e0e8c12a8e4d145a373c0908e5b83a2104a729ce2f15a61ee4345805110ea2cd41d883570746095415182a109b2087c5f5815e9c9b106c26a8e52980728b45978e491672300c7268e59166e2ccc4198e569cb3112426f8dcf0396048272bc7fd10c6225c196841b09b93956028868b145a29b44f2844909ba137c1a5834d03e6027c03e854f0c32161c2ef88a698072cbc7248b2918062cca729c379043e0a72728c1cb09ae3742601cb390e8228b453689e51066389c45983971c9e2cdc3fe8d8f112e21c445886ad083619d459584110826) (ReplayFast.packedGroup 6 0x1234247808b122e26e44858821182939460cf8898922339344b88b351c8e2b4c1d88357051a09c453589e309ba106c2248b371cae225c73b89109c9b20cc5e54e4797960a347178e6d165d37d66fa808a99330bbc1654bcb96720a3446b8b1517960ea41ef83d3153a2b4c1ab8e4d10ee2ca45eec1111c792f2e1468971166a235c7238ad307622cb443b8b2919320cb41a5834d166621dc594835709562f7443388630c1a1fa474387e9145a29b44f287fd0fda2cbc5988e5103e2027c5e5870d1199394626f841b088e0de403e821f1ca22f2c387873a97bb0fc45ee4c9986ae28b453689e509ba138c20d81f906f22a7402a821f0222326414d4d858a863612728c7df0bae1de2723c971051a235c5168a6d13ca110c71784dd09be2cbc1a58b33165a07e402a8e950f7a391a146c28d1665393e3bf839e9c870b941bc4e3f887622625e1c31306220e7a146ce6111ae2c5414683df153a0f4c5698357075212ac1388a6b13c628ac59688df166e20cc484c8b3091a123c5e188050d5a3054484890b136e26e448a895301160cfc30888668d5b036c21d837a851b25c459a84ab04e229ac4f18a2b1c7e2ce41468b290d5a2cb446f8b371c3222cc458848d0dea022c48b8915137226dc48589511d3e1ff460a8b2f1c5e2b4c654c3570762208621d84d911311ab671f8833167113660cf837a851b393c71f8b391c8625c459a827114d6278c51589e51122238c41986ad065a136426a841310c61fa43fe8b2f1c5e1dcc5698e8b051a399454e868702bd1ab67218e3f167225c44198b3504e232a420d844309ae2b4c4108357112e1ab44584ca992e238fc44888e31672390c46b8a2d14da279426d841103f2015415282a31cd208f465446ad8dd21ff459787e914d6278c53689e50836111c222889912220de403e820b043e21c43ba86ad0bae1b1c5954e439c86393e7278b369c8738fc4b8887912e238fc44888e316722cd446b8b15095609c45168a6b13c629b43de88330ea638bc5698357076239dc45988b1091a1ba45e187e90fda2cc4488841b1c860cb426c8e789223201444c837906f608d40cf894512223052721c4db08221cc40fc81f1058a394404f86790c0e17fc3ef4bc3912e2184721843b0872184c5e14ea380d224464d089109d3f225c43182df067d3a763768e8f8c5e199273cc971166a235c1388a6b13c628ac3de87531c5e2b4c7328a9d0d0e219c4588e6f8c1a392637487369c8b1fa43bc4c918fda225a4b8cb3314d621cc59c88751652279453683e11d12327459b883312e2235c58a854311621bd451588b3091a38640458915136e254448b89b912161bb459586e9095609c44f18c91165e38bc5698e430fd21fb460a8773166206341238e6b00f9390e431889708720cfa6e8c5010ac525c643a8b2911ae2c543db8b2f1666150c4398c91167125961ab8111075e0e8a46bc8d707be2a741e98ad306ae391413884ab0ab20ea44b28b3912e204441d08a2b13c629ac246848f1ba23a644584dd18dea022c48d8915135e26dc49e8901009e04dc09c80db03d125c65948b331c9209c4255855911ae0ea41ef8a9d07a62b4c722896516720d5c5368e6f12e22cbc3dc8e7909c237447214e79865a0a2c7474dd1945a07c445886e91ba239e24b8c7411922389c74a82670ebe13a44b84e8583ee138273ac741165d39be20d8449166e225c3fe8b2f0f7239d2724c2710956156446b83a907be2a741e98ad31c8a3a744b2c35707e229ac4f18a2b115a3934724811107460e841878e771c66151c2a28e6f036e2592737c139026a013c069890311e323c40064e439c8613824b8c4ab14d6278c74a8c170ebe08c44318861067e171c4ab8515134225c2726c829119a21dc3748b2902220e8c3bf866a9c8b235c1e98ad306ae0f841ef8a9d0752156425583f104e229ac5158e4d02220e8c1d0830f1c7e2ce42478e8511622cb437a88df01162ccc59b89151c8a26dc402880312a239bc19f88669cc7034c0634e4d9c9a235c1d483e107a62b4c1ef8a9d0ab212ac1388b291d3e21dc7278e6316653a8660488b09cc72ce459a8e7706ae29ac4f18a2b166e399445983051c8a2014731833f1372254a722cb3710c2391444a4e63900a398a726c8d707520f841e98ad306ae0f7c54e855907e23a8408883a307423a1471f8e4c9d0b196c43c84ab14d628ac4568e8516653a862ac8b2910ee393474fc8771d3b2ce474cc8331665393659688df1c9a2cca72ec33f178701a45e1895292df26d44b74e4d966e1ff44308d8f1c8b17247374dcf860a0c0c1cf4c03858a104246bca6d13ca39143dc8e2f15a60d5c7268a9d075e39741a688d70836111c1bc807d043e14a43bb48d79806393454e81111c8a38bc56983af06ae235c3dc8e5d069a3a5c59a83a304aa0d2c53689e509be104c20881df0346373c03e82a10a5208f43b88813059539767228e2f15a6393454e83af18061ee446b8a6d13ca1374271841b088e11140ef807d0a5239746e78b35111e1a643b887771c8207f4409823d083202641654e4d9c8a38bc56983570f72235c53689e500a23a4c59a83b11c9a0d2c1a68e9900fa14a43b887771026087c11e82cb06f23a6e20d84109d33111c0f984de9cbf03441bd4e4d89ba397c1524e4591ae2cbc6018e4d153a044474c8b35077a))) (q (q (ReplayFast.packedGroup 6 0x1ea46b54f0791ea260a782c3591b8d3c0e3a08b589e03189c6e34eff883637b277ec931172d3bee77d83cd07862ac277dcab5078e2b3a77cc3bb07622ac2522c41d14893bde5b18b4b0dda2cf277ac35f073d3bce15c87e28c0b17ec302858c9de311c421184ae9ddf0b1c7154eed95ea2c2c23884029dd703ec22b838a9dd33b0c5a44ee7877a0eec5494ee587a201241404ee396da1ea45654ee1839e07f276fc323064e087276ecaf91d862dfa76dc09d0c021f9c51c82c89db3181430084fe9daf07640924ed58c0a155a47dc74911f53b267618ec89d9b3b345ba87f316d93b4e5ba8b7b1da320ac3e74ecf83aa061a766cb751d8a2db2765c7410fe61d7a764cc8315cd3b1e4e489b51d8b1d0c3af4eaf9d5e2dbc3f98b669c0f00c47034ec3890e22d2696cb6d1a5a2b2a760c60910ae3afe04c871e9d7b00c4017838c9d77025c049871e9d7314742c34eb783b2049a75ac82b16b53ace3d287af16d1015e05580569d630ecc1da8a929d5f1fb43fe8b649d5b03dc3294eab80360c7c164806d00293aa60888aa09d4f2bc444b842915b13a961a782f505d21f8274fc4fb0a42359a528c01b14a13a5e6cb88950ffa2b6a746c079030d3a263a0825f0cc321c43c286610745359e3ef8a39104d28d610c8a3499ab08bc60e4a5181e629361c6838b05ee093a524c5b50b5a14c43274a4586b20efc6b34a4188e20ecc2574a3d8b6a13fa51cc7df05de1f9a51ac2eb049928c61af847107662f7a516cb950a5a16dc3ef4a29845a305a512c3571d11288646f8cd4804327f40104a1d93d228a250cc9e5144928564ee8a20940b281450e4a1193e22862507ca01142927b65048a10939327e450749bd93c226f24dcc9d5137126de4e689b6936b27d44da49af93a226ba4d0c9d91341264e4f68992813f272404f4985939226124c0c9c7130100fe016803e806b26fc01a4969804625a24e0c0311d1902be18b80ae80af00b402b4053805a014a02ac02d00a90136051804c8097028c025404f8146013a026c0370099012e01b804a809f00dc027409f9382027a00cc019013d005e00b809e802b005404f4021948a0082514ca31004128965168020944328940104a1d949a008250cca39004128565248020942329440104a0f948200824deca29004126e650e8020936f285401049b5947a00824d7ca19004126865108020932728d40104985942200824c0ca0f0041025604a80208127024c0104045808a0082021c043004100fe01f8020806b00d40104969937a008204bc09700410106020802080d325a4034400d92d200324acc96912b1022e4d0808a91f3268447c497b934226124a4c9a112f5241e4d08906921f26bc48748fd935e23f247bc9af11ed23d64da88f4928726d44a1492b936a24aa492c9b5124924164da8904928f26e44c9494193722602491c9b9129124764dc8940923726e44914913936e251a045c91d0115243e48d808a80d3244c034490d921a01a247ec90f00d1003647e800c91f323e400648f791ee003247ac8f5001939c64198e7097ef00e45fb4bf380762fca6ebc7971bad23b601488ec9c1f1d047074bdb87822f6a629c82b18a53a4e1f28e929c4f1e347134e6787ca399a6bbc7931aed334e46f8cd29d2b0ec46274119807204621a1c0a706850d060538340868b029c1a241e9814a07a20f3c0a503cd039601380e481cf009c073433f814e0cfa11bc029046d08ce0148232846b00a411a4549807a152228bc02b0a2d145601585148a3300ac28c461581521852026c0250099012e012804a8c2f02a430b404f804a013a071c02701c53a361758e8c9d0f0f5c62b40af815e3a1a717c3d31c5d155e02285568aa701142a94555808a15522a8c0450aa114ce019853280af00fc02b462581621892311c0b10c451886058862081fb00bc07e4101805e040207fc02f01fd040e0178102869f02bc1a74353815e0d4a1aac0af06a907ee05681fa840302b41004053807e014a02ac03f00a9304616a8c1083fb02b40fe412180820482092c0410249048e020812284db010c13641278082049a297c0330a5d0416017810486a302bc1a842538062094a0ffc0ad03fd09ae021826a84df010c1374535806614d2298c0330a6114de019853684a300c4128424f8062093a126c031049939060568e409d1700bc7454df38bae37ca233c03308cd23b63a0874b0e9a003411a88ed136e24fa744c86d06c208cc3b04e8785d20d4273cc8130ee539b6028815c9cd320b44594e658b661b1a730c6190b0d395e39d873503f21a92726c5b30fbd0a361468497167211bc61f8b329c9716cc3054e47875e2f8a6c0c48d11652f2e028815e851b2f2c58a828d0f2e2cca5e5cbcb051a1e2c5c48b3507c23a5a60ac7db0d9d2f2e7448b3517120a3248bc1a309bd245628f84fe9217204c3ef85d70ee124260ea841291af18bc594428d9666235c58a890b07be2a741e98ad307522f2c14684ab04e229ac4f18a2b14da27947268909166e112459689151662245c0fb8e4b09c125c63f48862922b29ac5158d47116607146c0835710c621846e78611011624544db8951067e0b7c16e8378922f2ea44514911857e1042484c3571211242e5998971166a2f2c14688d7162a29ac4f18a2b1c8e2b4c7268911065a219c43186110fd23a1c1d883571166) (ReplayFast.packedGroup 6 0x19a27b7c901009923ce3748b7716f2229c5a183c713f6290c255855906b23dbc8438b33212a2d9c11787a906fa037c31f80d911e6240c4a9804d050209f41818342a12b1a0c66989fd150a2882843d0871e962d9c2808d74914f0f1c4fe8a85150627ec521835907e21bb484a8b511efa332c5998b67045e1ea47c1841b114e21c43f487450e8e3e042898bbea143187439e509f8dfe1ce284ec61500d2263a5dfc3591e863e341be8bbf19d9426e617845d1441426620d84dea12f1fac3af509593fa2a14313862f16663df45a85081a0be4204845d08f1ed6422a849c50d21231b4c321508ba1160d645bb8a4313f62a0c5868477083a3d0c679837b0806100463d88b3044206fc05b8191061a022c4878b9711e2253c49a82b11eb605c2847cc771e622c32846c9bb0be6159a845c3c7077e2c3a842c487116620cc8425089883a3d12843c683188142161ac8b7714862a0c58683c708ee1074842837b0806100463d88b30962065c0df830d208142165bb83c7161a10747c18b6706b20dec81c80d11666420e3468cb6a103237c83fcf6b16f141f606f8646a0f71a3462050798f0221ac3325077907622ca83ac42d113141ce2159071900a225a837c74d04b21e0a836c64f20d713ec834c5d70a6138a64b68bc5045a38a2833c6cb20cb405c32b50638a86158a830c9051219417e81f8b62a0bb1d44438505b9056218282cc6290c85415e3a78870a0ab14ec81b505381a2195a828c0b502312fae10f8beaa09f1a04329504d8d2a1952825c30f060a09fa824c6350e9621c2823c6b31c1541162428b96a08719f43295041a032079a81fc4871fb33dcc459421384263f6281ec3590d631ac4201503b8ee61de43da852ea0730f1466d50378c62199281ac339100a218a819c6270cc940c663b8b78a05f11dc7964fd3878a34047e94f2d883a3cb2816c41b06f5406e80d86c6a0570bb43f0502992260ac2813cb710e862da2812c6130fde2182811c41b1a5d408635e85c30d85407e2ce86c2a03b01242b2501b83aa1b3a80cc90f1279405e0d280cb01f9405612f827e89b30d6426c477b91661dec1cf4c7986b20dec201840101b206fc63c500f9ffe403c2e48bc4a0271d344385011902222a226cc42709b1403e4578fff10c240362e88bc4a0172e5c49182b0a01308841be500790221de2680c359084e3402802c40120070a9c3f050018856225c16d84009fff122c2448b969ffb20245144f2786be3c9a7fdc0f1035d3fe634a8c409fef097c77a4ff58a1a15a27f9ca5d002a006400b89b89fe3181c42b4fef90ea3bda7f6c6d51b2d3fae2ce898700d2282c0064fe9837602f40b84fe78f161dda7f2c7410f261d8a7f1c3590852365c44b85d11e863f840ca84029fc31b8447e89969fbf005c4d74fdd843a02641364fdb802e283a78ccf1901c93f663e582b0804b009c0128279026d3f5e6f68f431fab08845dc4fd39e862f127e8c5250c9d3f3e49a81709f9b397c3294fcb9bea365c36e86df1e8633b23e6c7cd05613f2606c817098e71bd46394fc78bea19927e2c6f519453efe6fa8fbf172d3df645088a51efa12927e1c83315bd3f0656e882d15bd3efe676850711e123ce7de88710ec60d944794fbd8e8e1d144784fbb96ba20b45ad4fb98c5618b44784fb784360b227daca3116253ece3138b489f6311c458947ab8a221eac321886b18313ebe183831104f53eb627788709f5718b406c86448a0f18ac283864292570e845e1892b02313ea61bd8fa7883622927d2c77913e93e8e2018fa182c21b2a7cfc5110ecd25360b8894d05613e7643a8b429f3720cc5864f9993ea20444fc882d13f93e5e5b3882d16c93e56585882d16193e4e288864a9f2321d455d4f8f857a1f827c6c359084e3e2e070837a9f13006400a80429f0f012413f4f85902a1de26d9c8111b662a027c1c22f1bd93e0611787669efb11746228bf90bbe1b3c7be86569c3f20cc5bc4c79861a31e2252c8a5094a22826fbc8a511420bec6f88e1f1bee204440d807d034e06b436786571eff18046f94df7914a228417d8df11c3e37dc0d6807d17f21b3c7bec0cb1d9d37de17d8df10ca6195c34985df0a6201f427d8df69ef720a47294f798e963dde3a68b989eeb20b45d04f7390662d727b8c32d10cd3dbe1e38f4386b23d0a7b6c37d0c7f21ac31f87629ed720cc5d04f698c5618b45de4f679c162b0a7b2cf5b10e23d8e31b88f49ec3203403489a89ebf3cc455a4d79845e1d8c6bc837c9ebb20f45d04f5b8e9e18d44384f5984ba09645cc4f579d862d8a7aac41d06f53d4e340864e9ea3087c6794f4f9a6a2d6a7a6c52b1e9719f43274f49843e1dca7a3c7770ee20be41264f45867a12ba7a1c42504560de27a0c97f19d93cfe1bd8f3d883622aa79dc6271c153ce63178e0a9e6f20444504f3599be2c9a799c35f1c153cc623b88b49e5f121c5ef4f2d867a0efc2574f2b87c6223a794c3ad17bd3c9e24383a09e4b149427f4f23891612245e34f218c5e21c278fca0115123c345b84f1d88360de278dc16d17713c66492890c9e2f0f146f64f158e8621c253aca750032005400b89929e2700344b94f0b89ea191432180d90ab6171c7854f1186b221c277ecefd02dd3c3e3fb8a289e1b2284452845d17513c2e28b896b0e9a2ef2495c92b12313c2628986429ad7)) (q (ReplayFast.packedGroup 6 0x3c742808fa9222a2abc1f28acb04be443c5b68f3716f61e6486851159f523c7443a8b4911020ea488a8b1302220d5c5488a091a4a448457e51278bbe2282892cdf72243229488fc8a108a2114c2ef807ca23311bc209511590ea2d240888357075244827d4c35710ea2d2444283a9170244645b6911f0fd21dcc7d48aaf02224454890c3e11b262b2a88ac21f22293ea688c8b6d110a447c3f48773043e2e041ab83a907c63ea4589511f97023c74280835710ea2d2444383a9224a2abc890911f162544965c083e322472e74589512198c62ce42198fcca23f21d45a4835707520f8c1f08aaf159604446c9511997023c742808357110e0ea488783e107ca2c4c557843322320dea88ec4f90aad446606880df0ca62ce288acb1308660d5c1d48378a21f35d45654f1d86ae22141d48f1d170244541f283e315962c4c8878fa988660de278ec88511020ea47d48acb221e22941ab8f1ca22714e42a191129f53220444383a907ca3ea2887c21f045e44627d4c357155e443c7d4511b85de105a88cc77716d944564438aaf221e44545c0511788261064176846ca22b0d5c44283a906fa0dec10f84330eee2c4c5b683e1045e2b2a889c58b164d444620982ed0831443e06880df0caa2ce2886c1c90e6d0c26184820d055d442e209841706423262884c2490ee5441e19e87af10cd38a630a8e291315441621b81e5096d440e1d090d9220311ec6fa50ff912e225421b84350b92427287ec76121f721b41bc50f9839e07ea87bc5c10a2943d6124881510260e241c681ad00f943ce53c8017002a28425ebc22917ad43c621c90ef9012225a875c74706b621c2872c7410f1a20cc8728780a1cf00f487550e5906622c42f990e7007a22cc87281c50f1a1d043fe90b710c237d44c4875f0be6171c30a50ed90ea2a1a875cbc521b943a633d864ea1cf20cc3c687410ffa21842ad875ea1cb0c3c71350e390e20e841cf874b021204345f950e187aa315a86fc1d1024143762f990db838a2e5a86cc3a1061e0e8a86bc6310a7619a286ac0d306ba0dea869c7b900a2162a868cb7517831d245e050cf8ed61db42f050cd8a4e3d2a865c01700320102864c69b0d1a2a72863c1f902bd43163788ca29f070f1c7c150c38a02193a860c6291c1542fe05480a30ad2299a85dc6f11161429e3768b3ea11708bc1be503d8c521af2817c1f909bd229e37f84a48d63229c3e38ac5090e1ac250bcfe308011ac635888b5142e273c52b842906b2365c83986dd0dbe2f1420190b518f606fc5cb4fe3840e0b5c15846b1939e295c35888b49f971e845604f5d841608d23e3c8a71d861f1c24383ad1eb91ac621483591b2e225c83986b10806200c0ca8fe09ebb3f8c7e58c511b2e1b7c83986dd1d46253c21488970fda0d647ae8401216a00141584fcb98a23f2c7f1c7991fa720cc85b4f4381b223d22e9c6130ba51f1e7618487150627ec7e983ad0852365c44b86dd0dbe3d0c75189a70f8e335440547c786b21f1a7e9c3ad150627ec7e5c4291b2e40f47f146b188520d643588d969ebb10a41ac8403216a31ec0df8fca9dff1ff443047c788021f1c4594cc58db21b6c79148a7a0be0fc44538cc5159229644e88ac511b63d743748eff0d3a1a3c342869915262ae455d8ab701be189c3768abd214e332c6a18ac09dff1ba446d83f11fa63bfa805c335095d3f4e46d908a9ebf07e439c4f5d9eba3d7a7c8c3c119b53d761ac83f11f22236c4e88a591e1a2b0c70586270c5e2ae46fb8abc998b229c82f8ec3198a3d745bc902f16213d7637483f111b63f4c7ae86850d32429c805902f1605429e45088a51c220bec23181a703561b3439d90a38bf21882805c6ed205e2c127e9c359161a10747ae869d0d1e2aa481c8b329ebb236c37483f11dff1ce445088a50356333e17d8462998b331483f4cc9a14e2e5a662c3591eba42ec34e868f0d0a1a648058cc51992333c54f8b29045e428a664d00b21761a6434e88e10dd21bdc37a90b3075a3bfc1ac8c43105a42d46648a3b14f62a9458e8b97204a3f4a805c8e10dd242cc80550bb875a42ea3d2c7a5199142ee47090bb217d247e48f86f8a17f2efc5d0882d1dff42fc1178eff114942fe4fa8f0d16c942ee4708bbf20173dd484d4f5d91c227f45428f0d1eba2dba703c7390e7e17ec3104cc9845e3512510c8e10d322efc3da8e0719922882453c359114e2b2452b8a17158e2b1485d8ab508ee107445a90b5116631ec414882d1586402c56088112009402e20e835919e610042018229046206fc80550bb914e2b2482f90bb158942f64c48614a177237c845c9d114b23c347ba8ac2a1031404479c0d10c8d229e84588f32102417c7b588a6a1731fac43050b78152029c43350b5891241da62cc81b18b142ce05680b10e75426e84d89f9199542c60da81e8a15f06a439f50ad9a8e2dc2855c50d0ac5426e84d8811215300c40198778a14f3ef443850a5805e00cc32c89e4977f02b4058873e914f0d645bb8b7916420f1c76186e9114e2d0c8528b67045e0df45df86870cf62aa406f8b32977f0f1c1ac822f06fa03443d989fd150a2a0c4fd8a43094a2d443298b330f56306436987450e8e2efa852c9fd150a332a842c52d0c4123ce82f88f3210a423a479d08120be3b0c7b588f2a1470f146b650958e922d92843c03d0072) (q (ReplayFast.packedGroup 6 0x20447cc89f90f9e22c42c886b70dd246324b0c9f5006600c44358779102245d231fc3f10c7e25844c4895b045e1ea41d8835709560df41bc819d087e019c16f82e705023e040098011001e008443489bb0ac218524b0c00f0022004c11783b106ae26fc011837d06f225848a987470e8a2ef406c916692c3067425589c700460b9c21f89611d461ffc4fe463f845e1ea41d8835707e212ac4e3802321e20df41bc843b1d6e2f14676890d12a624bc4b790a50c7e037c069816f1be221ac8a987630ffa13b428a8ee51b9e0d0a852c48f0742070c45a4eb7900e3e04731c5cd112918fe11787a91cc618fa3aac0b702dd18fe1d88357112a0df44f88eb70c7e1d5275bd0a5139939ce34886509cc727341d8822f06ae1ea41bc843b08360df487889c7137e00bc01680130022008c007889322a645647c087430e8e1d1450c85cd13922ef45e280b5074243642378b970822104c4f885e3058a07e4348809f03a2055a4f4c9e913e137c61ab89bf004621c48758745177a042473149e99be2459450491c3238e46f486389e9076239cc138835710f6271c00980110046003c4f286dd0daa1b7c4c98eb7136e1a948e48cdb01be1bfc20d843911260df436386cb19da24342c88183128608d4102820b040e0e7c43887d508de47144e484110bc6462275bd1bd005e00b400783df03f21a1c0aa81271d6e464a4f4c3b11ce627841388357138e26fc017802d00461e9c878914713ca1b7436f851122be2f148b78903139a012c0fc86870ad205544f489bb020e386486c8b96a28f39cc4f087a707620d5c0098011001e19ec34889e9136e04441d087410a8638744578780a18f39cc4f080130022003c86389b7228e27f28b7c9c7137e008c36e80df06fa144467682291ed2191a8a3c3570762472435689c7137e008c8e58dff13ca1b7466d8bc51126451c41c916ea39710e483851c9891e45e608683a0a28f1eb44e389bf004622c44598861038a12343088613178d39ce0098011001e00844f891791ce61ee48a34e73806600b4018858f0c1a4394419879513ea39cc43050c787be431a8bcc3b106ae004c008800f0d361a0c34689b713d2279466d86dd0dbe10e48bc51c7a38600cc0098011001e00c40108d8f13ea39167228894a38746f400780110026281422491c313e147164e389bf00463da46fa8205040e12346e78bc30629470e0078011002645cc50251c1887e257e47e895ea37f18a48ae51bda2ca46f44ec50a5801e004c0088a190d2242928dec0130022003c5048487237730fc0104d17890e345a8dcc11110ea28728dbc3e3218d46d60098011001e286434790a4a3671b7444a50c7805e00b486351b18d3a431a8d6c38d09720e3a8d2c5f1232f13ac2cd5189858a027a8b2c00f22ca21dc4f48eb713e21ba40098011001e1c0c4c9862f1a9e337c4e69189137945968b2802f005a004c008800f006246944dc8357235a23342378499093621cc43b8a0f13d2049c8cb826f073e0e8412f811113a227341ef829b098e05528d7c4c30e7146b646c89f0a34b00bc018838d071e469425c88cca2cb00bc0098011001e00c44398a0f22ca275443b89e9232e0e341c783d307aa110c4d789b713b246ae12f811123530d7c1d151a791fa257c21e51a5805e00c41c684d1071d45960098011001e45948d1c877143945968b289f0999b1e2c01980310f4233328d0c7190d8d467e00980750fb216e28cec7192327060c365518d8d8e264a8b2d19322ca004c008800f10e6283c24d882911b21c3c8cd918d143237fc348868d136e368c4f0518d876239dc0f8865b06ae06c44e389bf00260044011800f0e7246344db81230222037c0ee90d90cd20584063910ea31b00bc016869b13c2150c3348787020e097c8c68154a33700cc018878b0f1e33328cac54313c1464e8ca884f13f212641919192a333125c2248410a32f0ea41d88ebd13a9465604f884d13f2004403982cb1192464e8b280130022003c705835f06ae26844ea9191888610428b2c033005e004c008800f10ee45944f4518f863a0d3a8c6c3df13a1462e41c86f5116d4626017802d03f21a6c0ab5187896a06642574d299f7a34a28c2c5c70b9235228c1d17f096246060cd81971a7545fe0d0819d1a7545f619a8bc310c545ee37a8c70a2f3271c01186270222353c1d090d921ce19a28bbc1f90e721cec34d90a2a2eb382c4fc517391be22928b8c429112d3e9601980311f4945be5e18b96a2db08c42178378a2d70b945e35169891a2f0c45951679be228628b2c6270cae28628b1c7551129458631d8870a2bf0ea44e389bf00260044011800f07a60f7c4dc89b721e2037c676837d04523da48aec87122b71d6432351599f0208bc8abc64106f9369e3d48da68eab21c43aa86429b4f08bc6d3515583f2138a8a9c7a9045e1d828a8c7450e8e2ef28a7c33d04f5453612f827aa29720cc43151498e76222439b4a41867a29028a3d0e513e945162a18d8690bf217c140514384be26ba8a0c313178d44fe3c2810f1eb144f63fe8020a277038489cc5130a162ee27d2c7e90ffa3e9289bc6010d9d44d60e781fea26719ec32951318462369a897c815102601f2896c25f0e960e8c08a88f4a25703e41c5512988360e3a890c543222b1e7c3c2510f8a8a151c5cc4fa988be118403e4f1d9102) (ReplayFast.packedGroup 6 0x2754019802f0062466c1c786550836113c4f28a051d7a233441480211f4a46344304ebd8026004400787030ef6264a6ffc63f22be2772016c02d140301c44ea83a91d791dee36a8898805b0e7c0169143140100b643d83a1073e0954083807113aa18fc4ee802f005a004c008800f00620e341c7841b096212bc0ef81b5065a373c0ab89b707de0444095829f143a27c46ff89e5231228146ff89e5002600440079195132618a43bd8fa6a32b00cc01886ff213e19e439b889f0ae21de43de5189801e004c0088a1d22de21dc8c48a08a2df18a436a8644a28701c44ea802f002600440078031071a0f6c8a1516b893a10428b3c42f06f2451e16e84aea0470d5c6c950198d021952038c07113e13fd64868fe7928608d27eac5f30f013e9e43b8a089f333e9c25840718c7e27740388a0908fa003c009801123751dee3bd8870939b0ca42534071801e004c00891a300e227348a34bd5858a2f527c5c6d519b92736038863f13ba11f40098011001e3e644e6865b0d3a459c1f289af1a530d5c1d58bde99fb096c1cf4ccd886612ba038c3570c7e27741d5807500e227d623c822584ce0e7a03ac357075611ec08b83a080e318fc4ee83ab06ae45bc4f280130022003c5078f99139a01c434d89f513f227843138369138e26fc017802d00ea240c5cb853f0cca19a42f48107022a158c2b3850d0a06012c13883e902aa1cc41128379083610cc4528a04844b271c4df8023013f08ac7ea40758c7e27741d5835722de27940098011001e283c7cc89cd00e21a6c04f8a0913ea27e44f08627138e26fc0118075120224146fa853f0cca19a42f481150ac61434281890d11e210bc112837893f310c47c54075802600440078075083610cc8dc8a0493eb1e6c4f0407586f60de406c89c7137e008c4fa88f104420894025807493eb271c01185030a7635242b185650b923f9c025409f9f322734038869b13c245bc4f2862706ae18fc4ee83ab138e26fc23e83a12306045c04f89f913ea12c425781e71b9e40624fac63f13ba0eac0078011002611f48c183570742045c4fa8fa7140927e637a853f0cc9027e0078011002645bc4f2863f13ba0eac23e918306ae0e8408b89f5013e28124fac63f13ba11f41ab83ab138e26fc011843311662e7466e837918f62f0c36e916a813f0da431f835713ba0eac23e916f13ca004c008800f141e0e84083802f1f32273401680710e6205541f48271022e1a6c4f08021199a462c04f833522fa408c257409fa306271c4df8023172e37d448089370096079c258842f00eb2f148c28ff480e30da431f8f99139a196c8b383e9002600440078a0f04e245bc4f286270cb63e644e683570c7e27741d589c7137e00bc0168023001e46dc0388157020e049c8da90d9074619a40d8841b06f60de406c8205221d01c631f89dd0026004400781df00e601c44d04073875611c467e40719f3227340f781df22de2794313863f13ba0eac03980710022003c03a841b096211bc23e8a0911a227d40c4841913f22334191809f109a0b2a4fcc033005a1ba439586650a72161c8ca49f591a21c0c45086c70e6a23342fe919e80eb3e644e681ef03be45bc4f283570c7e27741d58071005a004c008800f006246f425883a1073e460c25a842f022a045c12a832d1b9e0a7c3c591b9141201d420984110312229439686c7115200843ed8e6913f101d650491bd0c7e271c4df8071002600440118075001e129c04e8321082e0624452872d0d8e22a401085b90fd2462c8088b9713ea34a45e251bd8c7e277423e8a092373234445251b78c7e27741d5916f13ca189c7cc89cd06ae0da44e389bf00e601c4017802d00260044011800f140a11b4219837b06f2038406c91b502ae077c25884b71a1211e423d919b11da30ac5cb8df5178a254436e8341100622728dac65b06ae18fc4ee83ab002600440078107024e07441d081d708e2104c4d0518d8c1a1cd28b7cf99139a1a446ff5167805e00b4007815b02be431e0e581269f33003c00980110c7e27741d583571f3228148ac91669f33003c00980110c7e27741d590c7141e27c41ab916f083600bc45288a911a21fa40108a09199a11f48be83a12392044450e913313ca037c1be8f992313271c4df9175916a31ec48f4f99a37e3e64459516f86ae004c008800f19b6459a8b2c8f121b9457e23e9146a2b310cc66d50c7a18e27c28a3c8731411431e1ab863f13ba0eac8da80df06f618fc4ee80130022003c20d8433140a236c45249e98ffa227231fc0130022003c8de863f140227a450290a9889237c646e88a493d30044007801322ce00440078013006246f431f8a011d0e26e44f489f51be226dc1d780df2152278486387b7135e01248dc8136a18f42a431c80130062303a4b2c25f12c942a601980310f6a1dda6f8c63f140227c434e91b69837439401049e9a2ca282487289fc92c3037c60d463fa37a00bc018863f13aa110c1c7463fa37a459450480130022003c4f489af0c7e27d44b08df114093f9e1158bc49087210c6fa4eb7937618526f8c3b11be20d5c4e3803300260044011800f0062097c1cf848d0ef21fa444a8897004210ec21c883310c222c43c385c921cd37c601980311fcd25861ab80130022003c4d7863f12c227d46f887e9215137c64fa90a910e227d40098011001e))))) (q (q (q (ReplayFast.packedGroup 6 0x66c4818dcd809e04ea6a5d009011a023c0488d4b14ea18bc05880ad0e761ba45df92750d36373293ad009011a023c0488d4b14ea18bc05880ad0e7635663748d58a4e72efc3478a6d0d0a29c43138699016202b439d86e914d2337c538527190ae1f82937c5910d8d49b64168caea4d711dc61f52698f5e3532933c5431b89499610189849a5f113c6975263858e2612652c3c919b6037c652526185c212ba92fc7e910b622a420d84aea4bb078c258525b830a105a92cc7f30ec1394621d8e510701495e07686a6a4ab023c04680910daa29e43818a74a4a71b5467452518daa225290cc7a3243142ce0c286cea01329c438490b2862b0d6c804425b891a20ec199825b0629493e2808770a49b057c0ae80c9024d492e1e88049026d49269228d90a48f20cc542524594f202b437480b10e6d490e3b1886d06f9490605880ad247f32f439b523d8b1a44742c7523b8aae13f43ef52399026148c3ef860709fd48de22e8ba8a46b113c20850698fd61f3a5cacb9520d148ce57e8ddf15e948c600e80fea45f0b1c3f25227871a0e240d69226a45b0e24915c44b089a01f2914c38d07121dcc3bb81ad0bbe489e17d807c979f1f6417c8bcf1c552f361628bcca44b0b1420883290fc1488e1829076a443225444c8803085a33b289fd0790cca19ac423886b0c6218cc89f521f87b60f74029521d888e05f40d7521b8a0619041c0837b05ca08241ae8bb8a4331fac66c52178cfe193a7b1c6351ec548560d18186a4271aec81e88b50be206f405b81910626243c48c8b97126a23d47de816f24230d944384efd8d861aec0de81951df9483e5d484611149483632b876f071d349e4038d26a41722cc63d863f060e2e5a904cb111c062bea903c02b00521d9a902c01306c223d2901c0691352202a900c75721f547fe07980fb031144de89b86ca936f295400b8019002a26da8fec3571b8d47ee1ab83ab073d47e60d680fca3ef20ac56e51f595622b3c8f9ca31159947c67fb8aec9a9723446a5512586762f1a81bc4e9206d003e0079124a23f003c88f4fa9801e3ea2865c00f219531660078c58a25f003c89748a7801e229a87ac00f21e9129600784a49f13003c7c44f7d801e3df2786c00f1e193bbe0078eee812b003c04a4ebb801e3aea049c00f012501060078040812f003c04b4043801e010a022c00f008938ae0078e2a9c1b003c7064ccb801e332a622c00f188930060078c0097b3003c5ec407d801e01f25e8c00f17a12ea60078ba897a7003c5e951ef86ae3c026a5c0b1015a352a8f6c5df0a6147ae37688b0a3d31a5407e51e78d2a055a8f2c5d70b6d478e1798350a3c3069c0c351dd8a5a195a8e9c7fd182d3d960078c7511a627b40108093012a474c4d084a91eca47748ef91e11eea27228f0c9ed0fc220a45d051df85d60b228eec45923ba0e227b2d1dd08b20e2400791dd18ea234c4f688dd141e116404a89851be20be41c58f65136a092462c834f0352136a8e9cc7511a627b40108459115237c48e9882d139147760078c7511a627b40108459012a13147b589a1082222a46f88c98a3b706a427051d9849e0e228ebc3b11b05376e1e98ddaa1b717a486d4f658042272441687e9006a26044b487430f42351c45981c510c226ec3b0875f0f9e302c43182070b8e13ac18588ff01162e5c48c8987129e23c42cd8c1106ce3d926f8cdf1001e26148ec8ba89be3003c4f687e9102220644c28ba9004211844528df1142a475c6574df191a637c28ebc00f130a2ea48eb91d988c222944688a10a3af008441989ec9be311844f691d71be2283a8ebc9b50f42475c7b589a0a3af11848eb83d3049e0e3c0d288a5098a31ba8ebc9b518ae475610f8c16a37b003c8de51d3801e025464c91d199c222ca8e7c6f7090222da8e6c8d111412f5e289850b17ad45961879164a38f30ac2a291c58b3e13da8e1c6690be6199a8dacc17145246d27d7c25d1f5e1e0a8dfc10f0cce06e409a51bd91be3c328dbc22d236b088c5dc51a384520d6c1be519f822204d28cdc72b0b0d4656217823107014636087918c838f05ac23a81c6a31b1bbc6a85143886e3af636d88989bff1bcc45a4a098876036c1c04a0191c6137a4fec62f0dda199a4f8c9bb0c2d2796480804a93c312045e349dd8dda22d24ecc60711992756313866893a31d2c3a688f4938f1b1c4dfc6090fbd18fe0db81b9116901c606f916e8063140c323402f83e21cda011c30f004500b6107820506f1008e18184ae801f003c4fe401386c600463168870801f004c008800f1d7a00b450080130022003c31f89dd13e201c44ea914313b20d7c6ff83a1005e00c41c6838f083612bc19e89d107b226dc0888a1d0cf62794258812b0d06278408481e506763bd413280230c5230fc20189931412058438186ca8047271c4df80230c8a191c2e68503177146262888ce310d6191a6ffc07113aa00bc018912913fa004c008800f0c7e277403889d508e226848a18dff1409457e443838c805b27f4016800f0022004c03889d506be26848a18ebd9d7a28128a1c02f00623e9e227838e9f4b04441d240338a16190a016c9f10c7e2774016847d1412003c00980110066234450280211d7b01c44ea802f00620e3c20d8dff9f4a225a019c0130022003c0168dff141e18fc4ee8471134211f4504846f00e2) (ReplayFast.packedGroup 6 0x2844e2874d11323f1c5de917f19d909f609780db151a02b40558bbf20121a7434d862714d209f432185010a2229f432280d10a8619a408381551b1235763b8877905221f0a675c6bb112a16443f487de84fb036c54680b1015a495439d412f825e02c40568ceb04f9217e8b1851684fb357413e425b88de36f2097c27d14aa036c5468639011e02340358091025e1b5453a825b151223544708a9114ca2a142538d4b14ba217c20d842314c2104c0c280ff11020e2a42fc47d076a225c3f487fd14fa217c8848f4514b1352e1da83570ba5096e52a825b079e352c532425b90f6036c546812f0dba1b5436f827d0c4e295432d8639141a02c405680a1138a04446a7866923861ba439b86a50ab2096c4498dc3086a33b44869103242721b42a292049b8704448e18a0d0142299446c8a851522370c90982df2436246447f890f120a263c49e861503d221a409c87af009d486e41d8d80a427283405089c500d22f144c78b970c2a20ec911886484b704448e186691a9e036c54680a1138a225c9098a6504b62a1486c8be3100a439a909c0a1138a484c1708069178a268c90d86fb03c611ec258521b941a028423e82b5a41612c212dc35f14c20d5c52e83610222470c06d8a8d141a02844e288d9150a2a443fe87ed100a370c53e8ea3178a38bc4a78b9714b20ad412d5213941a0284257847908fa11ec8a0c8ff20e3268c37d4fc7886a41c2772c0df0701352e43d80db151a04bc36e86df04fa189c52a865b0c72283405089c511b22a14548924918e61a942ac87951a9620ec6e18b971bea2f144c488051d6e225c16f88689b87043c37b86669a97036c54688b10dee352c6bec805112e35a616f88629a97283405089c500d22f144c78b971d6e488c4334d1b8bee3f1a686c243071d04be0978a84997311fc42488b290bf22249228c76825f09f43138a5501b62a3405089c50c8a190c6738899112a037428085cf14ba0b9c3f487fd00d229f44b987790ee2087c124878b14b232e45488d0d0a8601243348567025e217a686c78b0a2e13bc2748dc29973236446a8a6515120f2c19e8ee50502145c09684e90cd130f63768c7684fb29c413e8d68865f140465c427d94aa09f41978a7c932b1ff4928432f94e2036c5468a0d0142023c04689c501220cbc37487090dfe2a4453a86d50c52191432188b10a16484a197ca7101b62a3405880ad0e6e1a0c534832f0ffa2a122f8c6d520b10cbe28887a719c6462444b88950ece1d143a386dd05c6346a13eca5514e2036c5468a0d016202b4050808f011a2714048827d0d061cdc37487090dfe2a4453a86d50c52191406e86430ef6225481e86bb116222d42e085f084fb29546868c3d1a9629a454287ad14d20234047809114e2450413e8cff1522036c546832f1fe6265444b889910061b7c90d499581b62a348e580df011a023c0488a75141a02844e2843b0852298436586c7030a35f44ca88930fda200c3228a8119da3da42da92649afb22c46a3882915021f842da9262865f036c546808d011e024453a887b0c7235f444b889503421b74538927318e20cba13ec0db151a18a436a864501be2974321877b112a1404286850305ce1dc43bc8d1b0f16087c1248a59009209f4108820f10e1450606d8a8d141a0284047808d138a024437487090dfe2a4453a86d50c52191406e86430ef6225481e86bb116222d428685f185ce06f42f891409a1b106c6a58a5510f629c406d8a8d0c7202c4056808f011a024493a8d0d0ef6226453a86df0dba1bfc39b868314d2486c52e8d7d150949de10f827c9afb01bc3f68a810d8e16d42978d7ca437283405089c524363292686c41b1a19352e6a5841b0fd2343606d8d0ca4eb0ef452a4d4b8fd229c406d8a8d016202b4047808d0122352c93a873a9a97352c54252758dfe494453a4d4b94aa1fa46a58a7124e721dc63b8a90a1fb108c44b4db981fe0e3a61eca5507520f241e88a5d187a29626a5ca71015a02c437487370d0629a43d680db151a283405089c518e2265454888d914ca0f3c6a586fd134623fc19a910510d2218c309831300d236ce21a84ae9a97070c0dc81350272034406f804914ba2964124838e932b29c405680b10dd21cdc3418a690f5a31c406d8a8d112a1b7c36a86dd065f26541974c718bd217dc4304995838a30fa197ca0d0142271437c899d13462f1447f832f1076218a477c82d1b591b8e8ad8d6c8ba711f45f140db81b623446dc45a18b6a1b1a06dc0b1015a2efc39d86e9114249cc5448d4b1522036c1d483bd14aa1a1c34d869114e229a453687e9015a02ac6a8810702aa03448c48db314f9036e05880ad0e762efc2d080db0cda29c22d0cd4b1522228405880ad0e761ba46d940db816202b439d8d4b114a2a4437480db14ba11642278a651e62298206dd273151229f405880ad0e76352c048808d0cb61c84452841b0d562a4445087e90dd22efc93a8a6d0d221a3452a8a690f4e43f486a90550fd2224450680a1138a23bc11482310f8a23c447a8a85130631c42d080db06f621bc45891bf10762e5a06dc99514da02844e280d101b6195c48686e30a02174a93ad2731512189c05880ad0e761ba45df8667114a106c45087e924ea1d0467152758c4e283405089c514d21a6c52a810b01be339c32383812346142c5eb822f11e2)) (q (ReplayFast.packedGroup 6 0x22b43e352a18ffa218a8dbc029236d2f5e0148bd6a4731e745fe510f807a443a358c3690d613d6601d8f588b47168c91c5159879e4562834c74320d128a63c98a289db7182476d4d198e9234627fec7931ff948663a19218a1b702a486d50dd807a437287bc4eb21ed3c764398f1c84270b6c1094fb7863e3eda037c5ff00dd477e10c91dea1bf033486f529f80d6005c00a80191429321e0358c869f13005c7c4529d849a1de294dc79510d14a663a48bfca52f14ac32b5295890e3bd2949c41b01a20e2a948c01b04863832947c4331b070eac6c1528d88fa34a2945c8a92513106c8eb528791d22282942c0d306f94a0e10f91d6a50337cc363527f946a104293ec797228949ee2279010a4eb006c07e4beb97d6195a939c86b0c8949965e290daa4c7037c1d7837aa49303e4923c3d9071949161248c48a4830b8c16f827a84ef3e7c13b8568a1df0864127495f92be1102642cc850b0d403e10f864b01a20e4275cc2c70fc13a7e34a86529c8f006c0814bb788e22eda6c8c3d90d2a03e45e54d73896212dc18283409ac31e3c60b4d5991a631d26a2c35913e133fe1ab902c9863007c29a4bed86ae0e8a5eec435112d2efe3a382050ec12a463d08d44951b2124459830f04f92a2621590ee950b061c3654a8188b222a253ec3d5225529e61ab8e4694db007407e4a6985be0d02506c903009909f63a08782825f1fcc3a18d1d01b71d8420d821f071102c64008cec815b1d043c98bfc812320b4712408f9106193a046c2a50546085c128406b80d629e2037c4fd0aa101ae06d8a8d025e29b413e806b14d201bc54488d518622a4454290e514f901be542812f14da01ac534868d00de2a446208a7d01b64394546406f815a02c40978a6d00d629a434687370dd2023c0468091141a1c0c53a862f1ac201ba055c7e917d901be13e8a85015a02c40978a6d00d629a434687370e06230406d80ab012201bc2c38eb90a0214ac2db8a7d1ace343c5404a55833612c2050c6e91d8501ae13e812f14da02840358a9111aa28345428a890f5a2efc3488bdd14a92efe0358a9104fa02c405688bd0e6d29c63488d8a80d702b4058812f14da01ac544868f0e6e1ba405088b094cb0d5c1bd406b84fa22b406d806b095621ec4724a618dda337a050ca85248e02845484a0d825e29b4538867b248902860508cfe938b067c7f040a184fa235454487ad00d604bc5368a0d016202b405089c5117a1cdc41a8543076e1a4452a81111c36342c86b886b10de18cc3c28da5038a2fca4f8d05306f501ae542812f14da02c4056806b14e219ec39b86e924e5261636d86d9178901b62928e9e80d709f45328a8511b22a4461f812f14da0234047809104fa299446c8a9113e21bb453a86f70dea238454492490d2229543928a8501b62a343d68a0d014211bc457806b14c21b1c3658111077a486c86b8b97128e01b45408ce90fda409444b81a10dc101b60c28a0d011e02344e280910b6a261410182c711e2104420d844321aa3fca035c0db151a2a445428a0d0142023c046806d00d6271404883f1091241cc6fa9221201e068444b87e90fda2a04365818700362966164927093e3299413e88d91b222a4213eca85016202b439d827d0e0635ca13ec12f14da2efc33d8a71011a023c0488a750c5e02c4056873b0d223562097c27d025e02c4056808f011a0244313862914e229d434386ff0e6d09f613e8a91025e498c34e8a890d0e29c406d8a8d13e2299434d8a6918e6490493286df150a49d452c5279916a29760e0866694b31eb46398a0d0142271470c921b172e2f148e5880520e6297444b8a6108360b7c17188691f3e29f4717838b14b20344323856107760a0293aca0d0142023c04689c501220f547f98e192436472c5e3526584fa2a4409792630d0e29c493286f50dee2a1413e8a91025e1a1c538924101b62a3450680a1138a225444c82e722fe33b490d8df4a4cb036c546812f24c61a1c538827d1522490450680a1138a2a148bd8895113222c445a866705ce45fc41d81c1178d498e13e92491521490606d8a8d0dba225406d8a8d10062a124f8c0db151a04bc92086870d3629c45348627247e49544f8523f886e449636f889893e304bc920868714e2189c13e8a91224a27c450680a118e632e46fa49f1825e490434d8a690d0e29c413e8a91247e2a2489280db151a04a405089c5120224dc4c48ced03ce10d493183cd00961e6c2a188970ace20144f85263886a225c17084b6a4ab1b742868642a48309f49208a90a47f09f4548812f016202b434e923ea24b09f45488481116a09f4548812f0dee29c43439248a0e30edc1d24dc3866a44926cfc8050676218a13ec27d01b62a340978dc311aa2a2454280ad1b3e02c492a87370d3629a43d686d50c4e236453288ad141a27142a18cdf0cd2070c931878124ca1d343a586470ac602d42f4800d20e149962a187ad0c4e19a436e86df141a02844e28503022a39dc5de8fc719d9498e50680a11a3620dc8a04d9f825e370c6a486271b3d370e53886872489367e09785011b86367c922c0b1015a29c438487369b3f02b40558d9f1a7619a4068810702ad370e13e88d515122a143ca88d914ca04bc06d8a8d01422714343869b14e229a42a1850d0a0619943348645038602d46e18c2b20132fcc3c24dc3941a) (q (ReplayFast.packedGroup 6 0xe241c783d901fd4fde3a18762a7eb2d1459f8b431a1e2d029f6c87327d94fce9af88a8a7db4fb43b693f3226e14ac296840f081605f43e1821d00fa0a1417e53f3a7da1db438b93f1813a4fc43dc826d043a103c36553f1803e14bc2eb86c6a7df0d5c5ef53eda7da102c89b53ed8e2e1efc3de92b3226e149c207817d00fa4fae11c82fd050a08729f4d3e516f94f9e5ce8b06a7c74f8c57053e596f22dcc6878b6aa7c72b7c56e8d0f15b54f86229807c8ae715cc2ed852ea7bf0b7c7f053dd8b923f82871c17d035a105a7bcd0e310e212347bc53db97e60e7a60dcc1b13694c069159300a7b30c9425353d783a2033409353d580f201ec23553d38f1e09f2822c48320894f4612483d307214f3e41587490f2a1e029e6c25d10821e0a9e5c70b0e0e4e7e00b939ea7931ff43b053c7a26e37cc36753c5914a22844088c59034e06b489b86cf1be6195a9e1c51b0b124f062ea84fea77f01f490b9380a77b08f460753bb8d0231529dcc24507213c6e0b28f1aa76f0f347a2501981f240629dac4670b114ece3f68d4ca7632afc3d78b5ca75f10a464853ad84522ef29d5c7250c9d4ea61a5829aa74f10cc25853a58e7e1c1c31053a38c421cfa9d0cc4511554e7e00a801913d94e762808d0ea737250c48653998b6a4c829cbc1ab03f54e5600c8015002e28729c9c2a305420bc41a8539180fa14b4327538f8c421cda6e0c3d11b814e36178834ea7171a443295389871a0e2c52690cf242d4e1e12592270ef14e162a78678a6271c14989538386320d3a421c845108542ae8c290aaa70303d41c5537f8daa1b0290bc45708aa01f2905cdfd242e06b42ef807ca01b1b2c363817d0b5a01f2666c433199a12c45ce8cdd05c2482c0cd900ca6fb1144488537b877a0edc54c5379954e0f3c58550f98e7e43e439a53778f5e21829bac409080a0d941b3842d08562ee29b9c23d0eed4dc64198b42998b08ec1c44985a16a2614662936f907242ea662c48b20e633146fa9220930b42d483988b518f61bcc6fa8b97130a48829b6c0530b0d40a62389028a6d70b0c00b53698e923c429b3cc5911514d9620b81d303114d8e0fd8736a6c3111c222807ca6bf114c9aec45100f94d6e45288a108a6316261bc7b9186d4d662ca8bc6a6af0e246bd838ea6ab47fc1c753538a861bb458c526185ce49828a3c2e3228d095e1d9836104ae34429a8c2bb08214d3e1d4838d1df14d360768e9ea46f1e3c3ce8ac080d701ac91b4bcf80d62f3a90fc06b243d489e0359226a45b01ac916520f80d6483a914c06b245146f603591bc801f01ac007511f80d6447a7d4c06b1f5131660358c58a13701ac84d512f80d644ba453c06b114d43d603590f4894b01ac2524df780d637da7bec06b1ef93c360358f0c9ddf01ac777401780d6005a00ac06b0029006603580189c5701ac7154ccb80d6332a622c06b188930060358c0080a701ac029405580d6015203ec06b00f92f460358bd0975301ac5d44bd380d62f4a9a5c2e7234d4d26315862d17e54d1e3c78231182e0b9c1bc53458e821e3c3af5343835644aa92cc74324b14d0617b8250a67f0f0486a533d85f20e3a7edc06b00323f6a6fdc06b0e2e1c646fd533b80d6092488487770bbe489a99ccb7b08fa2c3299bd11510da0e8a814c3b7205148ae035922aa66b03d4999c3d50715246e48d893881af26244c5898d1bea2f1413180d711e94cc62389028a65f01ac5d487e0a65b01ac03e932b8b521b1a7efc06b00323f7a090c0c9024124260ed8908a65311f42438b111d0e2bea993c6530cae1a34298532580d6005400c8df0a647087c3b053218fca1f7c19182c8a63f01ac00b80150032268298ec47126370edc6d2531986420b2298bc06b241e228298ac06b11ba3c3288ac25f222916c600f85b105954c4e03585ad00fa4c460bb86ca82c72f1447880d702c6031a987c23d1dbd4c3639c873b0d06188295fc1d1257d4c2e0d481faa6131fb456e530783b64c126f5c7a71bd54c160e986caa607068c39d530182fa105a97fc2bf0fc14b4e0ed92d2a5fb108c3bd52fb80a20a6a97cc837221d4bde1af8c12a5eb097c1328232a5e71d243e752f1837e1022977c1170cd14bb621a833b095d4bae676890d1bea250c512917ca5d307e439e52e78612244c676502988460d7c63090fd20e63bd420184010ba206543f68ced0046083481446a380a21a8a3aac6c10d7606fc3aa52e584aa09f2971c49b09323fca970c3e517954b7e243835f074d48560e880cd24294b763108734a5b7213c57292d9a1ca2b7a061c0c302dd4b5e41e8c8ea5ab01ac2da85ad02fa061403e8bcf01294b4e3808ff2a5a3150c64752cf8a864b363c88c8ea5970d7c56652c987563492963caf715e64a8c55952c595e608bc55952c389fa155a960caf70ffa2bca95fc0cd030d4af63c8878d1641432e035801521954aee3a08de4a3ef47dc56f52b9965a1b545a552b78d8e4ad62fc85d50c454ace23386c6a56301ac00b8019002a2812957c557255b162c2c685db0a694aae10f91d2a553014415252a780a20a8a952c3271f1301ac7c44e898f263a22785c86b1e154a8e3fe8d768f8f09c43e34cdb8792336a358c8ad0d61174e1da85d2a3a71e348e951318fee44c2429c06b034a01f2428c851013a214a714c0a91c51481643692048f8f) (ReplayFast.packedGroup 6 0x530657686b115a952fe3f68b40a97b2c9c6af8b48804b00944e554bb96ea1fb45bd54239196508aa5cd42915da2ba46d18a96a96f2cc45948b1524fa2ccaa5ad42915da353c54b54b38806382421194b196062bfc93e8b0ca95f026c6f994529ac70d646b1547996722bf45ba8b4915ca0d6479d4c5198a2275aa2bcc251615508e36586c703a637cc04e84a0897f12fc26093c7030a507c363840b115211bc280945728f1448612f9120a83f37cc27d8096897f507c983942311524f1c4509487097e194c2bb906b0d8e231425152c5a58a2b32a56cae3168e29e455654a187622b92a11d4a1283e11bc2809479284552ae83586c6a953521c9e354a796123cc45b654a588365202a50c8cb2941528e1ec838aa943507ca11d3c703a6521c36385d709f65124298541fa83e119ca1186cf081622a2a4ecd5f1689525e00a8020a8471304a4b949d08ce11bc280878b2845527e4da8d0f0041527623394530a021e2c5d28019002a4ac44e489b50fe63b1aa4dc25f1781525ea0f846708de127436786c7081622a4a4b5499970a0eac58754978a0251e63749478a92b0edc580549395ea2bcc57c8d0f15ed3a363678019002a3a3429a548b86b234daa0fd41f2916523ea4788a0a92312f439f548f897e22a2a45c4670d8e507ca4584a2a91b069c95f548b918a2282a0fc4670d8e1ba423785010f16232ca0f5489843e0a6aa43c0cb150952161af8f3aa907033486f8a8502bd52067578896a8ff43945bb45378a6614dc00e8e8ca8fb15d42ed8536a84b01e403d8468a7ef15ac27c8532898313049838017284a51f4a2c93f6a8fb1db4a34547b961210cc56d53f7a84a1304983801728d212746f986c70dd214049fb54798f16507aa12c4c1260e005c1908c87284a1db410e5477958a2aa4a3ac965168551ce5bb8b2316e249f45a25445a88a51c65be946f964a2dcc5a38c5316f15116a228af7194e2b7aa12d459284951b619e8b08a8ab07dc03e54258132509400d94550aee194c54293c6a8ab13046f9801f28aa14c2a31ceaf28c62daaa35c89715e610a456d53f7843e11bc3c593f6a8af232c363542589825094a2b876d28ca51a400b818303b61b246f982c724e151a6192946785820872a32c49d093e005aa2bd425098211bc2808467245e1b1c0ed8017190e1274a2b546396e61fac5bc546196fe517e5b68b751a1e2deaa2bc2c10dd21e2c10e821f27ef22d45b693f716e9509626094570eda50946f99459002e076ca2c9305002d516e57c8aeb19b62a5aa2cc32906421f82a12d42528b6076ca2c545d8f8e2b82a2dc6c902ee516600b8c8706420872a2bc01f0a6a119ca2ac07928494a865658b8116da2dd45898b7b067a20ac9505425a84a514e0ed81d30d91509600d9424a8a3514482f8afaa8a3417ca27cafd15e6439457b4a85834a061a260c09b0982027454284a8a8331e2c82f8ae915fa2bb4a0c8af4a89b50b456f544b847608725c7cb49171e2c9aa13cb8111f62dca542ca850982027404d801b0e2e2e9c36391370b4a061c03b81a5034e068c1669427289315dc329544786b2329aa13c01f0a621db443994270f855116a168ca715d22bb493e8af4a85b2b5456e927d15a1309e5908c271685509e10e88bf05120a1427284a0950b130404e809b003e509c3b6942d0b4a16cc300852f0f722a12a21c7ed10c551060ad815d0352040a542c26d150950fe3138b3ca87b2ccc3138b42a8771d245984a85803608741668077150950e65be8b7916e62b24a1bc82b286b1d2491c543384be2afaa18cb3315be318c554542f8c4e2d02a16c4c1013602745d284a8a8573114454542995da189c57554278982026c233801b003e14d403c9425830e1b3aa11c6c728431ba4a0fc8b5282d506e5b28b3f163a50662a18d18a82f3b345c054079f2e22caa01d09511661d8c7cb53eb907a2dc2260c09d27d644dc20784c10eda4fb63db93f089834faca019137081622a40be840f27da006c2378501280e1ba43888601245e50642bb857b0f76149c329807d098208fca0b941aa8331e2ca0c9412a83b0f6c6625413964a504c5bc5419a8024b5e5bd8b6f16ce2d0ca0492d6a80f4faca019137081622a40be840f27da027404d801f00361b1c2d2853100fa21d42bb857b0f76194c260823f01fa21f42539177280d505ea0c9416a8372dac5648d7515c5506663b84c6a82f2dec5b7883d116d501e5ae8b61098e43945ac44c795962db49518ae48983027404d82fd06a613042638e87249a03f2a01d3eb013a007ca0187b50eda1edc29785d7280d50563c38b1f0a862d0279acf351691504e5a3927d16e550465a194090cc9503e5bd940d91f62dbaa05c111154550262a18b20a80f1b3c20793f0a8074fb400f853508ce14cc2ed856b280e500a84bcb7916e6425c5b550958e824252a03c7010dd211bca02c8b516c54fc6136821ca7d74fb404d93eb0eda4fc489b852b0a5a103c205817d043a01f49ec82fd069a1f0a9f8d3ed27e21c4443c53f1a7e24faaa01d22f10a2182a9f8c76d27e14ffe10e87b904d94fae89b840f08164ffc2d2817d27d601f26d3cb6f158a2d9c5bb8da715bd4ffe89b840b11524fb4280922f0d8e4ffc9f453eba7d61efaa00cc771d994ffe374846f0f1622d476653fd96e62a445b553fb9152228422488e8a7f3)))) (q (q (ReplayFast.packedGroup 6 0x565644b92c127a629ec5b39593a0522c22ac4c6cd0e6e07240c35583a8c6560aa35d46327ca1d7ca355585a8c61404ac25401a8025624a9f5591890e2bd2ac7c24507115636472873b039207eaabed0e516190a461c58291071d5006abe85010f16119c36394012b171bfc43c54018dd24fa4a008b5cab0f4394599557dab0e55f4ac4c5770f79561ea3185010f16561623386c7212a1c0cac1c75f16b154feaab953eab03180c6f9557f8e0a1c0400b557daa7e4f1c3298719290d55ee23e8ae6aaf32bf45c08ae52aef10a42035575a6d61f82ab9c1d9019d55760bb81812aba01f2ab8c71510f155be82f88b115f955b613e8b68aad701f416480f1012955a636381d50d9d559e29a846700f201ec36395658d9e3b3cab1c01b264155862388b0eaabf1b2ca768853019655767c78092aab7521c1c75559968e337c59252cb86ae4b2aaabd3c70ca607560ea9486aaab20f4aa450c7890e2bea528c15f14a2431c0ad55538aee15d439a555186be121c7118ba11e4e42948008c7b085a2f0c01c8bc6aa9f09ac167832aaa9b2bcc23b8b08aa972bec23b8b10aa932bd423b8b0aaa8f08bc5715545802a061aaa1ce4109c15506a9f92b2a9d72bec5be8ac916220eec23894eaaa7f1b1ca76809b1be554f62388b08aa772c845a1943d1b462aa2a9cc8b32a6f20cc41e8b6eaa6b0f5c1c555338e02182a461c8c30c1554c6190831b05f950c6a188b42aa5f343c598552d893a1c5c00c552b87622b6a6cecb6d16f636745c05529912a4f92a93d0df0cf1549638b884d1c95548ea2c82bf0fc21f942d98856aa43526c5bb551f90563532a8ed05f12cb2acc5668aed12ca2a5aa8dd4c116910a660ab829902b154661dd8bdeaa2f2374665551595962b9481c8aaeaa27417c57e5511966e189c5a354e1812a5382a87cd972a1b2b7c6748adcaa172cdc6a48b468997026c265550999d22bd2a83caed02222a5aa82d21727a1540e8318b1aaa0321dc2a954ffa42e0e22a7ec21d012953ee5758b390d622b4aa7cc8d319954ba646c92e8a9ef2d145708a79155553d682f8af0a9e710a42118acea9e31d046ce54eb95f63fdc56454e395e631845845307a42e0e2a65fcafb162228c456444cb813a12a2260cd49165d128ea31889484b711bc26084a30996096ca2c8cbf0a4a4c1c98c94e329ce025ca7754e3a63251645f3900d012e0afc938531991964c6276dc5d70fc932fe251825b28b2132c260846f1db6538c0ed94e729d6147c65f54eba9c6076c25194591db6130423794d30fbe182400c94eea9c73b6c25184cb098211bc2d08be7237627b276dc8cb0996127c24b84a304b651643b684c108de14042d08be70d8e286404b8a150b5a534c43b903b0f7228747ed89af0c4e0edc5ef864706ae03447f98b95a4560e3a12dd4e31db64c1c265825b29d6539c25184c108de2e5428e8cbe972b41ac5ca54e3a60e096ca7594e2a9d3131c5bd425b8996128c26085a117ce403415f94e90fc2096c4f654e98946132c98cd00d057e23243f04edb8996128c2338b958fca103c36744cb972a132c29284c1260e128ca2c93191db611bca7494ef802a32faa74d307094613044659319a8b21b2ca77818700ee4c643f088c90951132e25194590982132c76d81db002a0064374846f29c253a2265c4a3172a5164260846f0b42530c2bb85750f7214a43da930529de26bc507802109964044a15841b276e2852a77ce650029132e2378a05012e26844d78a0f21e61cdc39a81df0996285421183cd0961530ea6994c30a5d3a362d080970d8e1b2ca6981870aee15d40d1873721e52e56a7584c109463a3498394ed29de005489b8609290e51245ca54ef8dd213042518e8d260e53bc23794f10a3a53a2a78d06b0d9e061c03b9320a9df13042518e8d260e232ca764b95972a1f7aa76c6c70d9641aca439448a9d75164251549191c25242a72cafd1b522b92a3fcb6916fe51fc5be5453877a2a92746c46728a650147468edb0d8d3a362338e8ca98701ec990540586521f7a65fccbf13d912fe4e48021293626ba251c4c1097e1db425194c3295e11bca7284b90dd2539ca7480190e025012a74c8b513d9530e04e8321063637cc85986cf012a102c0be85232985539e00a860121655396a57849d0972538e38b94e18e06523e00c90f289732f9ca0f86c68947128ca4784b8a83321d43479418a99f2be45b894cf16f9537e5ba8b2716f6314c5a454bfa87a189ca5f54dd96e6377c56454db9662324459954d9a9b246b456a54d986ae1ac4a6bcaf52852382a8d6cacd15ba521456944b9897252bc254809d1be6128c25f876d08de1b1c36786e9290e46b445a944595fa51145c04145828a0a6a919d2331565517657c8b7f28ba2b1aa6acfc115c946be26291aea9a7175c27d852ea9a32e0461f8b78a99f2ddc9d78ae0a99b20cc57b54cb95f62e0456487c715c553264598afd288b2dd45bd93af15c912e625194af097e1db4260846f0a021e2c24c82d1299214ac29693c702c2521c43b88731196508c13786c7283e05ec03e87c3069a0bf425c829b288a011c1ab8c2715c22b4456e8c5315a953263c588cb117e1b1c6f985d709f617e429785770f721cd4a6351f1a3e22aeaa63cb5d16b6526c55f5423a42e0e3a251d4230945531657c8ae106b2100aa61c2fd00f9) (ReplayFast.packedGroup 6 0x22ec10e93f104aa0a2414287b909c60bf4297862108ca1cec1c680f91d5636545b04eab96460a645a24d95a6f6575a14cc5430f0d051e38c809b2501051652c876d04b60a64296852b028a1c0c36594872266051c5d3862105a256b40c388d926050b4600a817b2b2e01f20a3c7030d8e521c0b0958111b20b44a38814729e651342198ae685a30e3c20d9471028f225c0a387ed15ea0d7c776414795ee0d7ca7894b2828b296414c852b0a5a1db412d82d1174e21dc6ca87c3028e538400a884f2b2e56f41a587e100fa194c755817b0289538612d8a590eda0a6429582d110ee36543e18147174e049ca7086cb118e55d450854e1a90e061c32981a7034653843534147974e23acad68015109e565cade87e1119a3edc32980af0d8a05163538147028a033aad6d5ad1f9f3f6c00b931f25624a7c0108969130240a278cd073112e226420384010ba2121447e8fce984f310c4e942d194b20a64295852d0c721db412d85010f164f1ca43865310ee1f0c3538129248e4b2ca6790bf289a504c1d88e952ba20f7c16886c7117a245c03e818705a60d3405984dd0836225c44c837b0ba23c6248bc1a7122d0b463c594130a0242fc3e1876d04b637cc04e95d300fa061c169834d003602cc13782d105360bf4023841b184e225c44c837b10063c660cf8f18aba71db40d381a32ba60a1426d55d188ca0e3ca678b872bae504aa70c3df02aa0a5c26d534f87d20552778c403080e11c42418485055a276c5118b989d1b2bb4581847123e10a6614c870314b21db428088770d8e1b2c2eb94d3290e15dc2bd85750f72554c39b88d9034607ec03e8187257e04a40ad82d301660ea4746943907d20da41c7841b112e574444c86dd0dbe52fc323802701c6249c47e80a714c63bc452f4d9397822d6a14cca590eda096c43b8299174e53842bb857b0f7214a46ca8e8d0dd222f446386c52aea1f8465380152b2e0c5c03e934f2bba4b2c8ed80cf1dae07cc92683a91b25476e0d691da9b271ba408395d51b262ae2aeec0ef28453a365d394e10a521b2c74688bb2aea1f84aee807d2b2e5512aeec07702f6576e04a82c8a69f53aca5a934f2bb32e1caebcb5d15e229dc4f79331160d4d3e0d680cf269e041cae895d59aa22cf2ae8ca6b13c62ccc580933115d53a365d3825b119a213c00a80171d1936566ca86c6a9c3534ca6195bb002d329e38b94e08533096c52c82990f161db4ae88ca6aba737cc04e807702f60b3410e941e994f534c29787c30d8e1b3cab480790e2e22f4ab8954527aa0d2c26e84e107be390214cc8eb2b0221dc3b695d3053215dc2bd87b92872329c5ad55819be6560438b88cc994f1b1c36795690dd205849eb838f07d2056c6534299a9a614bc35094130f861b1c367956900f22d6c374913502c24afc1c78299194d574e3c594250a5e57463dc94c6a96b2be4a1fcac714622c3a653d2cb296a2b647058ca7287e572aae3d45b1599559e3b1875f1002557e9cd8232a9e311c4586546d8c8e067c321510da8da2b0252cca5929e2026c80d8df30b5a41ac4548c450aee15d4450955f11d21c1488686caaabf2964a78901b08ce41ac2bb86531142026c6f985ad0e3222ecaaf5563822a443aa78ca592b8e559ca78956311522284a76841b0e4a1ba4380865301a255a40d685ad20d601f47d4857b05e60bdc17687bf265e20a4952829b075222c4a725563ab8e14d4233807900f61b3cab18186ab872d14ae18b34ab9f52d476195cd96922ce46ad8aaeaacf571c52c87bd2ace149c45094ed285622f447440c981920102ae5c47116015726aab8725114129361f78a4cab8f2964aa086e90a025704a3095c5aa6e22c2ae1cd5b155554bea978b2eab8322f445055af8e0a5622ab8c3d3071950060c3936b0c121b3252cca5928021c14a5586cb0aee15d48865401a8022964a78878b2ae21ba438087bd0aee56baadfcb2f2b0f561c59b55af98361404add84671836194cad795bdab7616b4aba87e1057255aaaddc7df06461f92ab8c6c729da119aab6cba115e553c638194ab0d8e1b2c2bb857508ce1cdc0e494ec94b355b4a789571280255b4a788a591d82393438f4a59a8021ef4ab694f128fe238c52c55b7906655967618af694b315dcab2852704b614043c586530e22306cadb8a589837005460d55b78dd20ae43f095af905222c46cecb6d0e82367260dd2b1002e306c9cf52db857256e404a4a5980fa03dc07d81ad01e206a40688a5925964b6a52cc01714b14b6e04a9575063a3b7c270821f26f60df457192db15b553c6280878b29e250043de85770ad615d4a92956d0e32559429385010ca656bcadb807cab7309a410e55b78a02565cad455b5ab622b6aad9cadf2b630ec41bd55a9802a56a2ad7c0f12b5256b642795abaaea0252ad4d2b1002e26d4ad3c0212b3b1ff49a255658a6a119c03c807b2ac955b6a00956d0f7a4acc29385772b3956965bc8b81218e30faad1c2390439568657d8ba11701567e04c88572ab9567636385b30ca653b4aaf959b8132215aacccaf71b2e2b7aacbc84f05721f82acad5450302024aa78cb6916fa53c45bb556da8021b2c36387bf0f7a15dc95985270af6096c3c5865329da557c42980cb0392074441487dd012608e445d821d04aa0a24142815d09c60bf420d956d26f60094aca93d316d5)) (q (ReplayFast.packedGroup 6 0x2ce457294df06b2336c36795690d8e2abc95f866d02b104ce0a28e4914b2119445088a91792106c3b685010f161aac46f962f0a5a57247d486c70b2237cc2ff94c3026654dc85f88b311625834aa4562fa9a6586caf994deac5b57dcb17962d156558be3588acf156211dc9db562d95ce11f49db4e4994b2051423288a111522f24a00852d1c9157969358b0e9c9322844548c4511d2271caf2485d854e36f43f0413395fa2dec5938b4915ca5754589854306b20dec06886530aca158c3488aaf026604b425b885d1c652f2620d88910a021aac2bb856b0aea14ac3dc85291f52311447495d128ba53ec72495f7106657dc77d962b15662bb4a148acd15ce3524631946d067a473c88384b7230a079c5e486e4ac571ac4b14cdad159d392677d94fb151e281c57e8b7b15962d247d98ae516263cb43238ded067a11d423980d9044212dc88781df1c921992b01d629107a580ab14caf52bda2b0ab0fd61b16c52e3e5ba8acb04be2e3ab07cae908ee2bfab06c5e31a3223ec41e8749184a00f412a87d7038a0c3c153820d121e08744cf80970df202cc2a189df221d58163488c54aaab066c25b549da93a2cd2aa8c8b12aaa22d2a54cb391f66191a232d55108ca051452c96052c1a583ca54961f288a589ea9b96259166588e2438af0ac3f587c296876d2c261f0aa54d4a92265587eb0f9621aa6e585ab0fd5df16fd583eb06960529a6586c5b196112c1d58766488b5cac371bfc3635619871a13341c75617974255ec459561591ca1bfc36487350d0e5632b09d217189158463748f199d863c6457a560fa9a61b1ab06d6052be657a2aefca8f140e2bf45bd95df1701582e5738b9d159958262ba856b0aee1bfc39b867903ee581e95f86caac0b1ee4b0095370f16580e5d09232ac032dec5bf8b75286e2b2aaffd30b0e7157f655487ed154d57ee01295e2abf354dc75055f795ee1ac456f53df8fda3244674882d10c621840d085c927bd57d657a86b115b903360668040a6134c2456f4fb19f622bf25c7c749171d55462329550abe754dca70cba115ea2ba4a708af6abbb0764aee55ef95fa2e0458994bb21f957ae3f690fcabd3537c5bf55dd83a21b227d9cfb31671576eadb88b0aaa3026c6f9901a9e33351c57b4eed843a024a33acb071b5a2bc2232c14508ca29643b6825b0cea1f0ca00852d138e3c64776955111c6576c43c95dd0d9619b432981a900fa3b841a683df09b95776a43904f1c81576e500829509c1554677695512ba7562c3655551a90e44cc43c4f199dda3c64aa8871f2ba619b400a86532b7603c4ade807d0fba0c7417e55519dda1b2cae9801502f65542ae9d5e72bb53c669b486212b163c62acfc0f727153c664728f190d221cd2776d5d310f119d633a89c78b66271a33ac25b14b21db40a284650f723bb4af588e30a52567caf4871f0cea57bc00a95bb0d8a033caf9807d2bba03a40d483ed140157ce15c95f186920bf2af7d5e713da268450789af2bdb0d7c797c3bb1e5d567e04d80992b3e215c75284e1039e1b2aaf5c1452b164da4af4ca59028a57a443c556faa26417ca66956eabd314a4ae9856b0aee1db43658679019a0104af3d36b1de157869b5821c937f16cc4df55d595ca0f0c5895579ab3e521aaa8c07d05720d1c17e4f1991ca1b2c39d81a32b193b76179846a88cb11940a28a590eda14043c595e10f86500429695e72aa21ba476e86e9242e106c35590bf2baa1f8415382ed00fa0634af495b7140e52849658afd16f62e0457295791e3202dc1bd55e9abd64b2c4588c272bd22bf45bd8b812af202dc78c55d58dd220a4aea55eb91625282af4c8b106f62b92aa8d21708361b1c36585b302c2567c0d394872a8a11ac329834b05da21e43f08681254a015414d83a92596309c85f955115f62e048638402aaa3225c44c85d116c6554457855e7a6d257962a894c310f1578e26c8fe0a9871bfc33d948ca803534c29794c30fbe1f94add80790036500404d8856abc305142bb856b29ea21e4ae8c6ff29194c0e9c583ee88cb50940a28a590eda3bb429795d108ca509443c95d3260603cc1c68653075219b436581a708d20bb43f088292bae5682aefd02916254c0e8f0913726055746232942526d253f4ae855db812a3f3aae8d30310f203cc8994eed828a2394ae88eecabab22c45b1548d8d96523433c55d38136567c38a86caaba30514ac59552a9fb4da4382959f0d9550fe35889b8a6d316cc38086c6a6073bc49b582ed2bb53bc63f092a529fa215a776cb631fb22c1c0a3c47715e1051652c814529f2228445491cd287e051ca598877117a1b1c2eb8df31f52178c96591e10166058420d85010f164da49818b5f1dda42fc7788ae915da314c57b4ef188063bc42388631160556b67058b6ea9c349f457653698aee15ec29587b926d152ce36586cf0e2e37ca9b4c41b23ea4b2c0b081a7290e4f5c0ff9368a87f051445088bd287d51c620081bd02e150fe0a288a911421b2c36381a70bae01f417688bb265d4da60ab945b0806572ca78943f19b62a4c5208a98a6072bc456c936916b54a0655494091a150b8643382e110c146865968b3d15b2318c5514eab880e100c18582b09b2b05dc03e414584b6051438c8a59028e026404d876d0f16468436585d702ee07240c0955d00fa024c41487dd10ee) (q (ReplayFast.packedGroup 6 0x21ccb0281332c663284b26906b0a6252ac80d85db0e024e2400b82c10822110c9d9564d8a4e48ac03e9351271158ce3b6852d110a48b2a4fc133029e527c2bb864d2c661ef2b25c44314f958ce3b6852d1729527ea4f814f0ca603cc07d81331942096cb19564799062c2ab19c5012c661ef4293962324564d4403e56338a5a48ac03e841105762842a4fc14f0266328412d867e99eb2724a4f8a0e8cff19fc32946a18222387233fc67f01e603ec3de8527245601f420882bf05764e2438184b88cff03cc07d852d245601f420882bf0576272425c86e90e0615ce69a89ec829f04cc12d867f19ea15dc299814f11061a82299c66d0d8d053e67a85770a661db4099825b0cfe42cc0a7888d0d3a38320a7c25b026619fc67a85770a6614bc03c876d00f615cc0a75135871e05441c4414fac361a942a990b31b721f0c1ec9247029e44d4b198a0f137a008450e8c53139158cea0a963310a254cc00b961584d2519a89ad22f2b76010c1a8829a99eb04cc12d867f21663284280878b226a14d4299947d27ee01ecb0a87bb19ea591c5084cf5a16632844399415271248bc84a88512a66306c1608411088658741aa953719ea0caab24cf9711615856b0a91350266328412d867f216614043c596232c8f48bcb22d0952b05588e5078095012e024cad456158266096c33f9415226a32849fb947d21661efcb199389245e08ec4289533265150560c187050d914ca6a338269183544d6099825b0cfe42cc3b696150f6e1ed481d8e8700ae01e4b1893290d8e406c43a8885226a4934706532988363a1c8598ca110e6586cb1b86cf081a1e2c9948255043a12fa994c78b2c3a54dca0a88b326723244994561d97022dec5658b1316ea52eca8f5467a8ce005a6dcc44321c236e2b0ac13319421db412d867f21661404b1187c30a5e38bc03c85db2c3a5854b1b95f916c558de91780972c69585647296150e6a43e43748701248e0344a5495c52c6b1f7cadd8856ac3b04cc12d867f21663284b1187c30eda14bc03c93f90836176c43b85532c6a58dc5ad961d16c158dea9295bb245e024c879563584b619fcb19c7030d8d588e3b687b90a5248ac5ca84110826214c15f82bb141e26bc4e49437004119fe2eb846724561db42088413172a061442982bf0576507a099c1332c8619fa6bacaf31aea2aca75fc09d1d7d56267cb956ca9bb55a43295389812a025c0498c1a8cff58d49c4867f28a153665b58b79159202b641980aca80722144b282f707154e2609993890d1e194c33f940320d655a2a01c1330cfe58d4280878b0f76500c9638b6d17022dec565963315c9500e9c4852702661a3c329825b01f601f4a0183d7242e238426e82f10711500e09993890d1e194c07d8c550aea4ece43e90f8a71319fcb1a9451271204cc33f85330f76119cb1a85010f164eccb048d9d2c725362963d07f287e4b1a9d9d389026619fc29987bb08ce58d4b1c878b25424ecca6e5389826619fc29987bb0a6a58d43c593890a02119ca0183d71b3a5624ab4838aab5f121ca035589883658e4a31889729b9500e03d94252c6e087c12782190fca4a84b119402a71304cc33f85330f7615dc29a807908ce51f4b1a825b2b121eec1eb88e12aa655a4367938900363b3aac4c4670a6a01ec03c942506aa58dc1278219042e006c3f295af2b122144380832b183519fe33f81332c8721f445055bdaa6e2e82a8ed4bd167141fe83f8afaa87f1ac4a0ccf6b15bd3b06a89951b20be2ba45598af70a86097c5c7c8330f0d19d6a9b867492cb22141c6467f971e14b409987b50f6e58d476089650cfe5064b1f86528cff547434b867f287d547632988752a3955e65fe8ab0aa3b271cabc86cb00ae56f438f81cf03b254741f1815cab7b271cabc86cb0dd2034431088e129fa1cfc0fb81f901fa0054ade88292a3622c45658b2715ca2abc02483ad2c83044409b49659d822e3c29681330f6a1edc3b696350f1625949d994dd17014ece7da93b328031ac4a00563faad24f1c6f9963d8136521aa0cc7b528314ece5598afd15ee2b9c57a88332765259643a89650d2e50fe347951ca8032ac45188ace92cb271c32995790d96188402b887d110a50048fa871f039e07640ae89650d623ed2a00c9c729fa1cfc0d481fb01da579c4f6943f13413b065c7852d02661db476083d729fd3b065c781332c6a3b04b1c9400ac772c2c5188ac2a803406ca005639ab76271c6c64ec1826658d43b687b5171e14b47608df3013650027dacafd1f6a2b2aa00d3c7290e220c3294ec18b661884441887510fa22143298c55071203ecabc846921f21b2c1768ec10fc12e3e09987b50eda58d481d94010f6a534c3db876d0f1658e45c787b529a61db41eb9569071958e63da87b70f165094b1b8b8f90ea53645c75637aad20e3ab1ac87302654b1e9638accac671ff47c05477a8ee2b7ab18c38f07120f7407f562f97422be2ae4cafb17022de49358b109c933dac5724bc996362cf46c28b5a94b3504c232c899112a38243f68af718c22c320a2c0931f9d04ce0a28e4914b2119445088a9179204cc57c8b7116fe20f4ae4852d188a58366d68b0eab932dfc5b894d316ee1b1ca61c6e91a8d04ce0a28e4914b2119445088a90266530c2968c4511d1530e5e494d30a5e01e4474845909a2135cafc841b15fa) (ReplayFast.packedGroup 6 0x5946367964f91c23b3cae181a3111a1cfa7a7c6e92c8a3d3aa9fc525110654fab22c7010e0a0062a58d4b116151db69f488730eda04cc27d814f2c89591e43a871eac8b1ba47a755f196662d0c6ad8aa8abcf110c1eb93ec8edb04cc27d901b0e0200640a7825b27d221cc37f86cf02fa1ba43b695e72be21eecb0ed5c52a3957c627d901b0e02006443986cf02fa14043c595f12843505ca10940729b2439499c55f1803e148c428826b00fa0adc19582f30821579e280878b0a4a593a9f6c411062e13723b6c6e90eda1404b28476d8eda148c9b093ed00f9570e48b8ece8a6f14dc36753e9826613ec9f486c6ab0b488c16f9264aab74784aad53e9826613ec00e958527d21b3c80d91e1115133de67b8a9caa7b54f4579558b8696136c144832aab0b4fa409984fb2b161b3c0be95850a361ef29aec8a90a424d72ac5c13309f61b3c0be965f27d15616291965ea8634d8420853e9826613ec0a7878b27d21c4c38194312b0a14743de549f82222fb2a18c51f293d509e22293eca83722d4b238d4726714fb615b95f0a7d304cc27d814f0dd221e4b0d8f4ea6a311f4587527184d60caa868c3b707762ad2763c3170821329e15b841087d322c441e9646829f406c4e395bb003104ce1f48133029e3b1c65386c70d9612e4b268df3081a0bdc04e93ed29561eec9f84ca787d2590c6534ef1a8362db2653c3e910e604cc1f48ec7029e3dfc367825b194e103480d86e90a021e2cb2786e908361e2c3b687b70f6a21f410e93f110ea221412a809d06321c7ca0794271de24d84271852d03f252dc6488b411ab62a9a778d40f18ee5872653c873194d3b1e0a783e90266096c4548ec709724d44b264ec790e63dfc80d86e9194e104416090d1002d329e7bf90b30a021e2c4e48a0500421fb476390b313da1e2c3db8ddf135d053e1f48133194e053c5f386c70d9640340c1840d05ee21cc2d995e70b660254938414f87d2590c653813327d250c412d8133029e175c362846720d64d842bb8ef0aa5f06b488b543184b604cc1f4814f0f6a4fa4a6985d70d8a4d844418ef1a22e06b43294ca78266096c65389112019329e1f4887304b604cca18963887d30fa4099825b1de2329cac5850127d2175c9af952f2ae64664b11558b994e096c09983e91de254bc28089c72b1642ccb1a87df118222acb11558b84b604cca188ef0aa5f48bc3628eba994f3bc41f4813304b61db44e38ca727d2175c9f486c51d7654bcab9d3e90d8a3aec3748419057e0b1403e81ad2b1655cca73558b804231dc4f6552f8e0646645084ca7994e52ceb1a94318d8a104a9f4c6cf081a1f92653c71923324fa465351998e3206145ea94e69de30fa4099825b0a021b1c365900d2cba16cc15f919908220afc0c18be705ee3bc40c18bcd2b523f6a9f4ceef1dbe005a8ccc14f07d204cc80682bf04b61e2c3b691990f72104413886c70b661b2c0c1900d057e1f84952882905a62f9c20d92db2b463bc47ed8ff3006a26f443b8a1d0a86475c71e8781022a23b28ccc3e902661b1c2d986cb0306403415f87e1254a1db45f396590f863bc445d9553142133d6134832a87d31e2c12d813307d233d48cc94311efe406c9f4958b27f54fa628093e92902106c20882c1002e1c04b2254318a02593415d841108361144b31947ea33304cca59817d030633d400d83e9029e096c280878b0f7e1ef42bb857b10ee598437487170e06005c16084110836599c228919900fa07fc293810327ae4f8c0ab95c3286254bc6528aa71a1e2a92b33d4b30306598438b801704d205f4ac2852700fa08e4b2c56618a02593415d841108361144b309663a9024f9267ac13307d212e47bf90b319e943463808f4f9e9e2d8a2b9c35719b50fa60998573029e096c1f490d127f622a4228958b2c9943463b696630f724344b2686e91efe406cb3394670e221c047a795e8accf09a443c87111f11593636386cb0bae05f403e50d18f160aecb2c841104aa106c22296612c9a503c63b90d0ac9b2e14b26953711663194b32c47d161559365478a07149e2b945ba8b812c9a3192b31c76d0f161f0c29496630dd23dfc367817d00fa0aec20884452b8a5872b31c7c30f161b2c0be807d057659642088255088a2394b0e95532a6e31945ad43e9826615cc3b6814f04b61404a598877030605f4b3186c70e2e1c0ca3380171d0609a43e185770af614ac2948e8b00fa11140ff83e902be4682b31d4b302fa21dc101876d0ea614043c585d71be601f404e85e305a60aecb2c93f10822095413887b9083611442229661170a51345f6835723ae00e41cf8235038224fc85f8df508f20c4c6328b0aacc32dc45bb8c9116f915ce09984b90dd23dfc85989c90ae61c0c508565facb601f2b2ec1332cb6403267ac50119e9596e22888a8acb30aec10e5657964e59565a48da3155d594e1ab8e0aaa8f551c564564dac9a2decb198b12ac9b20b44578ccd161958ce2198c90a93f2d7c5ad8b3d16ba314c58d53b380fa11149a84ebb858e1062718d22b1c622e520a7d49f1106053c32980f3276604cca4f96331942096cb2694ab10e621d475d949f0a0204cc0a78ca12c66096c329964d29561ba48358873245e5942a03cb0908fa501ab28c78b2c9f5714a0b564d81e603ecb1988732c994ece0a7949f0d1e194c07980fb04b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x486c4588a5f143e532435596030fd231c448f560387621f0c25f932b2d5635743bc821f047a0a4c14791d706fa35b44d0841b01a22a5c08e84dd09b6056c39888e2a99312fcb01878b0f725322055d17101563072a64c6ab2b7a5322b59c3b115a15ac61d88ad2a99354dc50f8a5f15f62ba457b8af518a61fb443088b129921844247848d123d580e3c59602ad5f0ee41d156a181f6195a30bc8ff131e185a42ec85d080158060e19600ad3b10a41ac8400ad172464b41c74d2259587e2e895faac0306e409c46178aca159c2e38616abf3214c365541b87762aca995c769026512fe4d784bf102644bca0d932aabd30cf48a5541b82fa48aca0d532b935e12fc897881510264caaac6c47d16214cae0be932b26c2506e36787db082d4cae3f4968325e736e48e8c6e9201936e645a88b110664ce2299d58d0d9112fe8e889af0ed61da43c592f30f724cac25f882500f2176485985331b7112fe22182ef2cf6496c24a849304da596425f8b9b00314caea0d88250bb24cacb00541b88960bbc208846f2a725802979d1d1135e1dac3b487c31c5e4bcc41285d928364cae99586c6a837587caf4532b8dd2506a299c64f0a6621e2979c07b00ee4e1c22582ef172a0f6492d841101fe11bc43c968b2a724cac5c051d1935e474497987b92c025a74afc967b888a2eaa8e8d67b23a142b65bb90ad16fd59ee374967b2b8a2e02b3dc3f12d4259ea8e8c9af23a25aa641296a78bb21b1a8e8d2f3088a26bc177925b05ea01dc3e1876923a2195c32780fd07be1a440a688e309c947463e192f3135e1fa43c5828d23a2280c5458b8116e62b8c5bc953706ae21844588c3f1c1617a40e29349178147464d782ef25e60fc4b3d84452a6e4742afcc8250bb257e2979c9af0fd20fc497986e928362e04b3dd6a715c94bce9798b7716fa2dc4b378c90a5e74bcca10d42117014bce3638591170a4caca9b967b25e65992ac6c8e50e6a1a6cac6568397022c4c5ce8ae4a6a34d445bf4fdb893e127400a8fdaaceb05f423654e7a9ce2f9a7edc46f093a127c7ed4ba5ad062e927edcfdb1fbe59d47f95573802e0b2aa4ec6271b454a2e5928543168d26be09989af25161de4b55949d2022114c03e85ad216658daa4ec2f720214a2ea4e8b7f135e04cc3bc821f19424a2c572549d935e04cc3bc96a92ae61ee411e8247164622849fd88a908a601f4b578a0f17ce4eac37486ff29395aa64d781330ef2328410f95372ae608f412388a127f622a420d845300fa5abcb548e5317cd5abeb4d85a90e52433aab9c9af02661de4650953710a21f0c51a95730482085c45093fb1152237c229835500fa187c2f085a51ba626faab9c7791942093417b88a8a9df36145a254b3984a2d6a4dfc4190656060c00b49af935e5abc4df96350b6a52cc237945903b6005ca7754b3937e58d42da85ad2ae652cab57c133135e1de45f396af04824032b57c1332d56025c04a88572d5b1f8415f900cad5716d427f87df0c0e58d2973d22f058e08742d987e1064e215a4d7c9af17020fc4b538ae502661e2c3bc824915962dd45bd882b0e9252ec5038a8f19d2324476987d1206a1e0c0d085c325cd5a9e5ba8b7b10561d24a5d8a07151e1e2c6748c9123963b4c3e881a10b863a8c4a7830917814cae5ba8749297649bc76949afad424cac09987790486092cb53824904862f9c12595370d961b1c0be807d0b5226bca1a89c8ad47153427f532baa6e5a846e9932aad2b49bc3e7532bad2a04cc99596a30ef208f4b53cbe7141e5a6e36586c702fa16a403e532bad2a5a8cb4d821f047a5a9c20c8411030a05f420d807d26565aa68eb89b8ad4f2f9c365817d00fa0b2c9958094ad4b2dcc6c38b78ad475a5409982470ef15a56b4a96a18dd25712b4fc2a708215a56b4e81332d2a060c3bc8a3508315a76a9b8dd2ad2b5a6cb4e8a35082210640d3967900fa106c1268217146a1f0c4289695002e0cac26a84d32d265a7a8f4c65723d2193ab4fd43916ba32445ad569582665a52b4eca352a6e0bdc8e84b9b9736025ab4dc1330ef15a662228e832cb15a5e39a84d70e6d5a5630c85a50bc15a4e39d857d0e714efe1ea93bead2300547ed568f8c4e3682b46c6ff16c55a2e336864ead13193c32b80f90d4d5a1e1258b94868737d44a88342ad0b377c4e4421584420d6c12c8214ad0716bc04b56818b5e0062b3fc413082e0c84165567d86ae35b2b3dd45711663f046128a7f147e27dc6668b72acf30bdc23656779372283c4d7967587764fbab39c01903061b42b38c24527f159be587843315c159b626f82f309c55796af28af8acd7121c7d8566995ea2bf46818ae6a69f015c9a756679f5244d294ccabb25322d02b31d22b27f159867d99656acbf48acb18565d96f232ac588565184be2ae2b27c4e109ba07e41f6564785e60caab21c02119d22722a9fc2692b4550865888d0316e54fa602280410cf149c6565949b16e93d3e9b084149117138444584da8edb2ba455b8a3115fd096ea858b5d19d22d6a099c13309f64fa4b21825b0d8d14de57d8b471a722cda12dd3e910e61db409984fb029e4fa412d8f4f013a0264b23953f1e9e13ec00e850124e251f429b87bb0f161b3cb2794208a6f026429b52719e9e13ec00f801d0a3e148c04e86210f6e594442886cf1d9e01dc167835524e1) (ReplayFast.packedGroup 6 0x68c36556ab8d961b1c2d696aaae3743c46765399803e4e62b8cc23b27f15c5e86388b2ae2b2bc46cb8ad8ae2708e415e82fcae23012c2b4570f87be07e4272570d8b5a48bab85d3010b5a1f92980d30100f95c267d488a4ae0f43f45875705830a2f9c62f84190e2a0b1400a570383e25a4ab80cccd2dff11fc4f056fd908e151c3c056fb89261254b4856f98b6a5a8aa24d6a101f65122829d05307015bdeb50807cadeb4d84b7256f39d862bc21cbc39710e15bc605280a709695bbe36585a1175a195caae8a84addb00547ef56eb8bce1e029f0d6e526fa4f82601d361180541d636f9074add3485c26f56e7a4565b96209841102fa5b5ab71ce6313c15b867d488a897bb2a34731923f17ba5b4c7518bc518f6255c5cb8341037212d25eec80917b95b7e21b8898adbb0974424827caa172cdc289950b2db717443af56d980fa07dcb4956d7857e01f252ac43714aa2262731c8071cc64d12b6ac03d00761e12b69c7412d822a3461c88af038a09f43c0803b0be65b46b63891e9b0321246c04db38b5a178219bc3371b6513065978a3b14f627ccb6386dd09825b3e2e78894a24b10ec89256cd8d1a193a6b7c78b0a0235bc099467f8d1a193c28e867ea1df0bac87756cb9aa20e6469b49e1a47e2782b64c539020e19e2b63c6f7172e2f14b62c6df22fe2262b61c5490f095b0628988070ebd5afe2f79196ad7749647658de91a3a34645468c2505c617340d090e6ad1b177c099562d8392068c0fd560d9a3217cc47d91311a5630940e2830f21ce2e5c07091a31f7257ce1ab8870aba7193c32b8695202d537e0e2891ea70f2ff45605089a4de30124d7c54d008925c68b8944c897f01ec9c34293879a0f3c54940d7852612fc06b8ccb11be2d8a06bc29316fe12fc9958b1301ae20444d7877915fa087c5f58cf315c9035e1498b7b16fe12fc9958b7510561d2406b87b912e209243bc87e918b2118445294df11d25114b0d4bad81e6195a4b8c29301ae1ee45938b750e922dec5898b7f149e281c547878b15ca5754a6f8d87178214f42a0897115fa33cc7888359083a08141bd8023017623c45cb84851bb925c614984bf135e31640be968d0d95035e1498b7b16ea20ac589878b15960cf406b897105262dec4158b1315960cf48448afd0f8615643a48b7f149e2a3c25f878b1152106c7d485bf220e4f346c393b70bce185423a8baca1130a4c5bd878b12e226ba06bc29316262dec565833d16fe0f343e1855916ea1d244158a4f140e2a3c25f878b15ca441c4318d871782172c2f387e90fe226bc4548afd2a26106c7888359211241ec279837b08ea185406b8b3897d757cc8084293897e2fac14995d316ee20cc57c960d2c5346f482f560dac1a2be2ae9d32b097e0a4c408877917d658a411e8247264216b480888a1285623a42d6807d034e574ab14d32b097e0a4c408877917d658a4b168459202158b64088a350fca16b4a155629902222a420d95f32c5958468878780abe70bdc40882431f5216b499054c99b5a2c02a46d62915990a4ea9b8beb052658ba6eec35f1ac64b240dd80bd17e50a4e5f584bf26560a4ca4682491bba206c35483d3244d52365f594c88d5354dcb344293aa6e2fac25f932b0f1653243dc82930fd2316440d9669188a332c46f95372cd254dc78c95390dd211bc95f86a90cae069436546a9aa6e57cc36586c7034601bc431832d09b60f7c3549526a57f2e8457b4293897e2faca649537114222a4b3484d711be1174268961111521b2c3dc932b257e0a4c3278657202e1a04af942938f724cac74595f30d8e01bca4686a902aa0a4c3bc5669974259a2aefc7050d9551162c887ce97d712fc4d78c5902fa20445f54cef97fa2b0a5f5d53719de22c225fcbeb170212fc57e8b7f2656577cb5d944518522dfc57294a101555116aef8b8116f62dd4a5d882b0e92511412483d30f9e1644648841b2ad20e42b5dc4bf17d62bf41af8b7f17022dec5278a07151e1f0c56583bb17be121424190732d7620d46fa922116c641ec59c96bd8dbe1b7467656bb84be0eec57e835f0f160e8c5ef8483090a281c5478e770f0e14e4b5d956316915aee0838b632bf31bfc341867897d72fac5bb8833097e58ba614c3d318512e4634a8b909853092487a877897d712fc3c58beb0ab21ee4afc8c28ad731dac4099226ad6f03d41c855f9974256dc457835f1066546456255058e961e02614caf71566506c419923910da30a2a64d5372b7a41fa9efc3bb158a1fb4561507f956650d457a4beb97d612fc995878b0d561f0c12493df0ef21fa4a64907f04923e143bc88130fd243f45d095b71f361ba4afc9504a993287c52f8ae915ee20cc43088b31162486c308848f073a247a9efc6ab2b7a2bd457d8af70fda2ba452f89d72a6e33a4648902527be218c68c95c52a72486c36f8e1f85be439a5f5c4bf0f162fac2ac87b92bee4b2c77c943f1853287c52f8ab3106648e412f921b214a22c43a583a30f0e198c2f98c2897d7532425f8beb2596121c4598fc31c3e10a48b896b58fd221725f5c4bf25961e2c5748af7106622cc1ce8beb15d9580e19f8866873b150c1ce8e3c97d712fc56683b115ee20cc45886e929924cacb018aeb17d61de47c288130d965aae4298656ac07196c25f8af710661e2c56683b1116611f4573846f214a)) (q (ReplayFast.packedGroup 6 0x1ba41428adb0cfe2a94260868d0d96405c32881330fd2225493288968983472c37a8a7b13e62cbc260912519ce488c36e8867178a262c75b467f96d620cc59f878b116611bc1ef869b00a207e40af815d0dd219fcba780f700fa0d3426d86cb26c20744a43467f95b6472c37a86e90982488c39b860d10cd0a1654280d70f7e1ef4a3f8533242a2cfc5b388330f160a14459846f2bc219fcab655e196ce2cfc55286f7165e189c41988b308de29ec4f9956d022239dc90d844308262754887816106c6537e06a80c6850b0f4c3c5960503f21a6c0288b2f02be057431380d1020e191c4ea85010a7222cc2c395e108de187c142921709b548565b3883311621a0c37f865b16d62d9c4198a3b14f627cc138878b0d56485456d94df154a0f248e588b3038a0d5c90d86ad123e58246388b2f0fd21b2c09990170ca1582641988b3038a0f241ab8e77243635b448f823518e225144018ea2a9bf2b6c341865b147629ec35583df03f201440af815d2a56034408f835706f6106c459921b214a11bc48f84db0bc60d2c86552158dfe41845b38833116611bc90a956d07a61bfc221976708262f9cbb48390a42b22cc0e2846f07a61a0c32d8a3b14f61aac0fc805102ba55b408f921b0886104c48f92150bc6432a830d74f20c149960d0886310c222cc16f92230b92499290ac34b03f201440af84db0926521a542ca852062035c3de921529bd56de39b85752d994ea613493a8a9bf561c5428b791516280c3a0853301ae51fc3de87bf1b8a389c29c85f32b6e2b8ca6f9608acbb01a4372c9990dc9537e5458a4b0d56196cafc81072652099ca6f55b78dd22de441995b6ac135d8c37b85452c11578634d95e0ac13004c5f955e187a607e4028815f0b0e03d4306861f10ce01f41969744ab6f0f4c5d08afb2ece315a542c0d70f7a48545425061ac265b34bb39608950b035c3de8a850e8235bc45895c5116a11bc83095870e825b2cbb1506190525be4adb8eef2e0a4e22542d58721ca290c4fd8a830e8214cc06b947f0f7a1efc3c586ab2d76398c5b78d6f151a418442388af150a2b7c87896d103864ca61d88d06a0c31d0445997392da52a168728a4313f62a0c3a08829108e22bc54297632e725b1a542ca4315061aac32d96f9123e06c40e1863f20c22a1462fc3bd15512a1634183d303f20144661815f023a032411d932915ee2a1496f8c5f04aa5782994cc0d0b664ca2830c1c313f62a0c2ac82712cba2aa4b0081352e72013c06e9060acbb1a0c1e981f900a2330c0af80c91e4e0e9411d8af704aa5686163821c8a6714cc06b8b592cba27868728b5c8a67239406b87bd0a6627843749215274f31dc5b352158e825d726dfc68d2c0a194c32780fb0aea43e24f0d5532d9914ce06b947f0f1614cc37486ff13c22d9c5b58b09167e20ccbb749e18e82561cbb196d52dfa30e43a088b1116a3e6c419884915062de4b9c96e28a6714cc06b947f13c227cc53d8a3b16d62c2456d8bdd878611f466649e18a66239406b947f0f7a1e2cac3969303be2f74bb187412dfa5b5461c862710e227845bc8a8b16222b8c4198dc521d60d7445988b10a8a23c423f90dc93c31d04b6a8c3921ca398c546973915062c3456f89e107864e9a5eec78b01ae1ef4472947f0f7e09c435586830e6a15c4afc8b85020e36e45ee8b111b7e2b8a706cbe70d065d9c365976502fa598a299c8e501ae1ef43c5976b0a662d9c5b58b0910665dbc90a8b3e8a67561c3a0976b11ca035ca3f87bd0f7e1e2c35597732ec6189cad08c7318725b54b4994fd1c1a509430f83890a66087c2d694630ec13836a7e95872eea383403e54fd835206ac1c54e0d80ee09140fd92271c1a026c0e4801d0d9253f42dc57758c4e1a6c02881f503de1cd403e861d05a609141c4838d05e6034414d8d3b0c8e09547c485cd1c4e0bfc5418b792d8e3b22bb9d76b11ca035c3de92158d065a4c39a85712bf2485436555a184e20ea47648bdd16f220ccad04bdd8e825b5461c90e515062f745865771952e2a649358aa8aedb2a5c54c8c6115595dae06b976b2eda2c22bb7cb2f0c4e31cc6cf88b1116611fc260576d99562d9abb5c74101ae1e2c3df87bd2ed6106c915844d0c3e14cc2c885ad28c654dca4087cf16e55dae5f3976b28c654e43b0846f043e104c0be93f8aed72f9c2d0938904760b1c9fc90e3071d5da60be80feaecf091411d969b17ce4e22bb2c61f0e695d8e5a190e5168d5d861328bbcaebf10cc4f8575d9ade5b32badc4552b1d5d6634a8c54a38f1d04438836506ce5b0436f8ced12fe5d545de8ecb238d34ce7b48d3317795d5e9918388aeab142c31d887106ce0d945de5753857e105ab7dc17d0d9e1804b7d8412aea30c84209574f8a4e5b32ba6c6cb295641929b6c72703f24db2ba5c1a70d955d269b0849309c13db67b68870ae8f006c07f574587a6091414d4d0586123412b88c9032e215d0e0b08d62ae8310741e184aeae7f2bb41ac8ad4ae7b2bc41ac8ad8ae7718cc4384d73833635cab9cc8090ec20b8c44b57378d4e193ab9ad61b20d643a2b99c0a9014629bc2a18566ae6317d42f58dea9a4f349c4359254ae5f45c457c572d8a223b2ab95c7e922e133e6325864301c233e2b94c1ef290d5c9e225958eae4b5a6c4e45723812e16e2b90c1a52e3f41ac32b571d8e76) (ReplayFast.packedGroup 6 0x144c16e8ca58bce427215ac06b09820a1406b87bd0f1604cc6d99095194a2d74a9b82b516b53296a9b96cd299222a420d8ca522cb237c4504ca5a91a54dc61c90b72daa37147139287079200b486a945b194a142c63b91652a715236a9b948d1665532656f82b515b9523654189fb14862aa45b783c92c1a22c2a2dcb012857340c59852879532340c5534db38266035c3de8db301ae1ef414284c100d604cca1592871b6716b4b048db2a50f4a1cb6688a908364d7cbb8966310665234a64835728b553261ac94c8acc75aec56f562f8b5a58e2a64ccdb2991496e5d08acca13f2b341e48a969f430afc92d4e3996e220cc15a4c098b2241a210dc31f043609ba2becc7716ed0ad68348d470b223022035c06b213e035c3df87bd050a0ad464283df00a21e2c71382551c721fac5ad406ba13e035c3df87bd050a0ad41ef80510f1601ac2be85771c4e095471c87e9115236cc6224e39906638e460b406b81ae1ef414282b500d6427c06b87bf0f7a01447d087e92bc1427e06b87bf0f7a0a1484f82b480d7311403585ad02661784b04c6192c69427e5ae8c8587be014446f81f90d365a4c84f870524990ad664282b5160e57466818b5a992f1a543274c8581ae1ef434d8c970f7e0ad42b5953700a20a14b0487eb161632146d6861f26be2bd264bc2852d1a3e843f482b52c1215aa15ac28501ae1ef415a8b77161e5744b1788e9192e2f4c4504c979066325ab17c8332cc62f4cb175663906604cc830935f192d574615a8b0f050a5a345bb8833050a3e845d48819192e05f480687010e0a5a4416284169f4322a414242b5850a3e8415a95d12cc62f4cb125663aba223a44508284ac4b20ccb1255d1856a598c06b87bd0d360ad47d084c1050a1e2c099906126be20cc3a08c39216e389c6e285392ba22e845738acd15da5bf42a2847d17ee4ca215acfa109820a1406b87bd0f162b7c3a08d6f2d8e23a44508ba917a606b432b82b4ad8f1a6cb5d889f17522f4c0fa8af70e721ba484756bb961a41849af921515ed3e861428fa12d1b23a4452566988fa4ca215acb0d15be0ad420e8af69f4313041428fa11152598e3f4960981ae1ef434d87bf00a25786419878b10c21834642c78b0e8220cc6b78c849f4322443c58b0d15be1d0493788a90fd21d849a282312bc22bdc23b841d06b2423c20186e91f4157860fa8077031a27ec54186ab02fa40340d786ff01a203dc5a18b330a26597469d526f975222a215aca8313f6290c5868adf16662bdc3a083c308ee0d647b6887104523ee415a9740a42b11dc20e835910b9325e6d68af8982b4c5c47492f92429130614280d70f7e1e2c260845907a6305484a95e0982b0a1426080d70f7e0f4c64b83d30476330422c88a9102e2ea440c8c1501de55a42da8f64982b05f460a930089830a1426088e9262e2294227867489830a1406b87bd09821a3432996cd01f6485484a8d6e89830a1406b87bf0f161304a9b856b2c12113c45995512a921ba49379068ac1354dc84a88a90fd238843b0821f2cd24c8e9fc801b030a442a260c0d70f1613043df87bd050a4c8c90a80792dc21fa49f091d52b9f573c37485a100f25b842308389071e0a2407781a51be21b243ed821ca7c301e4b70807727c24c048068321058e1c043829324a6471e2c1ec92f9242a4254af08fa92d1a3ea430f844f00a21a6c2c396030bc21fa49919569248d580e2d285a90aad578645487e92ead48565d48133242a22a297cc69b07b203d40fa8bcaa42b4c5c7d4889f20c3187c6d94c079152528c07a8ba889830a1406b87bd0f7e130414288e9262e54dc72984a48ad7418458644c18f16586c37f86cb0ad6119c260919b212915aeb0296cd0ad6437cafc44c18dfe1b2cb0d8467180e13048cdc6830dfe1b2cb0d96f90b5a3ea4b7088191752214c0bd838f04764fa2603cb0d180e41866818b6e980f16b47d496e10fd220643b08853180d36fe122807c898354dc2c890692cca54e2142c28509822d8a6ceca39201913061428b7b01ae2db45c087fd0e82281c547878b0d5636748e99061050a2e0406b8b6d16f6474c3c58d9d0ffa1d045278a07151e1aac1b484c10956225c44a82e3034217347068fe089830a142608b491702035c5b68b7b23a6087c3a08d6f0ffa293c5038a8f28fe1ef42ac87bf04e21e2c58988e521fa36fc57e8b391f665b04615919b155e0f3c91f92151aa21994087810b2bc2367c11392f8abc333b45e28df5131620dc932c61510c148562ac86ab0dd2485468481df2d2548566768bc51336240c37d804f2c01466e1ec869b00a248543748d510cca041c29c919b02b9485634d83d92eca48b28b0c897247e21c421a890d0412250c11944c181ae0a145b6874117022dec8e9878b1b3a1ff45038a8f0d561304830cae50462225c44a843b06d617348b08fe08983035c3de86ff050a2e045b68b7b23a61d043c58d9d0ffa293c5038a8f0f7e0da426084ab20c22ce4b608e0d912e225417186df234e5d5467644c181ae1ef437f828516da2e045bd87fd0f7e2c4c47290fd1b7e383457e4285850a035c2608b589d6f255cb014a8586de1d8a260c285098119feac7807c8a6731dc5ae44c196ba43945b0428581ae2a145b3883311622a1406b87bf0f7a51fc2999215167e2dac5b38833147629ec4f985590f16))) (q (q (ReplayFast.packedGroup 6 0x1b1c2d686cb0b423c1c32b864f2aba214c34a82f92c26405a5f2c49909364ac2264c06b0f7e2f94475878b09925222ac1c34d09b5522645d8f070b421b2c80d81c9030205dc2d6809300fa557415e95a3069a0bec14484da899323ac24c849b0992131400c80151f12005c4da803f00421d04a4493c897cb01ac45d806b0f7a560c30e88d91cca518c84a878b17ca5df43634be596f22dac5b9882b20d2361c2c88be4aefb1644704c8971c121f3c4158af721fa2c32ac1d77d1cca518c84a878b0d565124ac1802b2da614dc44a889716ba2bc45ac8b3d0b9a10ac0d0842915222f044ba92f514d64e6abbece65103e04cc04d8ed2aef71b2c34694870ca15de65f38092aa8b1b2c39d81c903465512bbbcaf108e22c1abbac7490cc15dce0e191409e775dcc79d8aeb2ca23bd2bb9d6d3158621b45ef51f1a3e20eec55d5771aca233dabb7cff308524c7abb5caf101562b62bb4c6cb0cae5d9e0e99486aec35164baec7e123be1de2babc7f32cde225a6cec5b31b395d562d286c6ae0b345457c56e3884643f420087e920055b4e5988b411a722bd2330c3bb04be0d7c3304def9bde2332b68c6310c665d82b65d73314cd45862e682e30342469c7f0863b22c15b1e1b083632d77045c887568da9565a22b31c017003226d28d2c35713e13b2e6f48ecb1a3a1fcc92c802b0b9a106c0d082e3082233b4153897f0fa246943ea560d8f0a0e6c438560b84ca0e7ab04c70309495796b4085b8ab9f18cc47854ed95822c245188af2a9cb43f4583544990ee01aa9f0cb1115f62b8c6a2c41d078635129d0c4972de94e7638181f70e754c8e1ef84e2a38f12747778094a337582c830d4f3112d3c1ea768ed39da61b2a604c01500323022769d4870cad053e2da814e981330245024e3981ea528a642cc1716b1305624d8719119930264d08c61142925d6313908716b22bc453b91c6916f047402040d7883611241bd835915f901ae03580d716c5229e07b8e9e80231d04008457b906e09f41818862850b03645eb40d781ae01ac5b6874116f62dfc5278a07151e0a1444887bd0f7e1e2c35588b7190a237c63a8aaf114e2b945a483c91ade5b3459c8fb301be339c8df91a312ea2dd43f5882b1b0e2f042bd886303420c0c86a910e92eb22443c586ab27421fa45d4818d0af522de06b806b16da2dec5bf8a4f151e0a143de85590f7e1e2c5898c1516ea1fac4158c09116e2b9468788610b8e218c6c3833509d225d245bcb7516f62db45bf88b7273a5b3245bcb7b16ea20ac5b6874116fe1aac71c8afd116e2ce45b68b7b16ea1fac3a08b7f149e281c5a48fb328c2144c2858a9110e23b4c104836718563c1c2cd4e399c422db45bd8b750fd6113c5da821f264530265ba882b0fd62c4c5278a8f0ab21e2c09996cd167230245728d0f10c2144c28588631b0e0cd44bac5e70c2a26244ba8df500ea1522604cb7510563024b704c1580d6035c5b6874116fe293c54782850f7a1e2c71c87e91752063460a8ae51ade5b3459c80118dc60d740084c15850a035c3de806b16fe38e45d487e916da1d045bd87bf182a4f84a248bb5043e573c6b7919a9c732c4c09996cd20c22ce4b708ae52baa57945578e3901be2bf420e94e4abcb2dec589813320c25b8457295d52d9a2ce45b68a4f140e2a3c3c581291c722bf41ac841d1f1a4d1ca7280d90dc61ffc5e2893900e64b24af0c1b503cd532664e8f7ca8b72294450844f1f52177c2ec909daad2195a035c28501ae1ef40358b5916ce20cc51d8a7b0f161aac84e8b6528b62b6c4588d19178230942f981c5061e247c32e9652a8b7516ca46c45922e5516e612846f2a9a31bc650817d1a6a3094374846f2a9a48d460086c6a13b2d9c419909d1612237c9d086e52ad94e8646f813320c24e8284ecb67106636b45798e391032394c8064e39826641849f94cd3aa9a30fa15ac97b12ad01ae15a8b7700d638e2652c86f13f1302630f8c090bc122de604961a80d70ad40358b5e8dc71d0437146e597a62292371cc1717ae1d7a260d48b168901ae15a8b7710661304570806b050a035c3de86e3175220643728ca50d1a194cb6691bd202e03c428e8b0f0d96283c3748dad116e2be42378eba994b2d145d4818d0fd22aac54389ff11221e2c3558b35194a46f45874ca58e821d7c28983c101be339c8ca965c8dcb1bfc341900d19a65792371c285056a2ddc06b87bd0266418445491bd26be57922bdc3c901be15ec435886d0dc515ee5da875f04621b9215ac78b01ae1efc3de855909820ad43f4857b2a6e532484e8b5d2a6e09c46525287a02e194a84ec78b01ae1ef414284c100d61efc2ac82b50af654dca6487e904e24274652c741194a018c02c805f00ca305c9a2886310c25b546e28e2704520c0c2f3861509d226244c78975177a37d44ac854906ba0cfc6d2c3b708f6369284ec7410ad6523446f868d0ca65b3464e963e9b67405c9e3457b8f16035c3de8559050a130415a87e9175206342bd8ca516ba035c3de828509820ad43f48ba9031a15ec2ac878b1b6632964198c39182e4d1485b88611b8a08c42e38ca49b671d04448878b0d562a0c4fd8a431ade305c9a296cd04622ccc372c51317ae01a43728faa8af72b7c7e18ad913a6296c2ac878b1b662b4c34696cd0af657826d9c7410ec24d1443188611b8a) (ReplayFast.packedGroup 6 0x61c773801d004a16e42df83f327be28fc5618b312da641bc36f886d29e50fce94c8975216e41cc79d889919d20fcc2168a3f15865b4c486906f225946b60358289059237bc97287c3235a53aca80c8d9119a30543659693290e12f4261838aa9d701ac6f792e5291341fc3c5887712ea1b1c2c8963b27bf1fb470651ada0fe41ec99588771df202ac8d69488a60b026c04c8854a5cb0a243dc8def00d64b945bc8b2516e621dc98252e585121ee46f7932b00d621dc7ef92e504921de436387e90bb2489c1e98897084652c2972d44d076202aa7efcaf715d22bb46298af49bdf01ac972884f10520b241448def1cca4cac3c588771fbe4f7c7e7877905d609045dd93e69fbf006498f8015002e4e547ef898112d20eec1af825f0cc22f7c3a68483090a1e1cab183a2a5cb01ac16482891bde1f0c732932b2a12540497294eb1026205446c96d8aa134cac04c975d102a3f3aa80c06b05920a246f787c31cca4cac97287e90ed644bc36594870346069cb49838f11b2466a972c7df2eba16b42da90f38c4a1b2a726c84d1c993f3e98986c69bdf01ac164828926564c443dc85a126d21b1c36585ad2626188403e971d02f623647e78095047a4dacadc42c9859237bca1c8b5d16b61b1c3f691f09bdf0a243dc82c925c9132643b84c885930a2487987b9059201ac427884d10521e2ca808a0314962a2c57d92b1159206c48378877117623245a38def06be0eec12f8bdf225a1e1c24185471231540614490f30f720b24035884f109a4caca4793df0ef2477c5dd950104864f9aa80cef92ed553ce896890ca9132bb40558ad4a1e70a24164932b00d6213442787c32892155451e90f327be1de411e93e78126060436553dfa25e1f640bb86c8a7935aac988c2471f094c166298b46a3e3164470642c996c20a243c582c90f724c14a634f3ba3e241fc44a93df06be3cea83fd07f15ee20ac57a530580d60a245d3932b260a2bc436386cb0b4216b49888099290e18943f4876b22e2508c56c5311aeba1fa43b5912f22e205dc0d294231fe54c1616482890f7201ac99588eb119a5d843f4876b112e4f9c20d91f50d965d9c1c742c985924b96a2484c996ba2c6c59e927d16b50b26144932b00d60b24a248555147a1324972849b093243ca972c06b05124cac26492e501325d74988912ea5cb4cac3e1806b059251242aa8a3d21e61b1c36585ad0c4a44bc3ed81a3034e562a312d57505a20252264c8eb119a5d843f4889708365762164c09d0b6613243f387df0592204c00f86252a025492768d769119938363a48ed092eb2d0c5b7977515891f76a8795092b3113262d98a38851301ac3de84c905121f74a44806b0f7a132414487bf12ea3bb443b88290fba09c43c58e0d260a213cb8192e4a60b4254a3196952da538363558e0ca5cb4c7c00c8017272a005450c89b506be3c02776c6030d8d25d603587bd09920a243ee87bf04e21e2c466897510ee1aac7068c150932006498f8017002a44f4ad48a19136a0d7c44a863b1b8d25d603584c9119a21dc3de82890fba026c04e84a1174e4254a3196d3212a1f74a40841b2d261b2c36384c3290e16441c587cf259647dc438917128511f7636595532d260724bbd428996c201ac3c582892eb625d4414884d109e523c5ae8b590b421b2c36391d304fa06043ee821f04aa3bb24bac2890f1601ac264975b10ee1aac46685a1174e1b2c36381d3290e16b4879897528b21fa441382f905f6225c1c794f315e10a269e493050512215404c8f06851301ac9e493051e0e232426487bf25ca168436586c7030205dc0e485ad0fba024c03e834d2b460a2427152e580d6213c41487bf0f16564c2d086cb0d8e06040bb85ad0fba051403e92e52b454c1603584c9119a4c1478353c981363c1a9a3c5b31acd1326bbe8b6b0e8201ac9e488d91622132459b8afb1516292c5018b790f7e09c43c586ab10ee2d1ca85862718560d7c1db8471268e4c761af931ca68f460c005850b1a92559c9a3965caf031ff487e577d80d64f2446c84c90f7e09c43c586ab10ee3832234cbd105da11a2706ce0d2b2727cc53d8b672b262bca706c74118725df4b6a8e0c839b07340eb815c9c1b5e0478987fd23a64d1487e91710b9a298c7068b00af035df457b8ae7173e1d0457b8a5f2582474c44b916126895dfe98f929f227a43f2a71d4e32efb225444c92c10ffa108c58653c989921efc138878b0d5623ac25593c9212a518cbbe8b7916d62bec5b98b37105615ec9f28d2b0f9e1f4443088630bca465c15482b5856a0cfabbed3c9099201acbadd09510ee5b4c5ae8b592b6f20ac844513d802a005c89e89b4a793132403593c929132dac3a088770a6d4c1e1e99306a79323ac26487bf00d61e2c35588770d961b1c2d689751d163c0e42983d32eb525d67818974a1ef0f4c1c5497595e23c4c4ba8b3f1a722cba4bad07318724f246c787fd043e2cf48b8942312ea2b4a789d43d1a2913263de84c9103e04ccb6684c9212a18e43de855900d61e2ca448afb16e62de44158a4b1406518c43b8b4706be21c49f287cf09da18cc73b8f1321ed522647584c9103e04cc3de87bf00d63c1c24d948108361b2c32b864f03921a5480b83d309b60a3c1c444c98f7a132434686cb1e0e0724adb44c98f7a1efc03588eb09922dac3a08d6f1176)) (q (ReplayFast.packedGroup 6 0x1edc3da80572656221444185a1097e5ae43bc8243264216cc2d6971d00fa026404a94fd01de05ec9268125019d5c7642b975c9a3f004443a8d1eae07144459356d985e20bcc1c74d1f8022347c5a3887316d62de4008878b170220cc9688b250f765846a6c8b809a3f5c0c988944f1a3e500ead78b6c9a3f5c0c008878b1a3e1eec95090e525ad4a8659c8b270a22505a68fd44f2e064254b0880110f161f0468f971d2541347e34c88e107ae5d94b6c921700ee500c1c482f109ba139426581f903e203fca43801d1a3d5c0e008970310e65dae5b38b6d2ecf20ccab65703802221cc00897030f761d04a278f132ec3439459c8dd7164d5d6e3fe90e5167233645935703802221cc00896110f825c0ca27972f8e823ed4b8ed0e51e255c0e34c88e107ae5d94b6c9217071208fc17582f905e22eec3f087e509ba13949c483290b6607c400a5611ac222d82b31c0152cc55ad64398afcac2300444f095d990e62d8aadbc18d00f927864f08b58ab2b5ad43af4a5181f20f7434b8a50ab171a5c62a554f842e010aa90cabf22422cf2a85c875002154262a18d2c9fef0ee47fb54ef890e2baaa24cf9716d920f6598883d16714c4643980108b070bc417b84e085934c1460a4289875a2b82008c06b0f16004414482c916ee2dc498887b9164621dc2c1531180222b1c164878b2a422dc2972c1112d5d46b612382fc8b0720aca7742c985124cac0088af900d60b24a7c8b0f0b0628c4563458390221de4988823d2a124c82164c01105124cac03585a1174e1b2c36385ad0592213cb48818102ee160a164c06b0d8e16b43658ba70b420b24008828925ca44bc0bb96910932233446c8b5e85930a24995801100d60b24426884f2d22168436586c7030205dc2d68583941e01f41208f84859300445878b7d15f201ac2d08ba70d961b1c2d690fd0fd24b92144c0110512553c0088b6915f2160c3a082c900d50a262c1806b225a160c035801105122134427969116d21efc5bb8b7d0ffa168436586c7030205dc2d687d9141e01f41a68e372e25160e00885832a162dda2c1d58b051201ac8d68582a7cf16849f3458380220a24035944916ee2d1457c8b0f15c210741ac8b69109e2134b4881b110521d0454389ff0f1616843658181141e080ca4c84710b06402cb08558b80222c3c5b48af916ee5e045be42c991a63df443b82c91669553e5be8b6916ee56dc5b8428581c20a12144c01116ee0a24a85cb6916e21faca80d1f10d8d0b261af8d3716890a260358289225a0b222c1c11507410b2603586c70b5a0a243658ba70b421efc00884a525ca2ea444f817b141e0b240d2823b071d0b26008806b05121fa45878af905922cd45b48a87148e1e2c570949910ee2d1420e835f0e82160caec875e8b0734ec06c8582a5cb557431296908b0734ec07086e2859f126424d9690851300445b48b7716fa1ff457c87bd00d643f4587828915c254045af428980222da45bb8b7d0ffa5cba008c28900d64b94144806b0022512c2c194f92656129436586c72a16553c45f958b113e069c22f8fa90ef20d5499685a5048609ac167832b2b29562e4548c590ed6562ab6dc6572d423164635cc6b11515b4e5868a311589553e36386cb094a53e499588bf2d5601e403b81a702ee05ec1aa88a90ed6553c2dc809d174a0b349f8554f803e553cb4056ab98b222a43bc82f708c5542e03582890d960584008944b0b06512425294f926561ee4a8582490ef2316444f958b834a0e3aab3cb4117c62a9aa85d4b11fbe11c47ef944d1ac652c283fc8d30949160e3df80110f7a0a24035907f1ab21b1c43b85910b06542aaa0c3b71615542e57890952ace3c4cb4a8d392a15160e3639541212a1e2c783864f0cae5d6404d80990b064dec5ad802515e2562c45483870706478c14d825517822d72b4acb3f1686543c834558b8b221fa42ec87cf0b72139ca878e0d1506290c586883f2639543e4158b42aa17542c597507f802242543de828900d61e2caa084a50d96234c0b095d325962e1443b907f083622a43f4950f2b161074a92cb011a6e2c0aa87d2cb212a2bcc57b8acd15da50a4a878bb506ee0454063507f970a4b2c83f8aeb159a524ca9295d98c820dea83fd2cb20fd543e5798a1f15ee297c5758af5159a2b9c3f5950eab172b4c69b8ad4aacf4254b6955538a8e361aa92caf3143e2bdc52f8aeb15ea2b3457387eb1f56543e4fc86e2aa1720ac8344011851200443df881126561de45f58a350fca54262d694f3a0221b2ca75c2f72913069c03e4011851201ac008932b10224c44a7c877904924044ba58462a8972344252401180d6004414492e59176129283fd07f080546b645d9316929b12bc258830103662532008c28900d60044896c8d31e1937be2e696da92eb1d0456d401180d60a244ba806b05120b243c592cb10ee37bc83f86cb02c2100c20d88a90fd22ea40c6801115b62b4c7808ad48023358c5848a2314c60044580507f9bde572c238953d1e022c0a79dc471253d37be5798aeb1e022bb24bac6cb0b422e9c36385ad2dc22ea43ed817702f637c400b83f384d2512a164c6cb1e0e168436381770b5a2ea4aae42899bde4b94a1c806b25ca1f0c8d682c9051237bc83d948911b221dc83f930510521e2c4ba9073216e4a6436386cb2d26164430181a303f2) (q (ReplayFast.packedGroup 6 0x506457d8b4715c62ab41d7811110e63c9c5c0541980223cac965979500223cac470887328f25d84a0c8acd152e0ebc088949d15d21a6444783e120462acaa0cd45528322b92a2ac0111e565d8447092cb29ae50fc1f0888f0d3239ac2d09369181e188412394550e75535e2148f2b24c62abaa3cd2cb29ae21ccade9478aec35d8459c579596522bb456a8a9f0852498abc4ce0b154d5d8656994ef14f22a7229bcb730e9214daba5caf110e6417a970c69f25c157261ee933a898f131c43995c8adc71a74ba544c790e6131c5738afd2b2b32ac57b44c790e65e5400884bf098e21ccbb095951f6a5b8c436926b1e255b8e2438dad10525b8a963c69d07ba223a197cb39065e2aba263c873098e12fcbc4979b2f2a4b1c5a1926b1691598610f8d82a58f4b1c56f926b15c94b1eb30847724d627ec5218a83258d59860089661065e39ac78e8fb5155e41843f487710ee608f4123807d26421b2c0fa94d31d164f5c73f578990e65e24bcdc9d714be287c5738afd159a5e5e23e92c6af1321ccbc4979596263e6c5d0578990e65d86bb0977b1b5a57babb0cb7b2eb74ce46128b6eae970f94447572fad4e0ed454a566193c629ac5158b3915a6572c96344c7898e2d82acac3db2675561e075838a98c7534c3b8432f98c60cbc8b8553b8492491aa76c243181d53aea6992d7ab76477c3f244c795e221cc3658161160e2d8c2118e22897f21d425f8875098d4b1e1d58ccc898f545400884c7258e2bcc96b8b1d16ce1e5ca7552d796ce238434c8873111e2db41eb83e12f113cae470869d1e554b1ea8a84c711c2004496392bd25ae223c1f1953b29d721ccbad52d78d3a5982963d515098e23840088699111e0f5c1f08873258d131ea8a9587098e2cfc31397952a2a4b5c46a8b6d2f06553445952d78022223c1d48af329da0d7ca9e83e52f2d131e2638873289d131e3a094eb2b0e545426388d52ec22dec58694f11642108c1af85110f22565496b44c7a9d6545400896610d3a131ab30d53b21ca21ccb3054eba9d65454008974b11aa5cbcbccc6c70d96119c9eb869900a2399c399858eae9753aca8a86990022131e44783e507ba21cc26354eba9d65d8c4398b48a9d753ac3a0974b07b63c4c43990e51f695d2e439974aa9d7545434c8011111e2354a75974ba0c21ff45bd8b0d1552352c56f5587965e561cba5579797c62a92bcac6990d3a2c746d18aa4af234b2c438574b90e62ce2b69d49d163958ae238962aa9d753ac36556a787560ebc54c562b86be0ed45f1551590e627865b089e116c5542e1e08ccca9d703fc1c5838d284a53aa782c2f700f903fe06581a501fd3bc61c5814d290e074c26f4ec18f264962444cbef071512fe5b587410a6d004600884bf015a37dc44486530d96193c0d28133175258fa6f1d6d315ed2fee56d87eb15b902b60088873002212fc0568bfb11b62294450974b18b12fee25f8011015a21d43db87b50f163b0443e86cd914a335c7d440ad802212fc6f180ad11b6229445082fb17f638442318823034e06ac366873b0b665a4c3104bfb914a2fec62240ad802221d46f180110f1602b43dd92cb2c562ccc5b387411e0902b60568ef09e0b34dc5a14ef19bc63c1457b4de3897e00443c595152d4e378c3dd950b19a7334c77856a795ee2d9c3a0950b1e25545646d88a511425a9c7d44ef1aa2a3bc2669ccd3262e236cb15cb592a2b2d8c4198f6b15da4b445744f0791b612926f1c011097e1f046f18f07015a236c34c88a52eca3ea2a5cc8dd18e93c1e84a8af710ea3c4a6f1c011097e542c98b88db19a602b65ac8b63015a2afa669caf716ce1d0478945759e4622ca25fc01110e6542c00885750f6e1ed499584bf0f16334cbae8ec099a700442ba87b7097e532c25f80110aea1edc3da878b29ea334c9888fb52f16546c4198f070d622acc6f18ae899a74b2ca2894b919a653eaa28cacd287e2b92988c8e10d3a3d7a783cacd2c562b92669c4290d6254522bac01110ea00449888cd30aea21cca284575ad9a15d48a486cb03923c1a6eec4711bb94c46988979124cf2de45b58b251702499c5a35791897e513c66980112f225dac5ae87fd21ca5e4e8b88ae4af235d74783906b20355e3e4788953067d334e008887319a55df600a89b499a70044bc787bb19a54b36bb190e5164250249664cd3897e00443c588752f225df43c5975b2f26334abadd76b0e825d6abc9c78b16862ccc5b38b210a2254ec83181f90c1a4522669d7932ec2334c5b65793a89e3c16a1e8b671e0a2b7abc8cb6116362d744f08b591bae2ce2bc7c4bf098d4b1ea2792c716da2b2c572978d875a3352263d78b2996513cbc484c6ac5720ccb15578babee2dea950d2a116d95e2687286b115b55e1e192826eaf0b2de44198b80af072d9c4198b6cab37026cacd577d96f22dac5928b81168e20cc968577596722d246738aae897f5dd4995977d097d5dd6bba84bf00221eeca55977d811e0042bbad775097d55b6ab68b6caef754dc4158b74aeeb1f0400897750266149c41382f9110a489abbac0110f821a4c327575d8d1e193a25fc01110e612faa90cabf14622c1aa4bc017292d347eb1d8af4897f004443a84bf0022347c3db87b52a421ed443e88830d8e5c7639a96b98bf21754310552196b61d24a908b1a897f004468f88750022) (ReplayFast.packedGroup 6 0x1dc429493f2aff711e419a84b4aa0b1514a8257f9920233b4026822b050139363f487ed16b62f5472697f7aefa523abfac479221d5fce0be8418afe31e34bdb57ef96c611f47ec57ed866a218abf5c3090f055fa6958977d893e5f9a8e3d77d2fce598c5ead1c7030a2f52bf3c1831d765f9abbec49d28ca127c00c977cafcf026438c96732ef15f9624e849f253d59ce2da9672a38f213c16291c70b6a1f9abf1c8b5116211bc4148eeeafc30d5c69b57dd8d321ed444757cf897e1c0c37497ceafb3139418d84deaf9f3b0cbe757d3aec62cfaab1c1172ac55f3e7d98b6d2f971d0468a54cd8d3a4932847c4bf0e061ba45728fc3116134e66a78a94814312fc38180a115fa1ba4a6640a18142423c69c46cd91b61b32847c4bf0dd2423c25f87031f6a529e1ed87b7267534e625f87030dd25f7425f87030dd234e43a094a6af9355f45844d399a7212fc38197caaec356fc59c40a1897e1c0c0508ae4abe30f4c99d55c38f724ceaa8bc249245252f27abcf5716bd52f615282a1063209baa45d62b15553d5e5788873097e1ba47ab483daf662ad22becbf7178102b605686e9065e20f4381857d16fd426e8348d2b0b3520f65af832f815a1ba4be98703107a5f6438186e9065e522c84d86b10f6e3cac63b95f0a9230f843dd888ea9170da4be797610e8223845a48b6d2f924e9e34c87b52fb50cbe38186e9065e236c45087410e923ba484d881118ee2dba84dc741274d3ba65b6881116e90cbe3748703065e423ca5e909a865f1d0437487030e0a423c19748b982f606ba197c69916922e045b687b5065e3ed478e8e9300a21cb4926483d907a2bac5768369259634da41ec0ad2fa61c0c37483591dd2236c45088a505f6522ca8b9315188a5e842ef85dd107a22e469b8b1716862cfc90c8b4091731c0434c873f2922133c44787bb26da1b3c2ab801d2b8520f659c883d29de22e21f3c3e7111d3ba605697d30e061ba41b4948b2ec20d6469b8ee8afbf014c91e576196722ca4adf94fb0f6e3cacbb0548ba136522cbeecb491e622c0abedcf1d111d5f4ebe980acafb32bf4a66d4cd11615f5e5c0978511615f5640897a723be1f82be9c8730dd25f465ae8c7716c55f3ea8b931521295f3663b8b42af971ba45998c7716715f1600a80192f895f266af8b26af8f005400c801713795f1600b8a18af7f20ac59857b59d925e92b95c5dd0c45426e5808f31167121765f684c18efa19a2056c4bf2f6a02b42608b7715f21d045b4874921362df45b88b45166a5efc5bf972b08522a1c4ff8359148e45ec42e8897224a472c4018f22af7f2be421497bf08520d6459a926315555f0e1a6824725515efe0fc88d9112e1fa472687390e761a6c7358620815b12fc05683692f7e13043a0874916d22dc4bd390111c2253ca0f7c69b03de1ce2bdfc4bf09822df458784bf15f22cd45238a8713fe2ddc91f874d0e961d0483997beaf8317dc2f48864af7f10741ac8cdd0dba5ef6676890d177a250c06c837b06fe0efc11a57bb88ea358a260c4bf166a130457c57b981c21912bdbc8010462305abdac4bf16bd46d63c991b4a44341cc910439d8f360e72048c7eb01210b460c082d09b831ecc6e0533588ae4cd2bd9c79929354dfe314937e99af237c8b98cd718894f6e1d08117022a4f6a975d20725d531e62fb8c78a5a31e8c96841639f72058a8dad207236938a69038e28a1ff02a487f56fb888e5beabd8c0192b5119863ce86609e1700f47854ef187aa3bc2168ce4d05a128969038a24a6db1cac9b6457b8f1a15ea1a1c0a706854fb624993eca9070744a415557aaae193a60dc01918354b563ed92d4a66f097c99b4bcf858e2f3abd7c78f15191f1e1b487c684c71d34131513d803244f2af3c4932bcd5b763c996dc9c6301ec71854bf8c7252fa9e6c74927994c9600b9324a5930d5c964539d91b24e728e3c84f238d5d161a69744a33346645f342158e9a0852abbc3592aed54b60ed952ca4170bec9054315878e0c5284dc8df213559ae1f8966aae5f12acb9757ad8e06512ab5fc5c12d7d52661b49498a7971c249e545b1813a16c28cbc5c1232d479627d91e4af572f146768b9704c62ef2954c3df25515ea605280a7096d5e9e408877284c720dc1318782ae9720d45cb4f079082099c6324675816e3aaa25fc4bf1e0e19d2a75c8110ee253ac3b94675897e19d4aec8873262a57245785627883a360aae4d66b1fb12fae4088beb0ee551e629494f28ceb21d433a541996922dd45bd927d164d334e84a88708ceb004425f88732e96237446d962728f219d45bd8cd32b9249c693887991595444e99d8aca99a72dd43a48b4916da50643c687eb0ebe334c6c385010d3e01448894e7b913e39ec7d4562790ea12fcba588db10e62374b1397a596922bf4557962b16255e8ebd088a9034e118abd0c5d910455e6ebcd8af6af3f092c3b9579d8bfe1632bcdcdad16195e563cc88faae97129425f54d796f654dc95f541996da1e349384e5b9cb62ca225fc875097d1e7ea0c879f0f2e2b12a0ccb210f322ada263d22904920a94150834b04dd12fe25f8011098e50641eb974b11c23cac447869929ae485c36394d30bb21dc2a6bc38b01fe1b2aa4ecaeb16522ce454e965102224b7a690c6331a4148a61219228a8ab1df41d35419898e12fc008974b1e56))))) (q (q (q (ReplayFast.packedGroup 6 0x187438093890a9636f472551118a661eec02896e307ca4e4cbcc957f04dd1b2646d984f0dca3a4c3808705273e005c00a96632dda1e4c88b44bf8d32236c452845326be187c87c41058a660a5c34c87b525424444082805307ce12fc04e923d0e522f9cba444bf820a444429992a1052e1ed4364826d288212fc3808be72d091b2688886c90a65041688882970f6a587404c81252e5a061406781052ea15cb604c809d2e5a0254134823d28cd5cb628f98532d361ba46dc95ccac3b0a5c299911125421ed43649441097e1c045f3961d2f2a08f4c08972d0eee3a0c294965900f95e56700961cae5b6044c13561d9736147c04b5441a542048e382818302451b2694684bf0e021b22946c7052ce5444629992a1052e1ed4a2095df251a0274b969749003a0614ba89111083211b403c85b92c395d26ba482c108221064b2f817d304e1dcab96c09d058a5274193972d193e5d22b96d72d1cb15d267a3851f01295cb6b2f9466a51b1ed495095df04da4a343808be72d0a4da494646c98b661b22b42d72d2e9249fc28f85290ede5a1404b527fa4fe1ddaba4d27f0ee55cb6b9687770ee26044b3c572d8a3e14a404b965f0ee65a16b2c8824acbf28d4bf99678a51b3fcc9cf96ed251a4a7aa20c7b50a661a6402896e307ca597c04c924d0e5a2f9c0939440acbf4e4c137823d1d06478c1525631854e0caab0ec40d0d9d547659c8b2716da5cb45ba5517882610440be818521de58c2a4ec2c51c55504617c965ea5cf577c2535117adda0064b424f1da326129a128c2f904a107ae78e8ae482472f9c09181dd03d6445a948cb1108fa52b2933cbe705820adcb4d8094897f4a7c9ca939f136e352c7f942978a6621ec14b832f0142423c25f97cf29723a965798afd15ee439457d44bf8a6621ec19780a1211e0f5c47084bf0e0a1c04374985500aa4a44a8b949d1d4a54749338b431a8e2d02933d51d0c4e31dca084ea5a4ce3a94973831b28b213940fb912ea5cf137c26e81f7063a0c5c89787e09d4b12a442b8ea509b9499e90b84550b5a204c99049ed86925d2214bc53313da1c0438292e711c21ba464e961d18365d8424992672a3a5f4c31382971a9e607214bc8e11e560f8c0fc869d249a1f0414b84e2ac3b27b437497952c39615679583e303f21a7492687b700ad53361f181f929995e5629992e711c258bc9b097951d0e0f5c71795e704964e341c5807d03521392bcad2e713da58bc9b085330e0a1c04bca96f529a61b142498417002e0afcc2a5863857e44bc3f252e793da1ba497356d391b61b92973cdb92a394b3653c8aaea543236c9ad49ed8a66613cc31976124ce4b9c95089ed26225f4cc0e9537259a5b4ac31c53313da238436586c702fa534cc3088832e396186c2987710bb201f2c2ec3e303f21a740ac563796ea594c57252e78a66613cb1b86cb03064b9a931c35724c5607655490e5154958de29989ed11c258bc2d0852f0d9216cc310873b0e6a07dc441985300f91b262d08be72c6e607436449ed8a66613c8c989ed24ce4b9c9509859b0b654e2973cbe70d8e4da4806985d002e2f3c91282f725cd27b6299984f232627b436394190b226164a9c9537267259943a487ed0f9d61665a38b8116f22c94c2c8b7293db27b4253945930bf205480649edac5e2f9cb7296e70b4227b475d817d225e59e481d49ed937228144b48035142a2604bcb89ecb0b74ce423e985ab0bb16849c4585ba1ca2c22c2cc5430f2e3462c2bc63f096161563ed8bd8b0a71ddc17c8770a5434a8495e8b6cb0a354dc65755df8306577ab39d67303062f9c75d8092ace7026404d9672b09f236c45288a1193a114c9af85dd17f21cec39a94150d3a07eac26d463303360645b3584b96f61ff45b6584995ca2b8c96cd2d915b5611e03c8077104d611619387e6b08727dc51f8a7f178d61064f98a3b14f62f1ac1fcae306ae2b8c556983d875e35b2299c8750a655486a908af0b06f2dac3a09836b07705f4ba8d751082d60e65718b11251a2b22c1bc791183160d62c6858b0bb6188ac19c3a11e4e55eaa8bc7b707b6545ac18cf89272560be3f58e24b05b0eac1d98ab0b0572fec56f4d078756341a082c1ad0209094e17b8252b0530c74151582785f611b2372c6e511415e56b1c981d0d9d14ce2998b3cabb357cc572453390e614cc4f095d910f642a47ab453390e6576443d8f570a6638bc743824b07ae110c1c5982716ba2d8c5ad8abf04be5e52c13c4432c5e5b9442984950926523cc12c5b30d9d14ce43985332bb221ec7ab9825051a2ccc5988ab916721e64b2888fab04b14cc56c8b5b3047189cb29453390e614ca794c3571e5160862378fd8b03f58bcb7a581d82fa44ba299cb632bb221ec7ab85330dd258bc9b096e5092a124c732948eb03711bc1539234aba32c1cae88b62b0332c245608b652a3f1e64a8f572597ce5c92c0bc36311e9501ea038b6cafcf2f5400b94652fcd60565ff8826b02722041c457798e325de2c08c07900ee2092c07c2432b416036915807d02fa59fac05d27116f536d63a48db4b0130f74c03562f902658bac03d22b245a0e2c12580f500f93a463da8e90b00b204c98058018ef204cc3b955d9b0023dccaec4f438c4e0d5c1d5807510e20dec48c874b0e9a3d0ac01cd4f155960065838caf2bb15ffe88882caaffb) (ReplayFast.packedGroup 6 0x4f124b8d0990e2621cc4b885012f2a3df445e88a1114a516c667ce21199d5e565c190952f2925c684c88730e261c0cb4497f328c6533c7ef897128255fce84c87030e2621cc7be952dad1251cc7ef944d1a8a52c27bec8d31ef94266439952d170642543898703117a426428097dd2f2b518cbca5099ad12195c32780d10d4e05340a897f328e6504ca268357076255fc4f8909929615fce64e88a508365f7ea398b8514ca5132beed11f114954b638c87170e2654b424e94651bf64e5400a97cfaf8e5e664e48c5300415e569fa875f16ce2c7493e8b64af1b42543af8b6717822d92bbcc4ff0d8a16a49b08412ae0f2df4b838af8aecb1eb458e57498f462da2b96cb790f422daa77dcefb06f55c365bc8ac91a9a2c42b57d62b16215a16363809d013237cc76953fda7fa2de2b3ad4632cbf2d6c3e7874316b158be1dd8ac0ac3b2da45be8ac715f25e34570561195fe290455b55cd912a2d821a4c4450692136a92bd2570c9d55fe219837aa23b4474c1a557d8e2e1c6400c557397e62fb2a99c717109a367262ec015003200fa4dccbd52ef226e47f9818518b93cee79d931ea50f4a1c3655523adda28c498f52a5b0624a94c14434785720d1c195551781da1952a20c11104be5abaa13d06b0fcd50561ed9726a8232a94579962b167d003e007864ea72f516c452800f23f2195a9b6d1db01f9317638b8c5ca60344842a1886b1a154bce77a8af683ff53f40ff52e797f242ca96ccb43287a1992969c8990ffa51ea966d7ff08314a9e56d928d967e29e4552415382a6014a7d0cfa11665423e92c908ea4ff2c844168b1ea3a30aec20b51af905a41a2847cf9f163d40ee04e809b2d021b1a7ddc35715b53e864168b309b7b3eec5b14c9597ce1b1c25c8045007e4ad42c44c1b8d9605f462c97fc93db14a49af429d90e60a72399c7bb07ca4a9a197c07b20190a7643a80a0852f26fc208841905e659d2082cb7b1bae2db2050c53310f60a5c082832f0142423c47083d729725f74be78ea4820b14cc08288e1052e1a64a48829d1d0e110c1eb95e7271a5f74272838b21de07e407f8416853b14cc08288e1193a0a5c34c829d092a124c3998c1b13831c0430e87348e67124c24a846f11c21a64a4897dd075246bc38092d327de5bb214ec533020a238414b8699292242a414e8733103e27043808705183627b464a8133110a4fb49b085e10e7e580c9b64c9591c21a64a488f2b2fbd27b630f872b26c227b4c1d807c9383041429988e1052e1a64854829d0e66207c4288be72eca4d843658411030605f44e0807d2d32509c9c48dbd18351cce082853321520a74bb0928d0e661ba43808c1b058a327c09384191d166174ae697d31ab62ffec0e8aac8e6714cc14b81050d322384bb296f4853b14cc08288e1052e1a64a4887b51e56014cc0f829d0e021c1491e861f0e564d842708411062e0ba4ab9429d8d3223843da94912eca4d84365927f082205f428f8a3500fa59ec81d4105820a0a745ff846f0e6654e4c0547338a665b4c64a873323a248ac41380771f4250428e8c5ad282a273425383210fcd3256b178733102a4c0416287db282a129a5ffc29d020a2ffca8b841b089e48acb088c9529013a86c28957c992b584464a85ad21665c340a7938897ff0a740828533052e1a643da92a117fe47445d5861f0a52163c0298ea130152eae9158bab104947463b987710486092c294980c9d4354dc3da980900f214a4c308ea0a2231d243e84bffac5e5b9a25fcb8116d62de45888ac901222dca14ec1050a660a5c34c87bb07b6223ca5388db097e11bc14e8bff2a7244425ffd53917010a7639992e706520c6c1928321053a1f9c12285ad104d1ccea2c9523094e1c1480644bf820a14cc14b94a707b612fc3998bff22232dec5b68b750f1a04ba5ffd4a730b11cce2998699294e1eec25f96e700f6187c2d6900d26d258d437485df0b0a14e43648b491f661992364d85b116912fe34c87bb07b6223c46d8b81162211f4a9c87bb0d320f6c44788db17025b9c03d92f2820b0a5c299810508de444425f87330d922ffc948953929d12ffe46d88a511424d7c2058bfe8d9314cc14b8105097e1ccc888846f2da64a44a748db90d9247444598fc3173a3e6a8e8c7e928b13c76bcb8ade8d931ba478e44bfa222041423782970a6612fc3649116a22304142378533222234a48e895389a532c4c5728d291595474623792e728b220548e888b4a52360e45c051118a660a5c082846f0e664444a9c911796924b3457251118a66041423782970e664444a2c912f02fa1b2c37488b52b99444629992e702091cce34c805107ca0734253809d0e65048e3cc8d4c820b04140918533052e12fcbb0911116262e045728aaf0866498a888c533052e048c25f81050d935f4c948981d30b629e496c41238246026404e8105052e14cc36487332c2253a4c2d8db90dd254e4162841117ce168404a965f1dbe3bba399c6990f760144b7183e5247a1ccc92646c9820a14cc14b88db309e22843728e930dd21fa41f48b6d15ca35dc56541238a660a5c36484bf020a1a640918c1b0e02187488884132c5a1cda888d3970e6d392e44a8b809b7b18742a596812a65048e25f81228d93041414b85330d924444136961129d2616ca9c928d18361c045f38dbd1cb20b1cb2f821c9b7b)) (q (ReplayFast.packedGroup 6 0x11b63818d1f0e321c5ca47870316361ba4389870308da140459e87ddad9632cc18e446d82a21c4c38b8555147a1c0c439846d14b23df45b0884f0e323a9c3f49575012a495c32b446d90e61c0c5af87030e2621cc236968902a21f744ef88c700da548476e86a729ba194c52480fb265644bc8844edd81f2528c9239425049214c24efc7030e321c5c4e2815088db3b743ee87130e06054452c89df0dd214042364edd90e61c4c3818edd2e6d277e4ef8b21164a299c57f902915d13b760a887130e2e155451e871910e61f7452c909d0b5a3b7432b93e101da03dc8cd807d0fd23e3cacb81449dbb213c98f929f1a8a3fca52cc7030e321c5c4e2cbd5291d1f760a888bd278a22844528ba9034e06b4b8f86ce898706b4a32446d8f365b2c5c292cb184e2cf418ec79b0a86387482a8cdf0ac641e4060811710d617ac804415190ee21cc0a8947286331a447af415182a20c6423688d90d8e512c36586390d560b2418e89c5290e1a443ee8ed30bae56046f992170bf20e2c261873a8fbb51bc7ef8a5914fe2dbc56e83b10852475c8b882e5100657ec3ee4a59a8de296468fc7950f362c8252ccfdf0fba5b2ca2683b10852475c8b88e9509b20b943fc8fe0863b236436386cb092e061446695810c062154327865724ce0c74348841108864db2236c87328e60c640a886c70b22512c2368a592c0a504c7ef8d1f13ee29fc5b78e9ba0522c2a68fd4131fbe1d2470487ed29622d0cb158aa894b30c640a8944b08da1b1c2c886390d5651bc7ef89c50d22296468f8b21275e2b4252ccfdf28de29fc5b78add16164de47e3917114b2200cafd4d1f9fbe51bc3a4879b14b2382498487f90ff65b2ca5883c32bf52716329963f0c9d11b618c81510d8e1644a25941308da2c849ef8b1e88db05442369605138a27dc53f8b4116de2c2c9bc8aa70f3633d62a181111a16435c71e886b10de18cc41a878517c6287623d8bf2938b0c640a8944b08da5814a0986c70b2218e435589c505a64deca5880250f365b2c67a8c91112e22645a18aa90ff23f840cf8a1c99eb10dc67a88931fc238342e685c920c62d0a67ac7492daa225467487f916862aa467685431a165b443c249c586320544a25846d2c0a504c365817d0306061436386390d565a6cb26807d0cae16fc2d280d126f652c4012879b2d962714648889711322d0c55487fb1fc228760cd919e938b106c21a843712e23f84b21446d82a22e1467a846d13ee29fc5a08b1f16de2b74585843306ae0dec06880750ca61a44ab38aa7073a044499f883521ae55ca236ccf508da2c8457f963315a111b618c81510d961b1c0c18cf5289605f40c286390d5611b41698b85296251345ce8cdd086658cc1ab87f92f5256cc4fd89c488db5a6c236807d0b4a25c4b92802118a6287267ac31902a2512ca37415190ee21cc0a89472937b0904b4c44a184821dca207c78f0f362c720a8c87702a20c6436581610d8e21cc207907f094226f4b1f85d70ca61a9c76e921714f926f618c86c70d960544207907f094200442c888732d1226f4769817730c126f67ef94632cea47dc8b894128943125c5f3817d03065a044de80170b4a4eca207c15106321b1c4398cf511d6103c68f9581295e128268fc319081e33d443986cb02c25a24be7440f99ea52c443988eb02a20c6436385910d962f9c0be81832d0226f400b86030b4a233403e846f0816103c778906b265609045c38773043a4fc43f482551a3e5fcc1cf83a516b621b43e7940b2a1d347e8fd944c99eb21cc0a883190d961b1c67a80111d36347cb1f86530d4e175c9eb946500ee05ec0d182cd283e52c49a782432ccd4d3e5c292cb269e08f410e82551c063f7aa32cc5900fa22a417b87729d3741aca964cf5863212940a886cb0d8e2f9c0be818319ea22fcb40841126be16949ca97c7002e5e6267ac40d180222a20a8c87706321b1c04e8df301323b4c18c86c7013a37cc43996891d3612643658be702fa499ca3286570c9e618480b87c302a205341a583492d3626f49878cf4a8cb0c6474d86c7013a37cc439968920fe504c3658be70932026432b864f202e05440a683492d3626f4a5289709d3721dc4398e9b06321b1c04e8df31de35a24baf4e9b813a0c643638df301321b2c43986570c9e3b4c06881a501961274933923501fa1a0424e8e9b2fbd347e32b864f2ad21a9c07b986097570f0cabf4971802e0b04a328410863325c443987130e060c64bca9473175658fc995852d278e194c0b086a7117a347c7788edd9dba3f7a778d2171de13b765ae835f1dba3ad4bbc4d1fa8e65f3cbf98de316c252c468f95eb1fbd5fce1ec933aaf9f3f7ca09944d296211c4a23577996c232442018b41073a2c7a76ecb61085251325d5c8730e261c0cbca947306325a2432b864f0d4e05340a880f7117a232cbaf84df1dba138a18cc9710e321c5c38988732f2a51cc18c932b1efe149429693c7216605f403e89bd0482005c16094652d321dcc2088bab304d26f64e48021143a49f44de431990e65e5438987032d12232c45e86570c9e1a9c0768151029a1c5c2aa87192ebe137c271841b0632005cbe74319ad125de418b8319043a087c8eb944caebf2e14a09944d29620d5cbaf57cf8e321c5c389957d2f9e4e52bbcc6570c9e1a9c076977901295e564b89099917a) (q (ReplayFast.packedGroup 6 0x3cc84a85010a4e4f1c0bd807d20c2518c5c193e50ebe2d945b39593260e20ac9c35061adc23ea499e4f8382ee3e0c43994630e260514462871920c2140428e963f278e02548f0838f212a087c11d8b830ec2524c59f8661158141867c1946302ee195cab4859116ba38345ad4f838c4a2312704c4fd1da925ae3f58aa92c562c32462c177028a21cc704934d12d61404293963f278e194c0bd85770af201f47a4871310e63df49bd83eb27c6524c9fa8ea7118a1d0476748c58fd222a4450841b05e60bdc17688c51f060cac1528255293e2a4a767cb830ebd3a9ea9e928c92d70514059801d0e2e156432b95690b7216fc2ec8ecf212a518c31c92cb12d63a9cb964f5f95be1e8456d496ba8c651ac015887109da14544b58ea727fa292c5b593ad15c53b3e7be8e11115138260bb871910e6382428093c71d9e478471088a91e9342545c1946a9c131c5c0a28d9d0c4605dc439864f0cae47a434a9569035a38842c885b909fa22a4a3190951da222f44658e0906964db2704ce0927c13b463df80530b11367603c852723d105de38c8717291e21cc0bb849d0d5629dc6ce4dd196f22dac41590b89b3b2e0c84a8b6116b23b2c5ad4cb3883626e64dc8a4995ba2b7c6488ae293730ec45324177ab82207c71081770c4b22f4a2d41778e321c5c0a2817708da16e49af90b312e20252236c5270bb2574c3674177803a14748f441518932213c466414588da26e4008814502a221cc312817710e6051443b8b4516462da46468cb28c4b29240a8846d137239ac5d3862110e60514a258b7d0d96168457c9691109e32cc31287e9225e43f49ce8b0e996721cc0a28a4908da512c5be8b7713722be45b494ab0ffa3b4487e88d9161d05de2d086c70d9616b40bb818100fa44bc2508a0e991b20a49674a4990e605145af49dfa25e565a4dcc14502a221cc5ea9533063b5df4b48414582a211b418e85a10d9626e44ef8a4900223234524815108da1b1c2d685a1174e1b2c7698145109e32ca0a2c151174e11b436385ad0c421684a258873002a005caa288d9028932ce312912f0ede05ecaad4a4982a211b436385ad201a5b9c40a931893bf26e40a8846d063a168436589df00222924646cfcf030220542508092949311b44ef801102a226e418e86c7174e512c36594870ca61a44524884f0fb24ac498f8ff3136e1dcc1e4821f1839292618e846d0d8e277c36594870ca61a444dc9133289605445d385ad0c42168431c86ab1492347cb658c8d002a005c98f8ff3136e00848398d9722e20f24b0f4c8d9a3e188431287e9225e4e7483089d715d22bdc5768a97213e33d45734a4995f62d1c55692b10c4a44bc9ce96ae93bf21cc2368151137216845d386cb201a2f548cc81832fce0afc40a97c7130225a43f088771a3e20a49ca854320f238cc3c39505073a2fdcb3b85e91ba24f224dcc151063a2e9c23686c70b5a18842d0944b0d9621ccb9a8b83137202640d8977d1f9e06040e4954505a6024c39b88d904060af434896cb13be0da411f88bb043a4fc49bd87e104aa09c43f48a492b261d043b0827d19165b5411985f5127e37d441b831325e529265928b47191a2daa4efc46d063a05445d386c70b5a188436589b903921cdc348974c937311b40a8831d0b4252ac4398b832e6a1b1c2d68ba7137258145d68a4917aa5f9cb7397c7272a26dc010898112d2125cbf283b719e926e62368a4910e61ef418e973502a211b42d08ba7289640345ea89df23325f9c4dc91c7057e3e24be38c5d272a44f44c0896900420d5c3a083b125462ed4b76821f053e5ec496782f30a0a20d4208846f27b52926a558ed2947b092c7c249df88da05448068bd52a662964bf4431d90ee347c5248873196628f47af8d9d291e06c44568b1b0d56277c5ae8af106be41ccb6589ef146e2cf4a81831d0bd2184c37d899d1346266c5e288ff244210b40ca848308053676439815108da2924659801116c22facb464cb3949228f40a8846d201a112c03d96e5093e54cca474a4990ee3674524846d00223d245b08cb31052004431c86ab2335495e59e92cf16b1466e68f96cb13de2cf47538b5d2e7a2b64b8a92cf0fd2224c401880516b244263b98fe1043e067c1bf4f499b3a3d7c524846d002228f40a88f4916c22bc47ed8ad8a01334844384fdba2e21fa43ef85a10d9616b4aae4f49a63e4ac47f9976f22e2475c3f48f4922793d7e5d38150949311b40088151094a1b2c2d086c7149216b476ec177175222ecaae4d9d88da0544806807b1b3a125c22296e49b3b054451e8d9d109a5fda6cec87302a211b48068a5911d601dcb5688cd304e44bc17a82f9093e36744b887bd18ba3e2414f8fda94b32064b2d4a3d94b23b742368151109e2f5404c809d0b421b1c3658ed30b5a28f43124edd90e60544427846d01322f540088a4911d62334a2c87e91dba3bc6a728af09dbb054404c846d17aa00445248b6094b311b452c907f16c205444278bd50132027423685a10d8e1b2c2d686250fd23a9a659cb2115a22ba4b599171183a1fa43fe821f0ee62c7252cc46d02a22f54008809914922e14aeb8b6094933b4ca55852d29e65e9a236c87308da1c0c5af446d8e0611b458d4a3d8bbe47b4897876f0fbb03eca11446d8dd21c4c381887308da5a242808b3d1a3e1f724efc5012d11) (ReplayFast.packedGroup 6 0x3b4415c8f89002e4ac462e97452efd0ae604a82b92a7d277e03c80771ace209c2da95aa861b25ac31287190e2e0514439864f0d2a0c346fd92b1263e3fcc4db976f06b23e0a186c96b0cae55a40bb85ad0b6a189438c8717028a21cc42788bd11960c345cd80f113be01f25cdc65701a2193c34a91e923f202540d495750fd227141f684df296a4b2c77c93e123ea45c4abf8ae6938b1ee49b9430d919622f40bb884f0e2625ac32b95691c124ad42d685b501a2051432786950c4a1c6438b86e910e62e0c76889c5061a03c41a58ee100fa138417d959697230ec41de8a94938b193c34a8657202e47a404a8077302a55d24b5c7190e2e27140bb46258e2605dc0a288730c9e195c34a82532ad216b431296a117525b82312d12d0c4a5aac0d690108c4b034489686e917060c3618685ff95f22c3ca458b44861b29dc9658b85184e2d6457887412daa2b646a291a316062a6470d854714f2353c2a295cf2089094e45e86e482ef05140bb87030d1a1b2c83d944b0d8e207c1298df30266026c30e85ff0e6a1cdc2c688d9034607ec0a4865284a705dcb66814482ef21cc0a2830d0a5605dc1298b9b0a4e18942808b83212a518c36385910ebe2d947068b668c4b58fc312430d9736094c0bb830d2d420044475d8610d8d0c36439830d28c6094c0a28b9b172205dc36386cb175a3b4cbb48f4b0cae164495a809b260a2334475896b2902106c65392c31da1329e1e98f03071208ec141496b96e638345bc430d828a2e6c5c8836904a605dc43986cb20fe3b4c7a586c7175a5a140d885912db642545c18b5915e22d6cb4a896b2cbe1d843ea821f054e0c3413893f126ae0a0c7d4430d8faa0c3410382d704665b54706883f127e2a0c6fa4c97a8222c225cdc25310e62e6ca67887304a62e6c57c8ae102ee1b2c83f8161161e1074ab094c49737094c64b8145173614ac28088731e91325e0a28b9b0a56094cb1f850102ee21cc365907f0ca61b1cb428e9f0cfa15e42bb8df32f46026c03b818700360fac9f1826f29263a9c9c98de31a1e58ea5cdc17704d309a40a2435387be39b2141c0790b52024c0c34269992e419a129c177028a21cc12982690a565a8414186c706a616445b88b7727be2df21a9c17704d2094c0a2852b17ce1b1c365865703060d4c03d844b0fa62e6caf243538306214c2d285d906a63256121877886a75a6cb928095004232543a4882b0f7248e4b76428398b23282134c26910e62d7a134c25302ee09a4653881f028a149c91584b92c9a241c15d823f08220bf4916849705060d4a653c25304d214046508c9f8fd226e69a28b588fa7127465342698fa6207c439817704a605145c886c70d962eb495a818304d201ec22589072d025c8c2dc82bb047e17fc91682fd1da20a0e14195a2920f499c8b542698d96060c36392b50b22195c0a28f4b175a518c5c8887310a61694b018ed1120e005c134823b24ce0872483d69b2e4a383401047d390e605dc1298b83028a2e4484a836907e21564365907f089e32847a586570d8e060c9bd87e92f420bbc17c80d10b220b4c2089357093a09c4b408b5916b626e43b08203046624fc4a28913120e013c3e98b432c822aa23e9c82b0af60abc3e949b999421b1c5d685d92e45094e0bb814504a614ac4dc4b9b813a05142958b9b30a6090415d93fe92e31ee4c29425382ee094c4b849b98d962f9c0be91e892e321cc5b48b7116ee1fac3a181450d96574c2808ece8ecb0ba426d425382ee1b2c0be86c717ce051443991e90a0212e4b268df3057602745c1897128c6094cad182552f19094ea31909527e2087c12987650822125cc26497190e61b1c0a28be70d9605f48f484b91be62e0c84a88770bc6593415d85011b3a41fc9af8411115211bc3f4875f27ea2d945b389f314f628ec7dd8b09263620aca82417790e62d7c0a281770a561c4c62086570d2a26e4b508c9f12e255a42c898610f723b9c6598b4115ea2a9c8d58ac299673c949ef8b4315ee32cc5624f25968e2b2457d8cb38e9219824b8c1771372327c0a2852b175a5a8432b87190e2e523c24e89710d8a104c20c838718021de24b8cb5b16c22d74648841b12e202547928539279d327e0a2852b2db526e60bb81450a56195c0688c410d2a1c4c80b86cf0b22327c65989b915ba2dcc57a8aa706b210a47c1c3c913e126e64dc90990e923e0a84ccb7915be10a457b4f83a59620ac70687d70fda2d1c5718aad15f60ec41fa8be2996705dc0a2852b0cae310434a90170d9e3e0c64f80d119665d427c1c7190e2e0514abe80151b3a16e27bed52f0825327e84c8177993e05da312d6e108db4184411417788da05dc4398b7116d22ddc3f586571f0621cc5b88b8316d21d0c6fd8a870d5612743128ecb16f911b62368c9f8a0221cc0bb8b6916e22ddc3f587431d9d11b6439817715c211b4a67887315f20d640a295570cae3df434a80d1161e2aac20e83c106f511b6439817716e211b44398b6916ee466c4398b690fd637ec24e8c9f216605128cdc8732eae2df2859d6fb23d1327e3a18c9f21660a9c2c887d488db051445e846c82ef231c0bb446da8b62284452846d23330bec41148c5a8c654a20bbc7190e2e05dc462957d002a005cb31802113921fac3d087430ebe140432b8f83a3e255a2462c177028a21cc4628f83175a)))) (q (q (ReplayFast.packedGroup 6 0x2bc41af89ad8c4e21c43a690332ac63542465c8f51359189601e862491831c4c59e80fd05fe1ba459688c116b511ae26e84e326c2485c17d81ab08d523063138c691aa240cc53b96c71c1522f64698c9c91731e6c58d48a78c6621bc1db8a1d27b51ea67898af68afb30ac2a2857c8c4b151c2a2931c8af303f459644a597ee199a1a3c8630fa20cb4b18432b8c4e343c2858d2b1d6a30ac84d90b9175e1852186c7431e210b465ad8b5915b21e9455f42b99642338c5b34287914a333c450426996522ccc8a28b14840305ec7fd418789c2052c26e417780a2479a0a2c78f1d9503f607e8703028a1b2c34681770196194a0bbc17701fa1c0c36385ad10e6051483d944b0d9616845d3868d2d9a14040c3977d03921ce445d88d92aba1fa4b8381fda68a12920c3c32b0132213c4ef8b9a81fb0514134852b0a4e03f41438177030e07f41688201104d07f600d93e703f90a1e439814504d214ac0c380fd0a4e14740bb8e6505720c341438829068e5df404988a7057a08fc10e93f104aa584c5ae857915f22da45be9781161d15e69e984a5ab262daa1a3c26901fa061c1868873028a14ac0bb851d0a4e0ae4732850106550a1e13480fd030e0c340bb81450a3a149c15c8e650a561404439832b2efa024c4538877002201dc15e823f17a20e241c7821d27e21934143911c86575ec4b48430d82ee051428e852705723994295809917aa213c04a9575104e0be4aad86ca85730514439907f2dc23ea4bac8ba91be203ec1c7838b04760fba0c3c0fd028a09a429381770e261c5c38c818701e60054427934d1dae033c362817b00fa3bcc100c2fb05f235fa0fec0f3028a44b4b708fa9269a080445c8ba8830f1c6438b80fd028a09a428e852b0a0205dc439818703fa56a46fd41fd82ee0514134851d0a4e03f40c387190e2e14ac439884f012a55d441382f505f60be44ef88bd1196489cbac82b9071e07f42708d7a830f22f498b40fd90e609a428081450a560c340c3817701fa23042938c9f05a30b44365430d830e03f40a282690a4e05dc365817b17520b42129c7a91589061e1348501028a14ac0bb871701fa1c6400a8bd5030e21cc389825317062304427801b061a12645ac85010a560c3435593450e8235bc19583b115be1ff4571432b8a0214ac9a287410ec60b9410f8c39094a29dc31c8ad9045e15dc1a5832b04aa31742e895e28657149c28e834706560a7cab58cb28aef2b243fe8ac4894b2bdc57d959d15e50c365ae86250bfe1ff45b04253828a4d3407e418782ee1c5c07e8719002a2f54389801b04d20514439912d269a2d7c965852b0a022e1431287e9115204cc20d818715b215e47e6418787d62d7c5c286250fd222a420d9341297a47d45078d7481fb05dc1298e6510e60514134852b04a6149c28e850102ee061c252977d0126229c03b88c1061a03f42bb430d82ee0514134851d094a024c0c3977d04a621cc43b830c91832ddc5b48b7d0ffa23022bbc527114e00442958b830a0215dc4148c9704aa50cc50a8cb38af2194a50ac2391429325e13e8b58942b0a7c150834d07d5229e6ca86ca861b00442958b830a4e140434a88a7223a01f4028961d0aee20a418680d11d3d0c369658a15061a2b6a50acef925961d04abc876306f64b1421495468aef3e3c3f4934515b62bcc7ed8b6a894b21dc2bb818710e60514134852b0a4e14742808177094a588c00b936b109e277c3f08bd100fa07f43f482f505f20874460862525b6321c1f6c3ed09b515de43b814504d2149c453807d0d2a21cc295818704a614742808177094a004450a44a597aa5f9c8e385772d21061e0a2826904a6149c28e8177094a1b2c76e8186941f37b42ff8e8d045e2a4cb158ab4830f094c83f86cb04d20514293852b0a0205dc439818702fa229c0d3928711521fa433e88c10c4b4d142ffcea715b5061e03e8a59030d094e439817704d214040a2852b0a3a094c2ff87190e2e189442780952aea1fa450788c0942b447401f8051002e5874acb87e9141f4d1456d8af322e22daa460cb7725762da22ffc7190e2e2f54bf391c71bf615dead392b084a721cc389814502ee09a429587190e2e14048968253118215dc1f585ff0ca615e4507884f254a548c94f4a0f8a0214ac2ff86530af20fac293851d141e01f45d488a92aea0bcc17b8043012a285414d95228bff47e464b88a90fd217fa507c51d0a561404326857917060fac6598b7716d2283caba87e9257532ce9658b8519664e544db8f3b17c532ce5c292cb0402025416195750fce1fa436281af083632cc10f8cbb23ea4d147534cb38ece0de456d457784d223040a285770ca647e445e88a48bff4d142ff48c1828a05dc28e87190e2e1c4c34a88a71752228409988c1223a55d401f4ca7991e2daa62ecbad2b323a5c5668aed152e427ca4f4bad968e2ab457183c9293d0c365798b6b085256d2134c30d02ee05144398ba70b421b1c36585ad256a09a4bac96a1175a3d2c03e8b9b18ba3b4c049823f057a00442ab8f8527e20874b09858904aa0a1c91396ef1052325c9e985fe98bb060ca474b9b81322f540c34269861a09a24b5d499170a2b82312c7190e2e4ac498f8ff3227a45c2186c96b0c4a1c4c0bb8145061a5d64b508bad0cae55a42da85ad256a382403e8a3d0e321c5c0bb814510e6) (ReplayFast.packedGroup 6 0x252407e88770a6d2526bd68224863f05141128703093a233443b871328722df41388b730e922d1c5bc8a4b01fa2cdc41482ff28de1e5462987810a8e2524a31831f16d64ff46e88863095634ac16e8615067e25644c74949844a1c0c5f3930f012a5a6c28f89708e275824112414590ee051214bc9e314d640a45754145844a234446c814516e22df45bb8b0f0fda0a5c87e8af8852f051445d849d16e208944688b7d0e922a1c355829717063b2c5b4414581fa089446888d9028a15f62be89e714de2bb45a18b0320522d1a2bec7130a6e189c634857d14fe2dbc74d8af48afb1d2470587a924fa0d7c3f68795105634845734145917605121a3c6271c16241c1ab9308863f31a484a862715162dcc5888b7916d6374465392192a0a30ac1db8d2b0afa18544c4898d240a440a0a2c49d044a23443558297212a0c7c5378b41167e05145a3431f868e0a5e24e82250e0623445f38297063e10444a4980105f65aa24a4c2250e06553c6d2969a852f1274112870311a22f9c46c809d12923694b4d809524ce090c14b4da585ee1f4a64bc6271a6e1d2c3a68ee1010e3692483c2250e06225c20d8906868f0d1c07e822511b2234438986270e062f9ca319095170631a464b8b6716122d94629882b1a4330ac76e4c97a12a12743b0821f12920c7ca52841092931274112870301320274a3380952d361f4c15b9646868f0894468849d0e062dcc5bc943928de1e545e08255068e1ee464b434796e62de441587950e92518c1a3471393c62cdc5988b0117122ccc3f68c5310562184aa990fe86ab07b4991422590e60892141c6cb0d8e005414185b8844b21dc1124269966e2ccc6c78b2e844b03f44a48f5704d21c4c7328b3d01fa25241128b6106aa2cb431389ef146e29dc578948f18722d741af81b110e21d2c3a68bf1174e20dc7364bf1a0e65af49104ba786be39dca828d211cda2ef41338483022a0e9a13ec83704f92e6e10f9626844b2cf41348713129203f4008822510225e9ca7594790ee10896134912d04d22e6c5c18949174e22b43558224974f03f441489e314d628ac5758b2f0e821e042a38a0f225a2c025cdc6ab01fa25241348713225a0d540088b2d2faa2e0c4568224937f11c4b78422595e22c1cbbb89bf06be0edc11243ff86be0e8408a88f71dc224d40b883fe929309a43898b9b119225242d98bf10fcd25265cd849f12912e6e1348ba70e2609a4b39894986aa523a134c26901fa25225c3d2a9042e09ba4a4cb2d12922d6a134c269170e125c5cd4f1387622b52781c3b115bd3bce3a197e09dc3243467688f51cda045486c4e4d82e2101a5c3cb5f16ba03f413487951c9a2bc459e8b2d170e14dc6348a7f1d35393659e80fd04d22cb45ad8c691056361c629854716c22c1c7268edda1fe218276bd0950f5109a6389907f04d13b4e77688cc9da30bac165426984d22d7a759c2491b270f641c4426984d22d725d7c78924260e7a134cb5b01fa09a45c3cb2d12931d245d7426984d22cf2460c94912890cae19d87f110c509a63ca8269089e03f47598b8719122cb4313844f14ee3ad4a638d930e925414615801304922fcc7d3838901a20f648df8aa284d31c4c19588c104d13b3e85b8c6910c621848c28dc29183608c56c426981fa2e24bd9826911822ae2195c0fd0d562e0c1954eb381fa1aac195427d84ce09f2195c32b16593a5e10f827a9cdb37d45de811523852ebe5d78b3c9bf711c457a4d9d807a00e44ea8a2e9b2b4e5400a8019002e4c7cb318ff30c4e0c344e44d7f8f5a1ebc55b42539afe2ddc1298b669aff3acc7e58ac69af732cc5bb8b670f4e2c82659ccb32e922c8a6a2cb230a222da21aac87306a9277e2118fa28d47119c95a89df0d461612659c7a12ec9306e8448b6686ab0d542bcc87716790d565af86ab01fa1c4c1aa8c1b165a15e40088b6119662d72667d33b158932ce17f88ad0c4e421c634879514ee2bc4839902906be26b4438874b0e9a333c65983bb07620ef455f8ad92fe62a8a667d087106a17a42a391c310ce1e1c08a825f2f1d32ce1af93db090a450264fcaf11e662d6a2bcc5790c4e306c57897cb16b1325e04e86cb0d8e05f46f9986098bb1e3c5ac4c398f2a2d7260dc35517aa12745cdcb6116ba39345ad8eb51736444420d969e97372d845ae8e4d112d0cae1958b5c8c4b19a41cd878486ab1c4c2bc862706aa2e6c0088c1b29f218945738f331615306e2bc8b9b06aa306c8968b06983742545d7c6271a2a2bc25cdc71306aa2c1c2248906865742545ac8b5b24320caa50ecaf716de1d2407e8f128c4b026404e884f1022242cacb939921e50d561aa8a1d01fa3d5c389801115e218945f597a71ea22b62312c0fd1eae2d743ca8af114ee27bc5ad86251b0d28762bc80fd06aa3d5c17f88ad0d562e0c4dfc627210e31a453b8af116b218943a0866513aa30acbb9435596be287438984ab06aa22ec9ad4355a6b6127404e8be7120e114c44f845124ce59349968779012a085c4df823d06a928762bc8b830c4e421c6348bd5212a12ac17f8713120e106c2278b852f5230ac7a18ad8941f541498e49dfa56a4ed2460c7b9183512962a28547114e12921ffc41f095e0b541ff4719ade2370c5e2841f095d1c5e20f8bc48e271c6438b948f0e262cf42bc88c117aa0bfc37489ef14ee)) (q (ReplayFast.packedGroup 6 0xcbc43b816302a239acbe281f100220ea4b7496b08023051416480fd1292089438186ab065e004443b816302a25f147e781f10afa0d7c5948e6b0b42406c36595450e7245dc0c086210afe03fcbb88cf714324c1c12a8a148f5315cc2be82250e061aac07e832f129221dc0b18151119a305423785a12f8a005400b9395130225a401a862706be21c45f8874b0e9a2ef408a945513a915f611287030d5603f4197894910ee058c0a8857315d6275c50f8a5f15da50a43ca931f0362126c0f88c151f9e20a416995051cee5b142be83a928360d34271457d874e33b477083631779059e0b382b126e915ce112870310ee15cc1978011129203f459b8afb168e2c445f288cd1052213c73592b1036207c47e7857d075259b22bec2d30f2a39dca82835f0c4e292c5018a8b074e3b847c6946d15c6140490b985309c22dac1a6874117fa2b222b9c949065e12ac07e86ab02c50cbe4a482250e060c7c19793a08593051411287031cca0b221ffc019292d0e9e8c2834710c10b2607e822511a223640a2831f05922bdc5bc8b331506290c4fd8b0d29e20d7c1db887716860e6e52a8c6120021b7464b42c981fa089446c88d1063e1aac43b81638f8a22b41cd83a716062b9c5318b011446276c313835f10e241cc5f88ba50e961d345de811513aa058c8e182c8874f0a5c1ff835f074d0ffe1db83ff084611c48398e031a4a29542008403041a02f44a643ff852e0e9e4eb8a1f14be0a0c576439b968e2c4459b8a8b1406292c57d87950c4e11c41db835f230648241d0826704ca045c08a910f2066450468d8c712a0a0ffc1a3c5cf0ba2352218fc0fd17aa5f9cbbe92b12f8a006400a929f130225a401a802110ee4e54141cfc7108105160a28b77028a2dc44a4834716f9063e0d9818f2081051643b839b028a178c2b980fd05062cc45a08af506be189c53f8a3f13ee2dbc4388bf120e62e943a5874d177a04544ea816305931df482283a6850715cc1cd874901fa0d1c3d4414590ee15cc1cd831f028a0a0c4e48af50592215460a42c986be241c5854283863e05142be8283272a0b2458142838736051418f857d01fa0a0c1648ae7290a2c022bec573073615f24acc35f120f11c4112870313bd15f607e8891095615f2141c2250e06006400b8282873721dc18f919d028a0894381839b139225644838b0a92b30e6c2b98b6f1f8e2dbc07e8b31168229fc51f89f710831e541db895887370e6c2b9831f068e08943818841161a241e24b8ed2908305148ce857300320d1ca4b439b828a15cc07e8347233a22b435589070bc62ccc5418a4313f62d0ca1e8e0b0e920edc68292050a8a2f9c33489a3022e0e6447f88410735241e25580fd0d56241a682d23f175e225c44a84350dba24325d7c7f90ff624321cdc627240a2ebc2a2839b0cd10c7e43b831e9393006400a801713910c8e55a83d115310c7e2b98323044a03f446c831e983731c470988608647089446c85730646550407e8b31168208945b7879511b22c2c53f8a3f13ee3f1c4acc959174b200c8d94959a47e189c4868c97240a21b42a28624864715cc191834716850c8e2b989590bc6089446c80fd0d56306c1918b0d14c6276c3f687490f2a20ac3c0854519d2324470691110dbe1b742cd82d91e810c8e1918ba512b12f9e6ae92d8974b08943a480fd0ae623642f18c1b1a6e0d5c56f8013247e27ec5218a830c4e026c1f88145115a1aaca738ba517ce1b7468282431b4a225c3f498009b4b189c20d8435071e243467680d1240a266c3238545206e357697786fa9a0b1b744fd8a4315062244a318b8316ce52049a28c170a1646d48b04be791222f9c2514323828a256404d857301fa539c5d287ed112e10cc1128703207623642f18c1b1b3a31a420d8fc707e2224435583231a0a156487f8d218f2a416a682d42d0486303c1c4932b0f863574c0893f8864731a45c1882b0646361a60dc9e316662c045c487ed1056314c76e4be799ba191444c8adf01a2106c6864a1da1fe379a4b8c1e70969256611288d901fa15cc0a287030d56464c483c3f12f8a4e5400a8019002e4a7c0108969006a27243a4879510561e047e383228ae721dc4a480fd0a6e05144838949044a1c0c2b984970592233477692b0920f089446c88d110ee15ce5bc8b7310561e543a48a4b14062a2c5888b470f02151c2b98a0f15f515ce5bc8b7310561d243ca80fd16220cac5a38b370f02292c50186ab07e20c8e3a487830a8a151c3138871240a252c4c18d04828b21dc07e8323028a2cd45b88b45290a2be20a2c323028a287218fc8910af9051618f832301fa22441128703028a0bfc2be8499119a20a42b98b3113ee28fc53f8af516820d7c3138795135a21c48398bf10e9a244c5d382b1090a4bc22b9c31f068f1fb411287032a010c8e18f82250e06051424e88cd0646104420d834716e232445bb4347828a0894381849d119a0c8c208841b10ee0c7c07e834726c2110c36385d52d2e395c34d8959120e2ccc56f8573155125665988add0ae62a9a1a3c145044a1c0c24e88cd0646104420d882910ee0c7c5f380fd12b22ccc5b78b43068e225c2258c1b0fd25a6cc008243012925661128703093a233419184190822069c20d889112b2225c3f4946330023694b3c82432e49256620d8c90920f1fb4483431f863e) (q (ReplayFast.packedGroup 6 0x56c0758cc3142101ae08d801f10ee21d438e806b297a4f0c6df411b8e36004438f40c98192010402883df02b603ac07c8b9309ae3d941a981ed0a9600641a5854d02361264643873310f1046e020835300a20f7c0ad80eb01f22e4c26b8f6503da152c00c834b0a9a11640c388d311ba21e2064c05107be01040ad80eb01f22e4c26b8f6508b2330c064967100f9032628d85870c325cac454404187be01440a081430f721eec2ab811b2eb204745c980c908b2135c020854d19820e2409e8245051e01f426d851b0c1616ec2c340c9819215c4305c11b023e04740a187bb0aae05045c9818907be014443b860b06960c9414d9745047601f4020851b0b565a8a305d0cb0952153c2218417057e0b1c03e80410a3639822b8c0c90282050c3dd811b0f725d6408f811d0aae1e2c1ef8051103e2f54020857104761404a3e93f708ce4ea48658877212a51fc428860b0e0e231495c909697ab05045c9811b2eb2050c3dd85570f72014400f854d0b76161c28d921700fa0914ba2953104dd2e4e1ef80f513b307cc5e545bba8fa13fc2ea85f90b75032608d811f023a05041ef8051019215c42a68587278205041ef89d9179607cc25d49d987be03d409e85888ae3010411d93a92196153c2c3861929fd032608d811f023a0f7c02880c9027a07cc2b890cb0976146c020823b275115c604e8571003e146c137974500f915c65c980408193046c0a187b9023e05041ef8051179603d42c4851b019208ec9d490cb10ee27843838e7c82375d640a187bb0aae1ee40a083df00a2046c92681f9027a330433b4557802201aa08dc1430f7205041ef80510136046c0f68bcb01ea27642b8855709fa2f525f2d76113aa096a5eac1d703b21cdcaee867708b2136c14793f893b3075c2c487b913b2032428d85870c3e17742ea95dd150219da4ecc1d70b1207643dc84d71cfa27642c392b52bba19da4ecc4d708ce577425197188d4718a43138b3a8cef2d745b08b592572363a26bc23b08b24fe2251c41b0ced050e0a083df00a2050c04d811f03da131c6c884a3003e4aba251c14107be050c0f68bcb01ea364408f8051098e026c91e81d103ae032426b94bd0b1609141c384fd00fa187c2ee95dd08264b5c45484a316c1050e0a1814107be014407c80eb01ea04f435180c909ae162c2a681268d47007c11d92291976005c093854f2559135e064851b242e01f41a684d68b13485cac1807c8a6f18642c4414182820f7c1c5853700221a5434d841b08b219de5b092b9113119c62d584fe8a6f01441ef81410ce21a6c29b839108b22782338c7b9098d15be1ef8cc08a6f09240a0869b07be33044f044d789a609bc15144d3813a02641a582a3190e136a25dd217277201f2134ca911dad096ebe98b4882870f7c028838b02860a8c26a84d31d262f2c345887900a20f7c1c581430546134c0aa834b26763304983838d04760cb425d84d51d2636445e5826921961a2c093801d04b63b544ec426997061a6c34581070236076443c8041002223349e184f909fa20a429c856f0bc21fa46538b832572218c13489d51685050e1ef933b02860f7c1c6823b0a6d050e1ef838d04760e2c02881f903da12f426b8e930286056c345826f013a0c9c43c80110e3623320a1c051028609bc04e98350cee155c00e81268a6f0f7c1c5845508863edc22b8cc100a24b846c88155179619c434d887904de00441938bd10a6e128e95c84a284b70f7c5ea838b08aa110c660933b00a20d2c26a84d3002a3a4c6c8815517961864338869b0b121a8c43c85010bbe0044990825b257214da5eac11b03da39fa5dcc3c906ba4a12511d259045244c43a18de91a3a37bc1b5843b10e224347b18fe0943f22842ee873e942b02e40ce8bb893bf0f5c77549598d2631024a4c0fb07ba1a5c9a1815e920f21ac89048c98c522d5a42ac8db114121061ed81ea8f531e5c67a4713871648b407d82f900f91c0e77b8d4e8b072f5c323457f88663d122bec6d519cd15ce577917115ad0e6e2949464865f4efc557431f836e06d41d0431d96de2d9c5998b431de62b7a164c8df299108961af8f1483bb0abc3ea41818bca1f3a0b1c3d92b85051678c8b7481fb2ce4b818b6c815b351459a401190e6089438181451cca077400882250e060514164887701fa058c0568ae11cd60b3c0a881812d21077600882c90e260772164c011044a236446881dd961e2df40b1895915f1059e1da8aaa82c700440a28bd5063900460a282250e0639940a282c90022059c112870302a221dc07e8b3316860ffcbbe849b03e22bdc1af8fcf02c6160cc008f0116cd059e0a2801103ba059c43b80fd16662a0c52189fb161a2d0c57b94f106be0edc1cd41dd929200445bc416792920c7a0b1c2f505f61382008c145059203f44a482250e0621dc19787c50d5615cc0b18e6b02a215f43d48829119200440b38fcf05a606043ca8d9d259606c441487c50d5642dc0ee89e71e262b545f88e7708520dec892892f12263f2475541dd8f2a20a485b81b118d22e9c5f84181844a1c0c7e781f102a203f490b84e109be0d3417882e905ea58641ea93f11776032407f81dc82cf006400a8017272a26044b480350f2a189c1af887120e62fc45d2874b0e9a244c5de8ba7010a12140b34011828a0b2407e89490f52232411287030d56) (ReplayFast.packedGroup 6 0x472c7fa490b8032005400b8eed2d2212341de87ad130225a47b28ff319ae0d5c6b680df19b626d41188f930e8237140d08def21cd0a8e00b8019002a011486586830cf21ba49e58c7700410a6e77696910032005c00a8981007e25a401a90cb05464e7c0088a750c5e008414d8ff306ae0ec4438874b0e9a242c26b821f2f8e3d0c4db81111a9e2ee433490d90dde443a7a1c69b1985242e151939f0032005c00a829b1fe60d5c0088a750c5e21c448587411369242e151939f05363fcc00b8015003200841ab801114ea18bc4388eed2d220ec43178019002e00544c0803f12d200d47c4874b09ae5f1c3dc82a107be26dc088885c89af308c3ca862f19be150c6d086ef1c250a6e00b8015003200840088a750c5e3e241388981007e25a401a83691eca0f4c958829b065a242c150878b1846135c3dc97c719be150c6d086ef1b2b384c4c9c74b2c19135e3c592b11dda5a4400b8015003200844c08969136a44f43de97b11b1e474c44b88690ab2171c0d086d505c6135a485c0170032005410f824923a626d214dc0150032005c7b292b107a600fc7c48ddb05364aac4da42c98c5e57ca151c65b0032005c00a82a3140a008463b86ed0592264a151c8ad002e006400a889127123d0c1518fc512150a8e3dc8eed2d22005c00c8015139241ec50c82a3065a008441687952885242e7a187b91dda5a442ac88ad0032005c00a898112d241ec50c82a3065a0d3401088570f2a20cc5d288671216218c30a807d100a262c0c68bc48593006400b80151eca237c8de82c9193a335c6ca8a189e875f1c77696910032005c00a83ff1f8a150c3cd898112d200d44198c771c7a541437b8e128547006400b8015007e3e24151829f07520f4c1ef821f1fe659f44db4eed90e64e7c7768f41a53e11f4792c017002a00648dd4f1982d65eea779c3a3074a0d8c1b097f49ddb21cc779948f11c221d49ca8eed1e56223c4db83a907c20f5cb768ff31e0304448114eed90ea523c4708017002a006401f94cd273e523c43a9395002e005400c80211dda30f44c9939719ea4e22776c875272a005c00a80191dd93bce439939f10ea4e5400b8019002a523c3478eed80420a7461e8a749dbb18a42888ed78daa190a76ad24f0c853b4e07b81f502ad3b2e8dc82fb23993a6ebd989c89cff3cac470901707ae223a736c017003200549ca93e90dd221dc9cf8e6b98ee0ffa732cf6519424a7c51889a09cc3205497f4e578c62415a71ac83307fd384e08a8bf70f0e1e1441b8f769c07176c39d4de98d223f426e8c0dd0c89369643783c906f5364607d920c9abb48f43028734865f0f441974d458b2e20fc3e7485f91c21a64a48436d87a65c9a0c3ca7300222a3a0a2c6290ef6225432182e7033a173c67688fd00d2249c4b989a91a8a217c071836d028a061c438485f801202e442f4d458c52190c2e785110a06202c0a280e3017202dc43887c926fd051632185cf1f5605145de4d25801202dc9bf903d1a0b17bc2ce4cf78bbe311267ad32b2eb932ee0ec815c992f1a3c3294c158556100238bc4210e2d2f9e5838aa32c562bc2198c33109692f567d980110ced2e4e20b841103a627325c3c46f0822284233bc6770d462ca2508cfb12cd655ea4d7cef52a0e0e92462cea9167521468b786470e672c942888b6a8e3f396c1d2471b88fa2c1233bc6a31c69186658886d51601150612f85410c1720d43c345bb90ee2d1a2c4d35f082515c657b8dc515e515be99c8b0d1a0e2b7a2a5c6972a2d02c63ff80b08a6f2ce4314851b853a2d5a27ec53d0a822e6226bc90d2abe25bc0058514898f13a42a44273982e218c5df82dd04e6557a25dd2b916c10c86383938484d30d5c6094187a2a21d3c4054145a1d60d6c82e880a82873edcc22414183b2046a020c04100861a2c34a869b0d3e0f7c02880c902821ee40a184bb00fa03ac0a6974509ae5e1c2c4414387be33042ab845907be05340a1834b09b60c9419483210926126414d8ef7043e4cbc0a2414381d6135c7b2814d0aae11641ef81430712155c0c38ef70136215c10f828f09b612540a28ba9042f16ac3ef4145828a42b4134976a828703ac26b814d00f611641ef8189226a0a3c26d845907be0a3c27288d30952301cb3f41418192116402080430d161a5434f83df00a2050c1a6834b00fa15bc075814d09ae3d940a08879030f234c24d84de828703241ef8cc1255208ec1ef80510546032422c8043029a134c13741418a3600642a58536808301041ef80f503e639fa064c3df2b86010c34a869b0cee00444f0406b87be01445c382a2808701041ef805102b6330c07c80c9008601ac0a085330aae60d20a0c143306901ae020805107be056c075806b06a607b40218141019203e4661804509fa1b1c0a1804106a601441ef815b01d6330c07c80c900d6010c0f68141008a13f436384c70ced010e0358b93030e010c1a6975500f9010e020805119860f7c0ad80f90a66155c0758b9305464aa410b8043048a152c9e1807c830f0324020805107be056c07c8cc302865fcc33b41438f7219da035c0c9008201441ef815b01f2330c03586050f721eec2ab8676823b43945a8406b80820d4c0f6805107be056c0758cc3023605044d7805107be01041a981ed0282330c5c9806b0239050611d93a9002d047602883df0082))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d0c3178211105220dc0ff846f2a320e94436836106c65aecb06421184be0eec3ce878310da0e8c1cf81c10e961e1c837839d022204548878bbd1ede412a0ffc639002229d446688770dd2046c9ca862f19be353cbe390c9188100fe01196ed007e3cdc4e497b307fd00fe468948e804707fc1088eed2d22217414d929f23f6099c9948f41273e006400b801506ae00fc0119663002229d44c08969006a01d46118df517ee3ddc7ad948f140a2724151c8d11e6d084600b8019002a084450c80232cc63d049cf801114ea3fcc124887724924e544db862f0222368461b97c6807f0a6c94f8eed076e5a42011c29b253e3bb4b488741076e3d049cf801114ea005c00c8015007e4ac414d929f1dda5a440118877272a18bc4b48897086a217452a8981112a1b64486894304e221c43c78a2480470a6c94f885d1dda5a4401f92b11e824e7c0088a7514aa005400b8019054609c44c08969006a201c93087f30ffa24346768bc512a61e3c3a0802311260d441b0960a86a31d044d5894304663d8c3b1887106c62ef427484eb0f0a1e0435d82670bee212a011c4af0682008c1838782854726044b4803507860d5c8b38cdd08662e7452a86d906f24804486826184523d8c438403f9e824e7c01f850683ff3d047a1939e82ef0bd41a8403f9e824e7c00c8017002a07fc1ab829b253e3bb4b4883c306d200843a9885d002229d44c0803f12d23e2420d934123c60dec25784b106f20a7c0688335045205dc4db90d50256078c43b93950c5e3d220bbc1df0032005c00a8eed0422286486581770f7907fe14d8017002a00640108211143200fc8658ff31d02106c7d485bf04c226dc1ec80f902b6055434881fe84c30a6c94f8eed2d22224400b8019002a084442e8f41273e004453a898112d200d41e784af09620cec0f281e3291e23f46e188d110ee265c98b93950dce272431786eb0b2e1aea108cf41273e005c00c8015002229d410886d5140a523c468862904c23fcc98b91cd114a27242278fa91342206c1af8f1513690986776969105364a7c1db8f41273e004453a8211291e1b5c369862910ba09c400c8017002a26044b4803506ae47ec9949167121a250c130837d0c8e081411a8bd70a220454be382a3272909867a0939f002229d410886d70032005c00a896913021b4c42e829b253e3bb4b4883b706ae459c5e2893926521b54502948f11a2037caf08f988423006400a80170f9226841af8f41273e004453a829b253e3bb4b4883b704c218a442e898112d200d4438864318121af435d84ef1dea16442e082110e821d2478d966313920b4c40893208f930a6c94f8eed2d220edc1308f41273e004453a862904e2006400b801512d200d41f887c906ae0d8c1b0864501a2190c6f886bd0d7626d40c884eb0a22481447b8bbd1266249c480816f01c6013c0f181bb02711f2600c87c91fe609847a0939f002229d43148017002a191406886431be226d428897c71e76281422794a3136e353c7c14f3b8c52458a6f8cff304923e9c1c78d5725611f2614d929f0f92337495847c991223d049cf83f105364a7c7769691076e09840088a750c52217400c8017002a26044b4803513f2190c43886bb09de1d343a091670b8237c4bde4261802e006400a8f41273e004453a86291dda5a4442e829b253e26044b483b70c8a190c13089a1176e0d7c77a81c3016a21c42778bf30dd63d0a130ceed2d220a6c94f83b71e824e7c0088a750c52191442e83f10f9212c425781970372098419d83fe84c33d049cf801114ea18a477696910c860a6c94f83b710ba006400b8015130225a401a8f3b04c233b4486892f1bea1d546e784eb24093cee7a0939f002229d43148019002e00544c089690dd617bc9ca8755291e24d415188fd0a1a5f1a3e4c017003200543e48f3b14093e0e9ca82a3291d3cee20d8e819e824e7c283d1b9291d098631486430a0e17043608755016e06fc499893111ea2e5c9028261073d37c6322819d0c8626044b4803512be33b41ab91fb1f5621c410884ef17791f267a0939f002229d4314829b253e006400b8015130225a401a916f0c8648fc630889511320b9c2e78ced121a24bc4bf875509d617bc902859d0f9221c242ecf41273e3d0c2378f41273e004414d8019002e00547c18a0510ba3cec7f98019002e00547408df11941217614d929f08f211ec7a0939f0032005c00a835705364a7c77696910786004453a862f130225a401a88710e961d346118b9711e2045442e4f8385363cec14d929f08de11e423d8f829d03005c00a8ff3259a062403b844d1d013e0e14d929f1e824e7c0088a750c5e005c00c8015130225a401a8c231bea3e0c20d8435086e104c67681611f271b6436085c511293e0e00a801700320a6c94f8f41273e004453a898112d2226436d86d919da3f1c1ff4f77930225a466e835708662e7436d86d906f20b946764f4185363d027abc62f0dda3bf433284f10b393d465f1811110de0d8c1b08f49a21e19a214dc29b291d3d1600c8017002a0d5c1af8ff3189626827a1c8772729242e124957085370ffc14d9395121621dc9cf490b85364e5415197c71dda5a4441988ad0f5a09c400c8017002a26044b48c7711661ba49f486870cf626dc50c83bd1cee2e844d0890b25624e248728ba51c5e3fcc1ab86ad1ada) (ReplayFast.packedGroup 6 0x42bebc98afca15b12ec44a509f8fc2180c3f2509ba02e104a0adc69707ba03e40ad50999e562d8a84bcba92c72175ca32906a8e071eec3818ae5212e2d8a381c7bb07b621d45a490991d26223c55786930d322f5414e8702a133236c5b1509791b61a64bed5089841e1e343a086d30dae09cc89c90890ec509ce3c697b7100209ca844c20f06ae557a83fd2930ef5129e5908b2521ca2c720e9c4170822074c253505b893e127400a50578d1e4e443298fd1208303c40494ffb86ae60f27fac2c7082d3fce4248489116529f653e80f9242e149c32a4351893612641a8402f8e1600ba7edc1cb0e6d3f3e3b9877104963f2e296807c9f931cd498b88a10bba208a7dbc2f9049d3ece4318fb1a57e2dea7b2cf6516993ebe90389f29f4707649264f99892a10427c4c6d516753e0e24a80149eef01e403b845701ea4f444134f6f877a2aba7b2c7a116a102565a68b4f15222d42049c093012919fe08889fc812f0f4c77592170cfd025604b809500293d263768ec29e8b01541504f438bbe195a71cc0791f5238e27a0c6d516713cee7c58b389e4b07e434d83529d832ce436a8b569d372cd436a8b529d031bb45aa4e6d84be383a735c8df188a137a732c5c91bcd0ba6174834e9ad735ac5624e5586be2bb271ac0fb00f937c61af886110c618446e7904522f22e5a67dc6eb2089334636c889a986f42bc87c4c2f978220ac1068c0a981300e401d8bec97ef22c418988b497af248c478816d1d5529d63dc8c9294c318a45304a1987ae23844474a1596422aa47498ac4940b216c25b49c990ea19da4dbd7bf166526d628e864e9357535cbbd961724e1233e04e84a68e2733ec46788db0e260a7443a89a19dee5f424cbcb2b1cb627f24c0c9dd154119663b786589103177c327471399f6328422788810e26177c4b4c87f0c9d232e95e87828fe7193c32985df10a50ffe22788a5089e0f741c580f522560a7407583ff0712086417588dd119e232c04c82cb17521fcc03e809b0b563632465c1892ea2129c20947f3812e02540498eec87ff113c1ff44e981f6194a1ffd3652469095e3029834808b2c743f58b1e806b39545974023974a2f1200cc37d06f2067417391c0802b3bb4b4880232dda0d4494f83cd0f3a00849cf801700320054022898112d200d4865825f08fa095c1d28d1110da0d8c64185c111661e143748663038621249ca8b970cf223c429e97c70d06523a1a8c3ff002e006400a8351140a46f4a4743ff9dda5a4401196ed0f3a00849cf8ddf13910d461ff8017003200541a88a191dda5a4401196ed0f3a00849cf898112d200d43f988b3116a31ec42483bb04be54641d281ff10da0d8c1b092052c1a070c274910f11fe190c4d1885d8daa1be23f9c021273e39ac1ff8017003200541a88a191dda5a4401196ed0f3a00849cf898112d200d445781c520de1fcc1dd825f17fa08442e0886d0e9623fc1d188f5134602d48b786f88fe70084246939e8f931b74672450784be17021ffc3ff00424e7c01196ed1dda5a443ce8019002e00544c0803504be123424785c112310ffe0108f25273d0d461a88eed2d22008cb76879d00424e7c4368e3517f90d46776969100465bb43ce8021273e097c2e083bb06a2006400b8015130225a401a88712a3242943a6874b091a0ffc48c850711e9170665188470be61e1a283d39500465bb4776969104be0eec1d18109136e1a0473643ffa14a5a0c7e2891886a300849cf8e6b1dda5a4401196ed00424e7c0ffc86f10d61e745fe88af2a3100fe3ce8dde8043004453a80210c5e3d0a010c019002e00547769691004226d43a0803f256221c445680232dda25a401a81ff1d823f948e987410f3a0eec12f8bfd06c60d847d78c8b0bea13a4465884a83ff006400b80151dda5a4401089b50e82004453a803f256221c41ab8ff300465bb47fe879d130225a401a821f044607fc50c835126ae106c89e889686a3006400a801706be26841ab8ff300223d14221935483ff1b548b796c10c86142c3ae8a15113500fe00c8017002a00844da8eed2d22008cb76879d007e3fcc1e38357045e35dc1bc87e90836228c469929f04be47ec256827a807f006400b801500465bb47b2929f007e1fa499289c92a3e0ffa01fc0232dda005400c80171cc90086a47803f002e006400a81ff140a008cb7688d10dca3a6c010403f802229d400c8015002e26840ff8a0500465bb401f8a190c5228c41af929f10e2234c3a48cd113922044617845b264107fe776969100465bb400b8019002a00fc50c801114ea18a44c08969006a1b548b7877b112a190c0ce82e70b9e2f140ff89a10776097c77a83f7208a4dfc2f786bc83ff005c00c8015007e28640088a751dda5a4401196ed0f3a1dec8b7819d0daa22541738969130218a432185cf1d46269c676897f125e24344b78753006a0fc43aa84eb240a145c705880b0a82167201fc03f256207fc1a888d9291d0d460118eed253e0d4420d85070866087c9ab8ff28a0f008cb76825f1dda5a441dd879d04f60cf41ff435180465bb47769691002229d400c8017002a26044b480351132225c36c86db10ee4e540108c23042220149db8837220233b214dc3bb04be3bd4241848506be308cb45866083ff3bb4b48801114ea008cb76879d0032005c00a898112d200d41dd825f0042)) (q (ReplayFast.packedGroup 6 0x40640a81010036415c14e4101a25e130c080829d01f6325a261c8151026214c64b829c820344bc36586e9053a567c64b80cf002204043478cf52bb604962618ae4819f2054897817d1c86033c14e8f052b3e325c82b80f123f23fd2067d85f0dd2390c897817d0022320437f87050e02005416286cf0b6a1f64ba88e2b21c6106c6438f9d16fe2b945a490970126033c08381251aa24e2c59c5097a506519a7ced85f225e05f436786e91f39320678e985f225e1fa444b817d083632040ed98252ea200527cec7db1aca1062782d85f225e05f47824f1d90222d82782c6cf226e1f6c20c90e303b6194c336811a9c8744bc0be88151c861f6c368912f02fa204c91597511212609400a4e43b00a5c2a6c5c62718e536160fc869b0e6d0c8634183209adf0d5c56f845922e62d7265dc79d158918ee43588950c761d7a528c51f0125285618d938c91cf0eec1089337222a045c435886d2d06346c5e189188d3f14e429084fe8a970ec41ab815b8872390c44b404390e6056c14e8b511666010c5908f9d14c22dea0adc15b0d3e2d442a5932b16ce1d046b7454b8d2e562c56f854b161a1a7c5a8894900224ce450a88e723f6223c12f83e51589285634b869f16a23ab4008815b0086425c4b4494980222dec5418a4313f65e5c5bc88db001d1a7e34f914491bb1ce439f870d0c411a7e2a58b0d08fa21d4865454b942a21d45a1854b02b6010c59088dd16a204cc9958b67103e323434f48dd90ea2d0cac58adf06ae1a5c021862f10e21d045b387b700ae2d740e5c87507c6072a2a5c87316f60f8c34b80431642237443a8f0d111e2d0c5b795370f1636121eec41b24dd072e0fc94cd19764c420adc6970c9d049e07c83dd00ae2524093887514a214b48958f050719049e0ad83dd0d2e362c0e5854b2032049a749d1fd15bd0eae83583aa8d3f04cc03691ec875701b48f687de80870eac0218b51053a25645b3975915be1a7c6bc8ac510be2d726bcc3570e820eb43c98d7880870eac1f1804306ae3a4c748887516ce37245a14e93875623845ae4d118886315caf3938d09c9010e1d580430f6a28567958b5c80870eac1f1869f10e62dec43a8b430dda2b7c0218ac504be2d9c3c9940f262a2de4761944f08864cd43558a1521de561c22184171f32062250ad0e12ac90ffe1ff8b4287570eac5a88875168621cc1ffcb7b267227721d5c3ff1d260eac4488b0d1506290c4fd8011053a2dec47396051e390ffe4398ac504be2c346f183ab26720ffc3da91fb15be60244ac852916660a743b88b510fd249421ffd339075622445bd8ac5161a2a0c52189fb142a2b7c1ff8b5113ba21d4be94a15876633321ffd75905390eae5bc8b0d0ab204a41ff8adf255628541d5825f228a2b7c1ab8d1087ff4aac1ff8e931bc5399e24b84de9b67115c26d472d8c9e194c9e3852710a51b2614e8969103e1b24099801112d25d744f046c9853a1b241f283db0e5a325c6d9975c8d931b24396423984720a92396c01112d22782364d2b1053a1a3c64b975d111e58fc9e380cb0d92563ca0e980d0a42024a364c29d10ea5d749e393d712d20044470825b0a02325c34790171bca4ad436386e90e5a399c3648b7516f62db4593882b259d4ad68358df30bf20144bce4de5a8c642546f252b192d20a74958975d0a02518c84a92b51bcb2dac6f28b78a56b25a4a318e36a563106c4b49463112e25a45b052af959e11f4572496992d20a72954ce6916b54a965ba8ae516f64aa45b6529f80f23884b704387835a0bdc1c3846292d34a7c6fb89692c7e21fc3294969a53e25a46fb529fa54a4a7c46d8b5aa54b4a9494f92ab91b62d72952d29f10fe42a4008864f0a024f1c0be92a5280e1fac95d52a98f4a2b2a952c52d18b24fca94fc29d001e229434b935f25ce4e5a192c32504d94a4e5678ae51f8632ba267d3d5099e4e8a946d7c916212ffe5ff8aaea50f2a5455792858d622a5a938c84d109e0052933cb5916b61fac5ae5259a74a1ce2927d72f2d4e2b3a909c1751212104c0eb86788b2f165c9ac5209a596334a8fad449270d47c655e8629157128c65818abb14622bb2890c86b0c5e2c648908abca3d32d243178b56a3cf53bc59c4a4595ca2db457e8b13148a2b2a8f1cb0508ee2bba8f0c0cf0125471e24d84e0a3832bf41ac8ae49193232459c50a7a596371a4bdd0a7169917be2f782af129e25ec04586f32d7d46fe03c92dc882b226435e841b02c210528ddcc3d15793b1e763834ea36b07e434d873ea3671d34438820f0f0946ae5908b1f2c1e39a28cec3d92d6d466e46f88aaa327180c8f25179803e53b28b5c7710a4601f28b0c1db023545164398b7aa13346e42308c59239903be07780928e1f1c343874f1789be139418d834e9dd34d7c808470f8e1e0052261cafd0ea61f1477487710a5a3c5c5c086530986404278bc773043e45145658afd1e2e2abc84c8b13077e307278bcafd08521dcc10f91451e2e2b2a8a2d1450ee21dcc2968525048e08f403e809301e2194a8a2cafd0ea61f14774c7e91dd245c45c0513da3ca180c3f040e7827204ec05a80e6a26b46541be91a307020d742189138a23b5dd457251018d1a1a0c5ea50f38f1a20d4b75886080474bb491f8022a19727745a148cf8136233a864cad724a22b4a859cb9d1609142647885091789) (ReplayFast.packedGroup 6 0x2748df86e90df6576c85744cf94a2106c0d5868909c6223426784bb11321bea267c4cf0e7e17ec39c46898f3e0cb41a7809d01321884344873f22921a143904689aa26452cbc5446b8a661e7c02b846f0afe21cc40a912f102620443f4804303e60f8c344889d14a211ac26f832d035a46c48a5951294a32384a7a489d87c64d8443e8f168d1315fc1f1912f03e614cc02b8eb108de005c4398201102a204c79588751dee55bc9b0889d09b63a2c1a783171e9d14ce237857f10e6080400b87b514a21a2479588750a651a26100857f08de1ed45288873002e3fdc34c86890a653fde3da8eb108de15fc4398201002e204443a8a5123ce14cc470888f03d6431c640d43f19025304566857d15dd14ce299951294a344bc40993611cb2104c7a3817914a13ac64ac8813225e15fc7d988730402005c0c688110fd23ac27d9c8e10d1e381e0fb8e069d632d845b18abf0f3e3ac4021887528ed3ac65a58a3713de29dc246848f112a1b647588bc5218a2e5a758c339229515fe408887304021fa475892af1e76448c40888730fd2005c100857f1d62284499c846f0e3620cc23e8b071f6647ac5814fb3902a482c72c90569d634a447588acf1e522ad2758cb9d252515fe6678eb1252230fc5728acb16260eb42bf4f9d9f3622ca758ceb11e7756345c04eb19d621c6c23e925116013ac65728cdf96ae3cec5894ccf93f6290c5418b7916f6010c56f8aa92672542c586499b8cce337c0888a9a913b06bc9eb8154840321cc1004659ac222ba2100c89d0402529c409980900a648ac00b8815225e21d44cd86590cee303c2378b8708260b144298175002a2e543b7876b199e595c38d8db91c871bb46cec47d1605333e34c861d0b1d303e50a8c3f16262b2c5578b490222097c75883a4942b05ec5bd49df8f32379a32cc0fb0d1e19645ca499b90260804408922b16c2005c89787e91b2242b244ec201294e204c9158811002e44bc3f489df07ae3a1ca7e84c311c212ec43a87db9dee2254beb46fb97022bec5648aad218e3fda2d0c3a907ae3ed465f88950df61b545a88abd0f32168237dd651181d16865a88abd2bd22c121f6cc3f074d080600b8815225e204c40887e90402489c3b796a129fa529c43a867707da485c9df84c311c23bdc25d889530062d1a299cef72bb5130e2728a1509bd0fb65088fb5019e0e9e43a817a8403529c43a801707ae28447da80cf02f7432c5a840cf9066585a00bd12f002e080406785332d4203ec3b7915f0ca5033e3f4912f019e005c10083a70aae205440983ed0b42130c0088897083655bc37486cb10a605ec1c78243012516861008011002e033c89787e9112e106c6c891792ade1ba42d085759e5e1b2a261c51f2df10e9e0088811019e5692197c4291139080640880cf0fd208045bc857515ed08064088017019e1fa4008962515fa5e4c5c04017802e204489780cf09860cbc00887e90fb6024c0bd80f10d96194c37487270402106c44b8c7717010cbe3f48b7915ee45c444b8adf0836364200bc1010aae2044067881510261fa41d3801716f22ddc57b832f0aeb45c456f432f8752333c1e683d1161a4efc5544017802e04040088811019e0cbc5be8a4716fe2be459a8b4518ee42d437d44838f321e5c56395c316450cbe1d380170202155c40880cf225e205440987e9065e120c6ce8a2a865f0ea40088afd170243f48b88b1315ca0cbc889448390665c5c4198795031a1fa444b848313ae297c5758ba518ee218443195851165120e3f4889510661e5483984830b922182241c8330f2a06343f48575191242dc241457590661e540c687e913ce29bc241cbc510c242d445890db11650e9e00b81010022204406786ab225e06343f4848300763e7472183a7168e279c5a48a6f168a2bb43ca8833116231c45d290730ae90e9e3f48811225e063400880cf0202005c241803b1f3a1aac1d38b7d16fe2be4419826711621bee54389ff00222dfc37b86f51bea2fc21d3c62718d20e9c57e8b81030e2e948398bf10f2a2f144cd898b212e31c437d81c30cd25a3c7d95097a066357c2a38fb38efe49921d3c62718e600ec3ca8833187e31dc85b83a710c207141878df513120e7430a4f9d93f63e72241c01700222044067912f031a1fa424189fb14863e765418b7916f62ccc57b8897112a10ac36e8ced1fe62d0c6c58f231c2e37d200bd12f2c361bfc00b86cb0b6a3cbe0bd8092890720440088101019e1aac897818d0fd2120c721cb3515d62cdc59c89e314d62e244198861112a41cc9ee44838fd22044897818d0d56004406781010905321e91480ef0715120e64384831702431c77a4483a52a293c5bf8187140e1e541af839f090a120c5f88df5106a218470fc5e70f0d321e4eb8a5f15f22bec57e8795106622c47d99223112e2e943c38e1f1165303e57591e71de91f6e00b810107db004443c40178202155c40a80cf002244bc40988110fd2586c37f936926261f6c365801710a6069c0d1930d11ca44cc7218f0507da090c643860d0e6e1a0c60743ed843a508c192938307d93c1611e95b89c874c3447293bf0d0e1cdc3068621190e0f7c5e54c87a9965174bc590af2596321c559883326ed321e3588f2f1561303e00f8c0f22f24ef410f928728ba53ec9658ef91ada5142640d2851529130e2da85252139))) (q (q (ReplayFast.packedGroup 6 0x1bcc24088b4a1671d0443891d306d6225a857c75922ad42b669d86431f5644ea853c1c11169425e3b9824b0486415a849c4c3072142063d88de69ea303543234d4b8f3223565ef886d17f90a6614c8af7053a2bbc439887515fa30f4576429991aa2acc57b879904be424c4ac8ae910e621d457e8aed10660a6246acf5111aa0f6c56683e507c22a5c5738d4b2d69235684b8af715e223544709080a12f424c3db888f0d1e2bc2849c873289e2bec84b8af12126427646d868f19ef193c4528cf71141425e14e8aef10e62bcc5758af1212e2bf457b944f10662bec46d8c752c2d425e31490a6a1272bdc4399081819e2bf27efc86d0efa0e8a758c621013617ecaff4c1184523ac487548cb90e62bd47ef887715da0044577862f0ab2232c84c8bb3a596382a465caf515ee20ac57987eb15f21e84a4988611196171c0c58c0b10c618545d98c109fbf21dc4398fdf15f140de0d68ba89fef37bc7844fef8bee0c1c6fa47a38f4620041168f9e9f6716ac0594f8d8c521af435d8d2502de021c2ce4f5190ea2bb27a7c87715f93d1e36f8dd09e53218c43287ad0c293c7636e96cf1a912f1e73197af178d3bee400842f046243ec5da4e178902385a772c83b08fe22ca0a2c14522dd3b1e1ae80d906f93ac6435886f1ed914267de87610ebe08a42844e6fa25e3f3a71dc82b2221384e46c91b4982b0d7c47a88f11232411460a4db3a06e145a6cac6910ca63f440764d45adaa5eaa667c1171c2531e67c68c7884e7019c13948a78c62229a640c8ad1b7130be436968294a31d048794a4b86d23bea4d0c0112c71120e3ca848291971e34617489d8e82232a13ec7a12171062e3a48d44830b1e3413e40a180220282079d31512d1024e079809282f305e4049417f82fe024a074c0e9012503b6076809281d703ac0494103830a024a065c0cb012502ce0598092803b00740814189803a062200dc01b03151f6e00d818887970f2c8a74663957a1b5455c45338c322c121a8caa915322a4c7968a9681e320440928b7d06a2198c00b8b55166e2de43ca87e901e222743ed886081e320440928b7d01e20d445888017225e06343f4887716f21e545aa8a8b1496280c5c0978529a243142998862932f18a4849466390220d4433189938cf62d82331c35101e2049489788131022193c295887711ca2d840d4d13303524962078c3511022205489788130cc63c7433d913320f63f443f980f1035a381c04988d91fea56923edc8772f09198e4088b61102204945be8351225e198c46c94d110225e145c08017225e07dc59b8b790f2a2d545458a4b140606343f4846f0fb62ab463b86f30de22184431832d24462e5c44e8bc506720b7416f8ac913262b8c1e48ee493270f4c6d9489d8c521b4c2e386428fb72044bc28b790f2a20445c08687225e07dc5bc87e90df722c473788608cc707dc5bc887717025e143ca87e918ee1ba437d43519e3a20445a3812516fa0d44556801716aa18bc5bc87951516280c89787e9187a2e0461183bd1a9e04446d086e90dde19a45928663162223643ed8829106e23342378f508fb707dc3ca87e90df72184306873a8cc72ab40888a8b1496280c0c6907b1de62cdc3bf8ece86a320445b08811168e005c5aa812516fa44bc40987e90cc61bec1a8869b16f22d1c59285430c5e1e545458a4b1406264c26b4351820e12ac0fa8b791516292c50187db1e4a2b241a8815907520f54571811704be0d5c108839f053639c21a8cb790f2a30f45c088d9236a183430e886906a20cb48ed47db96f2381c46c8c3d17011bee4088b470df61a4434d8b372d1e2c9237dd12f03ea20445a38b79002e2d5437d87db166e30f46a88b810dd2222e46c87388fb703dc65b46fb968e18bc6d08b248cc707d40c687e92b3e2c445bc8b470f2a308c59b862f1516292c50183b70afe3b3c41b8919120a1bec33189d50efe3bca331cc230c5e198c6ca46fb876e1e5459b8129168e2a2c5018d511abe55643328107009a1a6c29c84a51aa62b2402890d32102055a2bfc6ef0403045c6a84125802e44bc40887e904020fb409288750fb621cc2bf87b70df63cac8648b9d160a186444a46fb911a227444588e1199e1bec4c0ccab1605223659c89971651222e44e888b111a494459d488d88de1bec1f081f71c6e137a445c89d111a222a44ecb570daa4472446c88d13022a7a446d25114f22cea445c68915c91f6e25d88730fb51c86c1f8b36824b21d41f689590f6e080400b8815225e204c40887e911163ecc34790570ca61fcc43981ad1fea15fc39081249117005c43989a08e431bec56a8b9d16051bee6dc86ed21662b5a2bfcb7917022d5461e8b468a6712046e144cf80862aa2235c0d122dd0fb6408801710e608043f4846b099e14cc4ac86fb002e11ac1f644cf88d615fc4398811002e080489788130fd2133c7d9853307da1bee5ab925116711a267e188b28a672b8c7948ac8899f21cc2358b63116a005c7f7446b9022005c758846b09761fa4ae6446b899e11ac2998eb108de15fc4398201002e44bc40887e911c221d40fb868923ce1bec64090ae8d13205440993611cb213847a3834f231e0c5ca6987e6899f11ac2998eb108de15fc4398201002e2054897881310221fa426793611d8e38ec44544cf88de294426794f503ee3c5c445888d069e) (ReplayFast.packedGroup 6 0x29163a9851b164e32341d549658ea60e0c43a8b49164e2b2c3d895088c071d4c59382c5191a509a1c1c6030706236c6078ae516da2e045bd87fd23a6087c44b841b30250e0e565860316da1d041c18ae504be259443a89c105320d7c522829d119221c2522d60525862aba4e0c69907ae3a1caf384431a2243bca9a84171f3207e407f91ff138200524b2ca4516f6180c5b6838315ca146c98b8b810d323ed48e9821f110a25949168389035a187c6c6960521f136365bd8b6d19bf0a7459c8b810ffa2d5c36a8e4a981f2b2c5bd8b6d25462e02522c69902a628641c18ae48c071a643da8603274e4b640a946038f6a2b2c4708b1316f6146c19e879907da1dcc10f83b322990e0e1c183e717020da428d94e907da1ed49d38c9311c2168614e8cde87cf5b4c28d438386d20e0c5c088db0a364e9c8de8a4487073ed414c8acb07064e9c5b68385a5462dea179cf2b07c607e427184df27aa0bcc03e81ad0e7e46c42c080568707238482f41eb8fc21f9430185b682a7168442a86990b42054c30e861f111e21cc607829d12b25d7464b851d03d64a34a6c838307ce4ac40218b9f14f628ec4f99796870713a41c18385012601f46ae8f8f2c7e59641928e829abb3b7c42b41eb8a363ed40f5922b17d2489400a4c0f8d3221d42d081530c3a187c4478873181e146c7da81eb2456487c912885724761f7c8f2858a981f21cc43a8c0f267205ea607c833181e1c6c4594c0f82a618346078b1115920cf43cc8866981f21cc43a85a102a6187430f8c0f256247acbe98a310ee248ac95591e5244a3632607c87310ea303c4ac91eb04b5303e8f58db5160516862d08699111e4b1c3f481530c3e21cc0f58c0f1aba4a44c248b9d2519357643992dd2da64d7c41182ef170e54e2007c00f0539303e43983ed17324ac495086b1053116863f481530c3e1a64447887307ce21d4b84873d12b20fb414e88250b42303c17782fb19c11cf63f4881f104e01dc17c82ef05f60e3c39e84111726074c20b94691472026406592d503111cf614c8fb5197e43f494641538d32223c940873d02a63572940c699111e4a0490f92a4a5bb500414c52a590e61a6437492a5111d4a0634c9280a54b32040f552818c0a1a6443a923c9abb21d46ae4db596523e2c59d4b999b6a18e45cc92811b6a2e6495286390f6a3cac14e8b4aa54b010c6da863917324aaca53829d15ae2d3cb198b04a5030a745aa4db58f6a36d4795851b12b2451479accaf160136d64ac8b2c9733146c5cc80430f6a494c5b08f2b28412e668a287b516b63cacb3288b28a372dd45bd914517322db43a1878d0a362ff4565451b8a362ce45b1868f254a13a443a8b990d9247a46da88e110be025c79a807b0dd24a026dac51b16722d8c34792a509d236d45c08b7516f657bc6489415083601f4bae8653283a148404952a5973236d428d8b3916c61a3c5728b8116f62dd4b198b1311c25f6c3c58b6d0e86451443a8b49254a311c3dd8b26850f236c84e975d2fba0a1a96dc8db2eba229442a85df1f512e665b18b990d9a146c59c8b630d1e2e6446d8ae52fb61edcc054b998a362ce45b1868f16ea2dec5c08b9915ca58cc58988e12fb633d4b1b887523d12e66a53980a821f043c0858b988a37146c5c08db596ea2dec8a292db164e21d46da8b48a5b71c0cc0552d994322b9228dcb7516f61fb431c851b11294b165a38d8f167d4b0e9728b48a57f2d444168b4e838f043c0e352bd96422d446dd8b42a28b4514439977aa56b20ac58f5145aa6e451294ecb7910562dca28dc6d50a354a4e5b18dbd174148365f497510d961b3c300801497d3060c5f450bb813a58524a4c45909860e22421d0b91bea210c85d4675961a0a745ae868f129114ee07280070ce913be29d84ef21ae04b42b251f38dd61bbc48c4b8598aa2e12635cc6b1f4b316407d8461241931ae8f98fa518d547ce32b8fa58a5a5b82779cca11b223162641c8011769286e03d881b25390cc6949833115c62ac47d28ae114362b6456788d123e61b948fb4a1b94b6274c50d821125710cc65588fa5152a2b3cc16833115ae00449494331959e097c52d89d306622b54088862f0cd246fc7794331959e0cc437492b519062b92198cae1257e04340848107159e1e7412f8a5b13a6286c95e8a55073e21b41b0878517fa14e42fa867906622b4c33d8ad886630cdc36a916f1f7e04ac19852bf84be0e9495ec877255d4ae643b8ad4a56b1c2456c4fa59562097c54a8acf305a21cc43a92af1f4a2b52958c8ad25254aaec05883daa7211f441e9664a50f1b6c4865285906e5d2a940c07d0e6a176c3275279a5022d0a932c3ad07722a5292ccb1f1b462a9a905caa101be2caa8fcc6b1159d476e861875ea37f18bc377810f0ccd051636a8144a31f150cb068da0a2f31e141888780a2bf1204c2b413382665d728abc7fb1a6a30948738d189c7f1b6c71f4495892a060c209514f8e2a1c4400a505d86c241728a4c6f724f144ee34e81caa2571c3c46641d1a25607443ed512b819a07440c4512383e2471a88ecced016208c43b34fd59946211c7ea511380ce17442e485091f025c422b4c5110f4e21ac3b18ce3045e08c41148f69120233b42e885cb0c9615a406f804aa1f718fc0f450f3959a0a6457c92cb2b61434e1d88357214943264238c34a173)) (q (ReplayFast.packedGroup 6 0x441df842911322d7c4468b59112212ec1d8842913de28dc44c86db0c7245c42e8875706b230741bd82e51d4624344a789251d3e21c41e0820b015614042958b1b0f9614ec75580491d0e3c6a3e5cf5b0f96366274fc6b51ec6081cabb4e8789ea3a0a446c011111a2d2a6fec46f20065a726cccf1b080d22361df875708520d648b8889921e217445af86db13de2234486426188520d641e1826119e522364f78a370762475c130d20104c10efe43983be87830b949cd8cd4877f0f041df888c939327241df842910e62d5c3bd8b3893930f041df8011111b2db48b8869d8ffa2dea1e0c3bf07821a74008829d0d1e2d8a34ec3c1077e21cc5ab8b630d1e1a1434e8b390daa5dd21e0c3bf10e6049c3db97db22e21fa43b9821f251e2c4c4708b62877f10a41ac83c1207e1a3c7e6903f077e23841e0868f08520ea4447888d090e5a74153917129021fa43f287e12eba04cc8c9488d8d1e23841d4888f12b21edc02b81cb11190efe1e0903f0d1e0efc1b48b0d22e21ff43f48b091fa2272435887b70ee6493c11e838293930da460e821f0ee61edc8fc488d86d249941d78a928eb702140b843c1853a0f047b58b5087830f041df842906d20fc47f68b01165e22b4448889929f612ec3db88751e5622321e0c3590e82272443843bf99ba11dca238195173a1744b4e835920021d5c21483bf004e02dc751890d19da25144a78925125e1d6c6fe8b9f1b3237b41e080e525fa18f40b88085042621c26ccc2071b3208d26fecb331f22133a6ccc47706d20fc41388f2d2bed1d6e5ce8cdd0ba211dca23819506b240043ab84292d3a0efc013890d124a3a8c4a28ced016e034431c8dfd01ca0f0460e82070f8e08d466a87fd148640245a143bf86f60dfc1df83c10052081c2678ea3173e20f23abcd9901a22a0c3ab8a6b0eb62a1c8b887e90ffa29ec7438c1d043e1dcc3db86b114153a1e1d78a530d2e194a6ccc75b150e10a41ac837b06fe087c54183ad14ae21cc54790e514f645c43db8d988eb710a41ac875b01a256c269fc7fd10d11d6e02e80590102020c02d807f1a7e61043ab8a6b22e2194c32b85011d0e30743ad8a770d1a42fa743c6530792294c74f868114ce1e3cb994d3fa2e21fa41d8875714d63074055821f0a0214ac3b9878b217d1d5e3ab8d96941721cc54747578c721b545398757053a2a1a3abc42906b21d5c31e95b08eaf0d6421486d522e21fa443d8a7310e2282c06c837f043e1d5c53d85571a7e1dd2505c35910e245c4040807f00b2282c499894b02e2084cabb4a0b86b221c450589c313a133563ab8f5c878b0f14214835906f6034481c90d519aa34047eb8a2b147628dc01e8e832106289a741c7b30ac913b62768fac9c972f142e285cf1c871d5432448419082049a6e3c103082d36d60938acb078e2dfa6c6c3bb159534a611487629a23097c1d2458f8d16155c2c74c0f892656ec2d696f48aeb15d4c00411ba036046c3634b998c52371a50ac747242125ee417827c907b251411a47b591fa243449a88f509d61d523c9cabd15ae1f1c57747138ff2455a2bec2f7035a01f22bac23d048e15d403e43ed981e22c208ec11d024e0fb463b8875053a28521f6c0ef2ec2049c08e928d053a0fb452189fb15062b145b38b5116f21e4c7fe87410de61bc436a96c12dba37d4b6f8cec87db03bc093829d10ea054e12d897b0dda43945aa411d81de049c0a9887511c20a7463a89c104b60a641f6897b0dda04745aa43ed9d86049a0a9c0ef024e52e443a829d0cee054c2678ef718ed054e77b8d4f04b503be09387b50e2603bc0a98875053a0fb477b95c487db1a6450c4153853a054c0778b99024e21d441e83ed15a62b5c984925087db19dc1ab978907da382c5a043ed86ae04444fe8e0b169d05ee2678b3316a215f45a140ef853a1c4c0bd87b507ae48a41f687730ee2092c294851f242e03bc03e417b8f6a05ea41ecb5516f22d1c6db8b728e271c4c3da829d107a05ee092817a907b049ca9b883c8e270a743894cbf95522c34b158b428e2721d4389483d907a2f6699c88b28e27049c389953717b2303e4598beb9c861c6a50ad33914292f6638983e9024d28865a786d51661259630f85290b1d1c4e1f687b50ee61dc4125824312ca14a403e851f119e1c4c915817908251c4e0a9871292cb0a748f296348e270a6414e8127197e28447ce8de3084629043318c6082f71dcc3b88a350a52147c0f5415390ea0a740a98ef7024e1ed40bd89650e260fa24b2d7a7102228d43b8913d0fc91c4e85481530d9b417c14c41538f6a236c510815282f71ed4389817b17d625a20bdd4b90d9a1ed4389890710ea049c50892a902f5241ebd3881125ae1dc48f285290a3e02748ef81ea824f049c5b147b18ca6193c07b8ba926b9182e280900681df03bca9a4127824e2dea27dc7790a4a024a1c1c0ed0ca5049e1c18b2712ca2db430588751692150c28d83ed15961ec402b8a8f140e293c12f8907155e049c88a874b0e9a303c5898fb51a5211bc23d84790a821e1c5cb882911e21f7c3f08eef01660afc27d8bd8991b24ec0f34c0f8d1e072a483cb49120e303a305c87517aa0e0c593860b2ca9303e6d18b488c170e0c02b869d10ea072c5938b490a862b2c3d88a8f140e293c589911510da0ecc12f8c2f17be11ec23c860b1231) (q (ReplayFast.packedGroup 6 0x34c5238b6922a25c6a0a1c35910e245c475787c508520dfc44c819f0ba2009c06280370eae050c51d8b6d24060b6c8008407016e1d343a588f711f224d4493894f04261dec0724143885222640cf91710ba2009c3ab835921e243ac47e8ea3126a249c4a7853b1d561b5426c40c5806e0efc3ab842906b245c444c8c9123961744062863902861aac36d81951bda0dfc01380d1178a23f47518927129e14ec1e48a4716fe2d7c2778b4522f63ffc4ee4195828610a41df80371922472c44c91710ba21d5c36d80291d46253c1e2816d0d6a251447e8927018a18e43fe835906d20fc44388cd504e21f1ca2e905f149e36d45b687af1fae0dec27a84ed01a214ec841901d164d050e0628639085222648b885d123961d5c0a18519005206541e395e2832b050c28c91710ffa10a444c91cb192206520a1c3bf22e21fa43fe84291132031431c85d123961d5c1ac89ff16a62da42ab9108818b1d5c1df853313fe00dc59a8bf1122624bc8928b7f028610a444c917106b21f1c062837f0c7a036426c88710426100a299c143006e45c43fe91cb0852324444c85190b262ce43e38195818a0654abb83c5040e3f9c4a540c5805245c43fe8429113217448e58c910eae0d6447e8ea3078224d44a2894f10e208d41e280c50a65164e28c802922e21ff421488990ba2472c648875706b244945f88ea3125e244c4a283c509b20dec1e38235000e14ce103947089b34494214889922e20d6431e80d910e205c40de84d88a3310a401b889922e217448e58c910eae0d646f6837f0792009c0cf88fd1d46243449a8927129e14ec31e80d910e213641098a4f13a1084e244848b0426393226cd69d288e1d6c109414388520efc01b889922e217448e58c910eae0d64355877b0db63a6c59c89e3145623f4751890d124e253c3e380ab1bda0dfc1e4853a815710a444c86db22e217443ab83591d3e164a01bc757085222441ac8011111a050c8b888990ba202ac44d8c43183a0dec26c82e511fa3a8c49a8945129e00dc299826119220f1405b851902e21dec35a8a2b10e233543a58fd68a33021423a8fe32d3909865a8877b166500de1ac8011111a050c055889b188610a444c84d90eae45c42e88c1d05ca01a44d4890d0c723f8401b8a43161a1f2c130880a806f10a40a1889900222234055889b09b21d5c1ac8c4322e2174460e82e51d46253c6488037078b10a41ac84032aee0c2c7f14037828645c4008888d0156226c60e82e50852226426c8359188617443ab88fd124e3a8c4a7837b0c72324429d87fd1fc2251403489730d6a21c466a820b0e963c6c28c80370789226e214889911220f0c1e4853315321a445c240ab877e050c58784710155164e1e08870815722441df8143002245c45bb87fd16d20da41f894cf0fd25a7415387e10fca21348f294990155050e1df815100222d4c44688d911220d641f8814310ee2d143178edf16e221c43a08b69075e2aac2c9846f09320b3cb4e870f109a0a9c6fe87e7102645da2c9c3a911b20da40fc84e309be4f542c9870f22561cec39c884d0d3618822c9c34b075a2b1a0a1c877028513be8998e9a82870d641df81510022366460e8011077e05445a98b450c5e0d64438820b16e22ddc4ff8a470eae10a4824814311360b944018bd71e36100c67d86bc828705441df801116a62d14317835910e21d045b4842906f6034460e821f111a0fc474d9083164613bc04e884f0cae4e2c8f28a2d1556015451c87e702861da49808317053e2b1a277c3bf02a22d14214801116a618bc1ac88710e822da4446837b01a23a6c8418b230a86236438783191a162aaa0a8c88d11b200443ab842906b234741d88c43183a0dec06881510e1e13bc43b899914862d445a190490c5e21c4105874116ce164c42688cd08de37f4b4e94470fd20b5c6688f1a8b272d443178a43043e00540f889ad11361fa4172877917ae47943f282a70802101c8228f1b0dd6164c35d49ad8daa1cec39c8b330d1a421432b499986b2310c8e58757085222648b885d109b201a44cc837b183a00444d68a330dc22cec06c97e10e96027c1e049ad8852472c44c84d906b2310c8b885d10eae23f4493837b1d46253c3bd853b21aa243460e8c091d3e21c4105874b11e913be44681510e1e10a41ac8d1d07620dec0688c1d18862364008875716de2d3c51f948122e222648e585d109b228847c8890d2106435474f9133163e21c45a087ad041613bc47a415188520d644468d1d07620dec0688c1d188600443ab82ff02a22dbc5a78a3f290245c444c91cb0ef6174426c8a2111fa3a8c4869083124e253c74f8b1f1fc614ec438840704160f0478d804909ea13b4741415185fe02742148359111a0ec462188d900221d5c427815110ee1ba444c8fed0daa26b459d4fed802210a41ac91710fd21f7c8f289f101563eb659987fd165d3e465108319154d34761d88011085232445a88a4313f61f2c60e4baf8c5e284e43b8b428f971d5c214917111321b6c3e58bae8ff745c431c87fb0852347444c85d10eae0d646218c1d06f613644f88fe101a22ebc2808f5b0ca6250c34887cb000a00dc50983c504691f2e2e8875708520d643e58e9f10e11f2e3a887fb0f953d7643b8bd49e731d0459f4edf802236666cc8b529d0f1b545974d999e722d12446c0111696) (ReplayFast.packedGroup 6 0xe4517803d09ea290a14ec70b03dd00f643b8a4e80770dcc44c403989de28dc14e8a47007200f401d8a270a322754515403b807600e401e879b0f0a21ac6d04519853a291c01d803d20f6383c51d44f5807600f43ca8b8e853b0044527803b007a0a7451b868f148620cc27a8786801f0a7434788db001d13d63c687971476310451344ef946618bc843442986c2605a1ccc0590de21bcc928877b05ce1b545cb8429086e44941cc442980b224c43148e4a8733016417386290c8619142e7819d178a469c1cc86f30de22e5a1ccc6bd07ee22d20ecc68d2e9e194c39f807d01ee4c2a0c3c0591aa204546c588b517ee0e64664417f9e5e47820bccaeb15f61dec577413b967e342c55241398f161dc45c140c9858e0afc0bf81750b5601f2054c09903a5029e7408b46814b4b4c44a40a38ffa2d62041c6dd1e1101660518059150e2a0c0418a8f1fa61e343cb8a7b12b2299a051c059150e0a745398a83014629bc02c8a8710e630f454740a380b243b2041c05910e62a1a040c6570a5a3ea41c7405980b2297c0418a6701022a3c0c38a5f10ee29bc31780a314c600441af851914ae382c4388a7f0e8229ec3dc95f1120e296c0a88a8a814714cc4df40838b2629bc43b8a8f090e1e6c2998ba11dea1dfc214407f80a20f7c0fc8f25249a076418c405980b211bc03f8a63092e2a3c040c5371505016602c808114de21dc5478c3f1505020604085330a32295c05380a5096a298c53b85a109de294c02880c90d36330c52d8107265102065338533014602a403f8a630102294c541851b0f5a42dc52d856706ae393a040c5330a32295c05180a5015204ec27780d114de21dc547879b1166159c3bf839f06ae296c22190f680ff14ccb78405d8826016e0bc807c80b304e4547818710ee29bc3508a77239a2a2c29d862f0106020403f805d00b2016c381984109ea2a0a381c51914ae29d43dc8a6b0ee21b546d746b58daa3522350c7e9014e02a494d8a8289df14cc05180a51a2504e653b847d14c614cc041808100fe017402c805b0b422a2c09c841b0886225c52d87e906ae0de410f84ef30821ff454144ef8a32295c3b987790f161ee4277413988fa298c541851914ae168454584f514f638bc52d841302c204e41ef81f909b6560c1a5868514d63a2c3508a73243a2fa403e80150e025d52350c357010601744e1805900b61b549bf862919d2190c7d584eb20263faa342c691271603dc9c8460387be40ba09cca5b0a66028c0528a53202e04e409d811101be29bc8998a6a8b43237c64e45938f36150c214453b94ce1e6cb6545378f2a3f4a27ac7a109e914ce1d883bd076e296c5298a630a37146452b80411506146c5478a670f5a21dcb65451b950620cc28c8a570082299c3d690b68a331464543879d014e028c1dd90148a332a0c3cc80a70152219c4198a0a89eb029c0548d3e89df140485f44d9af4e20443b892d70bae5b82214c0a30152159a203c8b3116207142038429172e29cc8f58a6e885328cc8f58a2e880f1bd43788b3a87cf488c19f43e5802e5d4cc0a43c58d22193a1dfc137036a04ea1bfc3d318ad0dd61ba86db0db23a8a1bac899112a10dc4038ea285b70d3403e421398fe01f2093c17d241902ee0938b630176217c3818b131702084c21982db16720a743bd8b5685b702ec093895916da1c0c5c08b7b0ffa2d8c42f8b13173a084e09380bb16c6217c589869915ca0f6c43a8b49042613a416d9727048a2bf4924962b155d0b6e03e85272eb9084e09380bb15ca529c5b68b7b0e06337a05dc12706ea02ec1ba8b6305b62384109837f0b422e0216dc3750426049c3db8537164e2d8c16d96e30d0a59521bfcb6311b63cdc28d4375842603f45b68b39164e21d45a487910e822dec8318c4710b23362109cb63024e084c1bf887d06ea08e611c877286ff2d8c34781271082223c3db837596da21d45a48b6304261a3c42a8a450c9d0b6e420888e8427084c43a91e906ea2b9416d87410ea62d8c347812710e20d7c57e83e7282a22044134375a3fa0b6e5b681250a35084e5b1821316da0b6c080851a85b7049c5b19801047308f4123905684272d8cbae868f024e1d4c364906b26d2537480d961b1dda180c5a441bd8f760f94756805101da08e403e41958dca37da0aac6e90d4102eea538ae4806f3f7c6854005806e00140628b7a815714049a24005800a0efc0628b76800b10a405d80c506b20da452187c701562d740aa9125000a0dd4ad94155818a0da48b884291132174405d82e500521d5c1ac8fe1033e56ca002c3590eae02ec0148429113245c42e883c110e20b94751894f06f618f47f080ab0d6a001451587fb1d5502ae05d917105ca10a444c85d100521d5c0559286828705540ac869b00ad02ee3ab80c5085222648b885d106b20dfc01381430ea6067c0ca92030176382a0cac4291bda0ec41ac9001006e0efc2438b7e81770d64214837f1132067c8b885d11bda1d5c31e80bb032a0b6c8008407037a1ad40b8892f13221b820cac0bb0c7a067c2e8802711fa249c109414386b210a41bf8899033e009c6f681430c7a02ec0ca8213875e03920cac429113245c42e880370eae0d644908927125e23f487882db20022db4203848b0d6a05c20a1c35908520dfc44c819f22e217440138ded077e1d5c43881430792))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc2c584672c35052606684f505360f540a4844303a223640fc97590d1601040bc861f005e1cdc3748707002a124c0ac84db16ae2e044648ec105d210520bcc0cd09ea0a6c1ea81490886074446c83f103f25d6402098070eb65d840ac8d850c1a05e413088b32f0a30fc01c89fb158a2d445b396dd0731098691b8703115e095e6b58b6682f3110c1ea88b508de21f43b2841082b31ba438587072b8a22d400a82c519c1052614d80cd09ea5d64345865b090601040948159242e05240bc853703a223643ad8ea50f9a5b2479341d18d160a720bcc68b0e520a720a4c29b2eb2033427a81f9183e5694020817902921ba46c24179ab4a226413081791ed63b020acc0cd09ea0a6c0fc97590d16010430f8c1f2b4a1cdc37481491132576c7604149abb62b2c5ab8afd11923b0435e835f07ee5462066d7591016095c25180cc827b0d7c5cc40cd87aa0e24066807b10160a6c345804107aa21ec09e824f0a520c5c2a684ff0baa161c1c58149098621dc471413d843e033414d880b00820f541218219027a4ccc33992370dd21a2c43d887702b21efc2c581490929056628085df0bae1f9484a94170ec65124458413d87aa0e2c10c8243053621dc00f80cd00f2095c14d97590906010409e87db082e21ec345865b02521f3429c8679027e1efc956413d8d16196c094811f1f3214d433c40cd84ae0a6c34583d50a6621dc09e80cd03da1c7430281490715033609e829b04ae21dc34583d5019a056407a838900fa0bc4175823f09b621540ed818909521c72066c13d0a760a6c12b853310ee5d64345804107aa047c38e86050bf604fc2c2839103a201f42b881af2452147c06641d187aa0e4412b807705e20bac0e884db0953105c265413d8a76202c14d82570a6621dcbac868b00820f5409e8679023e0e2c1c493bf01ea04fc10f82eb05f2092c17881d10b1648dc26d84170a02119c2549405212a505c3b195888a770a6c299887710161a2c241804107aa14e42a6854f0b1e07cc03e838b0a760e222c7c87b0cb60f54094885524521f342c7811f002a124c500458f82b203d42c745719862093a29ac5390f9914ce02083d510f60e249df824b0f7d125643d8b6311c614ca12bc87b0aae0f5412b8841242e0a6c34582c11136125442a8535002a1a842b8862290fb4e0403e46239136485c1ea838b290e1b2a29ac7112075125614d868b1016004412b8841242e0b04bac865b090601041ea8129003e080c91485350b0a125443e888d0c45226e08f87150cf122362fe934690fb48dc91980bd16c51256350914f256d0b06008829b0d16196c241804107aa04a443d85390a9a155c42a92290f9a1254160484184ae202c43d801105361a2c32d848300820f54094807b11c615c478b8443108214e42a687cd10aa155c914485581d622dc0ac484180f2581c33c47cd80b200e491b8d2d0f9a0d7c5d08ec3090e02f485285f7000e24aa3e6caf31cda2aca05ec05900720d7c5d08ec3090e3c9c8b490a50bee24ac04580c1017a253c4388e2308120b643e6458f80fa08fc1c4413d8d1619e409e838a8583110c2a6854f002a124cba884110582040a12bc3d50536202c43d801104ae15c40f9855713c20e2c90b852911d515c614d914f0dd20044405887b11c60f5442080112add095e008887b11c62d8cbac868b07aa052409e85570b1e1ba48a782570a72153407592291d8615c4420c44327d9163e2ab868b0cf24adc2a6858f01d648a4959480b950201041ea87bb0fd21164660838901ea316410f9237212a1dae3b08b5885371dac6ac829a8aef234c452429b8ed613bc020855910160a6a18bc0eb07150a6e0088b5d053615da174c31705d115de5b08b3d002212ec1b484ab165a226444a8ba50aed1f1e02c8899174a469a14dc05907e221041af84bb0cee0a6c44a9073085a200c42a89e7165201a44b987c690ab322402c880300d225cc3e38b2c908312ec0bc88990537016401c829a901701041ea81f90d36236440592170c3e384a14dcb5515922d1c501829a90173c5c26184e509be54c43fdc70f0e711f2e2218e668423016401c82108f8f190c8b184ed0b9e145a3ddc459266a49ba3c8cb510daa2cca2bbc05918d215da3c6c01f26411dae43d88788eb72d5c5c08b3916f626545b64757880210240c98fe88e0711bc4578f7109b51a8624984110b270c5c26d4577a2fe4d2a241c3bb090514ee11f80ea8a6f1a6c0fc83d50712092c73e93be8a67359426f44e589ca0bd478b429d83f20f5439c829d236a1c1c30f8015242e5f6228cc7070e16005227ac1f900820f5446f8948890701041ea84f509062b0428c8ac907124cd410f926f158a2a445614519890613bc0208ac1025214640088acb0a374394562451980b200e455c89cf157a198c6c781448907010427a84ef15720f5443d83890716090c12580d101ea03ac9df8ac50a32506c241851b0aae1dac55e916f19422b2228dc51f0ee261848978ac31762361a28ccac50a323dac565451986be0fc400891f11ece204c2d592d689eb13bc27a921700821164564841b10f614a444b88990fd2198c55f855703f2187c34d85e10e6e161437f8e0889eb010422c8ac908362b042bb889689df1a5453e4373889e46e201ec69111a23b2c8dc96050c9e3ab488f8462807300e45178875148e) (ReplayFast.packedGroup 6 0x1c4e02c8712914f016488e489b807201648ba484380720164421488d80b200e485648878072016494248838072016460a459780b200e42cb450980b200e4284487f80b200e47f7487d80b200e45e345ef807201642f7427380b209ca38bc0590e2d21ee01c8059211102c602c80b080470164011409f80b200e404f44fd8072016427e485780b200e489a484180b200e46f844d780b200e426b482780b200e47ab480b80b200e466747d98072016489c458380b200e42c147cd80b200e4511401980b200620c7c03900b2063a3dfc0592abd1ea602c88a6894b01642524765807201645d3475b80720164770471980721c6239ec03900b24502396c03900b2283a394c0391d9d1c7602c8bf08507016401c82828e1701643d4470780b24f6a381c0591a891b8e02c8e5c8d9b01647b046c980b25fe2350c05900725e5a34bc03900b2370a349c0391a650a1602c8039050919d602c965c8ce7016401c86e28c4701648d3461780b200e498e434380720d0a2fdc0591bb9163e01c80592e01162e02c8039123d161601c80592dfd15f602c80390c2d15d602c803919f115c602c8039208914ee01c80591e3514de02c8039199914d601c91508a6700e402c8f788a37016481444f580b200e44c244cb80b24cc225fc059269512e602c803925d512a602c9348894701644af44a18072016477e449580723d8a241c039240911a602c8039227d119e02c9220882b00e402c91b687ef00e486d43e5807230ba1edc0590072440a1d5c05921b90e6602c910e8653016487342f780723ee2178c0391ed10bae01c8fbc859b016401c8c788583016401c8f22853b01647f04261807201647df424d80720164495400d80720032120c03911ed08f601c88f0843b00e447a41db80722ef20e8c03900b22e5a0dec03900b224620d2c059007237d20bfc03900b223fa0bcc03900b2243a045c03900b2022a0a7c05911f904ce02c8ea280d30164034411b80b22432080c059178903ce02c8cec814301647ac408f807223b2036c03900b239c200bc05917e5003e43a80a110e6005c64b975d0d1e01b49e3963f0306003c3f982fb05f20bbc208808f19ea3f4473f80cb27b20872047d75d01761b241929659020612e4b2286e909260fa2007c8750142005cbae806d278e1a3c64b81331cfe003c0d28fd127221284065400f80da451443a8017001e21cc05d825b0d924a3425f940703a2612487292cf02f22c82036c8750142005cbae800f10e602ec04781010236612403689a101e641ac14c885f242a4a32036c08f002e21d49b480a10d1e5d7400788730bbe209c17d806d10ae1f6419496e529b901b600b800f011e21d4050975d0bbe209c17a82fb10e6040408d8c970d1e02ec1d5806d037a405c365920d0dd2576a08dc87501421a3cbae84e907b6046c2ef8dbf244d046e1ed887501421a3c2749369192e003c4398133029e268450c80930b5a08eca0e922d1aba11a2080c08f002e21d49b480a10d1e5d7464b800f10e60404274811b029e268404985ad00fa08fc6ae8f8e823721cc2ef807d05f60be41c483d70e790406047801710ea4da4050975d192e003c43980bb30921ac414c95df002a0b1487180f30bbe01f417d83e52dca4b541948d6681e721d49b480a12bbe00541628c97001e21cc0a789a128b2489460787e10b5a3df42be8d5d0195023e00b887526d20284bae8c9710e602ec0808cf50a5a08e4c009097146a15f43f08857244a05fa00bc08f10ea028400b869318fe046c43980bb01e621d4050801712b254520e8cb9f0ce903ce07995c9053103ce14e829a811f21cc0798875011d073e28d8ac082f321d405086930e5a01ec3278653278e1474b1f80cb24560aec11f8178832b3abc44a411b90e621d44b4808f8142005c4ac89e0802f21d40508195002e25a408d808f0fd20bec17782f92826073c1c4838f110a0f5cc29852503a1073e43a944d039e45c414c41cf90e602ec208814188de52ca047c11b032a6004120824b048e005c43a80a110e602ec04793c70a4a040c0bf411b802e065443a80a110e602ec0a0811b3002023c9e3852d0a4a01f4797817d047a05fea1f82988237065400b814110ea02840bf93c70a5a14943b787f300fa21fc44386971e5e05f40e78df30235073e43980bb0532121c965809d09960b3448b821d249e32d20bfc195002e050443a80a110e602ec32b864f10fe220c44386970eee419c80b86e91d7e1b3c89b80150bb216e40ed81cf0afa007c96684df2aa1050643a80a1028205fc36793c70bb25bda0bfc87501421fcc4418887245205fcb50865730c2032c08d8ed90d8d05fe296876f244d050643a80a13002090c047932b278e14947978fce811f023c3b84017832a21d4050801730020b040a789c7023616b403e824d01f6090c0bf8f2f02821b2a126c8750142065400b82c1138e046c2d6814f3002098403e8873049a1b34806817d22c23aea160c195002e600443982eb04820bdc5dd8dc70d990656a8a8875014225a40ca887f0c9e41ac4d086cf10321fca14ec453024d0a6e52c807c84c315d4123823d02821b1403e904123c10746049963f02f321cc0e994690821056671a93268293016401c854311cd04fe1af8af8819b0f5414d80cd03f21a2cbac887b02921bfc2ab8e7d242e14dc16095f90716)) (q (ReplayFast.packedGroup 6 0x44b48de931527f63c344088ba9102e3bac07d8097098a3e9c8779234811b46f44af8449024e44b498a93fb20221fa45a5808d16b9049e093926e88b70f24551408da37a3c344c88985262a2b643de855700aa25640468993031a49ba046c45b09aa134404649939f5e4dbc419842918ee21843798b591636184c0d297f101e525665ac8d77157d155e89691bd16ba2d8c4b4899318ee44b48de93151dee2d642ab8958932746f458d88330ea646f492b4991a25a46f45b14985a62a1e2c4ac8d7a92d31a044b4495f92be46f4578496990be44b48de93151152194c9fd841b01a2417c879495fa25a58a2495c0f7125525664088771129f14b46229010929306b417d8238925f0f1c845492b87be2762490c13312ad247e4198d4a92335274895491790720742487c87716752436418859691fb18a48fe48f9955637e46d18b228c4b21bc31248f7985214b404b48f5988a466a478c2ab0552165a470c06912e5236e3f58b08911f0f649dc48758126194a439c71903a1217e7568ba88f8f03e4a9d47c1ac562c5a3dbc00f16f9055e45b81568f3f01ec9c84699a5ae1de2347c1a52179198e1c387788b0303dc0d744cf93262d1a001c79500060c0e4198c711161000e6a38795060630fc0e2817f130e07444198e0d2222225c44a81a105b2170c35781010006166a181c83310c60c0c47d44299066488c4314419a28a4faa115c22b0872475a1f1c23b06fd0eb60d0829c874f2dc41d88adc85e71fd400c428996fe4f4c5b64241906e5fb20e5c3b106f105ee77c8289158d054e12190e0824b39dc1cc8c8e808721b41dd821107ca2f0c0de400f801e21d40218b3c823b404c10e400f823a003c0218b4a823b21cc021862f001e21d477b8d4f10e6047405d8833099d04760218873001e21d477b842881df08740de40a797ce2cf2038c2411269010e1d3807119ae46f44708875001e010c33b90a918ea4822038c87510e6003c053807101de09c402b88f10176010c08e812502f6054c05d417b8cee23e459d8ad5153e1b54672415384e231dca3b40ef874e23840778f2b02a616048da4153874e03bc0fc83e30d3201c413880a711c2010c43a94cd2362073474582f309c60ba420c40ef823a01c41388043001e21cc05d887501de054c12d8d5b17fd04760388271014e21cc1d388e110ea010c05d8b2915a61a3c1ab83ad2ee20f8c74895be80e3029c1d3804300e22cdc5698ab9051a072a038c0a7074e21d400780430cee21cc05d807116762d5455e885f1632150c08e87b71e5623da08ecad7169a43940bd4071814e0e9c4708043001e21cc05d887500e2217c5588abb1592198c6738a9307c63a443e0817a80e3029c4398875017601c456a8a6115a101c61d3887310ea04745a38abb04b61edc7958071153d04761d38873017604745928ab70daa339c54d8f2b0f6e129a08ec87314c202ea053c87300860e9c08e88db00ae23c44478369001e12ac43a867701761e7c47a890d014e23f44f38b3b16862a7c36a8833206a2e846e887c6921b21d443980bb2f9a21d4439800f11b6010c1d3811d00ae23c433b899a91e344ec1d348dba94e223c4398043074e047400788750176096c25381531abd223e4398043074e047400788750cee1a3ca53828d165e5f2c14c468f80860e9c43a800f0cee015c89d868e823b217c08e43a7801e21cc05d8875074e2fac64043a7801e21cc05d888f10660e9a447c8b3017522160ed80f28d1f2a745948da316290fb61f68b1888d3144460c875f05ca1efa1f6d2d116990f8691f810087af06940794287987a2c0a0e5c9c9053104964868ac88087003c43980bb10ea072c021812502a636e211cc88100f90496021868f0ca6236c96d88a1114a40dc14340438396003c43980bb10ea010c3db8239024a45141f64043839621cc00780bb10ea010c1eb8b428087072c439800f017621d41f083d700850f864ac879f10e6003c05d887511ea23f423443d790660fb20e5d09d03960ea444283d707c20f8c447887510e602ec007895911ea23c44198b43099e4c04590490d968e2c949808aac91e321d443980bb001e256447a825f0f3e22c447e8b17153e546c56a804906ae0e7c23792770eee1dcc29681252cf62092447c1cb07c2427443980bb111e2b0456290e51591223e0e5909d07ae21ccc2483a910ea096c1f18f0117fd1f068728ac0839723c434788e1111e072c43a88730176003c84e815304e21f04470868f121a5e0c76182991af22704c24490da13a21d443980bb001e054c45841cb91e209c4470868f12b2015c0e5895904e2223c3c5800f10e602ec43a825f08d223f44f38b3b16862c5c54f86f310660ee46f087831cee21b41cf848d09fa241e0848fde91ff0cb49b084dc91fb448447cc6ed26a623de6858aa088d3256443980bb10ea22c441989fb1686133ca04846891e3003c43980bb10ea23c447acac523762aea478c68f11c2223c439800f213a02ec43a87b711e2054e12d86ed02a62d42478c87301761a3c470949110ea003c4788833257923c64398429916202ea1bac11107720e9201cc0390851061e01c818680b301641ba43c180b20f02476c05924051ed601c80590f6915a601c80590ad123ae01c805917b9239e01c805923e5232601c80592225051601c80590289043e01c8059021d) (q (ReplayFast.packedGroup 6 0x1ff40188741001609941b09345182e39dc6458227073e11ec443896d12f627a450c8def056618e42ad851492f710dc25681010b8e21a2159c7fd001e2d4c3d08de7157a21a460b8209177e1d044bd8ad7043e43945ab83b707460e7c2568a1924920aca4bdc7fd04522ed24a6c47b03a100c60078b530f42363c01887411bdd00c64f5800f16a61e843fe8b9d15ae225c21a841b1b1e068460b84ab006123165df8361073d00c63df821f04e24d5c0184583801e2d4c3ca89eb1066225443085c907590ace43b88c484c3067431141b38e8231045a640b788e210740078b53078612c41ac837b032e2d4479684af22ce33cc4f584011ac6081c0d980b7060225340b88933126a250c0a78179046a183c4bd421590ce218c17285cb0201056e1ab815b001e2d4c5ab835722d2434c892863913d60acc132821503a228847d58260842b160c4f5800f16a62d5c10a835722d2449442389bb16a22e943acc6e310cd160e007858316a50ace4f5800f16a62d5c1ab916921a644945f682b30b82160e3ca8b50856718e40d281d102f203cc510892d1e3a22547d585cf1bb2046210ac35722d2434c89280050c721e74115825f1bbe17040e8892314420acc7d5821504c114d62e7864289db142c3ac803910e10dde0078b530f421ff431d89eb0a6a2b5c21d8377045e0d5c322858309da004a29acb0505c6003c5a987a114be2c643fe863b13d60da40668aa11e8e020c079862306be21c43ac8f510a69297e3fe800f16a61e8431d821f0c7227ac92a88970a224624671841b05c6190ca3680d106ee1d1c3a28ad70f7e10541c8803101aa2c141ea8aa094b70edc3d081330972251451283a094b3346c60d4a578022003c5a989eb0a3523ce008800f16a627ac456887716760d7c47988e12a321214529c661042220d402148f3802222b41e98c29049223dc1c6850116562f544794a2b8022003c5a989eb149e2c141db82831656294c124960515421c2c5158a751631294e008800f16a627ac45688e1029241ec58c4a4f892e2364717844323220b141748a47a256448c4268014948b00440078b53115a1d244158a4524722b5c71788e0948b00440078b5318a62c643a488ad06ae5f847058b2b22023102521cb4d00222db21d0c117074228fe0e28d50947731cc78e83d68517137c14584e0835301e433d81a89473193c3298527208201f24ccc87106ce266251bcd1b10620742519c7431e4128be468920e945b1de410f905294571fa4897889701f644a2513c6530c9e03dc29694649447311c6fc4323a1822cd2149c2930645238655e801115950006004800111c1288651086d90daa278c0804a2193d62cac36e81009433120c44b479188f60c7c2584483801e2d4c59586df0dba27ac44988050202199c141848310ee32bc5ab466790b6221c0dbc4af036e12da2f3cd9f0f06046c1028fe68abb2cac36f86dd13d621c41e0889689db1b7c36e864706fa0dec857820b087212ee7f3811a86d72cac7fd800f16a62cac06f89eb0c8e0dac1ab84ec86d7037c32286df0dba0f248e5811b12de250c080893901e60dac1bd90d50412076a1b5c0df0792191436f86dd0c8e10cc1b58871215e082c28b8235198e42c492543bf96a22cac06f800f16a60f24437837d1b4a10e4356862d0c5621ac4f587ad174a12ec080811b043a08143c287830aba0efc44344bb801e2d4c1e48b2b01be27ac323864b10de19dc315862d1b4a1b7436f915906fa224c21c809f0f221eb459586dd0dbe27ac080895310ee2d5c1f3914a89073e24594431184be41c2018c031079a0cf442c87af090630b444884bb062240d48838d4d01e6040430688931272262c25b81df036e079c51088b10cce3b0436a8a190bce18448198b1916761c243418736943328640d24a2193160fdc2f48a19861e280430a4667879a0cf43d788590622353444984b7036e120c6169035020224e40f381df01e6441c44888b11d82286433b8b290cca199c2f38131034a0c3c6a94a198c1a12ec38487370d062c5430880492096069242cc4372aa90c463d783cd09060cf4616847b0621120e4018e6486230c4c41a81a51f8e03ca018c3cd067a1ebc25792ed230e12d44498d4d1bce17242f5803113c628740808939062206d46884031879a1ebc19e84af112635346f385eb0b9210cc25a918725da1b544f58a1d0202046c49c89250622078c18f886f06c6120c071803086230cf43d781e710b20c44500485990b217ac44b81a5086a03ca507c1e7096d282e4029241112d28061e88f86818b031427a8ad693b32a8457783bd1a2e121c1af91c9113527461ab90d89393022c4ab49c78f1e49848a38c16864f42e486281a4864b02d41d0401d803a22da136c6ed18e6264c35e893102dd09ae135826d064a0c9c77749c38056009c32449c18b3a1d52470c8e10a2d26fe05b819102dd26b653691ec934330dc2ed8eb0933321c43e787d106ca16642ca82a91109252e10e894a932b144c3698d48932742e45fb81d0932326440f3498f82fe263a4c8c1791279261630a8069131d257e49181d092b31fb470686af11291f760ed893e8e0f036407088848aaf3c1c1cc435589360d5226ad0490e0d13466f5885919c513161db8b0c811b023426288111752205c07d87dd0cae14c400f80971f6d1316540808c824f) (ReplayFast.packedGroup 6 0x1745a8800f16a600bc414831f15ae12ac4f58795187e22c444c81c5087604040798953091a0fdc0d288670b82097c1f3405d82b60c145aa827d00ba0c7c5a887fd169a1fb45a782b3100620144f582210c721a4414e8fd1031a1e7cb6b81ea84430c145aa827d16a2200c40289eb16561b7c0798893063e2b5c11383bf06f618f4595831f15ae089c1bd80d906f227ac438855d04421d2c0ed43bf863e0d5c56b405d801e2d4c18f8ad716a2089c3fe8b4d0566200c40289eb1542017420d936111320efc5958cdb10de0daa1dfc6390a5a0a743bc821f141101760078b53063e2b5c5a887ed169e1ff45a682b31b56200c40289eb15420174595920b06d60efc892862b1b4a01a444989730a2e192a02ec31f1cb212f4203852503d60afc02e44bd8a5a101e84d865685670acc56b4305a2ca056e3f4827d16aa2d440078b53005e20a418f8ad70956056c0fb8ba918b22d3c5a68f650f4a351c734913110c631c40e2830513920f9a0adc7e904fa2d5446f8b51001e2d4c01788290e7618340ad886087db11bc734427d96a200bc414831f15ae12ac44a91cb112e10ec26641519e4e4724084801681930d5c8b4402f805e2d42062c05b0fbd00be0178b550b42031418f897a818b03245a7802f16aa0c7c56b80c5157a335c3d28b4c818b0c7c56b8aef06b203245a7802f16aa003c5a980c516ae335c43b8b4d167642546878d3718a634542808b2b1632440432740c5818a05420adccd71ec9054618f8ad715de0d640648b4f005e2d5446f83ed001e2d4c4f582db0b7e054495f8407169a056c13e88b10836109421385e9058229ea203c02f149d056e5a7800f16a62d343a187eb1a1e0dec5da8501050a27c45954151805e2d541f682db11be0c7c56b8b57225622848b9834b0bbe106c1bd84e313e207e490540c9805e46f45aa40c587520f7c4ec402f863e2b5c4f584bd01922d5c0628aef02a2472c0174151844e063421d8899112e44940cf87e90ffa2cac1c08b4d043e1de47308fca819312f41f6800f16a60c7c56b88d9225652740a88aee805f12f40ad83ed063e2b5c4f580c515de3bbc2b987e90fbe1f841628583005e226420d841300b70b1415f80c9002a169c2d8805a805f27ac401810111260a7490d831f15ae07442f18839002a101c01792630d0e2a822c1c00f21a62d4a2b9c4ab112e225441984cd801e2d4c4f588b1116615cc08084cd131602249118f288ae71b742c144cd838a03cc08081a512a60fdcbe0937707cd12f65a787ed07da0c7c6488573083610441538e3a82b70c7c56b84bd16aa1334391872f02b51e4e90d81d0877f0efc1b5415b801e2d4c5ab82270c1a12ac87288330f2a2d3443087e90fda2d3c3ef85f90baa16dc7e8815b16551c8e2668b57001e2d4c25e8b55063e27ac0628aef0c1a0fb4419879510c2219c3f487ed065a2d3c3ef87e10baa0afc9b08e8500f913360078b53097a2d5430683ed063e2b5c46c912b02a22bbca4e8b4f0fda348225ec3ed11be12f466b88cd237a1c8c39591cd22e6287c8cc44bd863e2b5c0078b5307620fb45ab8a7d099a12f422489d8897b003c5a988df0c1a12f427081f700fa22ac40c881d169e4afc13e8b4c899b183446f84cd199629ca266c60d0f260d2c62284cd14ed29f6306879311be0fb40fc83df05b6137c2ee85d508922bbc3ef8f75169d1e4e18f800f11be0fb43c9844919ae29ccb2742db91be311473584dd03ee0b6a53bc00f16a6237c30683ed0c36187c2ee85d5002a2c640f887ad0fbe138c95f8f7087db0fb453b4a7b80f222ac5d48e69169d12f62ee88aa8937124c7c143ed892e126c24c8aef002a29ec66b91bd10ee2d3c59d8b51105612f430e83ec897b126438788d90e7612f44524a7b801e2d4c18f8ad702a22d5253bcb571b562d42539cb4d065a003c5a98b511eca21a43f487fd11562d52527ccd716a90c7e18f8b5091e7201c080459b98e2162a18fc00f16a60c7c5ab859b187e1e5441988b1038a43945a689eb24363dac5778e2f157a084412f83778b82162a18fc377169a23cc5a7831f15de21dc5228b3a863f23cc5a78749149d07a618f81e8949f166c4798b4f001e2d4c25589eb0fda1e54690882b112a48e42e4889720e6218c78381a10dc523ce1bb8b4d11e6293c57743778b3612ac8e98741001e2d4c11387a10ffa27ac6c788971bde0b8c1bb83ac8b372d542cd8d5916ad166e5aa91bd169e335c5a68b510fd61d0c0078b53105a09f468791af0fa239a46a389bb0b8e13ac2cd830b12820fda4eccaef001e2d4c4ec835f22d129be03d82391db6193a536c61f2369089e4bd8b4b044e2cac0078b53077a297a535cc5b10e9298e0078b53079e297eb028aa0844f2d440078b53077a2a844bd83b7160a033458c87ad044e297c5a6422794c6003c5a983bd154225ec1db8b05019a2c645d28aef20e61eb41dd89eb1ed62d5c4798b4f044e3c1c3f6882b0dbe1b8c4314a67a16a069438e4a6392f6003c5a98a6714c62d3471783b71609298e4bd8a67001e2d4c5318a6a94bf1ff452f8f9e94d72c64288959d16a1299e0078b5307762af2531c00f16a60edc1de8b0500822a82530c0f9112e106ca5149e98e823f5443e497b801e2d4c1d88ad692db1d841b8c371112d0ace0028aee844f33a45a84031801e2d4c1db89eb0f42)))) (q (q (ReplayFast.packedGroup 6 0x35346f384b5083612f443687470e8a22944688b571076385c0bc81bd03a224d449e821d0e3205ce0f380d5021605cc06344bd8ec2338c8a389848907003c5a98021167600bc5828b5106d63d9435180950fd229640ad9183169a017456b89eb04e20f645508be314b621b48a38c82812b02540178b0500422cec5a8815b23060a445aa805d15ae27ac8e68ca116ae2bbc8c590b51c2e21ca04ac02f160a2d4404a8aef05222d548e6926b16ad0dae0078b53005e2c141db805d15ae0a445aa909916ae056c0108b3b005e2c145a889eb231639a48c18b4f1c2e1a5c25780b78836404202ec02f160a003c5a983c30042056c5a88b3b23060a445aa80b715de341c53c8357022a459c1b585bf26be0174af08939090622944688b571cd23ba45a7405d801e2d4c0178b0516a202dc577829116aa0dac2df935f00422cec1e1815b06ae459c683811500ea460cbfd805d16ae462c73481d1169e4044241c00f16a627ac5a68f650ffe142202ec021001e2d4c0178b0516a22cec1e1836b02b6341c08a918305222d54468805d169a3d943ff867286d700840078b53005e2c145a88b3b0786056c1ab91671a0e045453c807523060a445aa86a313d6040449c81e7096a5fec34b918b1a362d5c468805d169a3d940924291801e2d4c0108b5113d600bc1b58b0482b72d440178b0505222d542a38b51001e2d4c3ca8021167600bc582822708f2056a113c1c1147d056e25e829116aa2d440ad800f005e23944568021160a2cec11386a30c7227ac24186dd14b207440d2873d126e353c36f8697144210d450744bd85222d546c4829116aa2d440ad802f160a008459d82271a92140466e8ad70ef2087c1248abd077f0cf48a64291805e056c468871b16ad089e017822716aa23445ab809523c5056e0078b53005e2c141db829116aa00840078b53005e2c145a88b3b08de1a8c0ad89eb097a2d5c466805d239a20a45a68f650fd2218c3a08a59066a1e0c3c0847b077d12f6017871a860b51b4070875d10ad0a46010802f160a2d4459d846f0c72056c4f58305083610dc21a8423086612b45778ad70522120c36e8a21131612f44148835119a16145ab44bd801e2d4c0108b3b0d462d440ad886510c618343d687351632185434d8ea923850a460108b5108de35246748d3b169e034472c84130822016c44a850116a227ac3f487fd10062d34080811b12de1dc43bc87df0f160a4410f8829157a09ec4338281061e0fdc2b08db2860b0c1444c43bf8e7a1292182cb51004200bc582863914310ace240858a83772a1432341719a76465432385cd0a1603cc10e835d13f100c6238841d06ae27e49648e0506f600b420180d9037605c443889330c560872010c02f160a003c5a989eb16560c140108ad700622d5421991d706ae337444b84bd06f500c60108ad716560c140d98b57005e2c148dc88d1083602dc57797dd2349008659581b316ae008458c815b16a20efc0188aef05662d548e68ecb11a228bc7e48b4f0cf649f459d4031877e2d345a881b316ae00bc582837300610efe5a881b316ae42645aa82b315de243c5aa8a2b077d00c60188b548c2f31b49154305805e2c140078b5307860c122d8c67b2721169e2a18583834a27942be4573867a3e041178db1210114c603c869101ee19443d8853083b3341c1ab84b106f61e4409580b503ce142449c41b396a200bc2b9404f871e0e2c124930280432cac5a8802f160a15cc5ab804f10ee2cec0108aef016e58ac52f8ad6804320a44158b4f0366127c24e80210c3a06cc24f802f160a22fc18f81d916aa39842a3c031169906ce3468eef1c560afc2ae404f8d1a06cc0078b530f2a00bc58283b71cee2d5c2ac89eb0f022ff43c18267121e54142a387a910e20d5c1b18ad7073208f4b0289031542013cb008d4e8ae71c6c61f455d936a28e2266c9b510e912f60cf85d105ca0a721dfcb55001e2d4c0178b0513d62d3c3f68d2118a638342f290fe856700bc52b8b0482b727ac0078b530dd2056c59d8b5105662c643d690550a8641e4335883510150ace0178b0516a20acc5aa8031169a41ec1598b2b16aa003c5a989eb16a200bc582815b06d70a0c59d42b3801e2d4c0178b0505662d5c5a8815b16761ba44f588d100ba2d347b28741063e2cac33b903318561514252861717822bbc3728b4e863f46e48e6868d1292194a182ca6315ad0ad63d880ec856735c45a8415b8e122d5c0178cbd160902560178b05001e2d4c1d48227079a0f0c1e78b55157a2b5c550844f0712087c1248c07012901760178b0521324d6c56b80b715dd00be0ad8b57005e3dec02e415b80ba231c017405d863e2b5c0078b5307622d440078b530f2a01745ab802f10520c7c56b84ab13d6056c5a6874127a6323c13e8b4f10ee49c459d81b12a0a151c1ab973b002d09f6bf887950f4a1fac68787cf10c629442bd82b5232d07ae8de930482b700bc02e8b57063e2b5c0078b5316a2335c5aa800515de21dc59d815b109a213c00a81b113d620a43ca8e7706ae54148e58ca903d62c646238e3d0a8621ac332880b0eb608864018c7083d700bc02e8b57063e2b5c66b8b55000a2bbc5a888771676056c426884f002a07c40f591010d1a1a6c1b58aa083d701744458b5682b701745ab8b51148a2d3a02ec30516aa2d4413e88051006) (ReplayFast.packedGroup 6 0x5a4c649428b83e22b8c46c84df160a0a2c196829510c61fa43fe877315b52d3657189d315ba4c24524950d1e0e4444a2181a105b21b64371466191b2243c4e98ab10cc2233441482108cc32ac40bd870f121e274cbd9825f04222b744148835293a2b348d486611697045c02141eb8e4621dc56a862f11b223340f592710b422ecc56e4b458e1e1c8c31786e906962d141ef8d38968b1c3c24c88d90e4618bc37484e303f234e259dc3a922aa2e421d9c3b7076626d22e5c8630b96219a3adc6f7214e38721f3c86b0eb50d161f3834480c3018c03040c390de030a312c86d0c4921463148850838f078c0e347db80f64182062ceb90189000e3f680028d5701dcc31401b8d56006a367c6ab0fb5062635581888b6f1aac2db45bd8d5616f2010c6cf00411b2e36580208207040c01045af8b5e0082362c6c5004105f60be80208307060c01045a98b52008238ac71500411c1638280208e031c0401046ff8dfe00822d9c5b300411c4638880208b4b169401045b58b6a00822d6c5ad0041179e01485e68eb721b43ad47b5804e1ed2139c6d51f19018603082728d9330b436448b991722f22064c3b1019108560148214966b123467e425784ae262a03fc69500fd1426903850896571b546924a85ab66262a0b9ca85298d017e02f8172838f1bbc0e34b2380f2381a1e1c3c31df50ae615c898a96332eb43db4a83a7fa1eda500d59311e10a465418d2c84271a34109401180220a421dac7b3140100be1da802e8e0f009c38340a99f3202a2087c279021d027e014809e8a831e642a047d980561f623dfc0290f7d24ae34a892a878300a41e04b0f813242ea582c8d922452be63dc97c295df1a44769434989260d2202dc2c700b51316262898a95c32054bcf4ad79ebe243a45cc8b910e92b1e61c8874957b3c4c4af4ab7aa822642555d6b312f52a86a9588f0951f5ac44a44a8ba94202ea543d5d501752a169d8887495073b8c05d4a819d2a26ca53fcb89129129f65c5890e94f73be44da46c78d8e0082368c6d1004129e68068020809f1e543c1400f801e013a191c00f06450e9e00783a692d7003c4b5417b801e05ea129c00f04a50a26007828894ef003cb824a4d801e293247cc00f11f104fe007813e8273003c09c4a73801e409a531c00f1af502b600780ac94bf003c6594a5b801e369a167c00f059d295e0079350949f003cb374a45801e5a2251fc00f28fd28e60079460945f003ca494a2b801e51ca510c00f29ed287e00795c69433003ca5a4a09801e4d5a4ffc00f28b927ae007943893cb003c9fd49d9801e4f8a4e6c00f1e3d0fbe00783ee91cb003c47249b5801e2b1a4d9c00f13fd267e0078b0e91d3003c4744991801e2dc21f5c00f07d5262e0078b7691c7003c471497b801e2c8a353c00f0d4d257e0078b448d4b003c3524949801e2cd2487c00f15c1240e0078aaa90f3003c43c47c3801e1f0a3dec00f0f7923c60078b689193003c5c140ab8156193a463c02b13c635244f340c38d761b040df80c2874b0e6400b84790749222e2a2950522f2212a3adc7450e8e1d6a442cc2309a9059e007937b02ce2c3a43ac00f16bd21ce0078b7d16e62dac5bc8b370e66343a42bd0950fa22b0c5b2915315b904960c28124818b03143f0484d838201b2418c8d92255202e425817f13651ec61e78aae8f5f190c32280dd0fb11ea63f48b1315962dd4a8f8b7a8f4b3e74589479f889e3bca1eecaaf170202ec3cf8ae506ae52841ee8b6d16c644cc06880f706f6316469e479fac0a2d8a1eecae50ea62abc5c083570d0202ec827864f01a203dc280837b07ba517a3aec00f11ca2682397c109047901160228b208e470044010471b8fa223c43e74719a30e12d463d90b91321086610c8ed08d47257c15746098c1217f439b4677a4e22732339c35902d6100a14cc29915f102ee05d8b7e8b2b16642ca8884856b0ad4329466ba44a074a334c3c322d90c9641897ec8103195c040852d0ede5b82126c39906ba5cea05cc0b9064902f663d835f017a001c12646658cfa32da31ec7af050115a6435915a8a8f3f7c334448386ba0872218c7830f0e1d2c2a4436b82f2267a148c8770ced00860108b4a849f21b47ef81b3821214ca0adc443071e0e2c1e9824e8043008443b815a82e70f0c031843113f203841c0886f06b60d7432386450a22140c0cd81db096e24fc19e8234812b0f0c77d809482b706cc5ab40958a2215a483e86470c860364464867480bb087c6978bb4805f078c08681348043017456b829116aa00845a6909916ae02542df8fa902b62d447349011169d008602e8ad705222d5404a85bf1f52019c0078b5300422cec351802f160a2d443d087ff0a26352432385c901a2379c4308d2b0ebe1d9c55e8d1b169e21b43a3821f046649bc1c8893f233a0ea475483da812b003c5a9802f160a0edc04a87e9001e2d4c0108b3b005e2c141b58f65169a0a4402e8ad702b627ac8c18547157a120c0b98761043e451c33a8d231a7505ce0078b5300422cec0178b0516a20dac7b286a3012a1fa452c815b23062d3402e8ad705222d544f5886d0e861d1c3a28b4f241e23445ab8ee51c2e05e40de81d10d2e24d449e821d0e3205cc25a4547801e2d4c0108b3b005e2c145a8836b1eca1a8c04a87e914b2056c8c18b4d05222d544f5833d276e)) (q (ReplayFast.packedGroup 6 0x243c19782db0f6e0d4c3f4817488bb1f5c14c4175921e0ebc481896b03f2001414c81750fae160463c435389362f1216dc81103de0b6c2378b5515150b6e4b5881b02f60ea416d8874823f047c167c68b06a507be4b5832f059e243c1d7890302f60ea443a81f911b2138c1a580150e1e07bc39d83ed8bba1882197c7e912d60fb4391818b07620ebc481845d0f6e153c38681f911b20c6454786d50b1a233424b832f0531163638685fd0e7515de1a682fb2e1d153e0c583b110e9117662c845d0aed01ae028809d0a9e1a2c035858d065a183443243ed951605ec4b583a918ae2e441d88f0315b207e430e86912b3e44bc1d39391069a0bec1f684da8c3b25ac62b83b115b2335c57187e9151e31b41d392511861181602887b90c3a1a6c302873698ff1eb444b8ba518fe218a636ca8f18ae0ec44b5817b15b2335c5718b9103f22a2c78189d304e212ac3e2882d3022530c636807d0b7e186c6c28aab0f5a33a436f8c91288631fe90d82df0dc531b6545882d02f625ac1d4834d05f6375262bc87518da2a2c897841912d6243c1d7890303f205ec1d48c7f00f60d3462b88b298ff44bc1d3896b121e0ebc48181f913162a2c03e861b0bb2530c39b86871316257c6db86c698db21d44b58a8b0fd201e403b8cd7104a31fc4af8c6d072a27f46184c5b987a3dac38085b318b531fe4b5887519ae1edc48783af12061a1c6188c2918f349445474c6d98da257a63ac5b30d8d31b64ee8c3098b71b440be829898af11bc24384db26c20a6261cc17d0d9530de3488c28986316cc617c7010d8d30b63488c1e8fc71cdc31085f90c121f8a614d39101ee44ca60fc445088e4e4260ec43b112d27264e4834498371c4460cc5ad0d8d05760ae8fa30e71305638886c6803b391c00e4c0f8f2a452a604cd8f15411cfe46f873e97ef05f401047998f321e544da4bf393ca2bc253dc03f15890f1e1b483c714f52fc6a82810e8eef23a4452445b88b64a5c29587b90eee087c5c680d120f6313456c445b9ff21ee42958b8d20f62e5c22d8ad897d7151c4384be98c5e594a5f3d77b16f5154628c85510c4200547ed867897bb49f44c84bd782061b2a5e4d1eb12bd2f1e908869290872fdc4214bc5800a0a625dfc189019509fe02483b904fd2ef60c187050d95252e00a87d78306104a106c86b0c5a18ac36385910fae0c24106894a977711248cd4bb396a202ea5d8c991027e382a5d6c3af12051a864d986a0855f0abc43a89910fd207844c587b7239a02ec52b8e68855f0abc43a81e119ae1eda5bfcb7f0f6d2e9e5cc872296ff2dfc14c4b998c5e368a5cbd07b10e92e3e790895e97170e2c1c7824907dd2d565aa899097132e8414c4b8584ca4b7a5c1cddf13692dfe002890e8d470a9c8c8430b86161a8a5bec5250ee12ddebd989b496e32644681899e96d32d4c05d4b5f820600825abcdad05312d56734898a96a710645a8ca5711652d16ba38d0c94cb5ecc4c849758b221b1a46dc1890d9e03aa3d9c4172ea2086238bc099043202a238ace0b13211c4638a87110029075636381d500411b0e7bf8df32c7a1b2a34ac90f12d62992330c69518fd18de24a811a88131004204871702d607422cccb0d11b62c2a16ac2d5168510166bf8ac50f662c8216acb410fda2d1a157c99113161fac478428b96821fac59f41f1806a2cca0f0c9910fda262a0c5c0c715b1044e2a4897712fa08f4131817e818f19844ba80c7259621c40f88722818f044c46886e5018d044e3308adb15be2b8c3fe890f03d62b3c3c7897513a61c8c6c78bb50daa1b6436d875f112e294421a80f30236044c282818b092a076c43880bf1b424ae20c5c661121e2b6c56f8ae30ffa25d45da872304120a2a089c11b12de287428a800b0f7d031e39181eb159e19845a28add121e2b6c3c7897513a62b7c8fb982b27a62ed4102857b00c241a4605818b1a9a08cc2cc893f122606940ed82af02d611d431b83630172044c06341b988ea05ac2028403095e12c416a82ad10de0d9c0f081b90b2a1b0a5a7c749107e30d25a6c79b231d19865a68ae30cc22b6448781eb159e2b7c53e89d3169e2b4c14192b8969f1c8c95c890f13a6541426b8b50969b198456c8adf11a24d6c45282a315ba2d343f48c59031a06b45a7913315aa243c6298b51a0f62b425a7c7490e462b344e98ad30c5226625a6d1cd15b1198656c91f7054619825a2c1eb12d51986571866115be20dc41a81eb159e274c391887715aa1bbc0e8896b168a225444b86d90db610d40804b4590b620144018101086e216444c46618cc24ae254ac6d50c5233aa330c66115b22d1434d868d152a356c5694b458cc247dc4148ad90e462d143f480f124a241ec5694b458fc231045698723167614046a486d5239a2b8a59dc7710ef21ee451a466195a21c8c43b8dbb15a9135608a823c893315c4a8c41eb95b22b7c43b81eb0e462b5431784d5121e12643878b9113a6125c97192cb0cc22b44438874b09ad198630e869b25d1135643b872315aa274c56f81eb08de125c97192cb0bc6135224cc17b11b212641a58b3a851721c40f8c62f257107ae0f8887719ae07ac56a8ad712ea2d14abc91bd23ed07c695c8ae311b212ac48789d30e4619841388b45119a20a453e950509ae2b445a6927103e20a2c20d88970ef61fa43fe8ad315b6) (q (ReplayFast.packedGroup 6 0xf165e68497106221d21d7ce77075e1d2c10e43af9cee1e0c3c0826709f90dc61238b7e867f091c4c58a8b10660d4c54582471316243c056811f02f625ac1d4833f0a9e1e2c53183af11661edc2378487091a123c14c8e5303f226cc2c083710daa1b6c4a4810103a21a441e285e3210a1cda1b8c37118c61b1a2a7c33f06a6091c3db898b121e153c8e58a8b023e25ac0fc82470f6e26cc056817b0752486c45888b317421ba423782990b0215dc30684d30e6e040434886df151d15de2378581136609c425585770eb116060fc85bf0dba4d844a495830d0915de36d886107260aba2a7ca8b048e1edc4c5890f15421ff443087b70ffa25ec4d98613075e225c21d810109a7486c45883f711650ebe8e587b6867f0d4c19f8a8b1162091c4c58a8b075e183408f896b03f21ba4376895f0d0e1cda1d7c247121e1edc6cb8299023e25ac056817b07520e4c1d7433f848e243c3db8a8b023e25ac1a9897b131602b40bd83a90f2e0cfa1d7cce9074d0cfe6cb829904e212ac44a82af0726486c45886f30de20cfa1cac34d088a0afc8d6439383f230c424d8393088a560a1c9c1f9070616b49b080e900f90e0eadd80150e0a1b1a19fc895100a022c75b408592a6267419f808501121be21a9c24710e90cbeb648786859f20ec48b42478762062c5728f031f86091c550832f1c4d091e0bd83b103162b947e182cf0836047c4b583a9048e0d4c03e81f307060e4c4958aab116611bc1ce84df157a30dc471439387620e0c571896b048e0d4c03e818d03162b947818fc314fa0b3c4e984ab151e2e947b584bf1ad2188a1c1c383074e02dc16743538762062c5728fc314fa0e4c1a983a687270ec40c58ae51e063f0c53e82cf0836274c73b8f6b1b0222cc566846f0726123c72c804f0f0e17040de874b0a72087405985230ce1091e0bd83b103162b947e182cf083602b44b5834d048e0bf41c183a7057e496a1c1c3b103162b947e18a7d06a73194197c39311650b3e16783b103163f0c57242cf859e0ec4056811f02f60d4c3c5832f15ae1a445be8e0107050dc65be8e0117ad0d4e167811f065e1a444b581f90762062c57280ad07522e845668bbb15c622c445986e908de1cdc3068f0310ce3bfc1968aa1185a136a197c3b115b10b3e1d8818b15ca3f0c05683b1059e2b8c197818b15ca2e844f28acc865f0ec41678ae303162b9478180ad12d6237c47a88ab00f211249658acd090e3dd45d08401074e20a4153932e859f0ec40c58ae51e062a3c4e988990dba1b7c1678ad50c4e31cc44b921b1c3220141eb42cf951e226436a811f12d60ec456c81f90d0e1bfc39b860d059e1e2c54788990dbe1b740bd83b103162b9478189d304e225ac2558897243620143718fc310cd0b3e54788990dbe1b5436e811f12d60ec456c81f902f6062c57288911e06274c1d488971492486c402810105b62af434386ff059e1cdc36385ad21450b6e6c58e1903a10b3e0fc818b003a1814c2442398c0a0072056c0ad023d05d63af87670e8e0b8c3df411f97222eb448740ad859e0b6c4b5817b023e02b411c887503f21a1c0ba832e847308e408f82cf147d05d640c8174815b0b3c11c8a8b12be262c90d917b1c3225ac1678239151612ac0bd8271023e2a8448782db12be0d4c531898b0fd206940e88951015a1d043b0886904620d12056c96b059e047c16d8a6312f6243c4c589b315421fa40bd861310ea07e446f857702ea1a4454780ad0ebe29cc5d4818d1f3e08c4080435393161fa43db8e1924360dc44c5917b14c61fa43b387b712f61fa428790f1034a26cc60e80f284730b3c16d897b1316047c550817b12d60d4c3db984710ea23642bb82391bae2a3a11cc69104710d4e167887712be0b6c4bd898b12d6234c93e89cc85b70b3c1d4896b02f60b6c43a815d80a207e446c869b10ee057216dc17b059e047c4b582db0d360cbc8de8a3e865f07e4197881e85b721d4167c11f0762062cc248f03059e0b6c1d3432f91be15dc41185dd0e7d0b6e1d8818b15ca047c5508e690726389a167c3b112d646f456c40e982fa3fd40d780e90b6a00820bac8df0e7e2c8c2ee807c823f05d41d8818b15ca3f0c0ba8b91023e2a3c1678ff915550b3e2ac817507620b3c1d3811f151e2e44197896b1e062b640fc869105b6206c310873e85b7062c572800315c50b3e08f8a8f02ea0ec45c8912f2b3e2b6208fc1750762274c0bd818b15ca2e4419787e904e225ac25583a90c72047c409912f10223c0c0c681f315c631fc55580510f72007456a82db08de0e5424389fd159a4d84269894a823f047c0bd835315561ee4167435382ea0ec40c58ae512d6121c781848d072a1fa425583530f5a2b5445889d515b20eac66b895d1492218c8bf82df08790d4e0ba83b103162b945c887e912d63c0c3d68ad903f21a1c37d42cf82ea25ac0bd8b9115f201441d88ad90d36259466b8824823f05d41d882da803b1a2c02882cf023e057c00a801d035a134a16dc18b11662b920bac17510e907be0d386ca82eb0b6c3db890f075e240c19787e902f625ac1d481f902ea00541a58005112e0a6420d849309b505d616d87b70fd238dc4b5817b065e243c1d7890303de2a2c4c582db0f6e0d4c0fc83a92b0605d4897807d074e17747ba8d4705321ba43eb87371b6e1a1c4af417592d6) (ReplayFast.packedGroup 6 0xaac092844f10ee029a190d4f115ed0aae092872301023ea433185bf08c2113c20d86f911a2473498b87e90bba1e7c46590f914c619ec7d7886503f60aa623894b083f70d7c20084032ace0ab415482ab02d6059429d859701e61d3c0d2882f0f9d04960928137826e23a498b41258102118422f8213010204dc0928fa9102e198c2df8461089e1be41909133070e07ea190ca1110ca0094bd288b318f62774414883b16062bb472a8bd1054e1022092cfa9089e16b40ea8124826f04dcae8413f8d86194a09bc0810f3e02042278a110cc604dc33d864f0a0254e451c4137aa725062092c6570c02449a040c1252372020493780fb11521fa4808813f103e195a092c45d010304dc040812501f21cfc23688a8824b049404081371152195c29385af10450496190887711520c848dc808101a21fa4391909511923ebc5ac8b07167a2a8c5ae8f21005e3ad41b1812486430c84bac813686430c8409b904310f11dde8f58b3c8e5b00847bf86ca86431ddc07d81370e5a433403e867d099a0c84054813f026e41ec7a585010d52517a054c2bb23a202a436743219e96433403e867d0dfe1b0c8e886c721be0c846f9472d8e5a1dda1f6c3ed05ea2c0a396c13720f604dc346813f104a1b0c4548a110fd223247d7953916262d245f38afd18461cb2361c1d50d86193a412c13f19423e9409b868d099a03ec109801f00f60aec8e880a903a61b3c04e85b90c9e1b1c28086e907d2517a3acc49f03111a9e5ba8b6d16922bf431782248b5f0e3c11f838f048a293209bc1370b5e1a9c2d791b92776291409b901111521fa409f85af2372207a353d1b90d4d16be09b845da62e23a493780fb226621e209bc13710ee04dc04091b9027e11742808a448ab7156c690450f95e236f46d6426f84de2c2c5818db7161909be1378b41168623bc576426f8dda277479895491b6e2bda0f2c5af185d04de3bb826f0eb204fc37c88a90fd23e9494f8a632c0a20945b68aaf140e2c9c5bd8a3916ea2d24088850f15222edc10f8afd1f4e03448cf8137005e07942b0886110d220bc34b482594c61fa47d782f507d21bd437b86e907da1b1c365906b1802176432b88251422521c04d85b909ce21947348ee5106206f2432ccbf15ed209617a83e90dea1bdc0e98b87013a0bfc2dc81bd09ce209473488318072559a412caa90072174a1f6c6ed07d10bd65a0926d168509be09f87770cf6193c280882528be4eec412867b0c9e44cc07d8055115222048f68371003e0be417a8a090f7a0a7c13795c5013a026437483ed26c5209689980fb26cd207e28089b88f4f4d145b64759827e31ac5848aff16262c2c45288a90e861e9c3f4875f0a021d645818b0d07d246bc6db87d78dd225d23acc64f0cf623a239fc0f90e7d198e7d4844f103614b433186568c1329ac03e413f90ea581409f88750c121a3426687590f3f117c23082128eb349bc07d838f071608ec1f74609827e4c5c43a88d114ae02ec040875901f649bc5d4844f1f520e1c0fd895f13ba16b40ea41fb8cf6193c535906b0fbe3574acd81fb0c111d6646880bb2266257c4ee86530cae1c9483586c68d4f49bc07d865310ee1a9a09fc08114e62dc405d872310ea47348dc837311a24a7c7d4813f0bbe17743ac80f91ce51d6687c867b171d0206040879f01f63164b7088a90a5a198a39fc52720991c365868a9116111bee22f888e8df3059cb028875076e2c1a1d9c3b321a2267a345c741106a30d2338c1c514b918360f286968c0b180480b80210d96175c9d546018ca6195c39285d70d8d039605c80e48bfb11e44a6445d96b62d646878b5c874f2c242cc875e86e3208c1a9c07d0ca606b44544247ae7e100c57641cd915249bc40b817d17ee180424d8588823f49bc8089720815b228445282fb0d8e1b2c5fc948880d73314049403b818a2e8a00ec5fd048e007405d806b0e461edc54786d5121e00ec8b7406b848e007405d8371023e05ec4b5835311b221dc03f401d848e17f44568a3f048e02b420c82af074e262c08f817b06e225ac1d4845b0f722be4028801d12be21d46db81f90d3625945e5924d00fa07340d68f6b08b9007643a81f900d60072056c2470bfa1edc08f817b06e20144056896b0752183437486050ce21ee46498a8f0daa21d41c981f90d363c94a4186ca8ce3091c2fe88ad147d181612385fd0f6e262c60485fd06e2091c056811f02f625ac3db898b121e0ea46cb82990c0a21d230ec5ad2c6918163dc8c9303f20e4c61e8605003a257a306c24718ee262a2fec96b048e047c056837110ea237c8cd91b50c3e31121e2cf7505310dc61b88a8b067e091c4c580ad12d60f1446f8f6b13ca0a622c0c5b309350f16123837115160cfc4b583c5089215de14c8f6b13150f1605688a3067d0dc619f80ad186625aa147cdf9092e2f341e284df09c61c3c4149361188e380c3a088f10aee0a3c3bc433f867e091c3db898b015a047c4b583a906e2125c2c08aa114be1ff42fe887503f22364271832d078a20a443145fd848e1edc4c5858115421ff452f890f14e625b22c0c33f06e225ac123897b131602b408f817b07521e5c2c083a70b1b1d244158a228b03125c5e6858110ea07e446c870f09c6137c14793611c061de22c0c3c524e207b443a8577979a125c46c870f09be4d842a7ce030ee1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc07681d3015202746f980a6823f01dc3488081023e413c7a980f7032e49bc5d482a51c22118c17682b51bd21f9484f85b70c421bfc39b97290d950ad683587e4832f01dc08f904f01a2020400e819725960b24354819780ee047c7a985010d2204a4448824707ba298c84a953908fa0e9a08fc0770d22020400e811f032e404420d824725960ad47e68ae4856b01dc348811f032e091c04090111c2220446f4869127160d4c07682bd0fc220a4b0b4197823e01dc0948081003a18e415a8ae516260d5c1638a1115fa341c20e807306f6065caf0891b01c90b1e348853124de106c7e642b58102007408f80770d2204a415a8a111d9222cc37482c713ba1bcc05e8aec858f41b436342b58a620a96937935f0d220ad41638a6e823f01dc3488081023e0a945728a0716262dec5ba8b4906ae01d41238a11027e2bf47908e571a0e0aac20e8751022a220a152c24704a30fb409f42478c9e289c296876927e5047e03b8691023e06be8618a38823f01dc34883ed0c9e41ac053c6c70dd20fa203bc0a70d1a020408f899f14ae02ec4c581af12be44cca9c807703b33dac14c41af921e0d5c2e98902823f029c3468081003a047c89980d1202e048403b92cb05924b2c00e96171f863e6c1bd841d2b2904867a68f4b0a024334a2f86a926be0dc488d88a8823f029c83d811f014e1a340408121026e5e92090c0810242047c053868d003a04dc9658a1110ca17fcb0b8c2708ba27743d08ad516062bb41e1925f083a34040ec41378ca601de80b8077035a114493a855c80ef49bc7fa80770ab9048608f80a70d1a0204329901700421b2c2d986e90e0a0054bda81372ea1047e053868d0102048483d811e8243193c32990170e59029e04080a714ae02ec09091330cf6149c32781af1fa214b4a9c90111022091c1a941af8c9e034404083eb035e22a420d8694835f243c02a801d23da007c12887bd27de52f44da417791e2262c4c88a73235e351c35b95f28243020451040a7814e05dc0d791330cf6193c090901110223f4429681ad00fa091e17687e5213e16da090c0d100aa02041f58121083606b493a93410f7a52f419883571495048653180810c9e140402a83eb003a49bc45487e923da007c27c82510f7a52f4198812116262db45938b7b0ae62b2a090cc810d621ba46ba8679242604820d7c177014e020400e8025035e404420d824715ca2c4c5578b2716f62d2488b90d502220d5c15583a321ae17f4016823c848f106c4088081048e4b2c508961713ba20a48028aec848f007401282a4835f020400e802502ee029c0d7824715ca2c4c5b68aaf16f62d24bd29117078646fc155811108f24d7c0d28bdb0b7e03ca123c41b14c6007401282a5142217fc43289dd048e2b54581806700ca1ffc0ec42a588364d7c5e985bf048e4ce41558d9d0b7e0fc43e2862f23d61bb48a4882906260b3cbf18941104e3ecc3ef424788ba27740928c7b08122c0a0d7ca63010200740128177014e224493788a5115206343f48247054a06bc5084247803a00945898aaf164e2dec3858b48835f063431c8247054a4ce43298731035e05846ce862f23d61bb48a486bd059e40844a386e6854b4a9c22e89dd024a22d44598ad516061bcc16783c326520424284424781a2405c7fa904109ce446400e92a708ba277409288b511662b5437982cf23461cbc9944177814e020400e8177048e44cc33d80d10c9e14b4152841b26be4b2c508837b2a722b92152c0a702ee091c0409133202e0a9450880812596029c123913301a20074a9c82c995ca2c4c7aa8afc854b19ec327852d1fa2162446797510aa1091e1f6941882ef029c040801d023e44cc33d80d10c9e05dc28089d919fe22a20bbce211359047e1f68ae516da2dd45a4810f8e860b22053c0810a4e029c0879011102204dcbd28ec92c2e1ba441486cb0fc2069c1768462821f0204293810f026e5e9476486e90d961b1c80b971e821f029c0408527114a49bc08797a51d921ba4365811f0d8d043e5fb817d20d64eac36540a78102149c0538177083604dc50882a518b2228429f8161048e2844bd288651cd2043a152c1ad034e1cb432b4177814e0204293805507d62294454860518b2207429f901702fa1fcc32b8a110e4a14943b4876f0d8e16e404e8177054a5e944328e692be914fe365872d2755029e0408527014e04dc50897a510ca39a40878b40826f4d7c3028bf9223e419401040a794c6020429388a511521fa409b8a112f4a21948d58e69014e2d02293d1330dfe405c36541378c0a208c16987e907e2298c09b8acf16122c4c5818aff161a2c2c7ca8743176a08a4869917b014e14161858c0a826f04dc17a8b48826f04dc5688a9b164e0444b34413794c6181441182ef0fd22e1c053c0a7021f2b745538b750222599499440a7a54e445c7628743116631ec73485050ec22114a6a856f155208a40874081814e58145838081014e58142279777014e58149dd8b3d0df2020420d8fa90cc6029c09b9605089e1c8c2df862f095e27bc5ac8af116ba0cec1af879110e2100c0b283e6828f051c5b14137826e5814053446d895e12c45b188b5116631ec31f8461860e162a22fcb7b08ee2bda204c4af081212c222eca9f13ba2aba204c1e30c190aae9b78b27169214fc3758e8e824b432c5bd40a78102) (ReplayFast.packedGroup 6 0x461c436886f02722f82163c5110116269c9a289c7101a265c44d42b996422ccc5b385111686460c6a4874102732d9c5318b2113f6350415c8def228e1b3203bc07702722dd4aa4953883f70bac438413980ee006c09c81fb058e2c9c05d8b390f5a4094589832b15fa281c1db835f1c0a2d3c73b8e0b05e212a407984210f210b1e03b977b02710aee37781b51aa107ee03b81fb02710ad61918e0d0b22025210ac6d71ba107ee416961683a72d5c4cf40ed81da0b6a09ccb0d08be54e45bd40ed95ee27ec262835f3066417472b84d480ef01dc5b440958dfe1b1a03bc1fb003604e407689f716ea2c2c58f8b310f5a01dc5b282b50c52265c85c8ee5012a2b744b5805f26de05e40de8697308624f421784b703ce41f466d85030359025600d82b5217232843f48c592a6e31dc0c688630de21a5a03bc01b01da2cc409c8b1f0f5a2c2c5ba89f7112201dc56e805f078602544cb90b926de040477281d080ef006c0768b3102722c7c3d680770c52350c0688ca11f4e1fa410f8f9e81db04e40fd801b03a603b410a8ae5140e2c4c59c8b2700be1eb415a8629132e5dec195811b1b0e382c29e81ac856b1bfc16386cb081605f49b342159a3e04e441680ed03a6006c15a82bb0036351c73486e908de0b1c00e8c211a8e1bc43148e69038a20b481292af06ae032482e8f5b03a206f40d2821d1f56036476386d706f6085416f80f2858f4d6c08f88a90d8e1b2c9af8453081a534c0c185a50b5200545eb8f050f86618215ac82d1e6900d601a8b2f15a61d0c5da8231041f08a40c741d382720fc400d807701da347c1078b1316722c9c4cb8ca1140e5dec195874903a63192107c82d1cd2328423787e9246a0a9c88840ed803603b409c882d041e0ad415dccaf15fd0ad690c9406841f20b400d8f3480ef113c0fd801b0dfe328436386cb0bb2015441187db05f203fc1c4868700ed04e60fd801b16f604e415a8d1f16f62ccc3148adf161a2c8485c8b6f13f650347058d191972083c1ae84fc856b2dbc65087e92a6e54e4152d81b222104e6590801b16662dbc586865b07e2224437f86c70d9605f40c182a515be25ac09c8c5911524d7c2d280151a3e54e4ae282ff0e9243240e2858a82732c845998b6f13f6298c5b385110e8644c46088d2b0aea04e46528674854b2c8465080550fd2298c5b385111d8907eea0c98512961047e62c889f023d065e5868e1713f62b7c2b783570192417408a8e5701dd015602a8ca0808b298c3b08d41008904e609c8871008a35041b78d428273298c3b08231045204e40c78b1f19c62cc20c7cd471cd220b463881c50a0904e615c8b3281db03f4a2f4081ae8e03fc8854077a53e113c454801b00ee052c39b85dd0c4217e43634077a4625d1c5eb401b81da006c5838081031e062c4b58077032e07ec29582a51022401c53a8139043e33cc57b83bf15650aa657a943715650a9603b80810036063c391818b032e07ec22d973d15e22d6c20e8a4b1c1603443178665167907ee0c7819701021c8c00d973d16362d7443b904913de135c59e41978102063c0c5896b00ee065c0fd42a1aa1e4a62128ce0b0c5e2d0a0fdc07703f6116c00d8b5d1d6a2d6ca1a8abe83f7063c040896b00ee07ec0c581979022065a0fdc01b0992063a0e9c7e918b21f440c68309035f244c079418f831e006c58340d381a6042409a41ad86b6120a0cbc8a908364d7c2968a2c831f006c03b8b6311d23cdc9ad850e82ef26cc157899110561c6a0a3c47320150036105808f001a08f419e89a9110e218c2e5880e81535ddc4428b3c80ef01dc43b80a8827f0dac37e40f7a12a57ca054c01b010201dc0c5872316b2372c59e407781ee020400d80a9027e3b24b9e8b0716b22bc456c80770e8221c435c8d62827f020400d80a91d921ba456c8b0715e21b2c23b9742824b43ac1264121801213c4250411f82fa104a07bc01b16c503b600d8874815302a400d88e90dc902a600d95d0814f5e844f24077828e2c1a02ac17d18b100f661f81248037006c43b801b063e006c02a803d12be25ec5d3890280ab006c8e687e911a202040c591b900aa2ea44088bd3102e06b40d588dd0d223a9c698934480ab006c01e80810036062c8e687e92372106c4688723003a0fac540807726b64b2c465886506f60aa4ab3839f0172100c0fd8f5b005a05ac02a88830f1620bc307886080ab0e7c12a837b0172072c10f8055014e0a8420240a790ca2a0402a9567073e100c7ad8255005a05ac150823d11060d4432c882f108101de00d91b9083602040c591cd1d96007441185df2349006e08f80770d220204053904f219a3d2c7a680f70a021474076812113b228e4054801b02ee04fa090d04f1e96147407680f7219a01f4348819717520af43f287e1213e16dc37f86cb2b36521a00dc077014e413c08f8f4b0a3a03b407b90cd0d2202a409f801b024102a603e935f057602a420886ff119e16e436340a7823e01dc3488081003a029c572835720f6074c0d740a7823e01dc3488081003a41ec053818f032e4b2c0e9d38b01a203dc816926e832f198442f93f2831f01dc08f907b014e04a4040801d159e2b7c9578ad523164e2c33080d101ee49bc20d935f096243cc9658ee5031e100a053c0770d22094408f80770d224e2c330864f01ee4d7c1b8851d1152)) (q (ReplayFast.packedGroup 6 0xd601a98510b3100d600d805f01220fc42ac856b16a6232401a827d19562c2a13ed5371192425413e8b0910c222c461f842907ee248c3e8832b2fd509f6a9b82a5159e09f431482aa854b54dc4598ee509020a2e4308d0f1376144c34741f19822063a048d537012232bc2cc409180be00b4a9b88c90ad6425432d8559003602445988b650ebe21846e28a510a2605c6263861512f22632048c2a51cd102063a18bb4805b017c00d8081005a05c40488b7516f61fac5b6417185162d0a048c0811122006c02f802d305625ac0f885990ab202440b882af16ca51243f887ef239e362c772984103a206948bf89f901c224744c4838106b61854883823482e331a431387eb10021ffc1828d8b1dca385cc21409198d2189c5b78b670fee1fd4875888d060a03cc33a86ed108500b61f88559212a2324016899f01762524478895f121e2644313898b08320c0c4d991cf1dca06f44388ec50a1606b2016c8c9212a00b45038b1316ea2ce45bd8b6d17aa2d24bbd8ae5150e517c9e98bb514b20814118857b02e100b64649537005a2c0c5a08b4316522cfc56a8303055630fc45884290c520aca016d5371192425464482dd10c602445848b6515b60c948e78e690f021e0c4b5824d095a00b2048d53723d642540488b0b04fa2b3a16ed537212a2dbc5998b6715be3f1469b8d6111620d6c11886f722220c2c61242aba1d644c40c741719e2a142c1ae81ad0fb206f4113918281231e8404880350c4e218c43091cf066a46141554035806a2cc2048cc891f4253544b587a10786189c41d88391822385c16781bd034a05c407080d90a11020600d82dd133e0abc4c880bb131623c404889b51942388446491d5089e020216ecca1089e006c71082dd16ea2dec5b687a91522087c040cfa707120f6404042dd8fd2232484a83f1003661445858b0d161254943868c0f04120b740c742ab94b21a3a09cc989064504b64198b5081fb277418f405f80be295c02f8077931630fc05d405f80ee006c09c8b1301fa017c155812d2022284420d881116720c7c227935f0c522b9483e8aaf074e598480343a78d0e534c29187df2b7658d491788b70a32181c33c42ab80be01dc07e8753003604e459c8b7b164e1eb45898a070f8a2244096901108364edc56582ab15fa0e9c3148647079a2b9454391c119e63c6478880d92092459c00643cd81a2106c12483b7176e491c258812b155d0e9e408801b012a1bfc1ee86cb29a6069cb5542ab9626006c59c901108362044503831f074e113c314899715ca2a1c83e84af09620cec0a7893d2bc2341a096c07701fa204409c8501200e1dc410f87c304922b94944901080bf03f400d813916722dec59387ad1626281c03b8bd51692357cb478543038642ac02f82ab295251b42b18565025a1844808869708360fac48089370096079c1e684b687d711e40d242ab80be006c09c8b3916922c9c5bd807701fa281c2818a1109ae0c7a02fc1391692006c59c8b7b164e1eb403b80fd0a8642acb478d5f03862f544088b13140e017c28094d3295251b42b185650fbe02d409686111052404434b8c472a0a106c3a684b3043a323202fc1391692006c59c8b7b164e1eb403b80fd0a8642acb478d5f038620445898a07200e1dc410f87c304922b94543805f19e6404457e841b063e12bc155869686d7184c2e8886881fb006c09c8b3916f62c9c3d68b13140e01dc5b680fd06d62bf41f5847508e61e9c34583bf0fd206945a480b100be51b4572862907b90fae09c836b15fa006c07e8b6d16722dec59387ad1626281c03b87a70e8235041df8b49080a323c44e853d040a0fac3f48a0707ba1a4c572805f016110161df8b490fd21d04503885b09a25d0429e8ae507ba0fae314946d178e02c21eec0950b5a5b821dfc741259e150c268436b803604e407e8b3916f62c4c1b58b6d16f62c9c3d68a070f4e1d04647889d0fd220043ff8d410a7a0e9c079821f040a0bc46a180d10e0e3e9c572436b803603f45b68b39164e2c4c503973106d61e9c3f488010ffe0e9c08085fc874f017c6508ae486d72c9c00d80fd00362ce45b683f11626281c44883b70f4e1d044e387ff10b6134425791870efe47ec251413982723e74508807702722bfc1b5831f00362c045868f9b11621bc47ce81c50c5220443d689db091a06f41d783a70a02191c06c8ca1159d0e9e408801b1602401c3b8821f0f8609244b58ec7159d0dae5848f9d00362c0458685110f5a276c246848f1f3622c4967836b05f218a4378946d034a03cc058886305ba3e7a1b7c2710f8504e623e813886d71a2c2c543538e0a005209cc13911650d46394869710020cc64c28866830700540c186ca864702c417742f98c52144c84842ef8c2a1a5c4344139906604e2100c6f704010b1e36385ad0b6a4d7c03e8bd702fa3fd209cc07700360bbc57b8139102253ac6d688290fbe534c803821f19e62b7c15cc2490f8504e6177845f15ee006c03b87c511222c845998c7b1b5a22d45b384c51e4e0ae409c81c30cb60b1a177d33900ee006c26282ef116620a417c431f902230c445483830b5a4d7a17cc8110fbe534c8088ca1200e106c9418ade85df2ccc3e28891057222cc32d8b6716421f14448813905925cc416342c9a1720a6e37f80950d9616b40be829a82732d9c59083071786) (q (ReplayFast.packedGroup 6 0x48c88385cb04fa498430a8473131d04c641b8c230f2a0cf41528181034a24dc4c4819700ce107c17784b705ca079c14083cb02621dfc4ea419781e601741a389de823f20443dc8e2d1dd101768c2898480ab00b402f8055003a059c0b183b280ab015405d898b12be295c02e8e691322277401688110176267c02f88a901fa3ea44ff87b928ca069c65e86ca81fb187c294817080bb295c05d802d01fa2da202ac02d00be015402e811f1626065c3dc8fb4832f2bf426c97a717362b9208fc05d142200b402a96171d9220a4374803d10221f843ef88a90b5a0bb40f7807c80bb00b402a88110f8a1d4c02f85590036224418f8ca100ba2c4c59c8b7b16922b943ca835713f20e844fa8c23034a26244d280ed10521ca41a3880f0c2a0b82076c8110fc22cec4f6901080eb0d5cbf090490e9a087408a854680bb0154016831f00ba0a1c586405d80aa00b418f8cab07fd0156016801b00ba2c045898f9516162c3458186271b6e585c73480552ca64aba02ec01b00ba01d45ba8bd51e662bf203ac01b142250ac61f8b6f168650f457b835f22d203b202ec02d003601745038b7516722dec5ea8b492ef61d243ca8d870f0630ac7838e77094a01d42bf8013073101d602a873d00ea2b9202ec02d003601741f6805480bb54dca15805d0f2a0bd48e783e91912189ca8286f5187e3b94b3292af037a06b4705405d96de2d0ca1e8fc5032d015622780551942104cba8805d221501de2e6867480c339a4237811e80bb206c63e88cf003e16e4368402d805a00d652b8076805b017c016803500c22c4c4b5816721a24be45d48f9b00b901861db803480bb3284b0b403580ba2c24589801b160200b401a820500c22e84573829b0c5222cc3a083971c4d018602e8f9b1625017602e806115fa2db400d8b3900be00d4464868306be2edc08381b50e82323c29c867918261bfa0dac02d006a006c02e806115fa38145db8b6d167208147da8741106a2bf41af8a0710e218ac31484a90bf61bfc04a86cb0362043457285ad290e2abc71c86fb00f9018602e8205142230fa02ec2b316da1d0401680350536006c59c88c9040a06d41448bfd1cee2b2c03087410c52281c438801306ae21ec3d78ae5155e113c02e8d92836b0acc5b6805f005a00d4464801b040a2ce414d865b0ab206143a08629140e21c4009835706c22b94163847b05922b2c19e8311036a12d2164c44f00ba3e9c1c480d107b200bc55742c7906a18a4443813f044e08f436b850b0d7a064432442b3995608162628b67161a2dec102845f18f6006c599874101232bdc4fd92f306be42940484205806a00b414d82050de24ce445a420597b2232499c8b6700362ccc02f80350d0600b444882c90566081456242bb896a29a425842b38622097c0838c8b19363202102d33907e227ec13888490e82271c0e8808b12ba255c1a084af230e11048fd8357012312a44384035806a02ec58983b7006a02ec00d8b6d16f61e845a48bd501221d046154091806a2db4048820500362dec5a48b3900be156457e80bb0f422c4c5038a1123060d7c1d082ab86a21ffc394420580362dec5a48b3917aa346c10242a58842460425b4227834a08cc0338138840b2bf405d8b13140e28448c1835f07422f0c4e382328123006c016803516f62db405d87a116922ce43a081850121060611382bb096902465038d372fc2004c1b0862515ca0e642bf8090806b00d4102899f053236b40c08205806a006c1028caf13b62c045868b0916062b9c31387a1142a42d48a48741191e0e641b39524840b5e0c7cd8035005a4dc400d8e9919121f1470b8ec90dda1bd4419862715ee2854424874103a221c44a08367073208f428584f7040a4d1213ec5cb066108ce0e881a5020202c428992ba840b17142cf41819066262a01ac02d003600d45808b0916063e6c8f5809123de2b3a0b8c5ad0bc100d601a8cae824b197409240359066006c599803515be2d9c8f78b42806b2d0c016803523d6024201ac01b287a2d9c59988c9006902462278ca124de20640be82c72ea224243808014806b2d0c68d8e1710921d040de8ca10fd227ec3b084ed0ebd00b600d805f005a00d4048827d01750246b108b1316ea2ce45bd8b6d15fa1fac3a1809123822b94543841d28be2ed4142837a81232c4c1b4865b0ab2024201ac02d00be006c0b8803516ea2db45ea91c11e2900d613e88c9040a15640c082331616166401a423384662cc45a08add15ea55244b5841d116a1bb41668dac84670a940c0cb6f287a2b7c1868af682e300b402f855900360da40b880bb140e2c4c5ba8b3916f62db45ea8afd0fd61e843a18a911e2a0d9451c8d2b0a161a4c49f898903a61854417818083a721a46f3833b046505c6016805f2a6e074ca9b801b2f360acc1558170856754dc464909513b62c0ca2b952515ce1e04245836506ce12241cc42abaa6e0aac6d68af485572324a9b979b054b15643f5803484fb267c20c8b5682e305c45b2426f8a1603ba102cb09289236b45794171aa9a39a201ac82d1162343c43085e90b8e18544c491af04de25fcb5f402d80be156400d802d0cb600d405d8b7516722dec5b687a10fd61d0ca2f85132ef621843c08a5102e102465bd977b16ea2db43a187eb01761e845da945f05120814030982f0f02294411988c1098d) (ReplayFast.packedGroup 6 0x351c73486e908de1b1cb3d97a0805b003446f802d0cf6193c05b907b0a5a06a462c88f4816f00b433d864f0a0244cc068800d11be32748de8073003a4b2c05c80b70fd23cfc5fd40b9801a237c64e92cb0cf6193c280913301a22d9c9a28a850fd23cf205bca2f2b7a1e9a016c02d19ae0032016c027001a237c64e91bd00e64b2c05b80b9005a2dd47a48b40805b4b2c01680b995e62bd45198aec816f4b2c5b38b6f14662d0a039d48d001900b67ba86a6804f003446f8c9d237a228466b88a505f65e8462281d51e85006e3e8890d0fa9003600680ef005a21d44688f37001a267c016887511a203bc9ad829908e2229420d8723004e062c00e898b003625244c887491b5219cc070817680ab08f408c400d804e00b40c580ef0e46006c0068b01160e18a4468935b15ce0d6470582a316150036013802d031625ac391801b00aa27bc5968ac716ba18a41ab88711c162d6c01a8073001a15fc2bc4073805a1c8c31480ef004e062c76380d9043e182c323400d805a1c8c013818b06ae4124314896b1c1603bc3a98891023a24ec0398cdb23ae079c684800c80e702dc077405580e600b4391862901de2344452841b26b6009c965818b12d6336c438803506f20dec10580d90e920a8c013802d031625ac05680ef11a2229420d872326b64b2c4658dfb00a901ce077802d11a2229420d872326b6009c965818b12d6006c4f18aeb06f611c479b840108064b2405c807316620ab40b2812b00a9046649481d10232274202ac40302d6100425884af03ce0c0449b891303b63d6c02a40ef829a03bc43a4139806a04e4875819190e20d743ec81ba829b009c077802d003625ac0c58723029a2d6208ed049023905365968b070c5257cc09cc86d05f219a48758745025b1c1c2b4837c81df009c016896b0e4622b400d80ef025a4b2c43b88c919622f544388f390e8254f444241319cea21c2096c8d10dc903be0168877004e00b40c588ad00362f5407b4027804e21d4013802d0e46006c4a48629213203bc539837314ed03be468931681532ae4a1d89b72471009e0168877005a1c8c0778027213204b46108b0715e20edc1af80a8825b009c93d814d005a1c8c0778629004e42644f78b5b167a15fc5638749025903be013802d2132006c59640338e821e8401992bb0ec6200402e87bf0262441a019c50b0fb2076c19d841f036e04e2013c02716b200cc013802d0e46006c59686292f962bc2019c02716b200b443b80ef004e00b43918629032227bc5ae8b3d0f4215fc3a08185185600ca0c8c0ef005a009c3918b070dae1b4c65089ef16ba1fa42bc87a10c5215fc52c87290d2e21a40c883bf044d06461db8479178621b425e414d90ee00b2077c01b165a009e01688d1262e00b41b988cb0e4606ac31480271e662d92013c02d0e4606ac31483731196009c1128b0a804f00b439181ab06e6232c8e687e901de05343148be10c8a009c0da8a150c860be481e87a10a1606440b6816b0a76076c19d813910d217ac431414d805a1c8c0d588d106e6232c8e687e90dae1b4c0a688a50e12106c1db8629036a1e840dc8dfb16822904257857f14b20cec25c41b9984218a450a87431e2a06e4687899906ce3954285823d146d03be016872303560dcc46591cd0fd20da4374814d076e18a45f08645004e285432182f90a1606d43d08c7103a637ec1af8bb7017245f40e180ee83a71e8450a874315222f1c49f89890c2a074a0dac22516dd05360168723035618a44688373119647341b486d70da65c24452807b0bba106c7e4873b03be06d42628ab70766059c548814d043e491a0daca15096212dc1908dfb067a0cec3df8a90835700b4456801b16622cbc0d588cb06be3d7478a41ab86e600b2038cfab0c52190c28590eb00e2047a019c1bd006621c20d3c5f7101500ce43780330071065e852889a823f18a408f418181d60e320abc3b7162504b64388625002641742ab411f8c8a26fc81e411389520e5a076c11120e100b60168b07005a5fba057c02b004e00a492189d2815b2a044e9405f83e22d6a02ac359083a285c67940518a161f6410e853b0dae239c81e40358c521b5cbdc402d805a00d2018c12d017500b60578a11015a4b2c016978b187e5464565402d815a02bc965805f005a015401888110d06006c3dc8e0111525e9c3b8841b1c220e1c10f851f28ca06ac0288a1f01da475c72440ed96662b7c66d8aa880a301440ab40ad80be00b40578031142213643dc8fb5187e378a018c0af1422006c4d580ad25960074a9c8a0716262ce45ba8afd15ca1d247058629006102b602f802d00aa02bc508801b015a54e459c8b7515fa18a479940ad8492058c3dc801b0dfe1b2c05680ff1cf62e2a057c02d00be02bc4088ca101da566c33b811f063e40449af84530a52286c3678eba815f02bc0898196815f02bc02a802d00be006c3dc811316722dd4572835721821bfc04a86cb02fa0e6cc304113815e015432d805f0ab2006ca9b975b0302276c5808b0b159e30fc3a4879506ae123c70580130c563f540898780830332acbad40af80be0154341802d015e06040cbcb7515962f9ca1a4181aa6e61445859435156902be227801b0f72058c1248b8b01fe31bc20b9751119e31f4057821b002a0a7c0eb86790ada2714885877482470cf409882a50302)))) (q (q (ReplayFast.packedGroup 6 0x23422c92450031029e5968629111102360168b5d014e023400c802d00c32d6c0da89e500c24d6a053c02d16ba023401681cd2c4902360168b5d005a2b641ab808d165a27bc00e936f243642940e881bd12ba589401a862906ae0fc40c3811c811b0234053802d02e5029e0468045003200b4006881112d21ddc41487e1146a253c803408d8032023401681b500320234022802d1b7a1ddc3408246808b00b45ae8077005a01140b9407780322044016905f005a2fca022c01902ca00b444880a7008a02dc0568aa31b7a2b6459e91a1165a1ddc06f92631ff634ec8bf82e300ed02de022802d014e006422d953711710236408800d14ea0232053c0450cb600b44f78b5b1b7a2b641ab8ac711621d2461f8e0b038a123473b8fd500bf06f424a858a808b00b400c881113ca589200cc02d16ba011400c9766808b011400c80b6808b017c0bb8044810302f45d040458f42006402f8129005a007496580af15e2011485284871742196c05e4045ade62cf437680ee803306a4053801900be00b4006804505a203341ea90e12c96330410f80d115222c7c59881371a81011600c805f001a0f7c04080cd21c2592c660821f051a03445488b1f008a04de4358d428103006401683f10f422d6c6de926715b244c46058081040e063a00cc019014f00b45ac401980be029c00c801d001a4cd48708ba921de464484f849a803300b402f80a70f420fc4094800d095622444f78abf02ee2b641ab822f026e20e44dd88610ffe00620bbc7bb001904de90d87a1001a12ac448835721a608bc49781a523ae06744ad843f05be02c4033828110d23e042b086c8814f0034224805f014e301c00e40e18e22060a053c00d0892017c603802d2436017c56c835721a6029c59e917b03a207344f780e105d63c82053c02d15b200344b4802d001a0a344f78f7311620734869835724361e8437882f9006a18a40bb405f814e017c09b8ac52bda2bda09bc02d2c4a029e02f8253014e04dc5b78ddf158904de053805f026e2d94bd98ac0826f04dc053800d00be074c734882d08de1a8c60541d384a654dc84a8cee826f029c1f8805f1dce00342558891026e27ec5b38b6f158a2b7c52d8d6f045e0bca09bc05f005a0b44053c02d014e04dc5ae8dab001a112472c81d4826f00b402f81d3014f04dc01681cd0dda029c59e4137826e07320ebc833270d074e5ac8b2d15462b644b08abe826f00b409b97e3116a11bc0e981d5801a2e8c9be80ff02b504de0e6802d014e049e5518d9b1679029e0068127026e023202fc02d16ba00b4b12800d00be0f4c01680a7198203fcc108ba280bf00b40ea81b503aa029c016801d001a0fc41468b5916ba2d6c9338ad90f4244c402f41d5805a029c00e80ad03aa4b2c07781d383a62cb20eac0a7005a003414681d30399060e63a818283a718a400e8b5915462b645fa835722ba35b2037c6c70d9601bca9341cd801a11240e641aba07e2bc205bc02d0369029e05b80a7035600b40e9801d015a4b2c077cb5d16b203bc57841d390f200340ddd0cd012d02de0168b5d016e20cc3bb40b7835600348668c45005a22a47a587e9103d029e016800d089202dc1e9812706da0dfc1f18cc1014e1ecc38b80931dd60624a9b8e530d8d02de0d5802d001a074c0dd89e5016e2d720ddc02d037636f43bb41bb805a0fc433e90cd06e20b4c4648b5b16ba06ec56c41cd839a30e493741d3835621e409bc67d026d06ae006808d035506e6175875e835700b40d581a9037206d20ddcb5924ce083c54841b9805a2d6c734846f16b200342248a6313ca1fa47628501080d06ae0d4802d035606d69498af0835700341e9845906da0dfc1f187b30e2e056c0498eeb13ca062405bc0b716b506a60168b5c82d7003446f8cf6805b003466b802c82cb003422c924481ef29ec5b740d786be18a40b6810929bd02e60de81d1043a04043698faa805b00348de80b916da2dec5ba87eb005a2ce40068073003a2b9451c8081050a035c8b940b9805a232484a9537017232c407b8b2f16ca309469a8781178205360e285f3022503de464802d017232c4039801d029a21bc63b9539038a03dc0b2862901de05aa0a6c073212a03dcbc840b9aa6e425446480b9005a27ec5998b6716de01cc00e8adf06ae3db40a68013182208c4314862b1a56076ca07870701e61bfc10684271509061e00684ab11220364763837b05c610fa0bbc87103a206940de82eb114e13b4763416b8f422bd441687eb2432486c14541659662479c734414d9e2a2d9a07bc5a1001902e600691bd005a425405c8bd500e6576205cd095005a01cc18e814d02ca02e407b4165965e5f8459f40f782d603da0a6cadb02ca05320b5c16b285e2cc20b5cd470fae46ba0b2cad30c4e2b520a6c7a115ba5354c158ad515223c547348c0b14b2452410383fd05ae0c2a05cc0b916ce2d946db8b3e817300740a680ad017105365998adf16de1d0c13440718afe00d417c835710e230443a283e7046220041bc837d1d8e1d9c2128641043a01c449989830dd62702095d1bd001902e608c936f243602e208cc62911ad02e605c835721a621c40e882eb01c2046459440b995a62b5410080b8823303642b48ec681df42d485284871d862e84793889b059e045432f81fa81c304544fe40b995a62b543768186816f) (ReplayFast.packedGroup 6 0x1c8c0508b6b15b62d9c0878877167e18bc46c89f3239606a471f811b004e3eec4389049023a0f9426b811515822c747ef807f027501ce00680a116d62b6c5b3800515e6472c4f980270c722db4bc1800311622d9437481f3161202947728b9d1006077c363829d03061b2c2da885900e6040c886821f161d07ce0068b6716da5e0c61f8b6b11620714374800316ca11bc0028af3239607bc0d48e3f26de486cc2041ef8d8e060c2d68c02826f22c444a86af0f9d04ae00b83af115e0e7a087cb5901430034087878f014232c4095818b004e18e409b8b5c836b397c32a412b814206d40f7812b16c507c65e18267051104ae3c78cb10f1e1d0409541ef81422b620dac00d021f2d84050c0a110ee043c050802703161e3c3918639196206d43178137168506d674987fd2165043e050818b0e8200340da8722815f44ac1a78b0524e1028600680270c7202bc138810f11926124658813716f6074c05097c8826f1d0487887fd1b1e42cc8e988971bde08a40d08637075902860068639119232c43e680051d4a43945b7813703e200344648cb10e82096c050882110de57ca050d0e51cc643c40504137919243c409b41d38f1e2a3473187412e72074c31f848114aa248415d41d38f1e1d047ea8a8d13d2022c21b89571ae622620e6c6f3091e22d20bbc125085a3af2092ca890f1e1d047ea8e6310fa0b046ff410f801a2b8c006878f0e822e045468fd51406049432d8b792f0a30fc45881c5021e06f2092c00d0f1e1d045c08a8d14062d1c5bc97851b8a30fc45881c50249043e2c583571cee0532057c10f039a02bc1c28aca815f073408790f1246e32c4013863921ca2a347318ac5045e05dcbe48cdd03be02ba0bbc00d004e48dc0e681d3021e439456280051d4a05dc12d81ef03e31bfc07086c7058a124c2d6943083df43c491b8137996238fc09b4177845e398c87290f1196218e472880a18e8202840bb95f283bf0c9c8a180f283ab21bc1b39149073205fc0e88e9d130e471411e41d3839a009c31c81d503a507760798595122607720eaceaf212a48dc8a989cf0f9a2b0a0e9ceaf15ca2b745588fc127a622c442b825d04b24d145148897180a22cc1fa85ee839b00343a08ac92f0a48e20dad5f30c5e16ea0d4c8030db222520a6c49510e104e6583847d0a6d02be14e8073833e06841c0406783ee01ca027c1a10ffa02bc43687430e8e42940278931124625744a386e100ce0ac421e84870eae3c9a042c049010904b66c787fd112e06849b784f50db204b431180f31dca42e40d2412d8f420b8c19c876710d218f42b08e28815f06843b08def05c60a72042c101023624e449290fb01cd009e006802711e228fc464800d0f6e2524391874113161ff4487875f23a60a148b7404f83a20b3c4dd8efe809718a408e4027801a009c5698b2f166e2ccc5cf87fd160239d48a98ab9051a45c45754027801a009c02589f316d62b6c584947b11321b544758a428097009c464804b0e46062c4b5804f0daa3e2c6c78b0c809f0034391862916f22c44bf8813880970034464984912d632c4096804b173e4a34589404ba1e22c345bd8e630e823f542c740278096062c0138b67003a00345b587230daa27cc31488951132200c402843b10ee046c03a8b3e804f012c013818a80970034255810f1192021405789f316d62c745b38b6d2f0631dc89291cb174a22cc08d8069029e04040e28905134624f487d804f07560fdcc2083af0ace150402583b101a5013e45981c50112488c1878867009e1e1c2a1885d1e1502be0068085021e0cfc0574085801a232408784ab0ab2007405789f316d62d9c5b6912523962e94bc18c3f020222c40e2814d07560fdcc2082db0f0e219c862825f01090536044922304f902be46480af025b00344648cb12f0a2e049e988b3194e22c43a0814c821f0034c2440afa1e204b4057810e825b21b40964191800a2baa0c7c00d16c104b643587470e8a020c09641879a3223ec612830f073102863c797af1faa43c42a195f30c6218cc645886f0eb621f40d2857d0142208448083c9009504ae8788fd52be621bc410812a82ef18c4319806901e625cc0ed85151a5105ae36a88c70289059636e850d1bb104de3a08fd50257434c43e410f982243c489296c101e60bc40c840efa29228ea03bc6c70b6a2f5a039c44701dd0116111827a804f23f43914019a12a47d2006c019001a335c0224019803223c403b895f00e621d400c8741001a237c0134073803221d400c88f10e8201dc039810f121d009e013862f193a29da087c95f06ae34dc4a440ef8936138205bc62919ca1b5c3698ffb24c60b8c25d4077803201dc43a408d83b202ea03bc073008a00348de801900ee01144c882af121e262c1ab82b480ef011433d816a808b21d400cc00d003235640224071a0b202a2030c2a116810116006801929f200640c58723008a2d9c1ab874100c2304c599404580c20064022812b212a062c456887717aa57ca022c01d0032062c3918b2d0c5221dc5ac89ef165a011459e87a10f8a01c2030c01d003200340c588d3186622f496588a5083631142ef89f0808b2d645ad810f167900b61ea81f301ea057a00cc019005a2d8a00cc019008a02340168077016e03dc030800d07aa11640da815321c2601c3d98cc10e2e01e45df40b7801a)) (q (ReplayFast.packedGroup 6 0x20cc90d839a821b09c432d80430956022e96587230f2a208400291cb18a22bf490d95db21a620cc2c582210735010e56f808b158a010c554810d28e905565de8c31002904360218aa915be022c1e38ac50f3a27ec0868b3301be0ce418a872316f60d5c12f91c91b022fb42e081d102120bdc299410d8cb6010c5548adf01160f1c562879d00e627ec05684ab011e0d5c12f822b20922fb4086810910ee2dec8628d810a6606f41a1886b12f20ed4b61408fa0f60cfa021c08b011e2d0c56f8ac513f604ac611862f06ae54644388671008504ae3918878811f04a456f808b078e2b143ce8073065627ec056865b0d0e0d5c12f822b2a3232a45f6846f020e07040478b3306721c8c37f8b7b0cf236042e0853902f207443c2892d020221ac82886dd0c89023e34388771852307c488940e811700741388adf0956001457b808b02560a3456f89fb06721c8c5bd9125155201cc3a983571b02434c0e5808f0f3605940b783d6811f3fec8698d8106ae449406f81551946211c2f9808f10d618b4315878904ca1f7411a408fa24a037c672864710e21b74000808e82df211c7ea8e7710d61d2c3e4817a82ab05e40de893d120a07a46e6412b811601cc056812b16f61c8c43b8b430c5e41ec93c412b81162aa456f800500e604ac5a1867f15ee02b483d8d1f1642502468c8b6f1862126c0aa81ee8257022c5548adf000a01cc4fd80ad095619ec62083571b02434c68f8b210d5a072c19f90c5209205e40de81d1126a24f408081e90db2034c44a812b02de171435f408b95be001457b89fb015a04a40fc83df01162dec39188d9092e05142718b3306961c3c18c408b95be001457b807313f602b4045828d06720d5c1c98b6f1c1650f4056807315be001457b89fb01160a3419c839316de1d24a9b8d81224a1bfc11c8d1f0e2602921c9c3df03f20e4c897844701d108e61ef81f90471022e0948adf000a2bdc0398271015a1a446208d1f164232a46c090d301162d0c7e294090b05022e56f90d31b021a4431c83df03f204a41388349218a30a460f808b02f2560c4a2892708de0e5a1d8c6f7091622d211cc7b904710d2637f81f918522ef439b86c7069217e400a40ad815a063a194c877041d0c9643b820a82f704cc08d8945064902b60bd84ab172202b456c89ef16ba2b1c55f943315460d5c002822b2a3220841d1810d021201b45fe8e770e96087408d8803112a17249bb41eb90ee2d8a056c17b172201cc3a98271015a1c8c0f589ef16ba2b1c55181a906ae412441091cb0266046c080894505ca0c9611a8bb904390b961328e770746043444340ad95b22d8c0bd8b9105ca02b47b98b5d158e2a8c59e8e7706ae044490d91c9074638cc3be824c85cb2d8c138817b172212ac32d89ef1ee62d7456388b1187e0d5c0e2848d1042472c1cd88030352166a0e5c439112e0b940e5417b831e0c94255817b065222b439181eb13de2d745638abf286606a411583572a3200144109049026601a41d1896712fa0704036849104221e1c0448dcf209615241d5c55f10cd0ca60bd8b6315b227bc7b98b5d158e2afca1988b1187e0d5c1158211038a123441087870b820ca40d4858a8657001457b4325831e0c940f58723003a01cc19589ef16ba06a41ab88212092472c08d83a7051a21dc59e8ff909ae2c6a1d3c6d51f56012a195c325065607aa192c18f15b212ac192826916c600741ef827113de3dcc5ae8ac7187e0d5c246846f1042472c1cd85bf11fe172a1cdc1010dc6134c433439786ae0074039875301ca0e7c5428c4d04ca10e411a432596c60e14192829d853a0e1e61f8224870b2b7c7b58acc87031c8c1058be904f50dce4fb8b41163e052456143718a9a24520c8c19115a50d967c5894886bb339c481435b8b9e10d4476435183be07442e785c51262390a01fc28d007d0d063a480a4807f2ae401f8b30867f19ec037c6ff00dd0ceeaf681fa86731b543148ce502890cc601f8a9283230644114432b864a063a193c9ef16362cf40a48abe82732a0409c4325800a2bc2191c99f0176243c3508258837f06fc35d431f80e621d216ac00504b1003600682d4863b00348184311801a3a92187c00d10e50c36006875c861700342674305801a4a2a181c00d25890c06006929c85f700345ff42f9801a534217ac00d0e410bce0068f3a85df003494642ed801a129a175c00d1eed0b7e006861885bb003442842d7801a1cca168c00d2a210b3e0068be484b7003412d42cd801a5a920fec00d03f90b260068ca6858f003458c42c1801a2a0a15dc00d306d0ad6006970c85670034bc242b1801a5d82157c00d13c10ab6006976c854b0034bb142a3801a28fa150c00d1bc90a7e0069462853b0034863429b801a52b2145c00d2a950a2600694ca850f00344f54285801a280a140c00d11c909ee0068b7284d300344714259801a1eda123c00d162108c60068ae2845f00345564229801a2cda112c00d16f1083e0068b80841b0034592420b801a2d1a102c00d16d507ee0068ac883e7003457d41159a6a1ba4052d4450d8d02860068b7e80ff20244794073801a02844f98b6b15b62d9c46491cb00e61c8c0d48e3f0236053c080893d00fe2c24a3d8b9d0cce029459f862f2a0a06b44388379023a0f0499f833d021f06dc50740a590ee01ca03fc00d00e6) (q (ReplayFast.packedGroup 6 0x26444ac8d3482f719ec60f815c82df20541ca415d8cf644cc7e890171fea105c82082bf272104ce33d8c1f1ba60642050c00501410366002887481a7122c6ff40c9968619fc55440b986ae20848e58c4f0171031e68282728173486c8698034816f1b54314936f1386022c90d90d303a102b644a80898daa2cb201ad36f03520f5a003c25f042221c441a8b4b074500160028035000e07ec044887704be0b1a044c005000e07ec1128231006a08bc3ca82850566083c45888b3038a0f241ab825f03fe17040d98bec800f00141128231006a08bc1e48795095602241f88007041602b4391862f237e0d5c14d887100da04447ef8e32815b001401a822f000e082c112823107921e5414282b3041e0be445881c50222032473b8e331fbe0932003c271000a08941188035045e0f240398795050a02b4255865b10ee0acc10788b1116607141ab80c91cee001c04790c5209207440d2823d126e034c86a819921f5001e4598231045e0f2445881c500e61d4c112828504520bd493180b705c6162c11a89bb128625540034089800a08c401a822f03e60d64044872310ee082c3178871058e04442604089800a01560f982b31742083a01ac005044a08c414284ab006a0f1c0fd805507e2022443b835702de082a044c005044a08c401a83c703f61e5414280ad0566083c45886e9011202d6108820a81131a1c12f832f17d901560028225046200d40fd828503e60a241ac9519090a21dc529820a806b00141128231050a02b401a872310ee0d5c0438133041500d605a8089000a08943ca8231050a02b4159820f006a082c61f88b106ae071424686f50dda06f41c995051cee087413d86331c1500d6002820f056602d40448129044a1e541188285015a196c00e8c3f11620d5c23781c5091a39dc063822902ba41249b7803500aa02e406c8ec705c60dea0aec3930b1617cc16640c78d0e307c0c84089800a08941188285015a07cc1ac80890416031c1078723010e04ce10680e5a092135a063c005053902d600e8072811300141128f6b0651021e1ef815c8087119c35e816d03b5001600e8004800f0b841a28866800b010c05684ab000e274c0638a7d15ca3f0c0018c3f1162071400281a926de360473b81d1037a12544a08d7d007e04045fe86db0e9622642ce81930d8100fe6c081a5131225440e88941037a39dc24a81a9000605941a286db10ce226430a8193075e1b04004859c800b001c02180ad018e2b947e18005187e11bc0018add11621ba40f74007807e00141f880730ea6010c05684ab0f2a472c0e581a91c7e07a462780f3023608e44bf80890c5e54140d6811d1c1621c404383e5000e313c08d81ad029e249c09989450202258c11a81c102f60df405a80e48113472c3ca81a91c7e313c0808963023612ac1f881e916920d5c73b9049092a382c18a8b4124e206c418c825f1a961e1c24880891b9e412c1d581688633046c10e8357029e249c09989450202258c494823504563134763905101cb039486c84908473072c0568005007e010c0f4882910560c543178e3f0352472c080811b110e08e418c88d9092e44aca4e8ac306ae0f9443843199596045c81142398086221c3778dbb1052001403980ad0472236424b912b293a4ad42bf845b05190c565a48b4111b2125c48c416983a20ccc13e40878c5e021c3778169203d0bde346855c847320a4bbd88870dde36ec54a8b2720f60a320f4ce3f0352472c4198c3f187a4dbc45881c513ce04043c941cb8e4600fc43c41c18266046c4a281ad1a6e1d34383823506f900fe056800510ee00fc32d83f1008612ac3ca81a9239638fc0e581e91596408c503825f02020d5c1cf896312ee0704248806d0112373c8258787075610c20f4ce3f239606a4419936f11621bcc1ab8d8118860f5a0e5ce3f239606a443b80730ea609c40e58a0702360d5c824822b155e07a41d38b3883d31a1c60f81e884570d5c080879505ca05ea0f4c63904e21d4c094819110ee11bc5038133029e0d5c4a28927073e039413282351899072e1388e3f035212ac086d1cb0219064633d81f907be560c614403f815a1bfc002872300e6010c01f81cb159606441ab951908de07ba0e5c7950cb612ac4198c3f116211bc11081e90396023a110cc3f0f2a20cc45881c523962e948928357091a310c2c5850702c907a60e296510b8212342c541cb8d0e30a44de8d94807f010c8e58795015a1bfc002872300e61d4c138803f140e0d5c65481910726023c5578b391ff62e94045813305ca20f20c8c72317ce52ec1a08b74807f09c48e584ab007e023c1468ba5224a04361ab8c4302c900fe0018271239612ac1ef868707260d244fb803f19522e940b2408ba3962e948928100800b02b400280c7070a2b92002c04309560434045800518a22acc57692cb02df097ca8c8211109a2fb2045c10d00e6010c056808b03524b2c00290491042472c6288aed09ae046c3178ae900ea41ec0c8408b84e2010c25592cb0e461e540458821000a472c6288afd1f8a42940b28833243627242e5410d8086043400291cb18a22acc0b78e3f03520404965825f2a3221dc5f68afd0382431459a81d082df00143ca8ab30cb61c8c57e8833187e22c40e292cb04be2cd41bb410d808609c408692cb095606a44108005239631447a781658f2a) (ReplayFast.packedGroup 6 0x24459c8a0715fa1a740134045a2d231ec02240918042196c3a0878f21ca32c4bd78fd5062205dc05b8487012102de8f3835f032d01ce00e877b04c245ba022d0a50b15009e3a0878f2d82225436a878f0e825ce444a8897268a10b41d6850b01e618ec5e34021804e00840f9833b041d00860139237004219ec65880731f6a2bf45b68acb0522022c255835f0e82097c7fe8bdf03e20e8c5fe8871090a17d427980c1068606f4022821c80e7009c91b8cb10042196c0398087062101ce00292370cf61bfc329864f0a020c4403986c7183241ac2da86cb02b21334a43823f057a3f72013c02700bf083c10287410f1e07cc142865b1fe63f541af8ec3252a4294438826500bd02ae002824504761822013c8c9004219ec013809f96da2dec045c7fd0155009e6588311004e196c043c0d302ee4314ab6835f090e4a5405e904902a1009e0108311119219ec3278501004e290c34e9344804f19ec32785010cb601cc01384231e62457c6d68477095e17dc23040739d5e42543af95ae804f001437f8c19012e5f22010c18f00422bc45b195ed157d008601083110846009c21184ab1422196c236402195e22c1c0108c5d16b232c40bb8b628043001401081bb081d008600283d300e6025c03d85ad1836306401095bb0cda1fca039c073280501d69dd800480e700140978b5a804f226436d89ef16c604945ac401d86d20016002801d0e46062c0138259133e0d94013898b00e623243cb8b9712f501ce013801d03160964002899f13161c8c043895f173e23c452789b312d6472c5ce8cdd1c7e1fa4401811b128601cc4bd80750e9a360c10f823506de1dca03ac0a1188d01ce013801d04b200144cf818b10ea262c5cf907b11e1009e002896b003a062c391808b016e009c14282290c520d5c4fa80870416308c1d080750379009e00e818b011610cc05b800512d601cc3a98723004e1e540d488990daa1b6c4f191cb013e2e72013c08b016e00740c580270e4502de002896b00e600740c58723016e0a141128357010e082c1c0862f01ca03c4003820d14ea07ea05bc0b7003a062c0458433000a25ac03987530e461e540d488990db6472c5ce8c4f013f0404050893906ae41241bc80b9067a027c25b81b7267e079a05cc3c10bcd02de00e818b06ae27ec0458433000a25ac03987530e4622645d588210db203445ae8b9d0a9644cc12888ec811700144b5801d03161c8c1238b0d13b60d5c0d488212396046c04583a71601022e00e8877003a062c0028247161a25ac8e5835710421c8c82481a913b601cc3a98b030c5e03940038aff04563fe454c408790ee0072013cf8b166500760028323000a25ac0398753003a083c5728b7b140e2c4c3ca843306ae1e4444c91d71042472c5ce89f51006028408d81011cee250c0e8823504be387c883401d800a25ac01380870116007405c89db1f362c0405b82111e3a449408640b99956007205bc00512d62c0405b82208117007465580d9000a022c5818f9b0f4a02e4346839d15fd036600e808b0cf632ac05c401d800a25ac043802713f6007205cc00512d6021c013807301160a045868f9b116202e4374907b2e3a1b1a050ca050cce066c080408b96c600144b580270272021e00282f3070d009e00292af0d11007600293390a6e2c32002c01d000a022c391890f10ee257c31783570e2a001406c808b0142125c391802710ee2364487825901be04cc4a486d502d207e4043817b0e1e0d3c0b784e10f86111c9b0912f0a9d05ee427949c82df1a6c0fc88d90ff505a64a4835d12bd021e002849711b2262c0fc83df0c06021c223897b225e1e5c14741338116001406c802710ee04cc4af415d91b20d341aa970f24e240aa099c7230c5e236483d897b0a86342c48181f90d221a1403d88dc804f0014013831f11e22324002898b0116243c16a82990e820d5c12c87fd0ebe140495189b5092e236409988970836101a099c6910c06106c0da40a5a4a22522045c0050176262c052895f187a0014487898b017604cc05282d50532257c15180d9011625ec5ee895f12f6262c2a18797106605746f089b482bb262c4af8c770dd20e4c0b786a502ba01f40fb8c5b271d057640985ad18620e0a045c005121e04cc4a480a501162644c11895e81171564002890f131602ec0998949014a0b5414c895f10660a8c06c89b304b205744da879906ae097c892839f091e40d4045917b02d105760b780fd26c201f40be975102a903f640980fc814b00144c580a5136a0284099894901760a8c06c890f035a02ec4d9825906ae097c59a839f091e0574378817a835b00144c5883304b21bfc0d68191836206442c086aa832306c406fc4451221029605080050266252405d898b10660a8c06c890f04b2064406f81e113221d2492886ff0149037e4a4890301be09640b7916f03631bfc53c41918142001409989490176262c41982a301b2243c12c81910dfe0e4c0d6c1e1068226420c8c259017626cc0ae86f10de6486c0bdc08b03a1057663b80ba8267001405d8133000a262c4af8c3d025504ce00282a301b202ec4c582590cf6028460f8133011e05740c84133800a262c0998799136a0364151867b0142307c05d890f06ae30a412f839f08de244447d8990826703640508005054602ec4c5883304b204cc047817b0323))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc5ea907301221b546c78aa5017a2cfc09d81111fbd02460488b2e811700dc010872316ce2bdc09e8b32806f00843918037025e022c0c58877004a05340ac84cb160603961af80e482b32a6c3e08afe829b2b9c54b8ae90e162bb2045c005006e04bc045808100421c8c3e387c300ae1db40a68075146218bc0c38da12c76041c5778e6e829b00dc0978de30eda022c04089d705522acc0928149146104be045907b0101022e01b808100421c8c4648cb129c61b6436d808b140204e40c587fd02b241cc097835f0202046c17287410299056601080810e461d040fe815903771404874408b80421c8c01b88c929c61b6c36c8cb10102156402282031402069c0c5808b20e6046c24a97ca83172bdc43b8cbe825f2a64bc08aa4811700744648cb115e62b9c960874114a2474cb9c8a1d0f7d00de04580810042062c0978037000a04e468f8877004a41cc39181a906be41240dd81c100de1f0c737818d08ae03ec07981011b2234341728b7d0166076a0e0c1c10c5e382c92c41c1801a2d0444a90471c1906ee54d80e5153d00de010808102721c8c54b887702b22bb4a83886b006d04be09c872315ee04bc1af806f175e56b20c5c08120f6022a097caf715522b141af94411425022e0108081011604e409788c90956009c8398723035232c40c5887701222cfc5cc8b1c812300743fe8d8f23a6294436d81010236250c2b8809083172a940dd874106be19ec7908a9e825f1c8c5b38af706be3724509408b80420204464818b0956009c3918cb110ee0014346974f0116025c59f8ac106be04ba0ddc08b1549009e46480210e4606a46588af325821d046c788970db6009a0c5c005019a23246588021115a2d9c57b8aa90e82017c50940818102063a0b6cc67000902060b6818b00421c8c5ae8b0715e227bc55181a918c2108c36d9073028e020407981a510ee308c59e416d831605b401280210e462d745788b1b06be03942bc416d83160084391816d015a00945ae8af115462cb4839871d10061fb43148f4722de25fc08d8b2b06be04720b6c1bb031600843918af115460d7c7a6816d167a01bca208abe8377062c0108723119232c45788b5d16b22a8c0d490730e82363c1af86db10e2040408d82e50929062e0c5818e834f5d64002419ba6421dc42eb80f68317066c0c595208337066c0c580210e4605bc3e181a7015a1fa459686d50c523b520dbc9fb036b051459941b393ae2bdc57581ad974a01ca0d3c16f00421c8c03a8af106be2d744f78b1b01ca2cf20cdc0210e46066c0b781a683372bc45ae8b072f022d620c5c00500421c8c0cd82490f8e02b43f487790a0200840c587228357106c922419b8336008439181a782a201d405680a381462d720a8cb5916361d040a88b3c83370014010872300825d640b1808929c5065e102835f1b920c920c5c5f11659061e01087230e923a340a8876c82f72ae4ae5817786be54620b7c0cd000905b659e862f193d05a60b4925115d505a644a90fd05bd05665768ae902a318bc5a64139ac0a0012099c877004102f657992f7165d024697a89ae804f007457997390c4500860138021041e0a2c1c34021804e00845038afd1626146c5bd4021804e28443d280210ea630fc57b89fb0121020623a925c804f01540108027140e2bf40408b7b035241cc05e87c502662ce436a862900871c7483a897f02360d7c824887100961d340b680431a0a4dfa099c0bd16f62d8c503806f15960d7c0928b49025f18bc0034125800a19ec2748e6f1e9a1f0a05ecb7b29762dd45f38895112e4444706874907f21acc4384081804e2bf4503802116f61e54839835f01022ce483a8ba50e3a040405e8b49074204364438764817b009c57e8b7b0042020459c9075140e41cc5d2811b02021c741af87950ea602f459381091596150424c410996c61bfc5bd8a07095609c40698c1929762dd45f388631e0e1b8a069c005242e491205ec00512de1e545038559019a2abc17282f110e21d2c28b8f51043902060028b6320f6581419f8878808f14b403d8813042600147e782b90ef1009e43c865b008e02f401380d32bb61bc41af8ba122d23c9c0408e99037a09e4084804a81fb1f0c3b840f7a9a61e342974081890e020206cc389000902f600280470042009c0d5867b09d24e4412584551e9a001403a80bd0f8639bc07b802509e902f66248004804f009c023406f91ee0012013c65b004d011e010806f008e2bb403780bd28522bac8a496c513ae2bdc05b80c1a43628ea05ecaf115da41ec5748af7017320cc1ce8c3e80df1e5457b404793ae12ac0378aeb008e1b543bd92510c520b9c29a8072808f00140108af10cb62bdc4198003187e22c457a81c501722ba46c0858b137617042a0908d10ce09545598047065a376a05cc0050cb603f490b8d81248a162c2838ab280df00144eb84ab00422bc433d84e927220b4c03790c520f62bdcaed883300061bcc01f8af504e21f0c737406f8cf601d483d806e816f20cc6be4091987e318404890fd184a49842e888ec812311dc52a408790e228543c787412dfa0d9c8a48ff71fe6061c13781d480bf0d7c08888710c6618c45f191a921b21214132801707321e0470d883f034d0116002868d0999008643c805f0cb600845b68af313e6021c013c48706be011476140218042) (ReplayFast.packedGroup 6 0x65c0f940bd800a010406780370e4600041d4804f10ee046405e907f05b9033e00280370e46000406787c700de034c62f845b10ee0ef41af89cb153e2a6c5538e5709ad033e00088c9019e056462f94530e821ff40008159075202e2067c005006e1c8c020813900ea054205cc00501b6225a02ac16f05de0f3c17d4037800200dc0ab80cf098900de000803700aa3b9a043c3bb157101761dd8ac480ab001401b80cd00ae00040c58d8d0252017402a83a903021f0c08b802d077602e2016c00503f22b849148687005a2154897916a80bb00dc000805d0212050a02ec00500aa00dc0008311056201740668d8d03160bb41dd810480bb0ac41298c890c4e021c1078acb16da2dec83a83bf23a61d047fe87fd04ea30ac02e8868810f189c0439075025d045e01b810d8246000202ac037000201547734109830e60741e881ce80ab00dc00083a9029a015ca7a800503f229c201bc00100aa00dc7b780d31ed6317a069c133000100de0948037036606d468f827101a632b405c8afd16922f5459c8b2716f65b14b4792550e3a41cc0808117021902e668f80b91fe63dac5908fb1287a2d0c42391490b4d02e657b8aed01722ba2069c00129ea00dc0d981b51a3e0ea4069818115fa2ce45bd94bb16ea225c674842d08561b5436e8108830354dca9c8fb100065642069c0050d0e09240fc80d310261de42ed85230e6e060428c82c307e506ce002803704e2000418881b3056201040ea8055039604164648cb1020a00740e38ba11d86121c83a8ff32f06226c3a08e6303862e1423441d585da2c9a01bd4f500020ea409c8f6f036641ec037953729c20014124838d01f619ec01b9390810f021c10241cb803a189c46496c5025e2db45bd91d30e82020cb9c8a150f7d04be4648cb11b160ec4533812f16cd071e36a862909ea2f845b341c196da2c9c1df8b7a836b00143dc95f083670ef417d41ab800a176c522418b877607ea0c3c1fb07a208ba043c741010d05ee1db824682ef2a941e78b0882df1ec45894159877a08ba0a6c4ef0009051e380835282872b2c1e88aae827b0ef454e4133877a2a5a097ca8913d1048e1dd8abe823b001407c8d0d1b2903f636a889329b503be9df800481cb189c07740dd81922dea061c8030ff22dba04bc01d113209843254043803a298c7578f971f4249fc69380428103025c002405faf022cba028c0050cf64eec899830d0c9d013e5748aeb1dba2bca025cc3b1f5d010e2888174806f01ec04b4033968a0012013d21b009d0086002974f012d001e1168622800300040038133041600840f9822f0e4618bc088811c800f000411281f3050a008439181330416001c072820c800f00140008133041600840f98007048e08943ca82850e4615640138229184600cc1028163024607ea019c01d184618bc3a08995142a34dc1b3803300c61084a36814700a1009e09c8080800f0894142872302de21dc10680e50415000600280210e4622b401b8027000e04cc5ea804b006e0084456813317aa010c00080071a3e0094391805f03522c045758b1516522a7487e8fc718c2108c2a18da1184602840a391b317e1012e36a8643112a14043f4877905721dc2021c00100421c8c01b8129036e06a402586d50c521dec4e18ce9112a0b9c021801d0ef61b5444a82e70c522b9c91f8645029e01a449389871656038a025c0210e4600dc000812901fa06da003c001004e00dc0108723115a001c02f813317aa32b409786d50c8a190c3bd8ba508ca0ab444a80dd01aa14043f482e7029e046c34c8935009616449bf83fb018504be01b81330002001c65680210e46017c2ac8b0115d629fc5948a9d0846071c7e390fd18c206a461180a10db61a5c13e40fd852e2c0202fcaf7161a4bf45994007800a15640008027006e008439188ad0252058c0998bd5195a035c518805f02f64bf455a835f000d035e65681b480bf000402f803713ae2b9c5758ab30f2a48fc5d28d5504be282c045c1011419017e57b832102ee2b12000c005004e00dc0108723115a12ac0458001004a017c097887717aa04f436a916f0ef6190c44a80d1083614043f493d101f9017e3918b330c5221dc93c4001800a022c0138753006e008439188ad0ab2017c06b887717aa32b4083907302861b543228ba50ef641d444a864301a2106c08d87e900020e3c96b859100960fec9bf41439652396c08ec35f17d5041e255810681af017c0108037004e022c3918143035241cc0a686d50c52270c83a8ce902362a9c1af80d7023905360028b31015206ac6484143806e00843918aeb24a62bd202fc005004200dc013808b0e4622b457b89fb16662aa431488771686017c3c5879d2be22b1202fc1110a8e017a045c0050042020446c84ab004e00dc39188ad07aa07e40b7808b025e21dc6568bd5027a1b54322877b01a2106c9e89092827b2c54098c0e5165104be01b80210e46041e57581b301231b54402889481170014010808102de07e41ea8027006e1c8c5998b2110ee45bc5a180d12d1e242c0838142804f00dc0108723004e538c36a82df15d62cbcbc08b32804f022c25588c9006e008439188ad0122009c658887717aa02f436a8d8f0c860c0c58e850309ad02f61af813081232d9c5998edd1641022e25588c9006e008439188ad02de022c0d480271962)) (q (ReplayFast.packedGroup 6 0x740424175803a05d2002cc95000900ee01d800480d701ac002423597160012118c3f3000908b6678800484573acc00242218c2e001210bca6b0009058e0b1800482b7056c002400f801e0012101cb8d000907f61f1800483ef315400241f38f8e00120a9c153000907c651e800483df464400241ed9a1a00120f4c7cb0009079ec03800483bf321c00241db862e00120ebc37f000907565708004839f312c00241cb9cde0012049c093000903ae0758004838f13a400240e7803a039a0e1cfcf000907061b680048083010400241b39b2200120cfc01d0f7d065e924800483175b640024187b01e00120c0c01d0c4505be718800482d3491c0024165a94600120afcb9500090576504800482af485c002414d803a12fa0a1d22b000905069168004827b48a40024133a1ea0012098ceeb000904be717800481f703ec00240f981f20012096cba30009048e00e8236822f0e3c002410d87160012071c01d01c504262258004820f113400241058886001207bc24b000903d611f800481d3090c00240db848a0012069c2490009033e11d8004819b0f4c00240bd87b20012053c3d50009025e3c78556812329840024087800a1a1c07c9019185214b4b43405f88fa2c0202ed23f217249443bd82e70c521b544e1800107e211fc862835080971b5416f86d913c62ae45978ffd2dba077a021cb6d1d5e2dd4766863b0e863c3c82e80130fb1001e002800108860f54003980702a63acc1c5807901d6010c3918c4b092e06248c881ed05d2136a021c00507aa0004221800707163accc03815301d6010c107818f03f201741434043800a0f540008443000e0e2c0688eb3300e054c075964b0086012c0fc916f167202a402ec00500f200042218389225e489410b938d10523752025c00500860004221964b07aa02240534043800a0f540008443000e0e2c0a980eb008607e45de81e5093600542c99190808700141ea80010886001c1c5815301d6601c759807b07122d8c1348f1727da07b49c6801509ba168c0a04007800a0004b2583d50086009c003828503f608141128229041e0174314804b03f2033402b820d05ae265c6a1946d01a21e8c90d815f02021a1c16d820a80bb0014000964b0086009c0038229040a07ec12983d50886012c0fc80cd061e083416b805d201e1eaa02ec20d044a08a43d182850002017433a819f28da462416887e902aa1a1c37f8c19058a1f8a02ec7ff0c2609dc1b5404b8002010c1578027800a0f5422187231896125c8c890ef05d20e4426d80f503da236a003c00500860004b2584ab0252033400381b700be00744f18ab916722cbc043812c800f007400280430002094cb2584ab07e2009c01b800716da2d9c5d2804b1132225425f819d24e6075a025c005003a010c000964b0956009c0038b67174a2db4129803707e21b7c02594811f2e35f4311404b803a001425580012c96010c15780270dbe001c0668b6d16ce486c5d28ac107762c74129803703f20f5422183f101d2012c44b862305a640d403e88290b5a30348ec404b900a247c2a0848f3081001e002804304a60004066964b0956009c01b800703a900de02589fa800f094c25580370dbe00746938511095600041f8805d0ffa225c7cf800702e901766938ac50a22097c3a08fe51c1e004c29e8414804f094c4f18b39165e021c5998d8f0ffa225c00e80268087001400084430086017424b8097031d017600280012c960a340208043041a0b5c1ea84430542063c02e82dd01a20e4410f82ba80bb00141078041041a0814159805d259e0a92021c0050002592c1468443095604a40218723092e024404bc8d90c05024636a800107e202b40db8d8f100620144f980728087001402080012c960a342558129008606dc02fc6d50c5200041f88d8f0c8627cc58e850d012201ca021c005003a010453180012c960a3413884ab07e2017ca8e8eaf032a52047d786df0dba188c02182e31afa423c5b3405f800a0104000964b055e298c1468271095604a40ea8cb100ba096c31381c118e65b148a492550a8636042c180b702c9017600283d50886563c0d8403791322254173800107e2201c28880968003000402e803702cd013e27d8004806f000402e90d100ba00040bd8005009e1f1c124805f000a00dc39186d500020ea444c841b08d60e4202fc05d292a0002027c12900ba00040bd805f009e0014000805d02f6131450087fd2c0a000402e8ef102f5017e000805d02f600dc39184c514021ff402f813902d1017e002800100ba05ec01b87232eb202b2027c05d006e1c8c0db804f29c60b7c97e805e80bb000405e8ee7017a00040c5805d017a00dc39180010752034c04386290daa033c46c81f90c862264280841b09ca130c3bc405d817a00040c580bd006e1c8c00080d3010e1b5402e8d8f2c5d034e09c80cf821a02f600280370e46000406780bd02b204f431486d501a6092432185011c89034e00080bd28a600dc3918159019e04f436a8d8f18bd02f60678037017a034c06d8225031e21dc00281f911b2092402083051b0e09ec078877902ba534c07b95bb0e1e380a06dc005008200dc06780bd049221dc0948723036e041c06d85010ef21fa41758895225e1b54a5b40db8232036c76b8cad0261036e58a86b5162d034e002878b2be102f601b8723017a) (q (ReplayFast.packedGroup 6 0x3340fe8081039e125c03a81ef00d604ec02d869e81573abc000984b187a31dc15786e902aa01dc0678b0e807301343fe89f3100a3abc3f48271000221dcc259783187e11f42478b0900724dbc01f404d9d5e1f14003804d115a1c8c55489fb16ce20243a08877168618bc4388b5d184646fc0558b0d079e01644d8888b02220d841b183a50c4902ae3918b430c5e001c00080cd038204c4109927880eb07040ad404d800e01345b3984b00ea0322045c3cf03a501d64fd800704e2000462f81d3161a03340eb813116ba19ec055404d9d5e1fa4138800700022d9cc25803900aa27ec0e98b0c8073041406681fd010207040ad806b0c3a48940c185211db1001e03a810f0072082c04580c101f2001c0bd8225048e0a140948241017a07ec15a81491aaa20d4026820c817b03e40f98039011608a431480c101f2089405e80d302c603ac0b4820d0266034413d82cd0ab6191a060c0390182082c3f480eb03f6022c07c800702f60894123828502520524108820d106e20d46aa804d9ff2013411489010afe0692060c0c1011503ae07c8039000202f4069816303e6079c3bc816904521404a69852301a203ac3238b0f0c52305416840f981f2043e43b8039000e021e043822481f3022c01c820b0c5e081411282850e8206145a68871041a0d841b181a7045215fc071c3990c49030643b8039000e05ec11282470252083c1798ee51166216c38c408b800e00e41128723010f083c1798c3e80871bb418e400f81f2088400740398086001c03a8039010e022c060810f01c62c044f18b29157208440a488351439038e060807500724942060c08b010e010c0038723029632b40a880e3023a05c4021808b0e46001c043814b195a054403a80c11f8e3e6c81a411d93022d22071c16b1671024659c80031661022e048800101f21a44045811d0ca214b40a1408b81221a4407c808700ea00e400390d10ca2140444b841b045a087c3b38b67221a4534560408780ea00e404882710272038c043812b1129021e07180910272010c0038723010e096c1588c89011605c61418b1281c701d401c817081b708240cf408b80ea00e4003889722fe189cbe491491dca10d451d408780ea00e4021800716f62c344fd8b43112e106c21a84370456385c4f48b6680eb01d44644039808600e40438cad030e046408780db0fda200c402889901c6001c01c90d1010e061c06d8899008632b4087815102522ca40a4808a830f010c0438007007232b4391814b100a05440608b1316720a0c5a440c1808632b40038db902d62604b6286f70c4e03020b5ccad16523a64108414b8086001c65690d116f62c345998ac526722d0ca1e923f1c2e32e419b8a3a821f04a40db40878072021c02180911ff21f0c08787ed06e60754342410f80862b144fd8b4302922c8201cc0870fd2010c00080bd03e6034c0b181e702d21de406885010a46534c075922f296e52fc3234037806e0a7c3e28b67161a2b145a182571012201c02c8e890e82097c4d887850bea15144258039060e0c4c8c3811a81af2d9c404887c810f010c048800702723eb404387230daa231c06b87fd16120a0c59f40d7808604a40b54087812204e47d68043000e04a412d984b19125f2423e83b714aa22d478e820111664984079814f10fe24f44b840759a3e058c0b240438002024402180d7010e001c44a8897083601d436a8b3310ee043a03ac6870e461bfc03a80950d960a0439c85d902fa079c03e814b01ee045a0b8ce37045505963ca8cba81af21dc0948001000e024402187e900ea021c0db88030fda035c06d889905ce043c31489c301c5043e5808cab1671022e1738b0113c62ccc55c84371006022c6aa40db800e434409486d50db21b6c16f889313c62ccc55c8805067a053c49e810e81af0004003809100861fa403a8087025202f4069822b02c6079c0b4841b036e1de43f6852329a603ac917877b166101d639182810dfe1a1c04a86cb177a1ce439a817d0baa17e40a181e700fa00540a580f7056e062c17e4043808601d406b887701b504ae46480070daa1b6436d82df13c62ccc5978e75076e2ed4b9c8a510202067c2fe88c481b7494415840d790ee612c021807505621b54464800702525f2423e83b714aa22641738037217206dc90d803480870004003809101ae2254048872300ea0ac4464800705021bfc00086870dbe02545de87390e6a07d4b5c85d50bf2050c03e8015056e10449ec831b01b604ac00c8ea100862382095c07701eb03d4ad040db817a036c97d40d78e461fa414f81b1057e042433540918252061c048812b0112046405680d7195a226440187ed100a2cb4071c1290c8a0674034811b130e249459580e282a32ad455c8283157504ae391818710f102460c3809102563fe4193412b800e061c048812b1192054401b855916b22afc5838b5d0146294450e409181f2061c00081f3012205940d38197019e1fa414f814302a206ac2d681710a422d7a0c3c1eb00ea061c044800107e202b411d88990c520b9c322864313863f640ce85cf08fa06020c3c23902e6000411b823904d6061c003872316c6320437480768477001c599805f187d08e603a8237000202f411580d302c6079c20d8169112e1fa45ae87790fda534c2918b5b245e03aa11bc877055d02162a28038803b) (ReplayFast.packedGroup 6 0x83406f8e5905ed00f600482050e820054000820f056600f402281fd042e020201ec043061500560048723000208141598741007a0054022d23903f50056082800b177a07f40eb8103043e07941608075002900f63918001020a001c13482f908de07bc0968e4109c2137c06682e8805300241028007045e0a14317811117d60d843128363237e025a00cc009031d002eba881470d9500260048723001600a475790952902225420d86d5015200640ae821f0ec2606200cc02909560062014c0090e46002c00387c5005200f41498cb1008a225444b86d90db61b5416f8b33153a2cbc55c843514a24aec6f3857b0202046c50e856103a224940f180e6808b01a47d6403d8002001c01cc105039e125c07f803781be39640ad4029800200240058007005200dc44b841b10ee057410f90ef0822305c2378aa515822c2459f825f01d900de005800700520a4c65880090e4621dc01b8aa515822c245b38b3f221a3f1c0d491bf18464414c20811b04c609744a18123079500de0058009005221dc00382930e4622b43fe80368053002c658800100121c8c1f884ab020a073c24b80751cb2037c0ad834f10a603ec04985bf03122c140518895112e321436d82e303010066757800b000e00040048ee7112e32c439188950db61b641f8804503022b0412f9240801300f4757800b00a2002400c84ab0096225200cc06500a10026028803d212a3abc005800700020fc431c801900b6013444a88970ec21b6436d841b086a087c014811b022e1d7c4b780d100722b2c5578b7504464f3424a81dd19a6002405f924b0a29019601e90951d5e00041f888971962065436c86db0181014601e90951d5e002c003801900a20fbc05c4051a12a3abc5b68b651f2e0452026c0451611006601e800b09560064022ccb1212a3abc00083f1112a225cb9c8def0342060201ec7c5009a00f403482b0807b013400382fb0f8a002c035829301ca32c4022825b237e00f45658b6d30962dec19e8ffd24d206a44439105020100f68df862f00020fc401e89fd0dda3a74639847f0216264c09084a11282167403286d904d90116005806b00020abc33d81c704d6014402280f5042501ae026800705f6000400583f1095632c4035825b01ba19fc8df8acb0422097c036837480d70abc33d809f009a12ac005800719620abc33d865b05f607348628d81034a05fc49f897d00d62b045b3978304be02dc837843102463702035c17f12fa07443a090e523b65ce4562834300fe097c36d8e0f04fe22642a481930c6a13c4360404d90f2000405582af03621bfc08482bf0cd6038404a8bcf00ed012e0258f40807342e44f4400b8072002c0358723212a09c443b8eaf032a0134743406b80161c8c3e2808300d318a436a800107e201ac44c8643086e10d4015916f112a173c034814f130e24d43aa84eb018d020e01c800b01061c8c13880071602278c54e8b331f5a2cbc73a83cf0352363c5da86db2e7204040cf820905c9020e0008007020a033402ac1cf01fe0432005c03904e203240058eaf212a015404880bd01ca520444a8bb5086e10d436e819f041218ec43840558016425475780c9007209c444a8cb1112e501c04581a10c76020cb9c876101b621c2005c0c90072001c0058cb105f6096c02a82b10c4e5b1406786dd02220b3c8e180e501ae225c21a811b01e602141ed40d7800e0becc2588931c2e11f420480d681cb0bbc58940cf85625b143138cb100020fc444a889930960d1c0a682e71c2e31cc2c280e520ee035a005c7c50072001c00083f105f60ac465880cf0daa18a48b7806b0ef6225482c8f4701aa10d4c2585cf00d2053c02e87b5130e24d463d800b1381033e00080e1055e0b1437f823100ed022e0038a9d16022ce40458b2e819300e400084ab051a0324000807500720a34255806b02aa0aba035c6d500d62252064d0951d5e00041f888950dbe1b74658889701830604b9c82d916da2d947cb91108157000404dc0e100eb124c16281ee80d718a436a800107e2226432182e70056173c039404d8db61b643b09739033e082410388710c5e1acc3ea8b40807301d4391806b009a00e41388007112a1b6436d809b154a2d9c5848b3f237e3f1c1208c233081026e0038cb102ce1d0439188950db61b6400387612e72067c080820910e218bc54f82e5168501d6026887880d7000408280cd03fa075c098807500d6026c0558723039e125c0c481ef01320862055c04d000e03340008105007207f4040807500d6026c055909501722a945b6867f167d02ae84a85a90d8e1ba405c964916d9026e0008081020a03340fe807500d614840eb821f0262013401c85ab09fe21e439181cf0312026c2aa974f1909013643b80390156425402680bd23b619ec7508b62817b2d9c5b6800316c901360559095007200040fe808103ae087c02640ab800202ac05e8b6716da32ac58440bd800200e444a88970156068413880bd0db20abc0dd8174817b225c20d800101c25d441628b930fce08c43628076815707f404080750126085c32685ab0cde13fa02dd09516da2d947cb8136809b085c33d876a80733abc003804d100620143fe8aa513e600e459f80ab0e4618bc8df8c2300b605dc584813b02223f7c2a28beb06c20d8c3818399066a441202dcb3f0e4618bc0008007020a)))) (q (q (ReplayFast.packedGroup 6 0x7ec22d820c800b001c006822f0066091c1e78285002a00240788877044a082c385820d031e14ac00281f105ed003600080150e46003400e8019000e007c20d8009046a03fc20b82a701a2059c012916f153a2c045998b312876450c21a802f0fda006a00fc89901fa225a00ec00d0032000400a87230012001c0b3801d046a034407f841308de416c2f18877195a45bc54e8b0116661c7c8a1802f03524bb413383d6803b006400a800702ce002400687230002106c0a1877b1132225c2df881313c62a745808b330db6201408d80a1009a034c0b68779162a534c291802f075e48bc059400d8056000400a801d0032001c01e87230012010c11a802901f6034c22d800d093e127482d930b0e1e011400f86cf0aa6474420b807d0a5a186c002873b1802230a022c0fb009e024c0c4910a801b007400c8001002a00f40048007008600a422d80450e46059ca589143004a034c11a80fb0822104c153821b02c20034317899b237e49e47c986eb1f8e04040e882ff0096596403e852d000a1fa4120404b9932013a006cb431682003471d4045800e2a9c5548a9f18a62a6a021c41b112e1fa4110402b802a007401e872316ba00ac4ac8b5a805300040048015000e0fbc0148723046a057407d80e900861ecc3ac80ca80871c8c20884130596032c04c8188803b006400480070002007401f823501f6011c0e5912f00fa03dc15f802905fa0a540ae403f8286041c023401d8032005443b8723000e059c5ae8b07004a3f1c0d491430202007459e862f237e00ac37581110d2e3684443827c805700543918007024d00760038aa28033000400a87230012001c08281cf092e04bc0f7805305d200cc07f81ed022e05bc00c82191c2a027404c801d10ee2364033811909c223340c4807d0dd21cac39385bd219e48f44cd8060803b00640048001002a00cc09784ab0e46001c1f880ad011202a4afe80c3113201c43148f470056053200cc00900660074000812f002a125c0f782e9020a01d400c88d9148d006600a8723095600640d48001000e0fc40568089004a201444c814d00e606640ce8a9d026a21dc72d4033801200040978015092e07bc17481cf020a1c8c01988d9160a13840d186cf0312024c0b791dd00f900ce0048001025e005424b81ef05d200cc0b9403d90ee0052019c497039e0414019803b24e222ec0e491c6806704140d9912e802b001c00a822f041e0a14004800102b20acc18e82f905e6123c09781fb04be07fc91c85c1049e1e1a00ac015001200740038166803b0004003812f1dcd006600c8b32802b007400a8878803b007400083f1140e52ec5ba8b7b17ce225444b8bc1222238346be81a10612170c0d74015803a002400083f12a7211bc00184ab025e00cc00a803d008a1b54314877b24a2010c4e180c3029900f60048001003a54e4001812f08de00cc0b984ab000e0fc433d8037038e0b4c7a687c3038600943f48895112e1b6c36c8180800759940019338806700040038105025e07bc09682e902fa00f404780ff006605bc081807d0b52025201ec2692a85007643c801d16c600240038001006a00fc025803d1671012e01f8281003a2d8c00480070002049433d803701a63d340848f851342045a01fc01d16f600040048b63006a06a450383f1095604bc565812504be2ce45058072806b06440d88109057e2e4c730401d90f21f1400487530096007401f8051006a30fc02e805e806b3204379800716023e6c54c89db1afa486c021803480a327ec5868b33247e1b543bd925106b6416201fc04b003a00240288cab19021bc437980091f362c1c4ed8d7d007e09c4092405180024ce45ae88b3006e20a4730401d8096002400083f1095604bc00e80510daa18a43bd925113860b9c0d6801880a32ccc4f18e9926de30fc90d848f00a100760048001025e12ac02580070c7204947a687c3004a072c55f8f7316ba2a8c58d818d1afa06a400e404b8cb6002400080ab19021ba402d80631b56012a031c5ad1026187491786d10b46040a02dc00715522c3499c8cb9005e226a028c1bd009b2ae40038a9d2ca248e473b87870e96241c10e404b8286104c208817d2dad01160488b32805f001c0f1847b005e12c420d80d1046900f63bd841b08d608d201bc67b038e16c2014c07b01ee050200cc007004a00041f886d50c521dec0a2889520b23d1c2e7814c802b001c5578331154d0026004801500320894003822f045200dc1238723040a010c1428029007a082c61183bf055620dc11340438c520852014c009040a00541148019044a1c8c314874110e200f41428029106a0b249e985f30bda097c009887b0d7500a60048019044a005411480450cb600dc1238723115a0814142800107e206940e880430052018c2ac8226808b0614102404382f204fc11989350dae047a01ec723000e08bc8c68324806f08140008105092e104415380371056302a01bc0070002073c07f8497020a00dc13d4029801200541148629000e08bc102828505ae0b74a3680d5016206e200cc009040a1d04107801504520a14112831d05660be43c081c50be6044c71340158012081400a80870e461d041128007045e0a1443b820b0c5e46fc438818506c20d8c0714015802a00040828009040a001c3a0803d092e006443b8159041618bc0148b4d04f6) (ReplayFast.packedGroup 5 0x240c0068105092e01d406f80ae801b04441dc825f0019007e46c80a703f2007c5368156803f130c06c401d90ee005a00dc001003226d412f801710ee257c003801b003a240c1dc81110072003200ec001002e1c8c00c88f10e8221dc4af862f004e29da00dc0010e4618bc4da825f003604e447c401b80021a34ba781c703ee01f448183b90222003424b80de8033005c00c8001000601bc4a487230daa034c0668d5701b1002600080170e46257c31780cd00820084004810500a90026000800880330054001800111e2005c391887712be18bc00c897b10ea375c2a189490272342c4814019802a000c00087fd0e4621d401080a4802f000400a80bb0546006c4bd87970032264400b812f1705006600a8001003202ec4198bc9002a0004151801b12f600743e181d5136a097c02b8797017620cc014801f020a21d40158dd3025900ae015810d005a03fa015c00112f60ea4053890301fe012493b81168053000401b8874803b0054000801c8033000400a801b12f61e5c05d801913222e0c00080150032264405d82a3025e0f1200cc01910f1007e000808d00290076097808c8037000400a80bb0546006c00f8991003a0096000800303c2116c052401f8002005400d80bb10662f2400080030546006c003907b1292494400180150002001c34182a3036a006c05d88330fd22014401801700ea007c02988b3004a11bc294861f00763fc42c34025802a0014419921b218a22cc0e6846f03a2037cadb8100803f0414053815303ce076c2d5837080370004151800710f2000400d8991036a005400080bb003b26d43cc8dde8037005400080bb006a076200cc015000202ec419809b00022e2200bc0010aed0056000898a802743f44cf400d800246a414c400b9b4225ea004c74114ed001e0008874800b00044d9400384b200060028003000a0594000872300120014069800b14fe18a436a877b0836001a005c0051a3e116c004400797de045a000c0050002000e3ca822480030024002800d0026059453f80d3000e18a436a8001112a52ec0019538800300143c580011cf22fbc0af4007801a002400281651a3e005400080d3000e005c0a1800b02bd005e002878b0a52080a00acac70009002e07f800a802700140048001025e0592006c009000a347c22d816480132324002c00d044a001c11780050012091c1e780150e4608a43148285007a082c8c68c23022227547ef8beb0a8a004c1b08017047a221c3c14009801a08941428001002a00240e7812f03f65ecc13d80f1018a21dc41480b4800b003400a8325001a00141808015000e08bc1428723001218bc08882111b42)) (q (ReplayFast.packedGroup 4 0x3c005800901a607cc0038013053200fc11a80d901f6072c023912f00fa0a54b89804e8027000400180090025003e000800b00121fa400e8a19000e005c007803f0f860fbc0e58b7d03bd007600087e9001607cc0b6890312f6006c39188771732257a00dc001002a0024018400b8002000c00a88f105461ff4391800b0149003600186d50c5206fc9bf400b8002002c0068a2b002a0004001800511e21ff4004899f001626444158e25001a001c34682a30e46257c31787411192071c10982d310e2289402c8944801700041518723001a257c31780070272240c088800b0002001c00d82a300121a3409c81c704260afc08487d3082e1044387962d20b622fc850401b8002000c00a88f10012267cbc082988033040413e83f70bca1aea00bc001000614ac34681e103e2071c109400d800221dc15140098002005c006899100120064000801512f61e5c2c64019802a00044c88723004a2dda004c001001a264400b88c9000e236400d89b5003203340048105092e07bc9f687bd0c06086c10c8f448037526c00a400980020074003800911e1006600080170e4600744af862f1762003600080170e46006400d801d12be18bc006897b0f86368c0ea8903014e04f400388d9027207e40f480ef1026066a006c00112be26d400388d9003e) (q (ReplayFast.packedGroup 3 0x22540008003002a26d43cc80090766006c4018805000e0044391800d11aa00540008009133e0cf40008003000a0054004899f08f2001c4a486d510ce48fc00c400d8fd220a43ef8591003e00040018005002a006c39180090766001c4a4899f00460034443401f800200140018015106a200c4028009000e25244cf83e10bf9007600180010016001c4a4816d0fd2005e00d800fa4a21c8a003c0010016001c00789b508b628ac43b80150002001c009c991105600245d9400f8002299400a4007800200540058009133e001c4da8a190f320ecc19e825f001e1f0c0e5807901f63a5c0af400f80022e5c00540078002) (ReplayFast.packedGroup 2 0x10006001400380171291001600a8001000a25ec3cb800b0012267c3f4800d136a0ecc3e1833d04be3a5c3b9400d8006000400587e9000e252406987790a02006c2f88722800b00040018007129200140f0800f002a000400940058002000c2ac80071292007400d87230daa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466176 : (runProg 6 (evenMask 217) (s2466176,get4 s2466176 0) p2466176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h48 h51 h58 h61 h64 h110 h120 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2766,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,Z3934,Z790,Z790⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1999 71)⟩,⟨⟨(R u7 Z286 7),(R u123 Z3085 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z977 u148 148),Z4006,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1544,Z2253⟩,⟨⟨Z471,Z3351,Z471,Z471⟩,⟨(R u7 Z1113 7),Z4091,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,Z2410⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,⟨(R (R Z1295 u58 58) u154 154),Z4167,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1844,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2801 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3952,Z847,Z847⟩,Z1484,(R Z2060 u120 120)⟩,⟨⟨Z315,(R (R (R Z3205 u110 110) u122 122) u125 125),Z315,Z315⟩,⟨Z1001,Z4023,Z1001,Z1001⟩,(R Z1581 u91 91),Z2270⟩,⟨⟨(R Z521 u91 91),Z3412,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1150 71),(R Z4109 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1724,Z2434⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R Z1878 u5 5),Z2658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u51 Z2819 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,Z3970,Z878,Z878⟩,Z1506,Z2135⟩,⟨⟨(R u1 Z383 1),Z3245,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1618,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z557,Z3489,Z557,Z557⟩,⟨Z1186,Z4127,Z1186,Z1186⟩,(R u51 Z1752 51),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z703 7),Z3898,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1387,(R u6 Z1912 6),(R (R Z2696 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z2880 u64 64) u184 184),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u27 Z909 27),Z3988,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1526,Z2185⟩,⟨⟨Z440,Z3309,Z440,Z440⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,(R Z2351 u48 48)⟩,⟨⟨Z580,Z3603,Z580,Z580⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4145 u48 48),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1812,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z742,Z3916,Z742,Z742⟩,Z1419,(R Z1952 u110 110),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2771,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z800 1),Z3938,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2004 71)⟩,⟨⟨(R u7 Z297 7),Z3095,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z4010,Z986,Z986⟩,Z1549,Z2257⟩,⟨⟨(R u27 Z477 27),Z3372,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1122 7),Z4095,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1699,Z2414⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1317 u89 89) u122 122),Z1848,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3956,Z854,Z854⟩,Z1488,(R u57 Z2070 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,(R Z4028 u120 120),Z1013,Z1013⟩,(R Z1586 u91 91),Z2275⟩,⟨⟨Z527,Z3424,Z527,Z527⟩,⟨(R u71 Z1156 71),Z4113,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1731,Z2469⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,Z1883,Z2662⟩⟩,⟨⟨⟨Z161,(R u51 Z2824 51),Z161,Z161⟩,⟨Z886,Z3974,Z886,Z886⟩,Z1511,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u65 Z396 65),(R u123 Z3255 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z564,Z3519,Z564,Z564⟩,⟨Z1191,Z4131,Z1191,Z1191⟩,Z1768,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3902,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R u6 Z1920 6),Z2706⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2885 u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3992,Z925,Z925⟩,Z1531,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z448,(R Z3315 u120 120),Z448,Z448⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z593,Z3613,Z593,Z593⟩,⟨Z1269,Z4150,Z1269,Z1269⟩,(R (R Z1825 u44 44) u164 164),Z2579⟩,⟨⟨(R Z763 u48 48),Z3920,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1423 u91 91),(R u7 Z1967 7),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z808 1),Z3942,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1476 u89 89) u125 125),Z2017⟩,⟨⟨(R u71 Z303 71),Z3158,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z4014,Z992,Z992⟩,Z1558,Z2262⟩,⟨⟨(R u27 Z484 27),Z3378,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1129 7),Z4100,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,Z2419⟩,⟨⟨(R u6 Z638 6),Z3742,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1321 u122 122),Z1852,(R u51 Z2650 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2810,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3960,Z863,Z863⟩,Z1493,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1610 u64 64) u160 160),Z2280⟩,⟨⟨Z532,Z3443,Z532,Z532⟩,⟨Z1168,Z4118,Z1168,Z1168⟩,Z1742,Z2480⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,(R u27 Z1379 27),Z1890,Z2666⟩⟩,⟨⟨⟨Z187,(R (R Z2853 u115 115) u120 120),Z187,Z187⟩,⟨Z896,Z3978,Z896,Z896⟩,Z1516,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨Z421,Z3293,Z421,Z421⟩,⟨(R Z1056 u69 69),Z4051,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z569,Z3545,Z569,Z569⟩,⟨(R Z1213 u120 120),(R Z4136 u120 120),(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1795 u115 115),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R u6 Z1925 6),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3996,Z951,Z951⟩,(R u27 Z1535 27),(R u123 Z2206 123)⟩,⟨⟨Z454,Z3319,Z454,Z454⟩,⟨(R u70 Z1095 70),(R Z4082 u48 48),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨(R Z602 u5 5),Z3639,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1280,Z4159,Z1280,Z1280⟩,Z1831,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z775,(R Z3924 u48 48),Z775,Z775⟩,Z1428,(R u7 Z1974 7),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1480 u89 89) u125 125),Z2038⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z997,Z4019,Z997,Z997⟩,Z1569,Z2266⟩,⟨⟨Z496,Z3385,Z496,Z496⟩,⟨(R u71 Z1142 71),Z4104,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1718,Z2424⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1334 27),Z1869,(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2814,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z872,(R Z3964 u48 48),Z872,Z872⟩,Z1499,Z2117⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4037,Z1034,Z1034⟩,Z1614,Z2289⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3470,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1176,Z4122,Z1176,Z1176⟩,Z1746,(R Z2484 u110 110)⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1383 27),(R Z1901 u69 69),Z2689⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2862,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u51 Z902 51),Z3982,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1520,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨Z431,Z3300,Z431,Z431⟩,⟨(R u6 Z1065 6),(R Z4055 u48 48),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1633,Z2337⟩,⟨⟨Z576,Z3551,Z576,Z576⟩,⟨(R u57 Z1223 57),(R Z4140 u48 48),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,Z2551⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R u70 Z1941 70),Z2729⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 (R (R Z3050 u91 91) u115 115) 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z972 u148 148),(R Z4000 u48 48),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u27 Z1539 27),(R Z2218 u105 105)⟩,⟨⟨Z463,Z3325,Z463,Z463⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),(R Z2404 u48 48)⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4163 u120 120),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1840,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z784,Z3930,Z784,Z784⟩,Z1433,(R u71 Z1988 71),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2767,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z792,Z3935,Z792,Z792⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2000 71)⟩,⟨⟨(R u7 Z287 7),(R u123 Z3086 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,(R Z4007 u120 120),Z982,Z982⟩,(R u27 Z1545 27),Z2254⟩,⟨⟨Z472,Z3352,Z472,Z472⟩,⟨(R u7 Z1116 7),Z4092,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1695,Z2411⟩,⟨⟨Z622,Z3665,Z622,Z622⟩,Z1307,Z1845,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,(R Z2802 u120 120),Z35,Z35⟩,⟨Z849,Z3953,Z849,Z849⟩,Z1485,(R Z2061 u120 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,(R Z4024 u48 48),Z1002,Z1002⟩,(R Z1582 u91 91),Z2272⟩,⟨⟨(R Z524 u91 91),Z3413,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1152 71),Z4110,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1725,Z2466⟩,⟨⟨(R u70 Z661 70),Z3757,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z1879,Z2659⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z880,(R Z3971 u120 120),Z880,Z880⟩,Z1508,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z385 1),Z3246,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,Z1619,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z560,Z3491,Z560,Z560⟩,⟨Z1187,(R Z4128 u120 120),Z1187,Z1187⟩,(R u51 Z1754 51),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z704 7),Z3899,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1388,(R u6 Z1914 6),(R (R Z2698 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2881 u64 64) u184 184),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u51 Z911 51),Z3989,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1528,Z2188⟩,⟨⟨Z442,(R Z3311 u120 120),Z442,Z442⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,(R Z2352 u48 48)⟩,⟨⟨Z586,Z3608,Z586,Z586⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4146 u48 48),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R (R Z1820 u44 44) u164 164),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z745,Z3917,Z745,Z745⟩,Z1420,Z1958,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z802 1),Z3939,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,Z2005⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3096,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z4011,Z988,Z988⟩,Z1550,Z2258⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨(R u7 Z1124 7),Z4097,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1701,Z2415⟩,⟨⟨(R Z631 u69 69),Z3690,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1318 u89 89) u122 122),Z1849,Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u51 Z2807 51),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3957,Z856,Z856⟩,Z1490,(R u57 Z2072 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3210 u110 110) u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,Z1587,Z2276⟩,⟨⟨Z528,Z3425,Z528,Z528⟩,⟨Z1158,Z4114,Z1158,Z1158⟩,Z1733,Z2470⟩,⟨⟨(R u70 Z673 70),Z3818,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1376 27),Z1884,Z2663⟩⟩,⟨⟨⟨Z162,Z2830,Z162,Z162⟩,⟨Z889,Z3975,Z889,Z889⟩,Z1512,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u65 Z399 65),(R u123 Z3256 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z565,Z3521,Z565,Z565⟩,⟨Z1194,(R Z4132 u48 48),Z1194,Z1194⟩,Z1773,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3903,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R u6 Z1921 6),Z2707⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2926 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z948 u91 91) u115 115),Z3993,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1532,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z450,(R Z3316 u120 120),Z450,Z450⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,⟨Z1274,Z4151,Z1274,Z1274⟩,Z1828,Z2580⟩,⟨⟨Z769,Z3921,Z769,Z769⟩,(R Z1424 u91 91),(R u7 Z1968 7),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2785,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z3943,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1477 u89 89) u125 125),Z2023⟩,⟨⟨(R u71 Z308 71),Z3178,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z4015,Z993,Z993⟩,Z1562,Z2263⟩,⟨⟨(R u27 Z486 27),Z3380,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1130 7),Z4101,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2420⟩,⟨⟨(R u6 Z641 6),Z3743,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1327 27),Z1854,(R u51 Z2651 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u51 Z2811 51),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3961,Z866,Z866⟩,Z1494,(R u57 Z2080 57)⟩,⟨⟨Z368,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z368,Z368⟩,⟨(R Z1028 u5 5),Z4034,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1611 u64 64) u160 160),Z2281⟩,⟨⟨Z538,Z3445,Z538,Z538⟩,⟨Z1170,(R Z4119 u120 120),Z1170,Z1170⟩,Z1743,Z2481⟩,⟨⟨(R u7 Z688 7),Z3825,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1380 27),Z1892,Z2667⟩⟩,⟨⟨⟨Z188,(R (R Z2854 u115 115) u120 120),Z188,Z188⟩,⟨Z897,Z3979,Z897,Z897⟩,Z1517,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨Z424,Z3294,Z424,Z424⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1627,Z2334⟩,⟨⟨Z570,Z3546,Z570,Z570⟩,⟨(R Z1214 u120 120),Z4137,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1796 u115 115),Z2541⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R Z1926 u166 166),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u123 (R u121 Z3026 121) 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3997,Z952,Z952⟩,Z1536,(R u123 Z2213 123)⟩,⟨⟨Z457,Z3320,Z457,Z457⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1655 1),Z2398⟩,⟨⟨(R Z604 u5 5),Z3641,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1281,Z4160,Z1281,Z1281⟩,Z1836,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z777,Z3925,Z777,Z777⟩,Z1429,(R u7 Z1976 7),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2796,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,Z2039⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z4020,Z998,Z998⟩,Z1570,Z2267⟩,⟨⟨Z501,Z3386,Z501,Z501⟩,⟨(R u71 Z1144 71),(R Z4105 u48 48),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1720,Z2430⟩,⟨⟨(R u6 Z648 6),Z3750,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1336 27),(R Z1874 u5 5),(R u51 Z2655 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2815,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z3965,Z873,Z873⟩,Z1500,Z2122⟩,⟨⟨(R u1 Z377 1),(R u123 Z3242 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z4038,Z1035,Z1035⟩,Z1615,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3471,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1178,Z4123,Z1178,Z1178⟩,Z1748,(R Z2485 u110 110)⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1384 27),(R Z1902 u69 69),Z2693⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2863,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z903 27),Z3983,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1522,Z2170⟩,⟨⟨Z433,Z3302,Z433,Z433⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2339⟩,⟨⟨Z577,Z3598,Z577,Z577⟩,⟨(R u57 Z1225 57),(R Z4142 u48 48),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1800,Z2554⟩,⟨⟨(R u71 Z732 71),Z3913,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,(R u70 Z1944 70),Z2736⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u148 148),Z4001,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u27 Z1540 27),Z2250⟩,⟨⟨Z466,Z3326,Z466,Z466⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),(R Z2406 u48 48)⟩,⟨⟨Z613,Z3649,Z613,Z613⟩,⟨(R (R Z1292 u58 58) u154 154),(R Z4164 u120 120),(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1841,(R u51 Z2607 51)⟩,⟨⟨Z786,(R Z3931 u120 120),Z786,Z786⟩,Z1434,(R u71 Z1993 71),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2768,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z795 1),Z3936,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2002 71)⟩,⟨⟨(R u7 Z295 7),(R u123 Z3087 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,(R Z4008 u120 120),Z984,Z984⟩,(R u27 Z1546 27),Z2255⟩,⟨⟨Z473,Z3353,Z473,Z473⟩,⟨(R u7 Z1118 7),Z4093,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1696,Z2412⟩,⟨⟨Z625,Z3668,Z625,Z625⟩,Z1309,Z1846,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2803 u120 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z850,Z3954,Z850,Z850⟩,Z1486,(R Z2063 u120 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z4025,Z1003,Z1003⟩,(R Z1583 u91 91),Z2273⟩,⟨⟨(R Z525 u91 91),Z3415,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1153 71),Z4111,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1727,Z2467⟩,⟨⟨(R u70 Z664 70),Z3810,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z1880,Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z3972 u120 120),Z882,Z882⟩,Z1509,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z386 1),Z3247,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,(R Z4044 u120 120),Z1045,Z1045⟩,Z1620,Z2317⟩,⟨⟨Z562,Z3495,Z562,Z562⟩,⟨Z1189,Z4129,Z1189,Z1189⟩,(R u51 Z1760 51),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z706 7),Z3900,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1389,(R u6 Z1915 6),Z2700⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2883 u64 64) u184 184),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3990,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1529,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z443,(R Z3312 u120 120),Z443,Z443⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,(R Z2353 u48 48)⟩,⟨⟨Z590,Z3610,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4148,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1823 u44 44) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z751,Z3918,Z751,Z751⟩,Z1421,(R u7 Z1962 7),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2777,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z804 1),Z3940,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,Z2011⟩,⟨⟨(R u71 Z301 71),Z3098,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z4012,Z989,Z989⟩,(R u27 Z1552 27),Z2260⟩,⟨⟨(R u27 Z480 27),Z3375,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1126 7),(R Z4098 u120 120),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1704,Z2416⟩,⟨⟨Z633,Z3691,Z633,Z633⟩,(R (R Z1319 u89 89) u122 122),Z1850,(R u51 Z2648 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2808,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3958,Z858,Z858⟩,Z1491,(R u57 Z2074 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3211,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,Z1589,Z2277⟩,⟨⟨Z529,Z3427,Z529,Z529⟩,⟨Z1163,(R Z4115 u48 48),Z1163,Z1163⟩,Z1736,Z2471⟩,⟨⟨(R u70 Z676 70),Z3821,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1377 27),Z1886,Z2664⟩⟩,⟨⟨⟨Z163,Z2846,Z163,Z163⟩,⟨Z892,Z3976,Z892,Z892⟩,Z1513,Z2158⟩,⟨⟨(R u65 Z405 65),(R Z3261 u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z566,Z3522,Z566,Z566⟩,⟨Z1200,Z4133,Z1200,Z1200⟩,Z1774,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z720 71),Z3904,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R u6 Z1923 6),Z2713⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2927 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z949 u91 91) u115 115),Z3994,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1533,(R u123 Z2202 123)⟩,⟨⟨Z451,Z3317,Z451,Z451⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1649 1),Z2394⟩,⟨⟨Z599,Z3633,Z599,Z599⟩,⟨Z1275,Z4152,Z1275,Z1275⟩,Z1829,Z2583⟩,⟨⟨Z771,Z3922,Z771,Z771⟩,(R Z1425 u91 91),(R u7 Z1971 7),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z814 u145 145),Z3944,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1478 u125 125),(R Z2033 u48 48)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z4016,Z995,Z995⟩,Z1563,Z2264⟩,⟨⟨(R u27 Z490 27),Z3382,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1132 u151 151),Z4102,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1715,Z2421⟩,⟨⟨(R u6 Z642 6),Z3745,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1328 27),Z1860,(R u51 Z2652 51)⟩⟩,⟨⟨⟨Z88,(R u51 Z2812 51),Z88,Z88⟩,⟨Z868,Z3962,Z868,Z868⟩,Z1496,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1029 u5 5),Z4035,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R (R Z1612 u64 64) u160 160),Z2283⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3446,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1172,Z4120,Z1172,Z1172⟩,Z1744,(R Z2482 u110 110)⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1381 27),Z1895,Z2687⟩⟩,⟨⟨⟨Z189,(R (R Z2855 u115 115) u120 120),Z189,Z189⟩,⟨Z898,Z3980,Z898,Z898⟩,Z1518,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z425,Z3296,Z425,Z425⟩,⟨(R u6 Z1060 6),Z4053,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1628,Z2335⟩,⟨⟨Z574,Z3547,Z574,Z574⟩,⟨(R Z1215 u120 120),Z4138,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1797 u115 115),Z2547⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u123 (R u121 Z3028 121) 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z962,Z3998,Z962,Z962⟩,Z1537,(R u123 Z2215 123)⟩,⟨⟨Z459,Z3321,Z459,Z459⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨Z609,Z3642,Z609,Z609⟩,⟨Z1283,Z4161,Z1283,Z1283⟩,Z1837,(R Z2590 u113 113)⟩,⟨⟨Z778,Z3926,Z778,Z778⟩,Z1430,(R u7 Z1977 7),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3948,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1482,Z2042⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z4021,Z999,Z999⟩,Z1575,Z2268⟩,⟨⟨Z504,Z3388,Z504,Z504⟩,⟨(R u71 Z1146 71),Z4106,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1721,Z2432⟩,⟨⟨(R u6 Z650 6),Z3752,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1339 27),(R Z1875 u5 5),(R u51 Z2656 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u51 Z2817 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,Z3966,Z875,Z875⟩,Z1502,Z2124⟩,⟨⟨(R u1 Z379 1),(R u123 Z3243 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1616,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z554,Z3472,Z554,Z554⟩,⟨Z1181,(R Z4124 u48 48),Z1181,Z1181⟩,(R u51 Z1749 51),Z2486⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1385 27),(R Z1904 u69 69),(R (R Z2694 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2869,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 Z905 51),Z3984,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1523,Z2181⟩,⟨⟨Z434,Z3303,Z434,Z434⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2346⟩,⟨⟨Z578,Z3599,Z578,Z578⟩,⟨(R u57 Z1226 57),(R (R Z4143 u48 48) u120 120),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1803,Z2560⟩,⟨⟨Z735,Z3914,Z735,Z735⟩,Z1417,(R u70 Z1947 70),Z2742⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 Z3083 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z975 u148 148),Z4002,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u27 Z1541 27),Z2251⟩,⟨⟨Z468,Z3327,Z468,Z468⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,(R u65 Z1679 65),(R Z2407 u48 48)⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,⟨(R (R Z1293 u58 58) u154 154),Z4165,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1842,(R u51 Z2610 51)⟩,⟨⟨Z787,(R Z3932 u120 120),Z787,Z787⟩,Z1439,(R u71 Z1994 71),Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2770,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3937,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2003 71)⟩,⟨⟨(R u7 Z296 7),(R u123 Z3088 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z4009,Z985,Z985⟩,(R u27 Z1547 27),Z2256⟩,⟨⟨Z474,Z3357,Z474,Z474⟩,⟨(R u7 Z1120 7),(R Z4094 u48 48),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1698,Z2413⟩,⟨⟨(R Z627 u69 69),Z3670,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1312,Z1847,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2805 u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z852,Z3955,Z852,Z852⟩,Z1487,(R u57 Z2067 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3208 u110 110) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z4027,Z1004,Z1004⟩,(R Z1585 u91 91),Z2274⟩,⟨⟨(R Z526 u91 91),Z3417,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1155 71),Z4112,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1730,Z2468⟩,⟨⟨(R u70 Z667 70),Z3816,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z1881,Z2661⟩⟩,⟨⟨⟨Z141,(R u51 Z2823 51),Z141,Z141⟩,⟨Z884,Z3973,Z884,Z884⟩,Z1510,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R Z391 u137 137),(R u123 Z3254 123),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1048,Z4045,Z1048,Z1048⟩,Z1621,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z563,Z3517,Z563,Z563⟩,⟨Z1190,Z4130,Z1190,Z1190⟩,(R u51 Z1763 51),(R u57 Z2497 57)⟩,⟨⟨(R Z709 u143 143),Z3901,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1390,(R u6 Z1918 6),Z2704⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2884 u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3991,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1530,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z446,(R Z3314 u120 120),Z446,Z446⟩,⟨(R u6 Z1077 6),Z4077,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,(R Z2355 u48 48)⟩,⟨⟨Z592,Z3611,Z592,Z592⟩,⟨(R u57 Z1235 57),(R Z4149 u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1824 u44 44) u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z761 u48 48),Z3919,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1422 u91 91),(R u7 Z1965 7),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z806 1),Z3941,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,Z2014⟩,⟨⟨(R u71 Z302 71),(R Z3104 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z4013,Z990,Z990⟩,(R u27 Z1553 27),Z2261⟩,⟨⟨Z481,Z3376,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4099,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,Z2418⟩,⟨⟨(R u6 Z635 6),Z3696,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1320 u89 89) u122 122),Z1851,(R u51 Z2649 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2809,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3959,Z860,Z860⟩,Z1492,(R u57 Z2076 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3231,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1609 u64 64) u160 160),Z2278⟩,⟨⟨Z530,Z3441,Z530,Z530⟩,⟨Z1167,Z4116,Z1167,Z1167⟩,Z1741,Z2478⟩,⟨⟨(R Z682 u110 110),Z3823,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u27 Z1378 27),Z1889,Z2665⟩⟩,⟨⟨⟨Z164,Z2847,Z164,Z164⟩,⟨Z894,Z3977,Z894,Z894⟩,Z1514,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3291,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1055 u69 69),Z4050,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1625,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z568,Z3524,Z568,Z568⟩,⟨(R Z1212 u120 120),Z4135,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,(R u6 Z1924 6),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2928 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z950 u91 91) u115 115),Z3995,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1534,(R u123 Z2204 123)⟩,⟨⟨Z453,Z3318,Z453,Z453⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1650 1),Z2395⟩,⟨⟨(R Z601 u5 5),Z3635,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,(R Z4158 u120 120),Z1277,Z1277⟩,Z1830,Z2586⟩,⟨⟨Z772,(R Z3923 u48 48),Z772,Z772⟩,(R Z1426 u91 91),(R u7 Z1973 7),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1479 u89 89) u125 125),(R Z2035 u48 48)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z4018,Z996,Z996⟩,Z1564,Z2265⟩,⟨⟨(R u27 Z493 27),Z3384,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1139 71),Z4103,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1716,Z2422⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1333 27),Z1866,(R u51 Z2653 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u51 Z2813 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z870,(R Z3963 u48 48),Z870,Z870⟩,Z1497,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4036,Z1032,Z1032⟩,(R (R Z1613 u64 64) u160 160),Z2287⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3469,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1174,Z4121,Z1174,Z1174⟩,Z1745,(R Z2483 u110 110)⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1382 27),(R Z1900 u69 69),Z2688⟩⟩,⟨⟨⟨Z190,(R (R Z2857 u115 115) u120 120),Z190,Z190⟩,⟨(R u27 Z900 27),Z3981,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1519,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨Z428,Z3297,Z428,Z428⟩,⟨(R u6 Z1063 6),Z4054,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,Z2336⟩,⟨⟨Z575,Z3550,Z575,Z575⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4139,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1798 u115 115),Z2548⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 (R u121 Z3037 121) 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,(R Z3999 u48 48),Z963,Z963⟩,Z1538,(R u123 Z2216 123)⟩,⟨⟨Z460,Z3323,Z460,Z460⟩,⟨(R u70 Z1100 70),(R Z4086 u120 120),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1661 u161 161),Z2401⟩,⟨⟨Z610,Z3644,Z610,Z610⟩,⟨Z1286,(R Z4162 u120 120),Z1286,Z1286⟩,Z1839,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z781,Z3929,Z781,Z781⟩,Z1431,(R u7 Z1978 7),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2800 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3951,Z845,Z845⟩,Z1483,Z2048⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3199,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z4022,Z1000,Z1000⟩,Z1576,Z2269⟩,⟨⟨Z507,Z3390,Z507,Z507⟩,⟨(R u71 Z1148 71),Z4108,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1722,Z2433⟩,⟨⟨(R u6 Z651 6),Z3754,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R Z1876 u5 5),(R u51 Z2657 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u51 Z2818 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z876,Z3969,Z876,Z876⟩,Z1505,Z2126⟩,⟨⟨(R u1 Z382 1),(R u123 Z3244 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,(R Z4040 u48 48),Z1039,Z1039⟩,Z1617,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z555,Z3488,Z555,Z555⟩,⟨Z1184,Z4125,Z1184,Z1184⟩,Z1751,(R Z2487 u110 110)⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1386,Z1905,(R (R Z2695 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2875,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3987,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1525,Z2183⟩,⟨⟨Z437,Z3306,Z437,Z437⟩,⟨(R u6 Z1071 6),(R Z4059 u120 120),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2348⟩,⟨⟨Z579,Z3602,Z579,Z579⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4144 u48 48),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1806,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,Z1418,(R u70 Z1950 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u123 Z3084 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z976 u148 148),Z4005,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1543,Z2252⟩,⟨⟨Z469,Z3328,Z469,Z469⟩,⟨Z1110,Z4090,Z1110,Z1110⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨Z618,Z3661,Z618,Z618⟩,⟨(R (R Z1294 u58 58) u154 154),Z4166,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1843,(R u51 Z2613 51)⟩,⟨⟨Z789,Z3933,Z789,Z789⟩,(R Z1449 u157 157),(R u71 Z1997 71),Z2765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466176 ok2466176)
