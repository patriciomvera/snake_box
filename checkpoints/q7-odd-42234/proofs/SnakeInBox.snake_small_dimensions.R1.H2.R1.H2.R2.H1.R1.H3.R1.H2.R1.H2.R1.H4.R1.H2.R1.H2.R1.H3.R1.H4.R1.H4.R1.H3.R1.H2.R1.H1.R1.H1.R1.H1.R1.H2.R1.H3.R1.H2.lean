import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (lf 106115691405495) (lf 120960977551514)) (node (node (lf 385041) (lf 3195211) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 139652607492186) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172896167501956) (lf 53332622835744)) (node (node (lf 84022336846697872777953286) (lf 15704342533) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819226791) (lf 129206509478091) (lf 128108608659657)) (node (node (lf 1286173) (lf 14630469649) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 6107619411) (lf 16040911055))) (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (lf 7084410014100092207262) (lf 121510733455517)) (node (node (lf 1695919) (lf 3342687) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 118211393167559) (lf 1876069)) (node (node (lf 7896026205551489900678) (lf 12080021511) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953460905) (lf 6241787981) (lf 59930565173291)) (node (node (lf 14832345237) (lf 92369177608216) (lf 14832345237) (lf 14832345237)) (lf 9150449853405433495704) (lf 47834326425623) (lf 1941713))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 14228717640) (lf 56628540137507) (lf 56628540137507)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 1812127763) (lf 1089543) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 57729796874309) (lf 15906676933)) (node (node (lf 101715094462613) (lf 15033171975) (lf 101715094462613) (lf 101715094462613)) (lf 270245118056103956) (lf 5436465223) (lf 130857655943338)) (node (node (lf 14966595743) (lf 100066832859176) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 119311441764553) (lf 2039929))) (node (node (node (lf 237573) (lf 3277117) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 1736828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11953832472922519257092) (lf 140202699612319)) (node (node (lf 117108257235091) (lf 1572869) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 128107132035269) (lf 127558852591782)) (node (node (lf 50031738740763) (lf 11274616849) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 16040714439) (lf 1067481769849749676)) (node (node (lf 106113677893785) (lf 12886376500) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 1794139) (lf 2089185)))) (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 126456051843126) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 68725987057755)) (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834058006599) (lf 15101305049)) (node (node (lf 100615582834835) (lf 1015813) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 120410416439491) (lf 15638257833)) (node (node (lf 4093911069) (lf 15301640209) (lf 4093911069) (lf 4093911069)) (lf 101717107974297) (lf 6107586579) (lf 140203773485287))) (node (node (node (lf 172037) (lf 3211543) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (lf 12953575609) (lf 1008927826794610844)) (node (node (lf 270353) (lf 3309933) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 139654620758136) (lf 129205167055019) (lf 129205167055019)) (lf 127007486173379) (lf 59930162520101)) (node (node (lf 13745439023113) (lf 12482723847) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 7315628109) (lf 495455339820105802)) (node (node (lf 2214846487) (lf 12886147096) (lf 2214846487) (lf 2214846487)) (lf 34638710399003) (lf 51682885550102) (lf 1071986469257216176))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033746499) (lf 105784551419033653416149022)) (node (node (lf 3025491222364862709779) (lf 1089553) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315365933) (lf 3837283095438648967176) (lf 61029808365639)) (node (node (lf 119307817394327) (lf 15435874311) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 7449731147) (lf 59930565189677)) (node (node (lf 12819095703) (lf 14228455464) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 136903762043081) (lf 8389492796))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 8265145767599913156766)) (node (node (lf 117110136316053) (lf 1736709) (lf 117110136316053) (lf 117110136316053)) (lf 4228243499) (lf 119311039013001) (lf 66527500755045)) (node (node (lf 10404369013426501156891) (lf 12214255633) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855785096552431766) (lf 53331750412365) (lf 61030076833839)) (node (node (lf 8264866511433774596240) (lf 119858847760436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864795044787683500) (lf 423388948615282762) (lf 16711950529)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 139650191573046) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117023) (lf 68725987057741)) (node (node (lf 1302673) (lf 3227987) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 128658162139236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 6778806339)) (node (node (lf 118209782161559) (lf 139271) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 981897982156300482) (lf 15638241449)) (node (node (lf 6241624093) (lf 15704342545) (lf 6241624093) (lf 6241624093)) (lf 101717107875993) (lf 14564368581) (lf 140203773485231))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 14631305306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953559225) (lf 69825498701915)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (lf 1053944579064430763) (lf 8486430125394151096454) (lf 486445941139456036)) (node (node (lf 18143619751945) (lf 13422362631) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 15906480331) (lf 495454789460115498)) (node (node (lf 4228112411) (lf 123155503644696) (lf 4228112411) (lf 4228112411)) (lf 279256166205636634) (lf 119311441649815) (lf 6577340466))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 139651399532616) (lf 100617059377319) (lf 100617059377319)) (lf 13356277955) (lf 123710025195679)) (node (node (lf 84672462880915) (lf 11274616837) (lf 84672462880915) (lf 84672462880915)) (lf 15906218155) (lf 114912455614661) (lf 468430992672604198)) (node (node (lf 6789122479188201341064) (lf 16643981319) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680295) (lf 14027448523) (lf 68726792429613)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 119311307448473) (lf 8523726942))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325256) (lf 14362312790) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 117111747322053) (lf 1843297)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 8560262138234951729288) (lf 66527500754985)) (node (node (lf 120407060603027) (lf 1572881) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 12396644407632502292496) (lf 69826438291503)) (node (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 423388398255423514) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 117660227125306) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866543) (lf 123709890978005)) (node (node (lf 1433735) (lf 3277149) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 128658296356966) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 98531217821735768159698950) (lf 6913024035)) (node (node (lf 118209782210711) (lf 10200743943) (lf 118209782210711) (lf 118209782210711)) (lf 12953460911) (lf 5167996997) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 1015825) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 14295802005) (lf 1958121))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 15705047146) (lf 56627600613411) (lf 56627600613411)) (lf 12953526449) (lf 69825498701903)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 3020251173) (lf 44535120453701) (lf 15906709733)) (node (node (lf 252219172996694024) (lf 14362001415) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661720085) (lf 15906480325) (lf 130857723322570)) (node (node (lf 6375858207) (lf 136349643374616) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 118761685827734) (lf 1876181))) (node (node (node (lf 7379454313395251101828) (lf 3211569) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 15302557796) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 122610245099727)) (node (node (lf 10182728842672787832836) (lf 12214255621) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 15906218149) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 17046683655) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945622) (lf 13893198023) (lf 15906726093)) (node (node (lf 10625756950164884652048) (lf 11275305000) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658900734477227884572) (lf 9150593986187843240136) (lf 17114587327))) (node (node (node (lf 1679517) (lf 3211591) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 126458467762266) (lf 92919941079177) (lf 92919941079177)) (lf 7822338331541218279556) (lf 53332555735073)) (node (node (lf 47832447000599) (lf 15301640197) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 120409073901723) (lf 1736721) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 14027432137) (lf 17114718443)) (node (node (lf 3422871587) (lf 102266795671606) (lf 3422871587) (lf 3422871587)) (lf 69823216672815) (lf 122610245001371) (lf 3260675))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 119858981978166) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405487) (lf 122060489179290)) (node (node (lf 647185) (lf 3293515) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 125359358771296) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 53332488618016)) (node (node (lf 84023517438318590189256710) (lf 15704563818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040452263) (lf 120410282221763) (lf 128108608659625)) (node (node (lf 4093878299) (lf 14630920282) (lf 4093878299) (lf 4093878299)) (lf 11511308765289750265880) (lf 5839151171) (lf 16040911023))) (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 128655343566906) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751483038) (lf 123709890928845)) (node (node (lf 927837191354318982) (lf 3228003) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15704490090) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 59930430972003)) (node (node (lf 7896026205551422750854) (lf 12080701492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7084346957107568115856) (lf 7315529805) (lf 59930564976683)) (node (node (lf 14832607389) (lf 98966247473176) (lf 14832607389) (lf 14832607389)) (lf 9150449853405299277976) (lf 51682885648454) (lf 1941681))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 119860189937736) (lf 56628540203047) (lf 56628540203047)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 3422740499) (lf 1106053) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 44535120437257) (lf 1062977070777794724)) (node (node (lf 119307280507029) (lf 15033491552) (lf 119307280507029) (lf 119307280507029)) (lf 270246767524872212) (lf 6376005711) (lf 1941613)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 119311441764505) (lf 2040041))) (node (node (node (lf 368669) (lf 3309885) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 17047388286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11953940561512599404548) (lf 140202699579599)) (node (node (lf 117108525670547) (lf 1572997) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 114912455598217) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 11275477032) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 16040845519) (lf 1957999)) (node (node (lf 123705863938201) (lf 109963242962996) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 52233044189259) (lf 2089153)))) (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 128655075131446) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 53332555816989)) (node (node (lf 647199) (lf 3293521) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 15033401440) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151028807) (lf 8302034753247350751392)) (node (node (lf 118207768879251) (lf 1089660) (lf 118207768879251) (lf 118207768879251)) (lf 11215841098488869093392) (lf 129206509461699) (lf 128108608430249)) (node (node (lf 6241394717) (lf 15302008932) (lf 6241394717) (lf 6241394717)) (lf 106115288719529) (lf 12470404365078690807826) (lf 131407411994831))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 13423345736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953575601) (lf 1826911)) (node (node (lf 401425) (lf 3342701) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 17046683772) (lf 129205167022243) (lf 129205167022243)) (lf 127008023044291) (lf 55531981545509)) (node (node (lf 31337759301653) (lf 12483354682) (lf 31337759301653) (lf 31337759301653)) (lf 3557187603) (lf 14027432139) (lf 495455339820105770)) (node (node (lf 4228128799) (lf 14228324376) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 423386199232135190) (lf 811091))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 128656283091016) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 123710025195735)) (node (node (lf 10134659219) (lf 1187973) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 468414498119122952) (lf 61029808136231)) (node (node (lf 101715094462601) (lf 15436144742) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 6375989319) (lf 68726792478797)) (node (node (lf 14966579351) (lf 117659019165736) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 119311441666201) (lf 8389361724))) (node (node (node (lf 1286289) (lf 3309887) (lf 1286289) (lf 1286289)) (node (lf 2066251531580122365960) (lf 126458199326806) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 117111747289283) (lf 9371954918371161194654)) (node (node (lf 6641530511650192507012) (lf 1736837) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468971) (lf 8560262142083443769540) (lf 57731273498697)) (node (node (lf 102815008792731) (lf 12215001142) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 8265006124671624773776) (lf 123157382692916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864795044787683484) (lf 423388948615282714) (lf 1843393)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 12886425658) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309487) (lf 68725987057693)) (node (node (lf 1433745) (lf 3277139) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 6778806307)) (node (node (lf 100615985488019) (lf 1187847) (lf 100615985488019) (lf 100615985488019)) (lf 11879702701) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 10805813403) (lf 15704662122) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 14564368533) (lf 140203773452495))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 15033958496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557105825) (lf 53332690001999)) (node (node (lf 1450129) (lf 3309935) (lf 1450129) (lf 1450129)) (lf 1053944578930204834) (lf 8486466157489772093574) (lf 468429893160960036)) (node (node (lf 31338296188937) (lf 13422878792) (lf 31338296188937) (lf 31338296188937)) (lf 1482805) (lf 14027432133) (lf 131407546245323)) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (lf 270248416591036442) (lf 122609976533143) (lf 2040037))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 14363033686) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 123710025162959)) (node (node (lf 1220629) (lf 11275378728) (lf 1220629) (lf 1220629)) (lf 11879686309) (lf 119310502125765) (lf 495453140528185382)) (node (node (lf 7969714099905612644488) (lf 16644104312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 14027448519) (lf 13429720636300764741676)) (node (node (lf 53328528793625) (lf 126455112319016) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 123709622395033) (lf 8523726910))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750308872) (lf 139652339056726) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 125907840344261) (lf 53332690051153)) (node (node (lf 30238247673875) (lf 14630821978) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 120409073885339) (lf 1573009) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 114912858317001) (lf 13503516619794991923246)) (node (node (lf 2885984291) (lf 136351522422836) (lf 2885984291) (lf 2885984291)) (lf 69823216705591) (lf 122610379350219) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 119859250413626) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 123709890977997)) (node (node (lf 1695879) (lf 3342685) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 6715326495144419672198) (lf 10201653272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 6241755211) (lf 1925227)) (node (node (lf 10805813397) (lf 1187964) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 1958097))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 16644571256) (lf 30239724216359) (lf 30239724216359)) (lf 12953460897) (lf 69825498701855)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 4094009387) (lf 40136939708425) (lf 15638241477)) (node (node (lf 252219172996677640) (lf 14362402902) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524986916) (lf 15906611405) (lf 130857723322538)) (node (node (lf 10805829787) (lf 10201563160) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 999917878962077846) (lf 1876149))) (node (node (node (lf 237585) (lf 3244337) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 15436775526) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 140202699612375)) (node (node (lf 10182836931262867980292) (lf 12214902838) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 15906349229) (lf 128107668906183) (lf 130857454854342)) (node (node (lf 7969822190145161560200) (lf 17046757502) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252231819058266134) (lf 14966972619) (lf 15906726061)) (node (node (lf 106113677910173) (lf 139649252048936) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 9150593986187843240088) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 128657491050586) (lf 128104447402149) (lf 128104447402149)) (lf 8412634141899923931268) (lf 53332622934096)) (node (node (lf 30238650327059) (lf 15301910628) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 12175328513094859710530) (lf 66527500509225)) (node (node (lf 120409073868947) (lf 1736849) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 15101206733) (lf 16040943823)) (node (node (lf 3615787041520735256611) (lf 12886392886) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823216672799) (lf 122060556427466) (lf 3293443))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 1810525)) (node (node (lf 253959) (lf 3342667) (lf 253959) (lf 253959)) (node (lf 101716705222793) (lf 126458870415456) (lf 101716705222793) (lf 101716705222793)) (lf 47833655337027) (lf 15101321437)) (node (node (lf 84023517546408279781031942) (lf 16643981317) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040583343) (lf 129206375243971) (lf 16712016103)) (node (node (lf 6241361947) (lf 15033171985) (lf 6241361947) (lf 6241361947)) (lf 106115288719541) (lf 5839151123) (lf 17114718415))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 136351925076026) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 123709890928797)) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 127008023060679) (lf 57731139264549)) (node (node (lf 1253401) (lf 12214255623) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 6241755205) (lf 61030076801099)) (node (node (lf 8117414157133615939732) (lf 100065759117336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 51682885648406) (lf 1908945))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 123158724870216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5570601027) (lf 69825364418639)) (node (node (lf 5570224147) (lf 139269) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 468418346611163204) (lf 1892455)) (node (node (lf 88520954929289) (lf 15301640199) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 7449747535) (lf 68726792478821)) (node (node (lf 12819095707) (lf 12886278184) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 123709622509769) (lf 68726792364093))) (node (node (node (lf 630813) (lf 3162431) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 119861129461846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 13422362629) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 128107668906181) (lf 130857387475110)) (node (node (lf 10404224882845128286226) (lf 12080021521) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 123708011454617) (lf 14228553780) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 52233044189211) (lf 17114603713)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117047) (lf 68725718605901)) (node (node (lf 647215) (lf 3342673) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 139653010145376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687899719) (lf 6913040483)) (node (node (lf 100615985504407) (lf 17046683653) (lf 100615985504407) (lf 100615985504407)) (lf 1369121227842879504) (lf 129207314800843) (lf 16712016101)) (node (node (lf 4093878293) (lf 15435874321) (lf 4093878293) (lf 4093878293)) (lf 106115288719513) (lf 14832836821) (lf 131407411994799))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 1736896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575585) (lf 53332690034775)) (node (node (lf 663569) (lf 3162479) (lf 663569) (lf 663569)) (lf 837765199746654370) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 18143619768329) (lf 1572871) (lf 18143619768329) (lf 18143619768329)) (lf 3959873587) (lf 13758980293) (lf 495455339819909162)) (node (node (lf 6375612447) (lf 117657945423896) (lf 6375612447) (lf 6375612447)) (lf 34638576115755) (lf 122610110881991) (lf 811059))) (node (node (node (lf 79790579942186610048679940) (lf 3309863) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 136352864600136) (lf 100616656707747) (lf 100616656707747)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 10403094675) (lf 10200743941) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 468418346611163144) (lf 495453140528414790)) (node (node (lf 119309428007063) (lf 15704342535) (lf 119309428007063) (lf 119309428007063)) (lf 34638441930791) (lf 7449731143) (lf 68726792478765)) (node (node (lf 14966841503) (lf 119858042454056) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 123709622493385) (lf 2089087))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325284) (lf 128657222615126) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 125907840311491) (lf 9371954918371161129118)) (node (node (lf 7822230220957683957892) (lf 14362001413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243495) (lf 7969930299079227113608) (lf 57731273498665)) (node (node (lf 120407194837147) (lf 12482723857) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 8265006124671624741008) (lf 125356405981236) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 851282596235411612) (lf 423388948615217178) (lf 139654621561024)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 109963645616186) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911309471) (lf 12839366271999406604316)) (node (node (lf 1695889) (lf 3342675) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 15301836900) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98530627489893313900199942) (lf 7181492323)) (node (node (lf 118208171532435) (lf 1105937) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783081) (lf 1053962173398221003) (lf 16712016073)) (node (node (lf 10537361557) (lf 16643981329) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 14832804037) (lf 140203773452463))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 15302393956) (lf 1368103) (lf 1368103)) (lf 12953559217) (lf 69825498701911)) (node (node (lf 1712273) (lf 3342703) (lf 1712273) (lf 1712273)) (lf 1053944579064422562) (lf 8486466157489704943750) (lf 486444291670442020)) (node (node (lf 252219172996694036) (lf 1736711) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538661834789) (lf 14832771277) (lf 130307900137643)) (node (node (lf 4228112407) (lf 126454038577176) (lf 4228112407) (lf 4228112407)) (lf 279255615845777434) (lf 122060287959238) (lf 2040021))) (node (node (node (lf 6198790635083801870468) (lf 3326251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 14631469146) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 140202833862871)) (node (node (lf 29138736029715) (lf 12080021509) (lf 29138736029715) (lf 29138736029715)) (lf 12685025453) (lf 128106595147973) (lf 495452590436827174)) (node (node (lf 7969822190145161576596) (lf 1015815) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 14966989007) (lf 13429788191944845393964)) (node (node (lf 53328528777241) (lf 128654135607336) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 136904298930329) (lf 8523595838))) (node (node (node (lf 1679493) (lf 3342661) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 123159932829786) (lf 97318121824421) (lf 97318121824421)) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 30238650343447) (lf 15033171973) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 102815008776339) (lf 13422362641) (lf 102815008776339) (lf 102815008776339)) (lf 31339772715033) (lf 14027448525) (lf 13503584176538449985582)) (node (node (lf 6644080675) (lf 12080611380) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 122610379350171) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 123157785346106) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 123709890977949)) (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 15436054630) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 7181459491)) (node (node (lf 7895918115861830975622) (lf 11274616839) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879686313) (lf 7315497035) (lf 61030211084363)) (node (node (lf 12684894365) (lf 17046683665) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433594008) (lf 1761367) (lf 1958065))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 1572988) (lf 56628003282983) (lf 56628003282983)) (lf 7121298999747529801888) (lf 69825364451415)) (node (node (lf 3422724115) (lf 57349) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 57729796874311) (lf 15638241445)) (node (node (lf 88520954929301) (lf 14630469639) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524986900) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 139648178307096) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 122060220711062) (lf 1745077))) (node (node (node (lf 368657) (lf 3309873) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 15705210986) (lf 127005875364007) (lf 127005875364007)) (lf 55530505150531) (lf 122610245099679)) (node (node (lf 86321931657363) (lf 12482723845) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 119310502125705) (lf 130857454854310)) (node (node (lf 1269787) (lf 10200743953) (lf 1269787) (lf 1269787)) (lf 279253966913847318) (lf 16040714443) (lf 15906676941)) (node (node (lf 106113677910169) (lf 100067638165556) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 9150593986187843141784) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824393) (lf 136354072559706) (lf 97318121824393) (lf 97318121824393)) (lf 8412670170696942895236) (lf 53332622934048)) (node (node (lf 47832446984211) (lf 15435874309) (lf 47832446984211) (lf 47832446984211)) (lf 12819226795) (lf 113813212455107) (lf 13282128667113555558440)) (node (node (lf 837756402579759250) (lf 14362001425) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 15101206729) (lf 16040943791)) (node (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (lf 11732412989545260630046) (lf 999920078253801626) (lf 3326211))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 125356540198966) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117051) (lf 53332555817037)) (node (node (lf 647175) (lf 3178833) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 128657893703776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56629748359235) (lf 15101321377)) (node (node (lf 87421443301523) (lf 16644087928) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715651750) (lf 129207314784459) (lf 15638257865)) (node (node (lf 2214830101) (lf 15033573472) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 6107586627) (lf 17114718383))) (node (node (node (lf 73733) (lf 3162391) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 12483264570) (lf 125905692598437) (lf 125905692598437)) (lf 12953575613) (lf 1008927827197264028)) (node (node (lf 139273) (lf 3195245) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 16644014200) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 59930162520133)) (node (node (lf 18143619768341) (lf 12214919222) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 7315497029) (lf 61030076801067)) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 47834259308566) (lf 1908913))) (node (node (node (lf 1630343) (lf 3162407) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644342851) (lf 69825364418591)) (node (node (lf 5570256915) (lf 1187845) (lf 5570256915) (lf 5570256915)) (lf 7315234853) (lf 360328107062231048) (lf 57731273482279)) (node (node (lf 101715631349911) (lf 15301927012) (lf 101715631349911) (lf 101715631349911)) (lf 12148056213) (lf 6375989323) (lf 59930565189709)) (node (node (lf 14966579355) (lf 109962437656616) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 123709622509721) (lf 8389492828))) (node (node (node (lf 630829) (lf 3211583) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 123159664394326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853827) (lf 9371954918371161194702)) (node (node (lf 117108525703317) (lf 13422862408) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 128106595131529) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 12080783412) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 1712209) (lf 61030076833871)) (node (node (lf 7084274890716363292816) (lf 117659824472116) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 51133398278171) (lf 2040001)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 12214829110) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117039) (lf 68725718605853)) (node (node (lf 9961593105864873607174) (lf 3162451) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 126459138850916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151012419) (lf 7181475939)) (node (node (lf 118208171548823) (lf 17046741118) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 129207314768067) (lf 15638241481)) (node (node (lf 6241361941) (lf 15436226662) (lf 6241361941) (lf 6241361941)) (lf 136902151184567) (lf 121510599237781) (lf 140203773485263))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 14362869846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557171361) (lf 53332690034767)) (node (node (lf 1187977) (lf 3211631) (lf 1187977) (lf 1187977)) (lf 1053937981860438178) (lf 7896134315035445444742) (lf 486445941139456068)) (node (node (lf 31337759301641) (lf 1572999) (lf 31337759301641) (lf 31337759301641)) (lf 3691405347) (lf 14832738507) (lf 486447590205374506)) (node (node (lf 2080595991) (lf 119856968712216) (lf 2080595991) (lf 2080595991)) (lf 279256166205636650) (lf 122610110881943) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3162411) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 13422788680) (lf 127004935774371) (lf 127004935774371)) (lf 5570650179) (lf 140202833862875)) (node (node (lf 10403111059) (lf 10201636888) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 468418346611146760) (lf 495453140528414758)) (node (node (lf 88520954912905) (lf 15704580202) (lf 88520954912905) (lf 88520954912905)) (lf 34638441930775) (lf 7449862223) (lf 68726792429645)) (node (node (lf 8191210140627843104918) (lf 123156577386536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 123709622493337) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 3837174991453258285064) (lf 136353804124246) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 125908377182403) (lf 9371954918370892693662)) (node (node (lf 7822230220957885309060) (lf 14362386518) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449468967) (lf 8560226109437932765320) (lf 66527500755017)) (node (node (lf 102814874558611) (lf 12483436602) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 12396576851988690042896) (lf 69826438291535)) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (lf 864795044384964764) (lf 414381199000682522) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 14228602938) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866551) (lf 12839492372788972978204)) (node (node (lf 1302663) (lf 3195229) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 139653278580836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 118209782145171) (lf 1187975) (lf 118209782145171) (lf 118209782145171)) (lf 11879702697) (lf 1679437) (lf 15638012073)) (node (node (lf 12684861595) (lf 16644186232) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 14832803989) (lf 1958125))) (node (node (node (lf 1105927) (lf 3178785) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 15436611686) (lf 30239321546787) (lf 30239321546787)) (lf 12953559201) (lf 53332690001951)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 1646665) (lf 486445941139210276)) (node (node (lf 252215324504653832) (lf 1736839) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538930286629) (lf 14832738501) (lf 131407411765419)) (node (node (lf 6375596055) (lf 128653061865496) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 122060287959190) (lf 2039989))) (node (node (node (lf 7379382255801213173892) (lf 3178801) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 15034122336) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 123710025162911)) (node (node (lf 29139004497941) (lf 12080685108) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 7969822186296669536392) (lf 1106044) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945638) (lf 16040730831) (lf 15906726117)) (node (node (lf 10625473221738958618640) (lf 136350717116456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658617006051033448476) (lf 136903761928345) (lf 17114718431))) (node (node (node (lf 1417373) (lf 3162439) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 125358956118106) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 47830836387863) (lf 15033475168) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 1663051) (lf 66527500738601)) (node (node (lf 120407194820755) (lf 13422960712) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 14027448521) (lf 16040943847)) (node (node (lf 2886000675) (lf 139650057355316) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 121510733373595) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 125356808634426) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833759) (lf 121510733455565)) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 106993846205060452603936802)) (node (node (lf 7896026202252887867526) (lf 11275395112) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953460909) (lf 5436448837) (lf 61030211084331)) (node (node (lf 12684861589) (lf 17046839422) (lf 12684861589) (lf 12684861589)) (lf 9150418326558640242840) (lf 52232641470535) (lf 1941737))) (node (node (node (lf 581639) (lf 3293473) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 17047224446) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 52232909938719)) (node (node (lf 5570207763) (lf 1105925) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 84122774184073) (lf 14630838362) (lf 84122774184073) (lf 84122774184073)) (lf 252230719546621972) (lf 1695823) (lf 129758144315562)) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 123709622509781) (lf 136354744402100))) (node (node (node (lf 630801) (lf 3277113) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 16644735096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 99516071190675) (lf 12483338298) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 128106595147913) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 10201735192) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 14966972615) (lf 15906676909)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 9150593986187708924056) (lf 17114800321))) (node (node (node (lf 253969) (lf 3162443) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 14630748250) (lf 128104984289447) (lf 128104984289447)) (lf 8412670172895966150788) (lf 436900847076114464)) (node (node (lf 47832447049751) (lf 15436128358) (lf 47832447049751) (lf 47832447049751)) (lf 16040452267) (lf 120410416455883) (lf 15638257893)) (node (node (lf 981871590655615122) (lf 14362484822) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 8265082710607389065360) (lf 17114718439)) (node (node (lf 11476967587) (lf 14228570166) (lf 11476967587) (lf 11476967587)) (lf 11732696719070832476190) (lf 122060556427418) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aba5dfc58315a92ef63a287c8977708fc36847f391761fca5d5c36d17552ee61cc897295b32b64047485581f2169a3ffc85509f21ffc4424bab86b60c945d54bb781f20d6a5dac32506b12ece398872b0a3a13e25d8c99f175f1f8c4b94bad81ae0cf25d5c967072625ca5d4c70b0db52e9e12a836a90ff201c03447f19326231c05980af014a024c036899b173a261c4bd87b50f721ef44cb898b12ce1a3c3a287c70f9218243088613078e0f4c1e6806912e625bc40387f1102621fc5d383bd05260abc397872b040207fc2a484f908861abc37386f70516258a5d3c913014a0fc4203899f0fa61f543b6876b0c76023a5d2c3c70f952e8e1e687ca97430a3c12a896a973f2e6c4c54b9d8fd625ca5cdc7b912f52e661f883bc8fdf1fc410583350fde1ec42c2800e95ab1fc456a4b97891a168a5cac58d0d1218a25c9c7d30faa153c31d8b91811e1dcc40d889f11652e3e45c887e87d7114c296847e87d30fac03b83e8971b0e2c5c5c255051d2e263c18b8784b21b725c2c38b06c52e0e2568b54970312ac5c086db0b7a1e0c3c0811901452e0601084ab0db61b843c1825e96ff14dc23f4b7d809604ea5bdcb7b14921be44e94b7b8dd61bb44e34b79873207940ac4b7789461b6a5b5c5c30b712be63c18af896cf1c1c36e4b65846a09ba59bc21d1643092c14648bd917a23a2583c24d06cd22f65908b1516ce2c841b68b150002233407888bd11da2d942e888e50f7a23541b98b07166e23625b2cb15117a23b4590836d01e21ef446a837311b22d944728b07166d2d965908b150f7a2dac46a48bd96ca03c400088cd0b8616e42418b15005a009c5bb88e509961bd445e4b7796422c545b5c37311b223841b68001119a03c40298159085a0d925b3c8d106fa2d963de88d496ab1e0436d4b2196aa2c8446a84c711b203c458c88dd16be23825aacb2111aa131c46c8001119a0e344704b4d8e121ea259ec2350dc92cb624186e496570fcc5a24b2392021d1447c4b07805a009c3778b0696431ef44744b1596d62412030cb2111f900060788b6b120a000407c88d900c20dfc46a8b1511c12c8658f88f8962b2cbc1f88b66918b023c1fe8819116221a2030c00101f223645b5890501ee03c44708b6511c200a4013813b11d2018446a8b1911ba2d7c200838b06d6234411a8b2b0dee22f63dc88f880c3238403088c50056009c45e8b2f070a0fc41b387d50fa62d1411a864503b220dc3f888131646023c47e82e504aa2cf233bc48d0d9900060788b6b120a23b4000867711b223841bf8b1911ba2d7c200838b06d623a44688235162a2caa33bcb6b120a0dfc263c02b00522da2000cb6b120a19dc46c88e101e223541c2836700020e04468825511fa2d5458f8b20800319dc46c88e101e223544768b2f081a24341f88061118a00a40138001117a1f5409d81b7098e04140ec8827117220da58ac6f10df62c522a1c54316992c8e59183f106d60d9411a8387165a234233bc67711d92c5658a88fc8cef238433b8b658fc6243233bc8d511c22d94013802916d624141bc813b03a203c401584c70faa1f441f8835507e61d8c46e83db16ea2344596826f0cee23f437386da96eb0e4c190843c8cef00ac0138b2d04de23f437d84a511c9131e01680270c5619dc47485b70b7a170424184c6914322845b9c08f0ffe20725b8c3cd07612dbe22884b096db1dbc3e84b6b8f6a23a25b4c325067d1d763ae807c96cf2d9c486840d165d2d9e3ea863516cb1fac47a4b638d1a1b325b0c68d0da12d7e200836496bb095436e4b5b882e0efa263c4c711c92d661b6836496af129436d4b558dd22c825a9c029004e04ea5a8c30101452d3e31c8681169b15143e84b4b8c9616da36ac7650da920be45c882e96931f542a787d2968f198c0514831917620c25a2c6350fa92d0e3e882f107f92d062d1854d0fa12cfe31e87d4967b09ac4684b3b8cb214343014b398c561f4259bc8fd166b09541b34b338c561f52598c6310fa92cbe1c283648cab16fc32a85b6965b1bc4595c02b004e09ba594c65d0b792c8e46288bd0faa1f4c2a78b22964f16fc2db4b258c3217fa591c771011d2c863dd88f8963f1a34016802b0d652c7630487ca9637122c366484b916e212a58cc327162f00ac014833e962b2394589c4a516092c4623a84f4961f124c2d1854f0d992c3625286e09617205c584c8b710f52c1e24684ca960b17042dc4b03805a009c2658541099d2c0619383cd06752bfe192836f067d2bf634686b095e715845794afb85561d0257cc78101452bde3bb874095eb1a3c3a2872895e70c140514af182e605ec0bc8af100460a7c152807d09fe028a578c17302f2140c284807d0536028a577c68f0e612bb622c845695d703fc07e8abc95d3106c33287dc95cf034c19f4ae582f617fa571c4830ac92b8607c835895bf08fc1ab4add8e761d0416d853100f92b6e18082028f1f1e443c780a295b3205456bc0690feb1fd44044ad58fde003a569c50f0e7d2b4600780690fde22e44034acf8ffe2232566c50d1597197c2fd4ac987b60efa563c3f30fa52b162af85b30cdd2b0e25285b49583126c55fc50908ad2af612082431577003c04787f31176205255cc815011d2ade2298738956b0e440ac4ab3822216e2558c2550dc12abe4fd837313c12ab60be801100f9) (ReplayFast.packedGroup 6 0x1f7263fc1bb032607a263ec47300f931ee2b384ec98eb0f1c3e4478f8f1e31ce3f38a5e98d7129c2da478f98d6294c49b897b07160d8c1288b5f0232028c12a8a5b046a31d452086ef0f1e1d8c367869518d31dec52e478f87160d8c11a825514b62d7c08c893712f60944051878f14c623ac12681170046129c3e08c690d9e1a3434a8a5914ba142c39c86c108ad31a649b88eb07160d8c1268b5f022e008c4bd82510232028c12a8a5b0eca2974190850b18d231cc39c4c7598d6294c49b897b07160d8c1288b5f0232028c475824d022e008c253825514b631d437386e9064215dc52c846908ae13ac2ae85090b8a1ea452a8a570e86298463cc6090f8d31d61c5836304aa296c4758937049a31ac529897b04a22d7c08c80a3022e008c2538c790f8208d43c78a630d9e1d8c63a4c798d1a1a5452c8a5d08d231de285845698eb24dc4bd838b06c609445af8119014623ac126825514b61d9452e83210e2e15dc63487a918e71d5c3df478f926e25ec331878e98e3158c0e580a298d731ac3f18a628f1f1f743b1878f0d9e1a5452e4c6f8b022952635c38b06c6095452d8c6f0dde31ac5204c6f87160d8c12a8a5b046a2d7c0788c6b1482123436887ab0b4d31ae475897b126e0e2c5af836304a20934632876304aa296c3b28a5d064231a44f2859d0f8203c438b8c6b13561fac52b85db06fe18d42d4848318da074409c86810092159c2794c6d92f623ac21e83c707be0f7453087c900fa1d0c2bc87a898d71c5c1c58b5f06c60944126832118d204240298c4d00460a44051849b15ba15dc27782a308d208c2634c3db159210f41de81c303260a8c0518c6700fa1d6439c4c6598ca1f42633c5010a1601f401183df02de0efa632c6350fd6295a56ec3c5077a065c56e475f86da0dcc4f283db08791d763af875c90ef22e443b4c638d621adc348846098c309541b14c5f84aa2e1262ec32d07e60ec262dc25b06d5316624685a898af2034458883d100e22e440987d50fa20bc41fd808f169e15340eb8c5581f216a261fc613187e1f2a629c3fb0c8e1f52628c4af0aa615843d444278862109c1b14c4f8dd21b42626c40b021a0d925a8c04516a1312e193832513f131264a980a2988f1a343478a98988b22e44094c4388a6144a617cbb10c4e30bc4c38c418c3225ea61ec707184530be4cd898b133e029446386050c6a1f2c3e3867b0cfa2f2c5a2818905921d143a7854305e201a43b98807115b22e44564c1d811e040440c88b11059306e193833a981f105c1b54bf9864a2b825edc7450f8d2ebe05a80af09061234607499f933e265c60e899f132e01ac03787b50c512e5634686ed17dd267e4cf897e97271704561499f933618145d787cb078e1f1c3a1899f0f82189c342806b00de2e7431487ed1726263c60d87bd12ce2e8c4b78401077e17dc3dc858d13161d142da868d1326120c5ed4b938c0a1f2c1e387c7172625bc5d18c3897271d0c31384010f720efc4c585f70e8a308c4c987990e71267e4b5899b00d601bc5fc8b95187a2ebc4cf86270c32261c30287c70f960f1c5c98c2f12dd2e4e3a186c5122602d405980a507e60cb456383570ec60bbc3d48b930dfe1d144c54c2f8e86189c34287b913161d1461189930f321ce42c687bd0bee259c1df85b7064a30361f88c0c972b2ebc4cf899b0d0a01ac0378605131e2e544b987eb130e18a460d87c70f9630bc3dc898a985f0b241e3896b07e625bc4b983f907f60fc448980a5118e1a343a78c2f0ede1f3c0478815117620240348c3f831219f2617c0b3016210f44b586cf0d9a08fc24189630b7a0e646174c3b8d2a1d945f44bf980d601bc5fc8c3c972b30ec0788b94987b2e743144b958d0a01ac0378b950b6d30ee4b5897300d601bc3f5862917f20d641928c398f7a259a60dc6e90dde262c4bb85c118352f6e5ed8738986f08d45c24c358f7a25ea619c399087930c61f887d2985f024448b8c2d823630ae06783be9817302c19f4c2984220cfa613c0b5015e245c04a84f309ea119c25a4c25981a16da313c06b00de2e743134c23816a02cc3a187450f521ddc4c94c21849e1b7260dc6e70dde306a5f2cbf917ca25aa60fc7630fa530763f48972983725dc588c0b5015e2c4260cc68f0d61305e40b808e982b12342d34c138e22258a608c08f103222c441e81d697430e045d0896297a3007c0bd8bd0981f13b44bb4c0d81e20d62605c21112c5302607885a8980f16045ef4c058c0a1f2a600cc0112c5300e5d2843c98032e344c74685975e1a125ffc68d17752ff61f88bfb878e10f25fcc0b1015e0db41b9837912ce257c2e180e902b51a164cd899f0d0a18ac302809501221ef44b387d50f960fc41e383cd12e625bc3f583bf0bea19b25fbc6950d992fd62418bda97e704445b543a1873603a41d04bf184222bf25f7c2110d652fb63b187d097d71d0c3574b0b9616023a5f4c23f0d9d2f9e088838d02b12f9605880af06da0dfc4af8be3822205625f0c1870cf91a16037806b0d0a18a25efc0f90b492f763b187a897b71d8c3664bd987e21f525ebc1d30d012e8605980af06da0de45d04bd584b61b925e9c25b0dc12f462898602979f02cc05786e70dee0a444b14bcd8eca1b325e5c6350fa12f2624686d0978f02cc0578255050d2f163b286ce97870e2c1434bc188be)) (q (ReplayFast.packedGroup 6 0x2f2c65f88e907b62dd43dd81d114b22d3c3408cc9011e15b43e4881b00d2227c16288b315fa1ac4347877290e31e3c4ff87e714be1f8c53187eb14ae298465f832112f223a449a88710fa61f441fc8639011e205445d880918ce27941928373198e330c65d87cb07a601a41e38523087a07443414cbb8c221f140348c69858e0cea633c3210f1e27fc49b897b07b62dd43dd8c6715920ef452c82ff037632ec3a28c69014521c63c789ff0fce297c3f18a630fd6295c5308355148232fc190897911d224d43b18c6713ca0c941b98cc1198e118c0e8843d078e1f243e5833d0676184433c82c700d2201c40688b91162204c41e808f03ae153409884cc88c7331c192837319821d8c65f826912f223a449a8b4f011e205440988bb11722024438880119861d0c6648a590e221ea42b386810d061f3c30887c508c60d6419e81290099118e26684cf0882118a664c74f0ea201a2663c613198b0f543e54cc38f921f1c1ea83d30c2201a2660c2f105de0d5a65fc3fb197b18ec3ea4c6794ae0c843c789ff126e25ec47583db16ea1eec0e88a59169e32ec3a1874514ba0ef464482a305560aa40ee8c67014532ee1ed8a57126e25e449a897b11d61f1c30286110c1229546448ac9077a0774578817b052617ec31586590faa028c1fc83fb05520a940478a5d00462054347843f11761cbc44084f89973035c1ea833c996f0c941b98cb587aa32c43e54c87990e1b0a658c18f067932a665480a2995704540e74ca999520efa407c069113e203a654c175004531963048a54903b1eec4f24817864a03e440e47f388961b323d9c68d14b11b8e3f9800e86ab1e3c4ff87b307262794192839913560db440b8a590e261b8c1aa4b478c0a17ea1aac7b3073226ac3c789ff0726279421c843106da205c52c871314a6319419284b704d225e44748935168e296c3f18a630fd6295c3e887d30c7618e41fc808f1952204c1aa88b91002014409b80d5157a1a5c366844b0f6132a61ad8c8f8da603c46474b478e261294370823504a62d1a632c7630fc6298c654887b8ec624dc4bd88eb0eca29743ab873b05461ea415485790aee01f4051816b077d205e3d9836d0f1e27fc1c989e5064a0e644d58717102e1b8e07c835b06b21b8c3f18c6514c51fd603487f510b11b8e11a80f90ec61f8c53187cf0b52120c36586e2902f1c5c3d9836d0f1e27fc1c989e5086210e419284b712f224d452987e30fd6298c5308a5719621f4c3e883f907f618ac31c808f102e22dc43d8cb314b612942de80f119560d6a659c68d0d9a1ec4225849499631d8c6548763096e24dc4bc88e9126a25ec475868d0ede1dc43b287b114ba32c43a1874f0ea21ea42bc8577077a0aa415180a300fa069c0c08ad899631f243e386af07aa0f4c657c611088a32b60348461101621ce45b8872995708d43704ca996ae296a653c2e305c20d5a652c3c70779328e1ad87af0b4d327e3b187cf193d328624185a8993f16a424186de990707fc1184c2d80a605423d9c3210f652b3e10083bc903b0dc41ad46e38dc6296a3d9c78f13fe1ecc38b881d078e0f6c21b89e5064a1f9c52f875f0676320c102823505220d6c02980f9135520763c789ff0f6612dc4bc8935087a07443f18a630fd6298452b8bcb0c6a2d3c6298b4505e21a0433e808f0c222074567856e98570dcc1ad4ae78f121f723d9c78f13fe294c5738a5b094a1c2c61587bb0f661b8436d89e514be08d41298763064a0dcc5a3c93712f60d6c07885bd168e2ce45314c2b926e294c5738a5b094a1c2c4bd8c2d062a30ac2de8b4714c62ce464dc7630db52d1e3eb8b46985730b421a831514a62b9c52d870b094a1e3c49b8c9b1855327611a835a993724dc4bd85cb00a6043c27980a30aaa16d2616ca5914a62b9c52d870b126e25ec6168a610fd632241e38437177a31b43bb8a5c8b9317242dc4c91977a2972638c70b094a172437086db0b6a094c6384c2d8e1612942e58053051e13cc12985b90b6a043c2aa80a295cf294c5738c911859326612086990d9d31f638985cb00a6078463e84f4992f25ec47583c707be0f7419d8c9714c1324619087130f7627943c789ff064a1ecc52f8373192225ec47587eb19120f1c1ef83dd06761d7403e820508e61b0a64bc07d040a11cc3e487430d8532462e5805302ae0564069843b067e08141484c2d985a296438b87e314c60c846484c958c62324e3b287d099231fac52b8a6112f623ac64483c707be10dc1ee87cb177a01f463686050c1229743b18a551672141c2fd4b4795d22d1c3ee4c8f89062ce42de4c8d8c621f42645c2ab077932261df8c7f087930b65738a530b96014c0ac878f0d8a24dc21d84370e2e0a3c14881fd04ce0bec1de4ae794a62b9c6164c87840a0cea573c7130f1e27fc3dd89e5064a03c457389ab06e20d6c11a8c83126e30aa573c7bb13ca1c4c2e580530f66297c1b9832506b608d4147828d08760814573815a985730ac08d81c3077d320e1e38435190d30b63c789ff14b21f9c52f87e314c61a3449b8c8313560de4616871706421e3c4ff8c6d087a1d8c1e383db0d9e1f4c4f2823506a2321e19d8205051130b60de84371859321631585b4990729643468a53126e23ac2e5805302160c8438b8291051e08140fe8023093a13c422c86b298cf319c39c4c818cb6) (q (ReplayFast.packedGroup 6 0x92224ac03f0929126601f8498892f00fc24b4461805a1182027c027009d0136013804c8ae302b42b8456f815a15ba028c02700a12bce1668c82958b011c5b748a5806a2dfa25ac047096912be02384ae8967011c25944b1808e12c223ec03508f9016602080588aff02d42bf40eb806203aa076c03101d90c8e059832283cf02c40f341ed816207b202ac04100a9015e020805683d302c40f4487b808e2bca40ec1cb1589046e021811a823b010c08e41218086048208fc043023d0996022826484bf011412f41238086048a23cc03508f103be01880ee846700cc11941eb816207aa131c04504c5099e022826684c30114130447f806a11fa23dc03508f5120601a8480846300cc118422d806608b2117c033045d08ae019822a902b02c463f48138a5a310a1f5c03507d5202603d83ee8ebf014c0ac46fd895a1b921aac355080e298c3f58a570dfa1c244bd8937080a100c05183f117061d7a3f4c23506ad1f7e28685fa8f1f14345a3475f968a294a37ec35514b6101c531893712f6100c20280a307e21fac52b87d3168a1f543b1876514a618c452e8a550a1a2cec1dd87408b9314342b243558b9229041aa8a5b114a204c3c789ff126e25e4474893512f61dfc3bb8af90fd6298c52e81a714c2295c3e987d107f218e4318808f14aa20540bc88bb159220244f28cc3198e21ea1aac3550dde31ca2e4c6fd06aa229440e83c7086a29842e4878f13fe297c21b875f0fbe29641ed89e5064a1b9c64b47df8eee324237ec81d0d8a12dc452881306aa1e3c4ff87e30fd61ddc5318a6114ae29743ef87d30fa20fe431c86fc8fbf25ec49b881d114a2be4190843d03ba32222e4c7df0fd2298c4098a5712f624dc40e85c918cd31b6029815a903b1e3c4ff8a5b114a0d54373897b11d61f9c52f86e90f2e296440e8c6d078e0f6c1ef83dd13ca01f41928473190d31b640983550fce297c3f587e314c6296c3748a5918da22943cd83210f1e295c452881306aa1b9c49b897b11d60efc1de82ff18e20e643e8862b0c6229540bd81790236028c2b085bc98e310f4644805318fa089c1484c6d94ae319e5e58a52914b0c8440983550dce24dc4bd88eb0fce297c4528a410dde296c3f187eb14c6295c3e88bcb0c5618c45298a5517061b7436d8c6704a6093c25584370146008c0bc8caa903b0dcc40e4c67926e25ec3e88bcb0c62294c52a8b830dba094c0518af182f20efa452c3550dce2294218843718d92296452835511d624dc373897b0dba094c63348a58fc6298c3c789ff0fce297c409893712f223a449a897b11d61fac5308a57114a0db41c989e5064a331c3e987d1197e0fe431c8631011e295440a88bb1012330c65d87430f960f4c034874b14ba0ef439c8af1077d22961aa8a5b0dd2296421e88130dce24dc4bd88eb114a297434a8ccb0f5215e46384ccb92f623ac3a1875d03260f04664c2930e5531c621e87a918e2089c664807c98e30a4427186c2914b1d5c1de87390f520aa415185510af2028c0ed807c8b9331c425285c890271d8c1aa86e70f1e27fc4bd88eb06421f9c52f8813078e0f6c1ef8431086e0f744f2875f00fa0c944528a410dea29643ae87a90a66321a452c76318d9204e3f18a6314c21f9c52f878f13fe1fac52b83210ec60d54373897911d224d44bd8813096e1bd452c88a506da0e4c4f28325197e33046668ccb14b93336663876b011e205445d880910f6330a665c7570e721ea42a8852b0afd22961aa87e714be204c37a8a590fd6295c37787e314c629843c789ff064225e44748935087a1eec0e889e5064a0dcc6638cbf169e33040478815103622ec44f88091166330c3b9887b8e9a1d2c034481394821fac52b8a610fc6298c190876306aa1b9c3c789ff126e25ec475887b14ba1d943b6876b14b61bf440987a9114a2b3c12986790779229614780531911204e1908cca8dfb09a44bc88e9126a0e4c4f28cbf011e205440988bb117220244528cc30e8a1bf2665cc6704a61b7c26c828e99530a6c183487b8ec60d54373893712f623ac43d8ca914b533260f08c8899530ef41548c6690f71f8c53187e714be0c841aa86e70dd221ec52c4c9d88d2115a633c6dd0db62b3c251849f1951315e0e383be988b035409a4c038eb21d6c03e4bf785460ef2438c18f0f95201e622808e8cf30b441574463891a2fda1aac78f13fe1f9c52f835514820c843f187eb14c6298452b887106da0e641c989ab13ca19e46638325197e09a44bc88e9126a118c3e987d107f218e40478815117620244208cc919761f2c1e980690a46149c34184cf025a04c41ad833f03e2085a231c325197e118c40386390a8a153433d84cd0f8a04c419e4807864a33043b18743198e25e44748935011e205440d88bb113e20244598cc9197629643e5871107a61ea403485670a4e1d2c33d84c50ee61f3c36583568cf332fc4bc88e9126a330c40388b9102619e43e987d107f218e4047467991d225e466188071172204c3e38325197e24d43b18463198219e4047876f0a9a296c2668709025a327436e48718f1e27fc3f38a5f14c20d5452087eb14ae1f8c531832112f223a449a887114a62f2c31a8c3f18ae319c4f2832506e6118c66181d11976300a633c7e314c61e3c4ff8a6106aa29043f58a5710e2294c5a283f912f224d431a8c3f18ae) (ReplayFast.packedGroup 6 0x35941fb83f5198e2e8c3088d611ad335746858ad69acf1ee45494d6593fe34d43dc8a069ac70024006858a9abb20e46ae8ab89ac30fd41fb862b0c72347455c8a5f1a5a2b5a6afc6391abb150c0eb86809ab706ac33e47278e4e0a5a5a0c645168135662a685a29aaf19145b64d3f8c7234fa6aac68f13e1354e3838b569aa3220455c4d4f894a1b926a6c6930d221b8a082c0c10209352e10082ac9a93172c25285b89a8f096c2568d3a9a8b029c05582729a870b94177826c9a830bac56c4447888e1ec267dc359198233ec0814d3f8a8619ea25cc4b90d0134f6150873a89931d8c37b8cd300960b941378ab9046a2b5c372845f0ada120c2644d3b8036005c022481d86d620743724d398e5614743984d37846a09b2692c2110d1a2be43b88d249a6b084460d489b84221ada30bc909133219f4340852100d2226c30b4d338ab6204a698c6970d322aea697c7770db534b61be8d0b864e342a695c60715ad34a62c487f69a4f08443468af916da34963598ab90a4e2b5a691c75500d222aa24cc441093134864c6894915b1347e37d8a469a3b170c68dc1110b6d346634d85870f61345e0eb86829a2b08f411c8aba9a27181c688c56d0cf5343e5c98b1316ae158c0e5866c9a1b04441b24d0b8792083419d4d0984e609c40f882488e4b0fcc1ac469f8d2a1ec2226c561095d0ea61be8b190faa0fd41fb87d10f56168c2d28d01007e1134364854d0752305c10387250d3d340e2a9857e8e4b1fdc3928d029a0f0fdc1fa8ad88ff303643fc88248feb1fd4186416382c62b42682c82310150ea60da8d01007e0fd43e8854d101a201c412883d1a0a17ac33e815f07513416193860b0c0e21fc1e48341183602e41bd80d887530ea40eb837b1835340e06085f0961700fc1fa87d10a9a2c2c24b4d01815a02a43404cff950629a43168a769307260c00d80170032225a67ec3270f6133c6678816499f720ac60b4cf983ae1ff441e4cf7892e003c43e4cf593d218b44f34cf3906e075a678c831157133be2c085a499db27141be89e099d733ac1bb837d13b933ae4df83731381339e6738ce914ea18f45334ce98c6218d45324ce7951a29cc3168a8099cb0cb41ab4ce3853a1cf2670ca890c1229f266fc6630cca006a66ec5550abe13ca66dc2ab15b9336666c89c10702269266cc37906ee268266bc4530c0133565058745140d334e1c0804b04e5334654b86f713b5333e17f83030405332e12c86e499870aac601873a9977300c39c4cab8142156c3a0892b0559325e38386da9923011c02185b88243072c0904c898abe12d25e2c6951789321e543860914f5320e1f989fa98e731cc63fcaa50e8a2a5a63ec1c702f931ce5528c4f152d31c66238c678e8a1aba628c8bf114e313e34786ae989b0fcc3ea4c439442282419683f3075d2ffe54b89db153e2ffc508466b813a19ba333c66b013e199a5f8c7990f3e1ce2579c1cb0239256e23884ec80b302bc02c4957803a0bec156806d002d24ce503893713b91a16342861f1265254e08b8364929f225c3048916929700c401a859a928f01e40be4943808e0114372493f8b420d6a49dc20106c508ae0ff822a926f084458049338be61884495807c925f143c22b492b8e720b443a0422b859a08aa493c20f15f9008e4778022924723ac495491f91c6249a48dc8db1245242e485891e922f23dc48d4915920e245a479c90f122922fe48188be9177239c45d48b991ae22e245bc8cf116d22c647f88b0914f23ec45348a391a6228a44fc8df113d225e47988968147232c051489591962252449c8c9112501060178040806f230401b486d804a21b2461c03315e50166017805880ab00bc02a4057805e015a027c0a7009d0136053804c80a3029c028404f8072013a026c0390099014601c80508147230c051401b8036028a00cc0190145005e00b80a2804724ec011492b926e008a493c92f0045248e4938022923f255c011491b9286008a48bc953004524564ad8022917f253c01148bb9266008a45cc923004522de48d80229163252c01148a7928e008a451c91f0045227e4958022912f24fc0114895922e008a449c9150045026604c8022812f025c0114047808e008a022c045004501060208022806f00dc011486d917e008a04dc09b0045010e021802280d321b4034400f90da003a047c89f011d1fee44f87fa9117227c4454883913e220a41fc89f107d2036458880c8ffb22c43fe47f991621fe234fc8b70d3d204645b88108fef22dc3fb4843916e210a415c8b71055208e45b8822900b22dc40248919176229a447c8bb112d220645d888090a322ec428484191762102410c8bb1041206e45c881a90cb22e4432484f9172213a423c8b9108d209e45c88268d3f228c34f458b9126162a40dc88f0b15206644a858a902322442c5408f9036023a406c819011d01a640880689017202c03447fd901a01a2007c7fd001d1fee3fd800e8ff31fe400747f78fee003a5c0c01b17012bae01d8aea957b00f455e4b7f808e31425b7c68d189d1b5634a86d4968f0e346264af98dda2fc2263c373098d040e01d8102861b02ac186430b81560c2a0ebc0a903ad076605481d881b300a406c40db8052036a10cc02b043108560158214842f00ac10b410580760412080c03b0201091e01e8246848b00f41224249807a)))) (q (q (ReplayFast.packedGroup 6 0x35f43fc4105820a185c679c7e7145930962c185a296cb28dc6498a3896a734744be4b2d8ada131249ec7ab0d6522a61e68ba3198e1f24308875110fd209e0ab8159033607aa40ec5810f61185e3da81048753371c2fd4105820a0ea452f44c9968e34ea1d4c1050752275c264836f06f62a2467c8d670fa9132652f8a8913ae185c6c98a7c820b0ea408289cf06fa35a2082c10506fa272408283a906fa22a41bf83730faa0fd41fb8d5c820b0ea426481051b262732082c91d11a225842f081050faa2d2431d8cc7079a2e8c3e486111a8113261d484c9103a364c6c28a54903b35846ca44c9875213243188617127a23c44c08d648c2f35845a944c98faa35846c9893c87972a843478a9287532a2c5538c25189a29844aa8999121227643f68a0f075226ec1c684c91a3a29c46b683ca899326ec6268a0f13b21f541f88dc91376313450787d507e217841e58d0d14e10f2e1be899912aa1f541fa83f70fa2313469683cb0c2e075c41b88271b02201a1d4c9d906fa24244cc8955184a1f541fa83f714c234b45d6881d099229fc5968a4f075229c45c987b9153a2a543788d26965b1f443ea86fb0096344c67944c993b20df45d68d2d121226644aa87d507ea0fdc3e883270bc2185c5968a710f722a5410886f71a4e0cfc54e8131172613245274b2d93b20df45d68d2d0bc2185c484899912aa1f443b187d507ea0fdc19387b9152a084437b8d27067e2a74098812704de16a411a8b2c903b27641be8bad1a5a30946268a0f121226644aa87d10ec61f541fa83f707e229841938b6514fe20745a7867d1a5636b2264cda909912d964ec837d175a34b46128c4d141e1f443b187d507ea0fdc1f88a61064e178430b881d86fa24244cc89550f722a5410886f71a4e0cfc54e813116ca20726e4cd0d0ccd371e0e386009adb0df43ea83f507ee0f2c6b686070cfa34fc6084dc58d02148433e4b0b8df6012c6d446c984ba1b921d4cd010faa0fdc3e883270b021ec42d183a90d221b245854dc3832a03340754cf39b52341a1e5c7d507ea0fdc19383cb1b7633cc19e4c25984a2a9a659c5c10b6d309631a86390c7618ac5308c2506fe2c645d68955133227645388d2d19661f4c6e18a9d1726293c3dc8a95042213226e1c9d91332255431c863b0de234946e04cb393b234b44cc89550c7218ec1fa808f10ba0c3465986fb19a61ee41088a949967266431d863912aa0fd460b8b090f9e18d453889d90c560c9c5278b93153a1bc46598dc18f722a5224cc04b099a12642674dbf847e3392612cc2514c136f606c833e9b770c9c6dd4c258c6a18ac19389d9137629c41be8d1d0b86283c1f98c249b770f2c6584db9989a27fa6dbc207067d2eb619383cb175936ce6d983ae9b6b01342664db385261cea6d8c0ad01521a0a6d7c3cf0f920af41d74dad87ee0fd455c4dab8ad612242664da98a8615342664da78ea2249a392c32d0e4936962048d969b47038c0d24da18faa0fd41fb87cb0f8e19ec69f83cf0a462b626cfc965124223541fa8ab915ae36761e787c90ea2366e3dc89ec9b3314ac2bf4d9792ce005c00d80191171345e69f8807188a20dc2918d168bcb0ec42f287d49ad30f3469a8a830f72295a679cd011a7e19f4403818719e524f64c0893d11e235a2488c4fb110a01a4488800e9b2b29546c9c609174506be0d780c102cd36460da81ab0271363e34686ed0d6536361e68a631a6a1ee454b4d8b8c2a1ff444c4d898032228a454cceb06fe22a44d04d41864e306c1d787d3058e35026b8c019122933e65068cf913712d4e5a985e11ae235944828d87898e23625a9c5e11ae21f545d1862b0c6a19d46b28b5311da34744664d059a0a03626c2c97911d2178452f837d1acb0c9c1e68ba3198e0ec43ea86110c763592688c6111a2135761e68ba30f92184466389c1134222a448e88d112c2357456b87511b071ee44e84d818a9a35fe2d485a3018a0402454c62b0c6a34744e54105923a23444b083f507ee0c9c1e68d7f1746331c3e48c1b067a184416380d5020a1ff443f880f0fa220d442788a9199a059c3a983b304160a5a6bfc91d11a225841e68ba3198e1f2460d8611058e31126bec0b90b0a1692622cad7188a2ae26bdc7651535359e1be837b1ace297a6bcc8391572075c6bbc56b0d01359e1f98a0d137233e44ca8951120a0fd41fb83cd187e35745d187c90c22359c56b4cf98c5618d468e8a6e988b18e469f85430c2233e434040018052009c0008136820b0fd41f983f7064e18e431a8675101a2ae45a98835105a2b5c15e83b302ce04146224d7588ea1b0a6b9c11102ad35866b08d71879a25e469a87b9131135861938b171ac22e8c30883cd0f92331c1fa83f70bc20c9c6b8803b000e00e46858d650272203c1d9867510a61f4438f82969ae317846b44d678ea2359a6b4cba30c22331c1fa83f7064e0f3460d8d0b1aca081c56b880f07662ae44298639052e33343e84d61974618446638d691ac224644668d6d87ea0fdc6b64d69864e18d46b88b171ad135c601f803b0b5135a65d18611198e18d41fa83f71ad135be2c280c10b4935865d18611198e0fd41fb8d6111da24e46b6cd0b15ae2ae431c8d5c9ac30fcc1f88d6d1ac224b46b589249adb238446c8d6b871a34326b2c3271a160cf43fe80bb106a059a6b0c3f3079a) (q (ReplayFast.packedGroup 6 0x3a063028373064a00d4018802f002a004c008803306421c5c720828b073208d445b835b01f2008c4918e7f8b82166a729c5e50fc6243c46d8e531cfb1fac47b4e5386e60c9446488c1004a1f2c3e38cc7197e34fc1e987431cfa23ec3a78e529cfb00d401987110d8539ee31887d50bd60fc473cc15d077d39ae1ec87fd10c117562ea85e5802a004c008890a8bab237c73588db0fc639b4338890f0baa179273bc59b124517961e683f3065a232401287c9174636bc2f28e759b7614a46c54df9806200bc6fc45d5806200bc1b6837106e6233c48385d51bf139ae3f1890f11be236c00a8013002239ac45c8011002a004c1f988f7079a0cb4464802512461ed43dc891511f60dcc5de88a9109e0cec1d787d31982377a739c5491ce3110c27c4e6f974a0efa6adc6371ab503fe07f85a49cdb235c735c7bd11d539a63fe886107ad39960bc8e650c05399e33085fa9ccb1cdc1e24e6391f639863dc88ea9cbf005400980110c0a17ec4a74cbd87ee32f272ec5cb0b6d396e1298315060d39661e687c89caf094420483689cab1cd41e04e5395ae394655c8e4f87f233043e94e459a7e1f443ea88c9118200943e782f1187e391433e4e4d8a1a028a725c2a90e7539263bb8d529c8f15bc0ea86829c8b06ac56c4e41805e00cc7204e438dee08443584e4186420a4271fc6db0dc21e0c12f4e3d8d221a4c56a4e3b91622e544514d73806200bc6b94e3982b6055c0de81ea9c6f156c3004e35806200bc0ee810d02a138ce0e284209c6307040f54c198426306267bc7b10b4e169419583290882152c67b4e2f847e1a5c1ad80fd0fed38b603c80770ec12aee2488493157538ae0b986009c5315f42794e2788a212d2319c63318a938961e282cf07dd388e1df82cf07890b9e17381f7052938863588e1f8f5a0cea70ec4170779386e28c84609c33261c00c8017122d385e2ff8603034614bc03e4e1587a6384e3a887c89c231a4c19487b09c1f00fc56b8e049c1b16fc2da4e0b8f620d641ab869701e603d455e4e09879a0cf2703c1c3023538162a581b91571380e1ac82ed06b538062c184850b4d37fe06a832b067937f602984f09bf7006400d80429bf307940ad4df78c822db26fac7eb146937ce3f58a2a9be31fac51d4d3586fa34d26f7c7770db937b66f183cd1bd2367c5168d351bd71ee451a4de98fd636126f3c0ad014e133c4ba4de5861a34226f1cd851bc31fac51e4ddf83e60ae414b41f583ea085a6eec7b91391376e3da89348e3f0ebc38f87d29bb31ee452f4dd7931237563dc89789ba718145d148a1914219226e8c4550ab212ba6e7c039007a2514108826e9a8b351410889889b9b35343d84dcb84e60b8613782e106193726034888c9b4b171c68d4d9f86fa28ea6cec7b914c1366e2e28ac29b0b349c0318d818fce27826b6c48d0feb1b343d585a28993184c1e887ca857f21cc4054219987e344443f40639ada349c4fb8965124223544f589bf13e61fb403184c90c5618ec31c863513ce0afc4f187d30fea2774675832d06b233946608daf01e208dc55c880710ae366c2db85bd090608644d185c313c9086642086fb0096334c07984cb0432116c37147f58c6a279c31c863b0c56259449087f50eca1dc455c88071122215c6cd8d81134634744f24d818df60e040258cd304e21b2c26584cd0a3e19cc3e587c7079e1ab43a947f58696259449089ef0fea36144d147f58df60e0402587f505ca0bbc13847f5900e305c42b884b1b36342215fc9f3137e1f4c15f89dd19d6339411f89ef1726279215fc763057e27bc3b289f113ca17042da85b7093a128408b81191172365c12b831908120a9c18344c98faa018e4f98965124223544f589bf07ee0fcc1fa89dd00c618ac31c86350f9e36b44038c1713ce210442b884b099236044d183810fea278c0258d9b19a634241388d691b3a1a3410c83cf058e1f226cec04b0d9a120c24385bd1a2a03c41988137017e1ec26cdc30d058636561e787c88feb132415f89ef13ca17042da84830d9a1a346cd42bf92ce1c1c15f44c992ce26fc37386fb0de2278c4f782bf894a2e045e985bd022e22e2031c3f507ee27cc4b2892111aa27ac4df8063187e34444f282bf1b3a311215fcc3f13ca34443e883f71616367a031c9bf1b2a1f441fa83f713e6259449088d513d6018c1c08c3f1b4218446228d9d13c9018e4f183f313ba0fd41fb83f112ca24844f587f513460e34031876f100e305c40088571056013c264827104de0afc18644c99346277411a86cb06d204446bf89e680c7268c4f183f313ba0fd41fb8965124223544f784c9100e305c40088571096013c684830d00c6019c6e444c98e0e1d8c4b388d70a7e1b7412d825d09911fd64b2892111aa30fc6d0861113ca1fd43b78d9d1a0d1fd646a8965124230fc6d086110ec60fd44f787071b922d3c2a68da516ae1b744f382350b5204b413782bf0fe937261fa83f716e6341c45a83cf0ee6371e3a687c89b4b1d8c5a7854d16ae1b744f382350b5204b41384d95937e27cc37b8d9393da36363dc89e49b0b04446c284ad0b7936161c68d0d081636926c0c3f107e635ac4ee4d6d9a4e27d26b4c69904721b3a6b3c4531acb14b423d4d27820a276c6938d5d1ac32aa43f38a3e9abb0df46c64d41900a202a695c4851849349e0828aaa8c2f) (ReplayFast.packedGroup 6 0x1d446585bf11ee01cc1f88401081610340be890f0faa18ac318889703d316342ff4073919616fc00a801100260fb40b4807106ca0d8c08c85af03d2242c00a80130022239c1e387cb0c0a253c03985fe91cf1e9c21e48cb8026004400a87bd117205a44a5860512162e8c44f840116be0d8c08c801100260054485894b0c0a398447d80710f961f1c1e387430e8a0efc1de88bf02fe17d42fb82fb0b6a1ce42b080a287db35cc0b440758f7a238c0b483ed119601d40788e3506c901d647183ed002a004c00888ef0f7a22e4473807511bf1f8c48748cb8b9e37e203ace01024a00bc73088fb1192230400a8013004a004475f88971216385403a894b0b9e23dc31a8cc70b4a086468887fd0f5e161456a8825041636f203ac011002600544858e6111f6181430c87c711ee1d3c31a8e4480e7232c038807300ea2ab40088013002a242c73088fb078e0ee45de87cb0f9222fc30287430bf6143405183030e75234e2008e6e87db0054009801111de018c4718169116e241c63d80f1023a2bcc1b081c3037a0fb448587e3121e3afc602889687db004c00880150f7a22e4471802f1cc223ec039807111be242c1f68937087a09fc4694ebf8b023afa63dc015002600443de88b9005e398447d88e302d223240128b5f06ca237c1f8840d175a243c59f8b45121638541e687cb18f63962483c16900220d8c1b3840b0239018e03189070f6a23aa031c8e300c6390446940639cda239c0178e6111f61bd44718015002600441088ec51d92117c49180630d623b2c481ce151215018e73088fb04220ccc00a801300221d0c03189030e8a242a5bfc7650fa5018e00880150026398447d88e7124609a437a816916fe22c40318363046a2dbc25d826e80c71f040b48401081a237c3f5806296ff239c0b480150eee34bc36e823504da09bc184804b16fe35cc4674ecb9cc223ec0b488c911820054009802500221eac3d686930d1a1a3c19d833f11fe22fc0c68d2f10fe120c56a80d50172233c2d380231ae7170c6b94ec99cc223ec10880150026004444d86b31b1e1d0c34788ff117e1ddc69786dd090608d4262826d1d8f159c18487a89d8b116c34886b29d872304012832b1d830ca456a4ebf8c7a169275ec5430ae13aee400804c9d07174c2764c7b8e9e362a01ac5810c5a1692017c8e3002a004c00889230f6a24541b687bd11720dfc467837d11a6398447d802f00663aec45886e90d1a0c8414382350da200d42e885c311ce123447740359cc223ec00a80130022248c3da89151d7622c4374836d0f7a22e41be88d30d1a00bc019837f119e0c8414382350da2120c74188f702d200d4018815b1ae6252c0e888ef0c0a12343418c7b11753aee1b680150026004449187b5122a1ef445c837d11a60dfc4678e8302d238d46304e838b9e3a0a71ac40d02d2100446f88f70026004400a88b91c6a349a75cc77b0e7138d60b48e3500e20054009801107e210342008409121e05f405187d5168a1f4c3188023112e044459d8367120609543b288b09d6f17ec2b1873883b3076475ac1ab035a1f52759c38d11c53ac63cc87dc9d5f0e34756c11116bd3aae3f5891e969704442e38b4a9d53105c3ee4ea7870a238a752c23506d53a8e130836a9d4318143e34e9f83f207c419d4e9d8a5219ea74dc5410ae105a60b488e29d332d2467d4e9785520f1274ac54b0d993a4e17d873a9d23212c1234e8f85521d02746c2a908320f12745c6450912168a731c6910fed314601a80310b7e166a46dc62d17bd05a60098011002a05a448387b5124505a60b48e6c8bab097c37241e58e8a31420b4c8db0fc6243c2ea8015002600440b488a303ca398a602c3bf0bfe0f1c6024e878ed6201a0f2c1e50bc9329e2a485f083cb084437b8373064a0e9446480251c2a0cfc19d83d51d022b5c43f880b10b220bc4398e8903ca03540b28e870f561acc222846119a6329c1864e8987f60d640db87d49d031d3c44d8e538a4a1f1a0f2c21103ca394a73bc0bb02c9394e1b98e15004a0c9419d83d511921f1c3a7880b10460cfc46087eb11ee036405c8e031a2d0796467837304220c9437b833b07aa0f1c19f8e1511922304018802f002a004c01280110f8a390c44d868f0d261a444918525117e2b5456b80b906b2380c1f88c4515720ef41df88f70a7e0aa40f285cf0146070c0a9416991b60dcc3e085d5074a1f8c48788c9118200d401880150026009400882690bca394c3028e8111ce39dc47b86110c26182449187b90b3623ec37a8e15197e21fc41781691d12233c62285c307f22d144774e89919223dc30980250c22004c008801512461ee447d8e1500d2202c43f8ad70c0a00d4018859b0c12239c09285dd0b3a3a1c7448009001a2062744c325119223040128e8b017e1fdc222844b098a132c2b581291d113a2e3d588490c120c9446488c1067a1f14357845b103603cc1ad8e03026a2ae4123867516d93a1e19288c1004a1ec4708869115aa03cc06a80c89cef394c3f1890f11b639dc7318e8711d53a267018ab89d0f3a0447386f506e60c9401780150026004401985bf0b9e23bc45b80f906b60d6411a832105161c24458868d091a31643e786cc9cef181473b4e8587f603d41ac452188be14842624e83873237e273bc0350062005400980111ced327e1ad8235193d))) (q (ReplayFast.packedGroup 6 0x1c04588897a975f0db40ac8ba112bd264e2ce8e6118822ebc4c98977184e25ea4c9c913016a02cc05288c7091a2e5c2d487f50f5616142c187630eca1dbc3ea86d1132606d43ab8d1518261ea25d7c98b175e2e7430289871c96266a613c6c50b3a1c3c6134e618d8a02d405780950dce1bbc7138976988318d44c380910126025431e8983016218ac05a8c410d1535963b886d305da1f4a5d7cb9d130e18d44c58b9d0dd21f046b2895f12f61a345d786b31872261c34686c50b3a082c10889631cc212344bb8717184d398648980a5118e168c2d486d10fea16142c182ef0ede2d143fb8e5f836a305a5d7c7cd016202bc05288c708b230945d785a90da21fd4078876f0fda0564575838d12d53596092898b0f9a16740498091012a261c337897b1aca397c22c8baf0b461ef42c08dc30bfe260a72fc6e90d1a244c05288c70d5e1acc163899b179630fc3a78d57168a1dc40348ad7111a2ae40da8eb518b239362b786809acb262c374868d016a02cc0498091012a166c3de84591b2e266c35786b317961d0c3a282110ec61ea44c9896317e21c5c6b24e4b8c6a244c05288c7187e1f1c5e58d57168a1d443a787711ab62b62722c6b30f5a0cfa713c4f31c4e13d2720c4b508aa1ce271bc08f109a091271acb6f091a1c5c4bb4e178802385c0ca8ac89c2f1eec03b8401070a0d241b183bd077e08040c9822d04ea10f249fc7af127d359655b8d649bf727e45148c3b144537e6155873e9b7b0f841f1807c95b718d43e885a30a9a125a399c73305b22b6c4874d7388321e443ee4d478cba05dc2ff45ad8c0217ec06685ad0b3534a62c38d2899e317c42f481b1030a33c269dc70919ef094c36e4bc18e9e2f0266dc3cd07a60ff4432887e9987344433d867d0ad6062456c4cbb92d6006400b801b123532be016802b0d6d1d4e03488ab0ea532463548e1e967b0fcc56383570ec62cf263dce370bfd22de4af80190036005c45b4c51833e03aa612c441184900460088e16980b00446fd4c038022351a56ec0111a752b460088cc2955b004466d4099802202624a7c01119751a160088684812f004404b40438022010a04dc0110135011600880449297004464840478022011a4a1c01112851d76008875c921f004456e49078022300a03ec01100f9240e3d887c7198e32ba47fc53908f523ee31e87d091ef14c428948ef832e05f2475c2b505b9238e16682ac91af0dcc192833a919f0ed40fb824691931ddc36f48c18b4e152c2d24891847a350c36745e5841e082456841698716100463040a3802201140218325064e246c607889e80c7082c194833e80630e2c1b4402f82320d92008c1690062004475988ce804b1e34725401182d200c40088ea711ad00464488010802b070c08e40138e122d72008c011002a004c73088fb02d2018c47f8031005e23244608025123e0e3c1c5891511461bdc10880a306860cec06b87ad0f5e1ac4359852710fe3b0c76288bb0bca2ef445f87770e0e354c36e88ef046a33dc094826e814700bc00a8013002200c40b4891f071e245473088fb0716228c37b821111920094051833f01ae035447187ab0d621acc293844505c32b5c405885910e6118402582e119a5238e00a80130022247c2f2802f002a004c008803102d20e3c48a8e6111f60e2c45186f70422018c47f88c91182009449b889f0802238c35886930d223a0456848e3802200540098e6111f624dc44f83c70e861f143a288bf077e0ef43bb815d05521ce427b85ef112e05e472640a3878e00540098011006205a448f838f122a398447d838b11461bdc108806311fe232401287ad0f5e0c9c35886b3113e149c20085e50f8a1d141ea88bf077e0ef443f877702ba0aa47618ec5088622ec2f78c97112e128c0bc80a280c7018c47148df891a0afe2c0862d0b4501d625885bc80e3183c3e540638d8a00c40b48071002a004c008838f070a0e2c15f80230fc601d4031889f0802237c0bf83bf12160f1c3e58605129e314449148df82d2004c04e81191d45232e32187d480eb01d42f243ed82320daa03ac169002200540098031070a22e41c588a31cc223ec1c78915005e24dc44f84010d1a390c3a288bf057e008c3f1890f071a22dc10888911b1e149c3f5843111ee0ef41df82a902f2028c29f86590a1a01d472f863b1c890afe46f8e6111f600540098011006205a41c78915070a22e41c688b70716228c108868d005e390c6ab83ed1b1e149c464802500ea224407b8eb518b216a409a849108c2035c15f43ed802a004c008803102d20e3c1c2802f07160e3445b86450c8e01d673088fb002a004c00889150d1a22e44518e430dd205a41a588c9118201d444883ed0d9e1f4c11e88c49123398447d80150026004448143ed919223043b88ab911221d9473088fb0422363c29380251a4a1d54172c3d501ae0d0a03ac7cd00c700540098011114637b445c403191c6237c03188e300621c5c720407390ea1182018c0150026004401888a2806701cc13040318bca238c0178169002a004c0088075113e10041b182350fce245401888b905ca39f2018c03100660f6c1a442e59cc223ec37b88c9004a08447408e15198e09b4407885d061a0b9417187d280eb179473088fb005e24dc736406380c623aa039c3031d25018e031801500260044471816900e2) (q (ReplayFast.packedGroup 6 0x1a344488b9d0f9a349c3d7844506760cfc16480d701aa15143a2899a80db02540498091186a365c5ce898712e6244c05288c700da32f406480b1133622a44b38806816325cc5ce89871cc2265c03680c900d6257c04a8093012230d46cb837f175a32f41938269122602944c780b112d60fcc6268ac706b233943188cc11572305c418884b035e233a058c973016602bc05840c9973a261c05980af0c722db4626898f12d602c63848b8c80db02540498091186a365c035895f173a261c4b980b301620294463896f1336331c70a806d0116023431c8b49169e34fc5b687d107e218444c787630a9a203c435870907fa308c62a87c912fe0f1c5ab843d0dba25dc11a8da9025a2eaa036ce61132e02540498091186a365c5ce898700d6257c1bf899b1c2a331c13489731226029446386170e9e01a44078ad7111a2134064896b071610040368c61078e263c64889671572074c31d86810faa15bc4cfcd91098612fc35986d1041609124b3c7710fa60bb46e640c986fe244c05280c88c2f2e744c38cc706fe244c05288c70f921f1c1e3861100da2b5c4b580c9864a3a14728406d816602c41c58401087901ae4bd80950126024461a8d971cc2265c5ce89870d4202cc057806d00d6170c2e8897f12ee18d46958be50c2e0db41b9837d12d6258c064896703de1a4c1188bc7050e263c11a8bc8819316146be8d6f172e03244c780f11669259e5ce898700d6170c4bf86350ba225dc6958913118e2b544cd80950126024461a8d97173a261c05288c71c2a086230bcb9d130e02540498091186a365c03585c312fe18d42e889771a562f94092899f12ce185c4b54be5973a261c31a8913014a231c3d7832b06522d143e88b410b4a1fdc1788e5e8c2f2e744c38635012a024c0488c351b2e25cc3e686a1016602c430b8be512c6349c108896f067610045fd4617812a024c0488d97122601b4463820504620cec19f81ef031a185a5f2ce61132e02cc0578bc705220a1c4c782351c69259e4cf80950126024461a8d971cc2265c4b980b3016202bc1928be5040a08444b18287046a0d5c1ad83f101e210f40a883c712cd2f9619280b3016202bc46b833f078e034c21e8c0d02a1267e5ce898700d6170c4bf86351cc2265c2e889771a56049404a8093012230d46cb8973122602944638399071a258c4b58211064a235c19f818d1afa036440f882115aa08dc1ab83f907f635e2035c125012a024c0488c351b2e39844cb8b9d130e25cc48980b1015e0294463806b12fe267c5f38be512d60c945fe839912c6084446b833f01a606342cd815308b203c44cd86b71c060d6470a87c507f6345a5fec0b3016202bc0ac815b01e2259c5fe83589ab330d4730899712e61a8403686e70dee258c1cc8d59179d384e1e78e12980339844cb8973016602bc37386f70dd23002730c7b512f5392e29485230d0535de31c8d769ab335641184dcd8d1a1b3a6e4c25b0466080a6dbc60917b5356605980af052207f41474c9b85220a3c0fe823098831154258496781a60cf407489669873160431e8b96985f00740be4c2b8faa30a60da85a4984f0fc460f4c1381ee191c2d24c0b8a9e35625dcc7710fa52ebe28785fa95631c0c5584b9b83a619f24c9c36b05020d924c5c17b078522563a286b090e31d3c3e34545918e029440589130a8a08e43fb45a187aa21c41a1454592260294463880b10fe1fdc4278329053207ea242cdc90add0d3e444856e81d705ec30040b5959e097a035cb9b00d501be1948db680d702d40788993016202bc0498091012a262c6178c130faa12143d7806b069e03e44af897302b2054c1ca839901a6302c6cb406b816a12142d085830b0a1ebc3d58993131e01ac373898b185e304c037897712f61f543e882f1036a024c048809512d603ac6cb88950a8a131422c87090b36258c0698b10912b244c05288c71572305c371882b041635fc359837f08b2018c069859a890b264c4c7898b185e304c0378977016a1f543e882f10ec606d448980a50126024446380951d16168c55c8c170906121444a896b01d61b946cb82551c22258c3fb837d042202e4195833e912b244c46380fd06a63732075c993185e304c05a87d507e203c4597897280d701bc4c9898f016a03c444a859d016202bc049809100d602545cd898b185e304c4bd87d10ec61b6c24184af0b46007c22887af0b361ef406980eb1b2e2ee40ac4895816202bc5d740b5816a25ea313c15b02b2032c09140b5912a02d40598c270c0a189c30c8987133618d43e8876318821f1a613c8951326263c60985a90906326c3e8489597361b9c4c9898f185e304c3e887630b52169424187ab0f5e25ec44a89630126024404a87bd0dca365c11a8255185625aa44ac993131630bc0498091012a22542cd87bd01a6365c588c37d185122564c584590d66084461c406f9326263c3838993162230bc609898b131e167405a80b3015e01bc27984f50906114422c847f112a168c2d487ab0f5e03c43e887d50ec60fc4613895f18aa25ac1b5825512c61bdc3578c418e861ea2613c0b1015e024c048809502a6056406980e91b2e2ee619f82111772258a609c0b5016218ac31a868b130d225605980b1015e024c048809506da2e844af815902b6032c09180e9112a096c6cb828f06fa258a588c993131e) (ReplayFast.packedGroup 6 0xfc43ea862b164a27a459f8b2713cd03be3478bbd0e8a2f6c3b686b11782064416287fd15ae226455c863b0c861852033ced513ee0fc42e289e7167e27a46a789eb0e02279430c8ee7038a365c4bd82fd00ce1cec4f88b7f16ce27ba033ced513ee0fc42e289e7167e27a46a789eb13ca186477381c51b2e0b7c4fa8b49124225943ea86471572223c428862b0bf605743dc89ed01de1d0c3e487c70322185403385251dd21c6c74989df13c210244ee832d076a0a5c6ef86930d693ba629888130a2615f422a879f09d53b9e2ff8ed513ee3b5e1f88b3281df17144f387011a9e27ac2e680ee8e033b5461389f681df3b544fb83f10b8a279c59f89e90f6e27d43df87d50c5603bc3a18eeb0d721f1c4f786dd0c0a3b5c4bd40ef8f6e3b544fb83f10faa18ac3df85c513ce353c4f585d3167e27a407789f116fe27bc38086dd12f61a2476b40ef80d6353c4f58ed513ee0fc459f89e90e761ce417e850f0a0e365c0e481c50bfe1874077807d01a20a8445c4ee382e60f0a6a7ced513ee0fc45a24c1f85461cea2e2cee30b8217143db8ed513ee0fc4182830105fa353c4f78b7f13e21cec77587be8b8b3b8c2e085c51daa27dc1f88d97039a07242de84a509a6136c4f78c1f1daa27dc1f88b7f13e21edc7748eeb0d861cec47184050fd93b8e7738d97039a3b8a773c7b713e63b544fb83f112ca235449082df060a0c0417e8d4f13de2dfc77389f113d61cec3a18eeb13da1ba457e89f50f921f1c5a487d503220b14308863b15b13b9e17e83051daa27dc1f887b713e62dfc4f8873b1dd627b477486e91dcd3bae76a89f707e22dfc3ab89f09dd31edc3df4ee780d61d0c76a89f707e22dfc4f887b913da27d434686af0f8e11643ea86050b3618ac2be890703361a2a772c6e913dd3b8e0e485b69dc31fac4f54edf8eca27c266fc71719bd3b763f589e09db70de44ee4ed9839a3b5e0e285fe9dab1f8c4f04e778bde17a40d98e769da7038c068478f98f21f1c3c789e89da308d46e64115822a025a767c1c901a10a16035828500a93b362a88d989d97041c04b4ec99b0a277a761c1cb039a0d92759c2cb06453a9e1288b849d47093c1464d8184ba1b723dbc7b71b013a4e035817b02e605e428685070a1e365c03e88b9054e1ccc39d8305199e0b5c1de4e7d90fe213c14a45ab8c8e1f540da85aa8e6701ac287850702e605ec03e8733013139be3ea87d10bd20bc42a48b909cdb09641014c678d1e319a731c9df065a2772730c52f0a25397e50f8211138524ce49989c09caf180c2fd819902f939462758455096938d603b86289c37033c0be4e0780d6005c6024c6598ca295a702c3eb0c0617ec0cc85370c5137b612883629bc707ac0f6819b00a6055a6d3c06b0552243a6bcc2a31adf067c1f74d59894216d26a5c06b0032006c00b890a9a7712d4693c4f109e614cc23f4d2185ee0a3a68bc1c910f53456029829099bf014c1474cdb860625da669c1190b6d25de0358976995701ac3328cdf0032005c65d804500860daa59ec32d167930d61998c34820b0ccc0824c718e3631c25fcc37117f130663a48c18992301ac0ca807c98831f346f14c3d87aa336a61ac2691bd9179601585e498471bc45f44abb807e2aea082c7cd0209304601e8d14981b02a46084c0191fa3482493c6ed124d2ff62b18caa97f71bec6694bcd8d2a2f325f2c6ed1b4d2f3e3c18d3a978f00fc7024bb18f121b925d5c38b1cad2e862218e1a973f0bec6a54b9d8ab23102471c1ff11c52dde0678e0696a313c42a984f495bb01ac00c8017003622c24cdc06b0032005c00d891e932f2ddc4c74015819e00524c7c06b002e006c00c8942930f275c12a8a9a92ff0384068497b80d62d424bbc01915b901ae0358b9e92e70fcc672496f8992341a4b5ceb51985258e31886090cf5257e06a833e9227204c2fd48cf882e0d8a463c11107120d9a454c01f02f91fc631c8b6c8c2f0b14160826c8a8b03c401a439783fe08b2170c37306b60cf405c80d881af209406c40c985561cea059c24d06c502c600e80ec815f0e5c2e880e918d902962498632812b008423f4093864a0d6a035c06b1761024634981f10d6101b63bf8b6680d71a8405980af0126024404a8e61132e30d46cb806b0dce1bdc37486f5180235644b1898f12ee25ac4af8ba1064a01b419d83c712f602941ac835b07e20fcc11a896f0516230c1de40a581e203e4589897e80db01ac6ac895f180225ac73089970dea25dc374898f0dee258c37380b3015e08145e7828b046a2eac07c897f16ae1ddc3f8406b812a024c0488c351b2e39844cb80a5118e01ac4af837f00da258c10880b10f561ebc72186b306760cfc1648527088a035c17040b18162263c04a8093012230d46cb806d12c608447308997173a261c48980a5118e266c6638e151d02384440580c90f5a0cac72187f71d8a30f44bb40c9918e02947308997012a024c0488c351b2e2e744c3806b12be0dfc4cd8e15198e01b44b18e81101638441088913067e1ec406a8e628163266c05880950126024461a8d9700da258c57c82111b1e149c346806b12be2e744c38913014a231c6638e151c221ec443f806906562b5444684411d8a1b343b78d250ade074c31d8680816302540498091186a365c036896315f2084473089971b1e149c035895f06fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4e0be86009daf1f547c347158d761c543da8ed69f23311c7854f8f952229a45478a471f0312345e64f0b8d6631c44f8821113a93b5e38a8f0b0ab637e437384591f023b5c7c34f0b8e2a31ec1db8f8102e60eec01083f108b21b9c2fd84ff0a1a11ec03e87070e2e3c2c1028221188e3e147bf4f8d8e8a390a7c5cc7114713e265508b7f15353e1e6398aaa9f0b311c3e986b31f0535ee6bd8aa09f072a443b28a8e9f0331ec05080210dce105c5658acd09fe11ec3838717188e099420b83bb07e211643de8ed5040608147c086b3152627445038ceb1c151c560108f830e1b1c54386847c9f071aec01084590dce0fac23e87070e2e3e0a7bfcf7f15553e0e6fc8c4701420fc430085fb077618ac326865f1f06080c10287d50d662a5a7c1c26508021fb27c0c9d317de2a3a7bfcaa913b62a5c63f8e4313ed2e5654a8a9d13b22e544fa4f7d955629c431a8a8a9ee33dc45344f7b950a18d45354f79949612345364f77891a28aa623cc4715221a545474f7594de18d45444f738d1e390a7b8c63515053dbe34786b29c170c9456f44798a6611e2698ce0b0f620fe46984f6d80fa141c4a74f6b8392070c1e24f698386033c0914f678dd237327b2c1d30cfa06dc09c4f63847a1da43674f3180323cc27b0c3210e120a3a7afcc7b102618027aec46509de3d6e29584569d4708747514f598db61b94381825e9eaf08941a4416382be058a789c4a51e253d56180825e9ea719943318976859f071c1e28c57059e0aba7a8c7e314250fb612e836b07da16cc6654f4f905e05927a6c111071a0da27a5c5c11ab13d26128836a9e8f0c541434f4584aa1e3a7a1c10d06d13c3e28787388e6712ac02343ed87da0dac3998f0f1e76010a1f6c41f07d93d0666d86e09e7f1b943c0878300313cf608c840b06d53ca6256840b08123ca279dc4ab0dc93ce61c58b349e6f10041df4f3584aa0e2c3848f339a2e317a798c017003623ca797c563039a0c1400c4f2d822e16f2795c40b12f60e142048e0706cd3ca600c8f1c9e4f1e343c58e069e4b1e043c18e069e47210c4054f218a1e353a664ccc907793c7e1c38c609e3b12ac2568017008d3c6e00d80170032008a78cc25d180616f227ec4fd0aca14cc22b4e9b8f0e1e1460244cf89963a6c2674f178702012c09b426f8702012c1374f158dba09744cb4f138e161b7a788c553095d3c3e3c987951c0d3a1e3b68e869e1b0e345af4f0b80fa3c263d3879f05b90f961f383e500f93c1e2ff85fb02e63c16283807c889b1b7422686e0854f0a9c00c4f0387be0f7403e4f0188020d8a77fc7d316922e4277ec77b0efa005a77dcefb13a21bc45474efb8dd21bdc4e9406b952a1bdc4ec401180d60042602c06b1809300e0358c0295a301ac5684aad80d62ab24a7c06b129d00660358018802f01ac00b401b80d6006a3aec06b0eb9243e035890e920f01ac4834b8180d62e0202ac06b00a9015e035805690f701ac43d407d80d601f277cc2c91cd13bde03583bd077e0a8c0b9807c9deb1ba41098afd05920cea779c7070f02128c36f4ef180d625dc00b801b0032011c36f4eef8efe01b436d84a312f53bb634686e90d5d2f8e1c88be29dd701ac310861f00f93ba61b1814706d5225634788949dcf0b5c1184e93872234326b8c06b003635c2624c06b0cbe19846244e6d940a08fc5424dbd80d636f270dc2db05b20d226c4c06b0036362268bc06b06ce1b8468b86dc9c1b066430a4c57839a315a312c01f003a11fc03d82308c4701ac311862500f9363630f86009a9f1cfc39c82ff05592d9e0358019002e006c44f4b27847e1bcc3684b0d8ab2115428848ff8c3a17fa44cc0210a160aba447c16d0bfd1e3e3858b0c8e67045c1b547018f2a1f7230ac1c31c35019e0338ed513ee0fc44fa87d50c5618543a187c70c0a1c044f88b7f13de1ccc256855913ce17ec59f89e88e673b544fb83f113ea1f4c38089f116fe27bc30a87630faa019c29f896511aa248464b86db13c61b9c35c80ef13d91c064fa8ed513ee18543a187c70c0a0fc43ea862b00ce1e3c4f587010fbe27a2380c9f51daa27dc30a87430f8e18141f887d50c56019c04f8b3f13ce27943dc85bf0b6e16d46ac84a70aa623fc345859b085a04f40cd81e68c2b3b544fb83f10faa18ac3e9876300ce18544f887390a1a15644f48b3f0c62279c4f585b50b7e279230ac7b71daa27dc1f887d50c56019c5bf89ef0c2a27a459f863113ce27ac5c184ad0b6a1bfc2df87be8c2b3b544fb83f113ea1f4c5bf89ef0faa18ac3b180670a7e259446a89211b1a27b45ed86050bf6156464b86db13c61b9c07745c58dfe1b72033c9e500ce278c3db89f31daa27dc1f8896511aa24843dc89ed13ea1bd43e98b490faa1d8c31580ef13e217146cb82fd0e761d043a185310f921f1c30a89eb0e02178459f851113ce115470647019daa27dc3db89f307e22d243ea892111aa259437a87d301de27c417e87630e761d043a187c90f8e1854302819105be18ac4f485ff0a1e1ccc0ae89df079e362c5e0845f0f5a1a4434686930d6e0ed44f78205052e39b442988b9016e1fea30ac60503220b7c315896511aa2484318863b0c2227a455c85ff0e662b5c1e789de8b8b3b544fb83f10faa18ac0e481c50b8a27ac31a863113ce27a40f485b68b8b07140e48ed513ee) (ReplayFast.packedGroup 6 0x3fd42fd85ff1ffe204c296855107d6139438b809f01421a2c3de819307d201f40be801d045e0ad47844fff9ace11ec29b85fa9ffb399c3f64fc1842227d2733ce670e2e1f8c7e047db8cbe19843ed4ffb802e05f27fac61911493f067fa86e7147a3fec22c87bd1f813fee22c8fef947231c452c4e6781463fd46b3847b08fa1c6403c807b0a6e36345658e670bf605f432d801d002e0acc3c38317060e08d43f187bd1ff23fec7f78a389ff7289450f8a1514323fdc5104ff9952a293c54e8aa714e23fde2468b6e9feb116437387070e1211f43f187bd1f822a545518ff393b227d47f8c2111edd3f0651c8fc11fdf36fc7f0cbbd1469372651a8ad397b628e23efc5370b2a11fa051c6bb0145159617e82f705b90c1620c865f0035028e182859501451386503837313d90c16051853709021c1c1828fe108a61144270856507e2116437387df1c0a180c30e83bb076e01f45698f09040a37223efc3051fc2114c22884e10aca11640e687df1f2a2adc3bd801a8acb106420d801b0cbe1e142b24fed92fe01027f5c7110e2e11ea7f4cceb1fb61f4c3ea8b490f8e1f2c76f83d51c162dfc7f4863b1509382e54c89d51c16282a7f4cb7f0e961db46004fe1814616547f04fe594e227d45078bf913753f8e32d85b49fc3028c7ddc6bb11490c1635d83049f3f28945d189f29db30ddc56f42b1803e143c1584bfd8c3a01f24a3c09f128d1c5650c80f9134d0c1618280a30e2a17cc7f281cd0b2a22940108bfd00351c5605185950e2936fe1e689e09b6733b451d4c27944e283c54e8dbf13b10c16051859506092fbe6c28a23143e289c7e38894928f028421247db9a96079600d8019002e0792182c0a3114a0fac1f884590dce0c147cf87da8fbf18ac7dd47db81461c561f588a5003e0ac61588602860b007c15887d90c050ac60cc81c502f9028e35d87df060a3b6405187db1fd23f7c38a82b107e2251c2338fe2928f359c30083bb0e7d1f7e3ec87db81461c541588baf15ca3c1c15187db0e76309c47947db85621c540518ae5175e101c48f430581461c5415883f107d62fbc07585fb060a1ce43ed856300363f8a182c305156e0262214c0171fc5028e35d80a288471f7c00b40a39fd20ac438a8ed90146108c4a38bfd002d108e21284230bf6143421449478c560ac438a89471db2028c1f88db308ce3f826d9cd670c0205f403b8d4e81473fa41588715128e3b641f88acd16ce006c00b8d4b0f7a019c05183cd1fd61f6c6d94feb8bfe05741d84fe99f2a1c527f3c3270679251e1f58bef1fca251c5fe85fa928f0fac4a34fe5860a1ce238ac6bb0e293f8e59988f29fc31f544794fc995ca3f242fd4fdf802e156c0754fdd96fe288419383cd0e3e39627edcaa3141e2a7461d89d89bf728846fd89c29fb318542fe4fd7944a27cc19383b09fab3f3c51f4fd3800223327e8cd8514512c6658c88dc9f9f28e47e6cb7f146d244e05084208e2b0ac41f886e712263d7c0bd8fc90bf61c542038fcb8c563f2a38ac91305623d7c0bd8fc90bf63b641f884590e2a1064565899a9f97116476b4fc99026114c04d4fc79cbe277a7e2c5bf1f7d3e263de8d849227244c3f58f889dbf3b7c4f74fc394220dcc4fb4faf952e29cc5288a9f1f2712345b14f8992263ebc7c983f108b21c543f383f108b21b9c7c38fc3188e3e243de80670bf63e9c38b8d669f87116437387091f853f0650f8fc113bd3f0e3de80671b0a288c50f8fc19cbe3dba7dfc5b70b6a3ef67038117094e011a7dbc4d51f6d3e163b28a3692273b647d784231f0a244a7ddc6e707e23b5a7dcca3d1f1628d2489c0a112253ede22884ae9f6b033c08e4fb395463ec63b28a9c9f5f1f647c98f5f056217ec409852d08a6028423d809b056a05c403e87bd0f4e1c5c3f1822f07d20b727d6c22f05b9079645f81e5114d3e965578a3a8e2b18ac38a49478c02006c00b894708fd10a64bd8e0708520d9a066c0cd1f493e4e1f585fb0fb23e1631583f108b21c563738ed689c31384299848085630ac476c80191f2a1c541588ed9003210644098f850bf51c561588ed900320bf44bd87150d7e080a38acf9506020bf410182050e2a3eb41f884591f251c56182871509aa332a38ac2b11026008438a847a9f5b3e5415888130fb217ea7d5c2a504053ea620c841b00313e7e3158ed69f0b100c31583f11f093e5618282fd0e751c5603c87149b93311c6e44f899f122aa27c9cc470dce37263598dc89f0b1f5451f4dc99f0a2a5a38ac71517df07340e285fc8e2b00747c942b188b21c547ca8bef1f3e139426a84e108ea0ac428687391e5e17ea158c09f01421094211801d07e21b9c63d817d1f4a01dc0c982b10f7a1ed40338dc9188e3eac32c864d1f513eae623801d0b6a1a2c7d4cf871f123e9c126838b18da04741b34fa7820a289c4e18a1f1f1a288a6e4c70b1b913e960ca817c9f3f1aec7cf4fa39b0a289a7cfc09f0e2a008400e847b00f205f463d4bc994e62a7c5e48a5097df3e5438a84590cbe2b342fd8c7b09fe05747cf84750f7a3b543838c4707e21b9c38b8fa3152a2fbc4ec4fa39f22287c5b8c32716e13e863a2889a9f3f008435d847a9f2b1aec7ca4f9d8d2a1b3a7cdca5d0d2a296a736ce6d139d3e6652e8bc514b53e5e27284d50b693e5638a809f07d60074010847f00f2)) (q (ReplayFast.packedGroup 6 0x3f243f0905302e605e422c87db0f0e0a941de83c70fc607ac1f7807b062611fc183823504ae3da45ca8c670b32054c6388db3213727b45038a69136640ee07c80929f93028c80f4fb7885e1a1c7e4862b1a6603ac45888bf1f6e1a1c35d8fc91a6603ac04c84590dce1f6a7ffc62b1fe741b45314ff18bf617fc296817300f93ede64988f2980b010c022836d06e60da448d442f885e1aec3838709180911f65f688f2885f1aec34387071ffe359c1d486e71f761c2423e80eb01463edc81d847b00f608cc84b864d0f0218ac22c8f870fda10bc76b4f6f9ede313c3a28fc0976f1db447c894513da2a0c6668a94885f193432c855f0a7e18ac6b383a901d6016422c909917aa08d456785910b32048c1e38c67176e055c217815298cf2a8454889f113aa282c10888d6976f2edc50389dd1fe227025dbc3fb07f22edc6338ff315292ede53789f313ae26e4192836f176d319e63387c900521d143a68de7128a291c5418807043140ee22c88a29f6f1c1c6b380eb08b21b9c565877f0cb63edc81d87daa133157c2b186e4a12f3eac12c8018a12b0a7c10148a39172229c4518ff1117d09ee13d8306a1271acc46b8a069f833f044ec509188c628aa847c2ab07893eee3de8fbaa11b1f2483fca3520971d1451c4c6798ce27645388a4f141e412c4dd4c67a00241fc63389b3148e27448258a68a0ff292c53689b713aa412e07c8f169f773eec8254f8195562a745388aa31f02293a825c6bb08fa1c1c35d868720fe1b9c825845901d6248c6fc8f870bf618ac836508b8032095c7d5504b8d76028c343907f01d6248c6fc8acb2096006415283bd14b20f1c52e9089977a2982843c2351f3142164b38ad89f573eac00c508382f2266a840c7791ed941fe35d83eaa0fb313c51c466b814219aa83dc25d06c53f667ec85b68e1b3e4451a46878d0e1ed438686878d761a1a83ccd5b198541de5228a67150a118c54350758fc628ea839cdbf0f9541c60868e06a0df192c2fd501998221b4244ec0f90e4921a651189d52032282a324c7650d2a2f345e287d1007e0bb42a581b9101a2274434864907fa19dc4e38c3513c505061b1814106d541b63e88a5d0eca296a835c9771c0e0da282bcfd320ad41a65118bc51441419e0678042a0cb2a7c4ed8a11047e418e5528a9f0d2a2f227bacf751551418632885ff20bf1e647314eb78a1a3ada80cc32d06ee406282ec2a70405416e02180450061416650e86351431415e6dd8d8aa0ab143432685faa0a717fc300865f102541460d88166a09f0ecc1d882e9052d41360b6807ca09719840518eb0a093005c0b8902e9b7f36fc5094b17962e235213fc27f0879411e1cd8150964f123459350458aba266a818c73b2062410e03b817101320ab2820cd01130940fe7918214a07b263c81dcccb1285032e0658042a0731ce417f873ea06f0bec372503586e60dfc4d25033943e2b1c50350319ff640be811807ca05b28846268a08a0571e446715029940e27b41b9833ca04f086c10150258542080a811c79120430a7439d4fb582ee025a6c6cd8d04a20d8c1b583911f69407e3ee88a50bf5407632585b4a01f39644f548a58aba204a3efcd85201d1a1e3cc86870fbe229422c87390a0e0fac6b38feb0f7a1c1c6f4900ea0370f341d9501987e62b7a7fac2a70e751a1e3ef86871fea1fb280bc2a10e7d1a1e45286871fd61c5c03c807b0a5a3ffc3008c7d1a9f00746a746878fbe229434387991dd30ea42838e63203217fa731c16d02ee3ba403e4687a02e1ce439d850d0a0e0fac15387bd0b320fa451e8e6301320a7403e87ed02e217fc34381a4a03319443f650178efa1dec4cd4ffd9cc6352a7d7c5fb038e1802602cd670e321ddc39c47df8fbe3012731c0171b122d9c6b88d97114e36fc69a4c058fc630144528faf1cc61c5c3bc8459147a1ce41f587bd147633ac7fe900f943e270c7e38d8f14413ff651a89c5126e2782774cd3d012d301605188a51f5e398c3f08717159a1de43f18eb10cc22fc439d83eb0bf21ef42cc83e91dd23db469e829d0066005c602836a9dd301dc0d28b9f1dd207b2731c8a50ef2359c39c4c4b9896398a7d7c7071ace2fc2733c36506c6010c12b8e06838f071c06648a59cce1b9c7fe88a51f5e1c1c8075015927e1b42809ca93154231c4553500f88b2403431587eb201d3ec66388fb10fa140363f58a3e9f5f399c7fe88a51fea028c22c847b00f201ec7d7862b0dce40267c390039dae400c8054faf8c96193440986510c561b9c80487190c0231f47fd801d062e094415983070ec61f447d750098c0218547fd900784ba0daa6c6c017180a25dc1b548a59ffa399c05186e71b1a139426a87070e2e229422c862b2021229680388a508fe0fac300807918fa18540e3801d0b7219bc05082610fda0da4802c38517dd363631584590dce359c23d847d1f0e01e428b8d8d0c2a071c8048709201a19647fd8f49200940468028f86a01f1f4451c8a350eca31c454e5005a00a400c3ea500d988e379c3ea87d11f061acc357802b058e3ecc638894d144629b454c8a871aae30fc683500b944e0fcc5075003a0020fcc8014ffd9cce3ff47ff87170fd63814804c6e7200f1ef45f75005944e2a745518a0f0eca2b1a801d003143d40068008a06a007319c5115001941633546274ffd9ffa) (q (ReplayFast.packedGroup 6 0x41da344c11b0fd919261df83c305fa0aba08dc7eb0235051e3248b7e82371a24387871102361eec7ea83f11f321b9c8329063046a051a7ccc6e71f32051c11a8f9b146d3f365a08c00828f0d8c1b583a3029a051c3434f999f9e2d9451b87cf1fe6424451c411b8f761a242ff81790e1e41bc5ce8ae50e221b9c2de85b50b8e0e8c08d86bd1f3208d41b183bb08263f261018e070a12010a7cccf9914c53e6e5e28a5c9f0b0b5c1f746898fd628f437387110e1e181434487bb145e28e47e4834b14c61f1c3a587cb1f9a3e143e8864711d227244bc8f9b14b627947b18c3c9f9328e48328f85212228da344c70f0c36187403e86050d122e7451c8fc907e2400a7e4cfc90c0605ec14f829b008e129c6f346898d1216d2801cfcd147d381654d8bcd1541379e00d81790c05028e6f386bb014638143f58de714592ede5db82609fff320c51f4ff980b2411a7f9c9cb14d629b4500823f1f393fbe3f58a2c9fc7272411f89fe9f970b541834fc9974a0ef27ddc047008616ea7dccb9d0b693ede78182a3191608bc7d0c31f1e060b727b7cf0307812ede17d8bb691df06ac66140a3814614dc6f388ef0c5611643738f6f0fc61aec24087071fde29827b7ca631ede1204383906c9edf1bfc7f94de78b2a028a6d9c7e318fb372451e48ef814617cc5f845f58bea388c77544538cb2197400d442f885e313c4f8442f989e226c4ea40a38f8610bc22980a30bf51f7e190838b08791a1e3d2868a85c30e8c1b240a3814610bc22984e50fc61aec22c86e7147a28d4825907c81471164051842f05c2114c1d484e50c02007c4778c7d03261aec3ef84510dce1a1c51f87ed0c56193400d87830d92400a343c62b08b21b9c34347df8c561b9c3f588e71b661c1c38b87df070a40426d9c8e70dce36cc3848f87200a400a6d9c6e70e320c8421e838b20112fb65f686e488df0bec17f86e4861f279410889c885c310bc229860102e61394237865b0c9e0ea432f801b0d76114405185e10fc61e1c71882e10dca08d417d825d061e29641de83c7211228e2187c7070e12016422c86e708d60ef41e38dbd18ce0e6c2cc859102b636cc7b7909a85c31aec22c86e705c2298452c8c7114b90b8635d8c470fc61e1c21f84590dce119c235871900fa0c3c15b829b1f920c1c1e38dbd046a09448098fe321263e940158ff92002379c192833d012602e419287c90f961ec4294818f1016208c40880f905c12ede17a82dc8d7f0a6c1de446f885e114c27283a90c0211bc37f8bb7078e3e841ed86be9f431bfc82983c71e061afa5dbc46f0e121c1c37f87a70f3205cc228802101461b9c5db83bd1f7601ec81b82ae976f1b148298021045e18ac22c807d056e0b7414d801b0a7e19643268fcb1f0e2edc4f98aa715422a4c7d089d6976f379c3e882f1176e3dbc4808aa314962a1c7d8c773115a08625dbc7d105e223e44e88a91152a291c5348a8313da2edc1be8d11187e08640d581b518a62b5c42386810b52216425f8de488df05cc23786bb1f6236f42358ffe9f631b9c22c8fb920a63c0a774c251060d11be22c86e708de3edc7c3846f0c5611643738ee908d629747d88a589dd318ac7748fbb8f7a12027dbc46f0f4e1e640518fb70e2e3eec00d8fc900fa414e23587be9fd73e0c3e84fe393da27d463889f09f930a6c13d82dc9f77311c31584590dce19643268f871f961fb47c090791fc63e3c3e886b304163b7a7dbc46f188e18ac38c8f7f1dd3119c83647db8422275a237c46f1ffd1afe8468a3c8d0f2d943ed44e587523adc81c801a89ab324c4ea442f8f8610ba23ec7e7133510be34384d508fa10bc7f5852d0c020ee43cc873c885f11f4051868709aa139477486bb085e3eec35f4ee99bf217e484746bf88b23edc2968fc91f6e17e41e282a305521cdc03e83df0d7e3ba47ef447d89ca18ac26a86870146322c23e8feb00f201ec29680eb0752026404d90811eda2fb4798447d885e1aec27284d50d0e3eec051845908fa3f2671d86be88fb18ac23e852d1ded11f6075847d0e713ede30083b90e7d38ee330817b1d1a3f7a272c5fb0a5a3fac2728fbb09aa1a1c78382a30bfe05e42fd850d085e028c22c83bd15ca0b5c35f8aad199e006235fc8b91c76229a273c7790fb9139634384d51e0e0a8c05183bd09aa1a1c2fd850d0bfe05e478382a30e76336c35f8ae507ba425448f44d58d0e139469983a90c5610bc26a8fb703de1aec05184590dce139c38b9053077a0a9400c86590c9a3e1c76b8f811f9241e66238de71f1e1f4435786b318e20bc43a887c5005625345368a4b20f22a1a829c4e71fd601ec35d871709aa3eec34384e51a6618040b983a90c5610bc7db81ef0146116437383c707720fbc1908fe30cb200641258799060d3f8e3ed87eb1f023f263e48de71f1e1d143a8894d153224045368a4b150e31646958b970432031456a47db952e2a946388aaa89cf135435d8fbb0d0e1394699860102e618ac2178fb7188e028c37387191efe139c1de829f00fa11c483644e788b23ee4699860102e60f7403e84710f7d139621786871f6e1aec05184590dce3fc414f83bd07ba3ee2141c24d06c60a0c10144d59f6e1aec34380a320a605e426a87171ace2b2c00c8787054a092c18b830689ab1a1c7db86bb085e3eec05186e70e32139427384d51fc6) (ReplayFast.packedGroup 6 0x2bd429282c503222e844378875171e01a40418e70a023120c3158bee9fb71d944c4894513a227b43e88bcd1ec63f3e5bf854b037230d4462430f861e2972692c76f1a493e364e989ef1f1a2a3a187ca59061e2252641cc8313a627bc5478e8384222252641cc470eca1f443158b3913a22fa4503414b829628f25f7c5c10b692ce65ed901115e91ffe592857d0b9a1864343879f0376064c05181e709da053c2cd414b8dce046c51c8a37178a08d43b287d10bc21ffc7e783f1188e052c1b1836b074604445f78f71177a1d1459c414b82361b9c51c8a370bc21ffc7e783f10e3215f46418bc5179a08d4241836306d60e8c0a58e8299071e7c05147ff9f9e311c51a8b65190628e451b8fdb1e16259c44a87cf0e8a2f145e68bdb177a110429282c503e22bd4395854b0ffe0a527cdc0f1027138de24e80469c5f1fac5434ddd9e560d926e9ca210eca288a696c38b147d342e0848042991f1a5c3664c439cb22782613c1990c052b7e4f1837313f91a7e4f2837313fd046e08d8f9a8ae3012c4de411b8f76046a265c097123e02641c2906a828f05c42ff411b82361c440a3869e88c72dcc44684ca828f046c0a387571d721c3c38886e708c506b60db81ac88c717842b88e751b0a19c456f8c27131a23f454e89d308c627ba613c34b0bc2309c48e896113b2271c4df89cb079a2e8c1938d5718861d8c39d829318820ecc3e78dad030a316441881ae988712343e986770da60fd41fb86991c6d309e3dc8c2698830f3419383ae984f30d44f24adf9a5a1d8c39d82930f722b7c54e89ef079a310a56fc9c919d6312c6208adf075e27741e68c2698830fcc6474b4b8d3238ba2b8cc410bc215c46e9898d13a627bc510837d1b0a19c45a58ba31cb2342c29490569ba715c42ce85e11cea3614338864b169637746e987630e72143c5ce8f2d0b7a04647fa80429ba71f4c61a8dd313c53f761be83811345374e1fa83f7186a259449089a30096374c3e84e758f72285a6e9c8a10a86122c26645719ba615c45104dd399d636143258d2d0ec61ce45ce85b50b7a171c0788b770e4a17fc6e989dc9a5b2b1c4e08c8f986a27722b8cc4b19d61674494896d138627e411f8adf1d120d6c1fc80f1191e1d8c3b78739101a143c5ce882d0f7216e459485bd1fea192c44f85df016e049408141ad835a04e2265c4cb099a147c2b841478f76051a434c9c306ee27e20a3c6e702361c4438785e1028e26744868aa914523f4455589db13ee19c4231c37d174639646968e74828f17842318999153a2a8c7d18fdb0ce20d2c0a3446388c61a7e4eb89f3186a2892231c5e110d20d2c231896513be27c484a89ee88c721a41a585e108c63614338909b186a25840a389d488c723744b68a151442270c51190690eca3f745e687d108c6120c2a584870c5606e450c8c11065616f434f80f1022202fc78b89a690d337ec43489f113de277461d89be90d321a484dcc3513a521a64348765158e30d44e04c419882289a84acd850ce2051a849cf031e6d1ae678186010e6a0f0a08dc6b9023542461ee908d85a20ef2844ceeb0bfd421e0b983eea0fb17e483cc45701313f7e7ef8ae49fab1e1c18c830695973f545655077802e247a832c3c5060e05e400c50639c1627c2829c49d08ad411e2ff85fb02e6140c03e501387ba28ea808c60509ee17ea732c17b15ca388c1df86031dd62ff40d18cc98a5e18a259cc3c7199100460bc8e2300212b061ee8acf2129004600883be88532b0404d411b9f36399408d862b20220a8c214865118ae1f443b18f6d07be1fb2214ceb91fd2404415582a300362ce43b184290e723db41f885f9077e0f7c4cd50118e7640263b18b38a00b068c1e14d71802e35c2732c11b1fd23ae473287b9200605e42ff86030a0e298430281790f960f1c77b83c307e2101415187d5145e2ff431a8a32a007006400d801712453fce39d82a31e0e2ff630d8bfc9ccb1c3c3dc8e651d723fa403a81790c062e742da85bd021e177a7f4cf951f91399675c8e6507e23e543e980750ec6072439c8b9d0b7939967e4807502f2399447f8e231ed93f263be8da680eb006c70380749d73143475c411b82363e6e3dc8a6291df181477587cb0cfa0adc4774dc787a6371a08dc11b0c561ee48364f9987a61f2a4b5c7d50fa20bc43028eeb0f9619f415b896a9c0b2a6c6498aa090af1dc440346bd900e215c186411b8f72046a0a6c7eb146d046e38786e7023605345318a5b14ba1d947cc8a52829b1eec0a68a628d13081c194823903f50536344811b0e1e1c44373814d1536275c5508c3b141a10045508a9b1c0a2f1424182350b6a3d342ef414d8d12046c387871101461b9c7cd85fb173a05342da85bd0222177a0a6c6e702361c3c38880a30d123e6c2ff85fb173a2b942da85bd0bbe052435e814d1f92239c78183b90a06010c84382029f9305e420183bb04ca3f227eac50901353eae284801a9f373e6c2008d6b0bbe16d42418a5d179a296a71ac07b1c693e6e3028fdb0f8e1f2c1648fe907e20f1c1df81990c5201ec28b83f10c0a1f2c1e383bd04560efc0bc85f702f61f1c1648f9b159e3eac29f8fd513de282454283d5197e0fe46004fd594ba3f8c5e24f9b8f8e1f2c16482af05be026422b84831f3627bc5048a8507aa32fc69f8c009f372f3452e4f999796)))) (q (q (ReplayFast.packedGroup 6 0x181457285ff0bf622c4652c1790a1a32926a1c07b0f9628dc1e38fa11316086c45849178c563eb415189171a7a350c81349178c563eb43ff82a3056e3c3c48b898b07ba1fb248bc917117200dc4368893121618e431d8e531bd3331c84248a18c563c3c30c8b2520aa2b940bc8ca51d551cfe373814b0c5622846f4873f1e0d3b3e1f883c48e7f18ac787873f05560aa476786290a0e180c0bd89229d9f06840b986030a1a248c7328ecf002d1cfe7cb873f0c513e5e0b990049e1f143c75c8fe91bcd3b4603c8f6c9c8305cc301473f8a0e1cfa6f4ce35175e2b9452d82a306aa247c69e90270ec63b426a1c763046a3d9a652cfe900312f5e2bd909a8fff0f8418e87fe914318ac3cc8ff28fff0a8c343c22505b9052e3cf814a83cf06ac33f414b8296079c702811b15262a9c3158a9b15421d9459c41e782961ffc45081e71bd228920f3c8a102361c640a587ff0d0e079c7cb45c982f2388c8444331955a3c3c48a41e797de028c31581e71b0a3dd4512833114763c0c2e48c8b194a245459dc17b1cca2cec1e2865d0552005a450c14b14751ffe3de86868d7301a456b888d0d71124e3b784930d991ae655c856f17ad1a1e0a58a5e8b93100c2028d7086631dec2bb84a10b91052e08d87190296350c5f783310d0e1d0c3ad8907152a3bac3de89ed1cb228d435c8a1e8d0f046c1988d4302961c644508e411b0a287c3438f9714691a1e08d83311c82052c6a188a11b0a287c38c8bef0c561ffc34387630fa60fc47db8fad9dd63c1a720c7bd1a853296287905286631e7c19846b982e61ae2198c33102361c640a58d43114232943de8d8514423e5c3f64ca58dce046c38c814b1a862fbc19888a1194a39043de8d8513863e5e3ea83f11f593906373811b0e32052c6a1833111421ef46c28bef194a12dc83487d507e23e5c7d68fa321421a348358b1f1c813eb65f78f8c9f2f28747c6cf031ded39065f28e5316da30fc5f54ca5994a27126b4ccc715b1329634684b7194a1f443b78771163e41a48358a3313c228f46638e811c2a2faa692c18f068532963468b1f20d62db43ea83f1147a42947298be5146625c44b78a129923181477587cb05463292450c0a302361c642be85cd0c32079c82a859b0c9619448048e411fea1ce4276850f0bf2015409f8fec8663046c38c814b1a862fbc31581e706623dec2e088a10eb63bac8448c911f2e166a450c11b0e32052c6a18bef066218ac0f387ff11423e2451048a191422fbe3ac85070af211c430f853c86631e7c08d87190296350c31581e70dce0cc44e789c50c7618e44b0891d12ce023c60b886b16122fbc7c489c297df1a3425b83a50d0e1d8c6e687d30d9a0ff41a8cf8d06a21ec2450c7990d0d0cc6346811b0e32052c6a1862b03ce12dc37385e1163e41ac85087ff1f5a34943e78d690d9a2fa424190af17ca394c19889850c6a2fbc4be43318a9606e40478c1710d62c241fe8f8d12de1ec4450833115753496346906b163e1f4c3de8d851f4641a44ef8a1d17ca331c31d8d249f5b3c0c343876321661f4a343cf030c561ef43438f07063e0a8c69e8fac8d0f3c0c34350b387e23bda857c62b17de3df23ffc14b1a86046c38c862b03ce1fb2343ceeb054642bc39e41e78b9a1864592868720aa2ebc3cf87990fd6064c0dd80a30ffe079c7fa859b01c2011a6a1cd4314b542c600b8d88a15f17dc1e14d43823629644e48d431fde41047f78d4302361c6425b86e7126a29844748a571ca630fc5f290a116da2faa856c681110e15ba852cdbd1ded350e8528a5a85c7350c3e982e305da09b2855c7590146426a852d0a51391391e4438e46a1531fac4e250a59fde404408d90a50e31429e2b78682a14b29844bc8be51ca61b9c850868d20d62c7c25b8a570c7218ec55c880715ae221c309856f21471f2c0c48682a14308f43b88dcca13f14a4357509d8fd625c284dc7590a0e425630d853c9ca71d3c7298eeca0d700fc01e86d0a0d3259482bc37d1a89404608d8a589fb7141c29e48718c2221c25f5c06915ae223455c856f1d6a1a021d6c6e708b22fac0514397859a0e5a0a5c3ad02961ef452e43ad8296046c37383ad13a62a3c7ed8a9d11fa25244c68333112a31c45ed8bbd041e14940c883d78ffa21843e887d50ed6341c1eb4fdb951e1b9c2f08a9d11fa25244c6889518e22f6c5de82c50a4a0644034887f110a320c57a8e870c7605345424c838a8e39c21d6c11b0e321b9c3b28c83075a1f444b088d113b23f3e44a8c7117b62ef45e6896716fe0b1429281911c1d0eb63b28c930c560eb459c8998875b311c25b83ac9a7334e4224849509f2220443c43ad963e2f145e68b7f0eca06e42a5823f047a00f40478c1710d62c241fe8f8d075a1ec27c6c54b0b3e112c24a4aef870a0d8a1d6c331075a30442248aee9907046c0a587bd14b10c3e0dd819303cd052e08d86e7029625544cc8a9d152a2a8c4ec8fb313ea1f447b3823d047e3f3c5e6414b8296046c6238719096e1b9c1878c83132224045488a9913e2275472187510e9e3c2c7c68a6d1fb61fac5438cc700d230940394fdb8c6a38ba7c6ce430e9e1d44480894d132212dc7c6876f0fd62a1c6638d2500d23ad431d8e4d911a39327c6c7d120221b32641cc471f1a320c1a58c47096e17843b28fdb1e16225458f8bdb177a) (q (ReplayFast.packedGroup 6 0x2a7434683ad11621f443ea876307e22ab4485817b1cca2cec71183bf0cd63bac7ef873f03963b4c1f748b18a1e2fd40b986210c0116be141890f10ae051c077811b02961c5c37387d507e2324447285af0e7e28dc3e887630faa0fc46489041155a0bc43468b1f20d62db44588e151466086440381b518b228ba458c3f11172279c0bd80eb18b2388c28380f11da601f22d7c7d10ec61f541f88c91155a2cec2d788b10a1e2ebc74784528b5f1f541f88b3b0fa21d8c6489041155a0bc4373868d163e41ac5b688b91c2a23bc2d7873f9f1a1d64283873e91df2cec556857b00f22fd44a545af87e228cc10c880707f627ec48f89930b5e2eba45cd06b208227ac45c88ef0a1e38ac5fa490f8f7a051a141c857028e03bc08d814b0f7a0a0c6f048ed8c32192c2df8fb920dd0a0e38b861911ca0a0c3e887d50ec60fc42bd85bf0b9e1fac51b87d10faa1d8c3738e53163e24e44768e15121d24e605680a712fa1234266490f87e20a0c33885e11dee0f1c3e487cb0e86362c0c08c1f00f923fe2468c5491db0fc44f389a3091a31645b08c5501e208d44ee803113c123960518d671c56241a42bc14b0e2e293c524814701de1ef44f18857148a394c70a8cc711ca25d4522893116da1f443b88bea90af1c5c6f947ff88023e322bdc59b1dee243c7818d78828f051c52f41bb8fd62a220a3c0ef0236052c0a381bb14b2296c530871b16da24d44bc88e9142e2794211c327079a394c5d18e130faa36b46838851031e06141a0820b209d051e530811b14b2296c0a380ef0dce1a345b68fef1ca62c7c83587d52082295c50b82b99c2625ba141c57b2155051e0778147029506ee1aa8a2c828f0ae43e887d50ec60fc476890a481df046c0a587170dce051c5498aa7037603bc55041bb828e2a9c315814b0ffe215c4f981bb144a0a0c7759089175e17ec283807d02da05c448a858f0e863962141ca9b0c560adc3ad8423151228944ca8951120a3e7c3088282837718ac7d6875b063a3c3c0dd48578f7a1ffe0a38a5e8377404c0dd42b98eb61ffa141c6390c7613244b7887f10ae1f4a0ddc2a31316350c48a41478236052c38b82690dce17840a38c47037626244a28a8f1f06291c5488a95178a2f345bf82ed0a962f1c24381b9182e2144440884b176607dc12283f305ce1d3415d87c88377051c08d8c4702961c5c13486e70bc206ec4aa8999153a2a8c5278fb3178a2f345bf82ed0a962f1c24381b9182e2144440884b176607dc12283f305ce1d2415c86b0837706ec0a3828302951cfe3d2853c85071b9c38b80ef132225344808a991ca6259c3de89f11c2a0a0a077c62b0e8a2ce465787650ed626344a480ef14910a0e39f82830c7218ec6b4473f8fd628e20ddc11b14b2051c37381ba85072a1454388f5130a3f3a0ddca6114b629744bc88e91f9d068604d8512828f1e7c39f862b02360a0c69e814703763bac0d090888377046c0a38a58834317ec283807d02da05c42c788a6828f0a0c39f862b02961c5c3738023028e2982011cd3d1dd642242fd85070a1a01f40b681710b1e22c445d809920861a3403a873b00461d8c33b41478e7e0a0c69e862b0dce06840a381bb0c0a285c47689230b1e069c52b86390992184452d893512f223a44f28967100e223e70a887e83771f2c3e382c91d55051e69e80a30c562f5c5fe807d028e18ac447892283430a0c39f862b029606840dd88ed8bfe17ec0b88f04837734f431589230b1e17fc2fd8a2d038a06ec28383e516e9223e447858f9d72163c00c41a182961c5c39f828311fe34f431586e70c0a2cb43e587c705921d3c50b83d114ae18d431c863b1a9e141c5ce85f700fa06840688e351ef625f44768939210938d608585df0b6934f60108f20965b1cfc30287cb0dce052c14188ff0f8e285c1e8874f05920f1c52b86390c762cb410e8d3d03420d241c987ec9a7b01f42838bf0965b22c401b889310da421247fc0a30c562f5c5fe807d028e18ac5fe8baf01462f5c03e89230f323ae45d780a317ae3fd473188fe8b5b247c4cd858f8efa3fd2141c73f0e36046c15b828311f2262454a8a1f1bea2a0c26490110f7a27b45d18e590c221d4a141c077056e028c39f862b02961c5c3738e3508463bf454e8a4f15163df434686350c7218ec5fa87bd13ea0a0c48580b7165a045c2db85bd173a12c43bd85ad0b1e34f40684b2d944e0c9c4cc89551212283c8058ac706e60d5c67d8771175a1b2c55e8ab908b62cb456b4d3d8bee253a141c2a11a7a1d8c3e983f10506402a5fac50f08ae2fd44a74efd8c561cfc78385ff1dfa3e5e2ff8baf00ee01ec82f817c9e0f18ac39f8e3508460adc37386050f7a3aae3e587c70e9e3aac31c863b1bd22e8c1e889ef12ca235449090849bd323746f44eab943a2e8c4f54de993be24a44b68de91441108e03b807b0c322c945d79061084605f271ac73f0c563fbc0a58e35175e01dc7838eab0bfe3bf60bb84239dfa40842114f07854234f43b18a17158e27fc12690269d57025c6fcc17d0bfd350e10d82a105b9329677e90209143143c495473f8f3e18ac08d814b1e1e1cfc54a8d431f5a22843028ae50bfe17ec65288a69a87046c39f8a58922f141c6fc48a180f60a8c3e58a35078e3e844c5821b114d1cfe3158f0f02961b9c39f88a11f5a0a8c48b8a9d1a86) (ReplayFast.packedGroup 6 0x163c81848b18bee16b4416c6050e7d16b601187ef0ef220b432f8661116238ec27285ac9163307c775482d8ef23eb46b982a30e7a139c286882c89cb143c2724857803641da423c419105b106c4cd47ef8bee1efa39fd073147917de3de85f68cd7103c7ea45f780461f8c51645af8216010a2bdc9df06fe269a211c2fb0402099a1d6c92b1f590e1e3e4833512050cc628b8ef68507092c7a3411b86e62ed2018c2ab0405008e011862b023600c454b8a9f0d1a2aa44ac890d133a1b9c2f08aab05061c5c5288331151a0eb42118a63070e28a461f87bd13ee0f341938e15177a1ec410c882f109e15ec5398bc918b234ac2c281af15aa07dc80d457b93ee178432c865d1e620b7c2bd836d1f860dfc2048d0d137915ee19383cd16020cf41058ddf017e413c8288c40870f2a5c54f868d155629445468a630c562564486899d0f7a27dc1c38a7317922e5c62c8d2b0b0a08d40788e1504322b541208a11071610041b44387874a294454b8aab0d1a2a345e0862b121a26742f086590cba3cc416f84030af631fc5528f871c2a1ac422d82190416213c5c783868af722c43be8b3b155a23ca2b6c0bf01b10b9e3b38aea850700c41418a2908461fac6c287bd14c50a0e08d8719096e00c44ed8aab004618ac54b8a9f0d1a2aa4486899d0dce108c2b687bd13ee3dfc108837d1c862fbc3a1874f0ea23c0c05186b311620a0c5398c250b4232b2141c6590cba0a0a011c11b00622a5c3738aab05ce28a42b685af0e2e15ec4fb8e5917461d0c63f860500463e5c2fd85ff0a1a05dc6528f308b5f00c4198856d05ce3e2451443318fd6108a173c0310846046c54b8a9f0d1a1b9c2bd89f705ce0cc47bf87170bf613dc3f58a51152e2aac5528c1918fe0e94346890d133a2a347c3845f0d62082c59c8cc70e5e0f5e3b48e7c86632b941988baf1e0623cc3ac891685cf00c45558423023618145318eeb05ce0f743ad82a31e1e0f5a2bdc7bd0ad90f5e1eb83c28adb00c45314453853e08847844423806228fa1ebc5f702f6405c4794387852a1cac397876709f10cc65728baf11e60aac64583c3038a05cc483858e85cf31fc3e342838b1e3cc447982a9131507c67718173029b0bf41df414b803638620a3c9070efa338a097c85111020b9c5d94129871602cc4a9905a81df1acc2938754806303bc0948e05025203bc08d8feb01de04a409786e70236052c38b80ef025200c40a38c47029a26344a488fd14922a645108745178204cc5de8e5907a20f5a0a6c6e70236052c38b80ef025200c40a38c4716da394c58f906b16ca1f443ea87651ba6264415c8e2e80633e047c78c47006226344a488fd14922a6453587450d622f040998bdb177a34ac0c883d70fde21fa018c14d16da07c42468c5901e22c7c49c8bcd16c21f546958aeb046a0fc45058031147107c66498a6c829b324c5254147825203bc0a58717023641b47f586e7023623b409783a5188e17840a3898d129223f45248a99150a1d143588c3f178231c40998bbd0fa20f5c22d82190eda1dac105884f171e0a5427c872e828f1b9c08d88ed025e311c3e887d516da1d8c3b2877107e226444a6890114962a1c0998219100e069c1fd8eb514161a0451c838b12a6159c5c280b3046a09440228b6112ee3eac2298ae282671d4435882c50f9104be7d987d0825303bc08d814b0e2e1b9c0948a9b15262934553812f151204cc512868d16da26544a889050faa2f0415c4133825e04a40a380ef02961c5c08d87d10faa1d8c1f8813302f6399459d8e230cd63bac7ef88e501d6072c3de850712fe17742bd4133955a0cc448a875b120e143c7758e2a825f37c4094c14701de046c0a587170dce178409988f9131225145478a47152a04a45418c3f0faa2db468883f1025e287c51a8c4d1b5a341c5038831079e1f2416382bd029a29a43de8b9718b227b43d781af203505361c58a1f1a1a1ef44d989ed06fe2c02097c11b02662a5407786e702961c5c523814702522a0c3ea83f1128a262447c896b11ca1cfc51a4129948e2a3c4a2898911f219c44768a69091a316407887f50faa2db45cb8d2b0ee20fc40da84630f561ebc2c2880d182e1b443fb882d046a2bac0f88d7f140e04a40978369067e0e1c4f641338506215c0a3871b01de052c37387d10faa0bc40a681332082108c4a488fd153a28845358a85197a13247098d11180231142a68dab169e04b42d44423a0821f541f886e70f7a108c2b68a3c88472db4346906b163e1f5472984230572277c50c8e1518b206d46f4456da01629c42468c5916c203c411a80308267053414180ef0fa21f5417883f110ae051c0a586e7208216bc190856d129223f454e8a21205a2a1465e84c91c260e2c6888c01188a2d3c6d481d1026604c421e87bd078e3f9c4f7456d8b5e41043ea83f10e361b9c3468b1f20d62db43de884713ea289c545900b064e0e2c68689bb06fe2eb477a8d0708be15b474e86ae908f2db4346906b163e41043e887d505e20fc41348e5308460ae44ef8e15043237a442383fb1d6a27e4340838b1a1a269c1bf899e8847287421189ea8b5f410438d86e7146e28f43468b1f20d61ef42d7414d850603bc42b814702961c5c476814d1bc21c6c373868d163e41ac49c87bd0fd616be5b689e10846284a141c283121e051c07786e70b5e))) (q (ReplayFast.packedGroup 6 0x263c4a1855909fe3cfc03e8bd71e110c1616886ff0cbe198466585510c0a3bac2f983050b2e005c1758d4b17b622fa2cbc4190be90c163bf83051a420a6c189879f060e028c36b84568aa3198432f8ccb0efe15444c780990fc605ec075814d0a261ef4404455185a21dfc1828d210f4e1e7c3d285510bf2115481b83c48aa3028c22b86010a7a1b5c0b98ca900f90b463da8ffd0e0217243bf87dd0fc21f8c20d8ef11f423d043dc8ef107e218143108eeb03d60b4400e81230dba165c3de8067049e3fe416dcbf915a628f2168c09b02f6180c2a885590dbe097c18e87a905b60b422e4c70106963aa420b87930b92303a619c1dd18653ff632f86610c9e1dfc77887e30fb21ef47c882f5078a0ef40b98e3510123fce2bf87a89c5738ac51a4fef95422a4c3a28aa69ee728ec51a8a3913c23dcc4e249c78dea1bdc4e34933926627e259dcb3b0a26390403c86149fb7197c3308fda9fdb094c36f4feb8fba0714720860308aa1b6a596c7931659310e5098c431479130e28f84c308c13f9e330865f1335395e72b8fab0aba0682690c65f0cc2006a489c01700360102210c913084225ec6904fdf8f1a33da7edc4af1e0d3f5668b8c609f9f2dec22a8f069f731dfc7784ccb80420064257879519953ede3ca8099093e1b6a380c4190e013e863c984a90db53e5e12e86de9f27027417c4b899712006270cc55f0ac61b6a17cce1907890bd617c82f50db93e4617d82ff0db93e264f68bf994d2281c5fc89b29f0f29cc4fb8a1117f226f27c0c211138d3dfe151875b0e7524560bd891515c92f4636c87a8901301e4404455d8aba15645ea4915922a2f427bbcf0712f621ec36e4abf89522afa7b1c3c71ce13d1e00d80191d553d065bd85fa9e57028404f8fab0bf53c864f68325140d3c3e7a0903c9e0f1b8466d86da96f715742ac86da9317156427542d5a0ca0ef41e282d5210d0b46168898a8de72dec3798a469e0b29a45238a8f140e2c9c4e846f38de62a3a77ec2d904611afe35f807c9ddf1d5c7f44ee395ca0a9414d9047013139967bb8a2e9c0b38140bc8e65211e025a702c09d013e3812769c901129a264456c4ed191f225144c48ad89d57011c02185bc9d3b100c7e44e8f862e3a36128828e829b05341e14e7d8e8a27c2739c1191c0d39c63e48e6794ba1d1452c4e61846237c2720c6031cc217fa6f6c4131bd938ee2da8b9d0bf538d616d83ee960f04445834e2f8a721202715d04b147919266de807d02e61922607c9771c0e303c65d4e199c460aba647c491191d385e07e80929c1b075433e47198e3205ec7464e058a1e379a38cc79105521c6428787409bf32a6456e84190f22369a6f9c7d50fa20fc43b18aac91e7143472088f2833b07ac0ce81f09be30a4414682f504cd37a600b801b003222ea6e9c31b044e338a6d4ccf314bd0e1e0158386999b1db466643ed883a0fb2137c6fb04dd0b3e0e682ce9b431bac7c943e387c6385a6c4cd011b411ae668086b8998734046614c63995e318a6bcc6a11f2130d63e68c34976b0e145da46bd81561af21f6c79507d90b3e04e82ce9957198c6554d738dd2259a229c65f08a5132e04d84ca9ad31a547b14d4f8e0e3bba0a3c077028d1c663c887188d131a643444d43864e406a69ec5bf20390ac61588bae860b0734182406f86fa01ba601c25d1805320e28c8c829a6b0ccc7d248998142226268ac5191ce1338e1cc8d14995b18d46494ca58eae3ae2648c0bb209d309e62387b0983f336c1474bbf8b0a2efa596c9130fb914be00b801b1cae2cb403c852f1bf11bce37989d097eb0c041334beba0662a5a175c01705d52f5e0fe804497932cac4e54bb59e56399a3e1c7c301c52e8e76f89f696cb3e0c54b436f86de27ca59dc5fb1c1a180a596c55d0a25244e04f89129603149484f4aeb93da1a344f74ae383c61a2a4cfcff5209202624b7c50d125525ae0df81c902b125661c9821d069124e672c8a12923f0c6c21e4917880e211a071c0230fc6038c51649158a5e180a487cd97079a2d9a071c7b901c524163f1907288a714344798c2715990eb628683ac87c30f8422949038b0a18dc55e48f3920e3ae2071c0230fc6038a472c98d127225d2175c0190036229a071c8e501c6311c01186e70bc21f84175862b0fb2410451c8a3d146a23be5ed8c71177a1d1444a802d0a4a0f1c0c882c5077a21fc1498b8f0e5639cc39742eb91ca038c6238a39146a28f43738c7117b600b42928bdb0c0a2ef43738895058a06443a283a5167217ec27b872f03e60bac4b88e7c91db1d8c3c38add0032005c00d8f1b11763e4c45348e5945a28f407187bd117341fc2fb48b18f8a215e82590288fdf2dc450940e38f3e038a38cc419155a02622fbcc431425038e01187e301c516b600b8b671b2e3624453827b879a34d2071c7ef014617dc01187790fc21e942d683e911ca1c64458865f0cc2196c3ec858f10ae13947ed899b013209ec03e817101c6166c0d285dd0292034213dc7a711da0a7413d48578cc2197c77585f32056215a458c5ad0f4a028c011877911622ebc56685ff1fb622e2472c0230bee16b41f487e10fde028c3bc871711ca197c330858f045e1a142728ffd17de0264476807d02e2038c2cd81a50ba207b2476c29d1e1123963f78bef0b5a008c3bc88b1175e2b342ff88b99cc6) (q (ReplayFast.packedGroup 6 0x64c37987dc8faf2ebc2fd85ff0a0e05b44838e628de71bcc3eb81930822071441685fe8faf1c0416e86f30fae2b3430289048faf0b740c987010de61de43ee87e313363e543a185f68e031f8c51e46f385ba064c327c7791efe3eb20c9c7e3032517d682883b283270b7432f864f0ef2064c3da86610f7a17740718a3d0bee1d0c4cd90390e76366417987a88bbb1c644cd45d587120d9216ec7e105b911ee2e7859a85bb1f8c3da82dd14750b9e20b82e688a70c74112829087af159c5ee42dd8fc60b7430287b918f90b9e1a58ea91c461e1c3c28179181d0b7617381930bf617fc5ce82dd1c7616f42e180cf03862ddc74d87e319023aa41f885ff02ba1ef43dc85f485bb1f8c17385fb08f60b721d6c7ef13c10b7616e82e70bfe05743de87b9075a0fc42fa43ad83261ed416e87b9188e114c17385ff0fba1d8c3c2852f146e070c3d383ad06d608d436743ad946e1e9c62387bd18961ec41eb83ad0d9a167c5348b3914d90f5e5388a4f1b4237021dbcc4b147a31f445885f685bb1f8c3dc87bd05ce17ec22985ff02f205cc57283a5032613dc2ee8ea90baa0fc41db83bb133613fc565807d03de0adc379831d04360b743a18203046a28cc3808a3707ae1e9e37486ef148d0f5e62388e50da23de43e38611146a23841eb4701953a29c45278ff71b811bce5578c470de63c1451e8c7d11ca2c0451b8b1f20c60f5e5de874515ea1cbc0c883d68bbb1e143d345d585ce1f7223dc7b91acd114e3f1878703261ed407182e70bf602846cc87bd08a61f7417b806708d71ea4182c7430609114e3c384190fb90b9e3f181930f6a038c327865f05ce187c2bf8eeb0c4218147f3878706261ea43ae8c7c85cf1f8c3dc82e70f7a22e451e43ad8f7a311c6258aaf0bee1ec48398b17208214a43e2885701a6063c05f859b0bba049406c88250ffa1d443a68a9085cf1ed483a87e3075a34cc7af80eb0f721ef40b981930f6a038c32d864f0cc2197c173834b082e363460787d70de6114c2bf85d500f9114e22c846b10120ac445142e788b2064c3da80e30cb6193c330865f0c561e9c82082e708a615fc03e847b1a420c4c3d48743146e3bb451a445388b211ac40482b1114e22fc45d86f518e10eb63dc864f0cb61ed43de819301c6197c2598661075a0d2c60787d708a615fc3c980770bab0c4c380445380f6202422943ad8c9e196c3da87bd0326038c32f84b30cc21e9c1d6859b0bba17542bf879300ee1c047188313063a381c7fc47938cbe01f43b081730f5218043ec8513078a0bcc69045d58cc2197c03d88091336114e32f8661056210640a6817b0ba90eb60c9865b0cbe19843da864f0f7a1e9c07184530afe1e4c03e83ad0e020c741cd47a78f0e23b417586e915b91e4e32f8173033e18040a68d210a250eb62bf862b20820b9c03e83ad00b20c7438087870032244a380c7a90fb238d48464453832618ac32d87b50c9e410417380e30cbe12cc330807900f620241588453075a0e7407088470bab0efc1de85f920f20aba229c0571226038483e814c85cf311c54e890914e2293c5518a95141e12343778c590cee34ac1738b60875b27ec229857f00fa0eb477d831d183e17221d6c4530afe311c47683ad0b930c7414882d90f51114e623807b10120ac473083ad9e0a0eb43a28f72875b2a645368a4b164e2752158c019054a3ea41de41e99e060efa0c9c19303d21f8c32d83ad05621814228c7bd0e7d0ac62298ae705621e242fd85ff0f4e141c0e2879f133e263a1d6c7890cb61c041d68ae9131d07a60c9865b0efe32040f4809d0f261c242ea41e9832607a43bf85c90c3e1f8c228865b014212b45968f2d1cad1146640897b0cb6114437245c983d2064c3bf87e319020fc432d85ff02ba1ef403387ef147907a60c9877f0cb61c042e48ae9131e12b42de85b50b862ddc0f4458d952a27d472189d888a312ac59d82db8b1a16da168c4ad0db5064e22881930c32193c5928acd175e2b9c0e284af12f62ec20c9c4510f120b440c98ae70562114c2578bb10db625ec18087090f3e071420f873b21120a8412f419388a21e2416887b50cbe198416d86850fc62f3c0c9878917e2143c2578bb105f61e7c39d44518f721e542284793813e3faa228c79308a21e9c3bf87dc8f4f17ec5bd87a692730c6c21e827705b91e9e2ff81c51eed1e4e3dc845105a23ac43f187950f25175604f81c5083e3904301802108aa17523c9c3f10bfe1ef40ae85f580ce31f41828a3d0f8a2dc450f8bbd144511463dc87950cc2197c3bf87931de21f8c3da864f0bea0b440c9cfdb00b2007c7e786db0dba3ebc300845104ba166c0be8f690f7a0e6c2ee819302a11e4e3c987958c0a36ca3c9c7090cbe198466582d10f6a1e4c6248d211a961ef42d647938cbe1e4c25787b505a21ef4384877f0d921f8c3ca47a581463d7c716817c8f27197c3308ccb05a21ef438487b50efe19843f187a70fb21e4c3648795947a37242fb87c51fc2319a3c9c01f08aa1b5c300830702fa01dc15945f58f2a33da2a8d00f14390c1649c8a3c85a30b443c4871905b60eb4573841b131d0b6e32f8661131d0b463bf83050e020b44758841b0fc2101c3da85510c4207ac30286ff07e2172438480590f7a1634033839b0c4e0b6a2cbcabf003515462fd85ff15ca05cc1db83bb1f56) (ReplayFast.packedGroup 6 0x64c0f285fb0bfe05f46e1859b0b82005417a827d0f0a14bc0bb81c506d60d943cb879d0746093413b88eb034109f617a806d0bfe064c3da81e505ce17ec0be8dc30b36170400a87b901d61f7420f80671f5609f47fd857709fe156403e84ef00aa0c74235427d80f201dc71685130aee15643d484ef050a0c8c13e836685eb01b42ff82e70f7203ac71987dd0ec628f451a8b39147105f62e8859b02fa039c0668615038a16dc3ee879b0efe3942173c7b90fc608bc075806d0bf617fc0bc904503261ed40f2806d01d60bd42e085ff02e605e457285fb05ce12dc75489970fba266c1f88067077615dc27f8acb0ab234d403e84ef056e015418e90270f5208d43a1831314762fe451989051fa6184c3088a3716de3bb4220846110ea25c403443139476372448242e780da1ed40c981e50ba20c4c17381790736180c3af879b09d50c4e48a817b02fa180a173c06d03261ed40f280eb0ba20bd477582e70c421814189439b88361f72189c5d103d6266c2bb84f500a60c4c7a5839b01a6048c0aa4313946a2b4c4fa8fc113b22bfc50742f58bf617fc57281791f5605f400c8513008e244c2bc895a82fb15dc4c540eb8f721e5407541218ba237f2075c06d0fc61e1c04e80a10f6a064c0f285fb0bfe1ee43ee83f105ee019c20e84191a9e03342cd85d1147a0e7407583a1084205f4274801f11ee1ea2075cd35147631f462381211c161f143a28abf143d01b63de80eb0b2a01b2158c253033b014c14540eb8fc6197c330819d002e064c03684711ebe05c403e831301d61ed423a845903ca0edc3c38c9709a21ea412cc7431885079638380e2824317dc2c6406d8f721ef43f1822f0fc6197c0ce8661002e03ac0c986f30f0e007c00e865b0f6a01b420e80d7002a032c300859b0a26048403d857901c6322415984ef165a015206bc41d04b101b63da8a3b0cb6197c0ce8661002e03ac0c986f30f0e035c0368707192e0bd411a84db120a034c2fb859b0e86135c3d440eb803e05ec0758419077e144c3f18808833b1ef4330865f03261ed40ce845908ea0ac46248d4b03ca0bac37386e91f722b72158c193033a11d43ca87e3033a064c23380990f0e11d422c87b50cc20ac43d28b87076f28ec51e8a37146a0b563748f8a85633d7c3da8787032611d422c86610cbe178420c82b102e60a941e38f8505aa425c12b824b172a189c5508bbd15250676330865f033a0b863f1899a833b1ee43f1819d045f181463e41f18722014c747419d8fc61ed40c981f101c6067411780d7147508be1f4865b03261ed420e822f15e6096647282e0845f17442cd8faf01ce05044238257008a0944275822f0a061e845db807c81af1ed4071865b05be18ac0c984b70bc2312c5578259073a28d406b8235076e28f477d8c7d1af217dc4f086ad0f8a0cea1dbc787062e1f641db40d7988e312c3d884db017e410451a8aaf162e24146e48a3713c21ba48358b6f0d9e2c042a68ef5031e362c3fe86b901ad0ede14488c3060d0e8618b80771c5a1ea42748e6104960a3a12cc5d10b36034c1db41f180da1c1c12c8fb6833b1ed451d87b50326197c330819d0b36164c071865b0ba22bcc20c878703e2053471183c5078e202415288c305f61e4c1b584e9073a37c46338a35177a0e820f8c65b032606742cd85d115e61064330865f0f6a07c46c682e083e3064c32f8661033a166c2c987b508321e1c2f081f101320ac415283c705aa092c31341f1832617443da839d0bf2311c07184190f0e198432f84b70bc2008421f84570906135c26e86bf1df6098c4588e6d03e22cec51a41f182e607c235fc5c91cc1164e3c387ef192e115435f419d833a370c628814c833b1064073819d1c4a05320cec0e70b261064330865f0cb6064c3da85e10bf21afc0718a3b033a026464482b109e20f1c7c280532116189e77d8c47155e319c51a8b7711de0e867e088b8833b1ed451d85f9004210fc22b8483188e196c20c86610cbe17840ce8d8d02823bec11a88b0833b120c62387b50cb617e407385930cc2067420c87870cbe064c25b85e110ae3bec13183a11162189c73684d9146a2cec0f8c1f100fa0ee47e54b3b955e3bec5bb8c470a2e14f43a1858d188e3c2c65786b115a61184309887316752dde4b28d4512c12cee477880b13e208344ea4857955e311c3da80e30cb6039c2c980d30832198432f81930bc20c5c0298e270af207c41e38f85051608d44588b3b16ee3704790885696ef1ba454c874515392cee59d8b6f13da3c8419e4b3b8f922a72458c6d1131a22c235fc6bf00da096404c4b2d862e3ba2182c30500cd2c9e0298e269267312c1ad8933141d2c960518f910e752c7e54a8d8f13b12ba68269088957f306c51a821113891a16330865f0d0a00624a1ca9516c62a72482ca71137627d4507837f207523b61ce82888d0b1e4434248e5883a3d2245dd0351db6268a26dcc4b155e27845098e09147904862c987ef01a20484364825d09b51d7e2ac84551c8110a61cc875e834310a445d807d034205b400d48bb80f2140c04b817c917327d446b8a0e91632a3c6fc88ef1539228e3de8d96908f1154644451f8a4a147c33d482d95461a3c54a47ef813240f412c84db89b61b7235fc49f08ad07c60f886be8de703842e8859a85bb285450f8da11431064e3de82dd0ef2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ba022c39900a602bc14180cf0e161654751814900fa0c847b08ce3059625dc0ee815101be011424f8bd6859715e41f587810a721ea20a4c0cf0e1610ea074ca590dd2296a067c0cf0ba2175c1cc80e909061eec1908cdf046a297c52c8b6f14b503a607480df05060e64029871706420a3c67181fd008903a6141814901d202840578399185a1c5c1908143085a2cba141c0af073203940f08c2c829302bc029839903ba054404e87170642338c0a18345081630ca0a1c39900a60b2c14740e98732014c07480df002e13a418a8717051e336c2bc87a90a7213ba074c71700a60e640a480458732014c229807d0732014c190857919be13bc2328044819f02bc1cc805302ae033c21480df03ba050c141814908fe137427184dd050602bc21481dd00a60e640ab80e90e161eec2ca801b1a4d138e38b8e2709e214cc229807c89bb1c5c057842900a60e640ab80df019e050c14181dd029211fc023849f00362eac7138df1044a12d62bc807c88ff16ec24e8fba8877089418d8ce2850702bc029839902ae037c38b839900a60c842bb828f19c613cc0fe849b0089050e02981430e2e337213acc6514c1050e057842903ba014c1cc815701be2de408381491c6e014c057842903ba2de40a14149843a0a0c00c41438b72041a091c49d0936041e334806d0cdd033e1cc80e50197078463640af8e2e041c06780530196027c08781dd0f7602bc09180211a75048e0678399019607746368107021a014c1a38df08197041c067839900a6032c63685030246381c250849b09ba0074084826708760a3a091c0cf0a06041c1cc8053062a338c147821d04a212d4085849d0b663aaa065c107019e0e6402980e901be039409e81490196050c278849b093a381c09183151d190526010821d0f762c8400c84dd0942349a0a1c0cb08ca0f9403e831b0a5d041e067839900a61c2c2ca81071c0e128c28184f301be155c5ae8b570245041e385839900a63a8c06781070392077404b8c6d093e039427984f10a660f9448f807c819f0e6402984e30e163a8c067809f0292164c1f240cf80a60e64271870b0b2a050c2e585d11c0e128c06783e508fe09d41a4447f8e16165470384a30f762e34091801f08fe15dc27740cf89c61c2c02980cf07d516561298315051d164e0838097093e3d720a4c14309c61c2c1cc80531d4605241a485131c0e041c0e48097087a127c13ac2750dc10fae251857309dd033e0a184e30f761c2c1cc80531d4605242e585d10ba611942698537008611ac06783eb0a262d5470343eb87d60f1c07886010b2629c4545803514fd164e63287ca89c705241cc805306421c5c66f8ce303fa14bc1f2821d0b26010c23280530e2e15e427184ee8b270e6402981090e2e15e4271821d09de14e419087a9051e0c0c133452f8a260a3c21e836104cd144e050809d062a0a3c4bd843c8a070e640298c6d09e613c40f0853309d30f947ab807c89c70e6402984e30216128424e810f00862cdc70344e38732014c190828f19c607f425a8b4702120944703849b09b912d613380a1013a12d226ec04302460874126828c896b12d426dc01f024511d60e4842488d7041c0ee8c2c88430dfc195895e883b22541058c190d1e2f6c5de8b01066a0f543d8880b1a52362a20dc9f91cb2277220cc58111b50fa611a86de835706ac0d4835887771a6c3d8422f9a2a08ba1dbc06d147d0eb60b3904e87471d2c3a6880a8743006c00b8019117d0e7622a84ae873705e472043238dfe1b6a189c10f1cb90c1600b8f4685eb143457b896f17e22e7c36e42e782ce07cc1d942d58402097a165cce303fa099a142ca0106e6279a12cc80b10fe1fdc12c80fd1c0509f616682ae84ef04342ea4259900e2b5407e88c0845f0a5439740ff8c6e03fa0f6c03b183901b63f1806c83431ba44774193950a1bbc522417d8f4e29240bbc6f5151d051e37b89c481af1c2c7f6406d945a1f843f187bd028e01b430280d70c9e1cfa0a3c7e300da2b340a380d70ef21f5c4cd4147832601b45f781470c4206820a3c7bd00da1c6404e80d70bfe2ebc3bc87e30142064c5f7899f060a1f7206bc7e30f7a01b47f380d71dd617cc0a340d782ee0fa40c980d708ce198432f806d17de1de42cc81a102fa07b411781a5013217e4153874082fb1ed451d806d03262fbc0d080770ef205f406b859902ee0fa423384750f6a198432f862b03ca09642c787a9133e1cec59280990462159c27181a512fe255c0e880f102120a2c55789330d0239b212cc17704b1035e330865f0f6a064c0f2806d0ef205dc06b86211dd61a143dc85f3120e22840a3873d189225dc6a5891311c60b2c14585ac81af198432f899b032601b45f780d70343241c81740d78cc201b40d081ed02ee0fa432d87b5045e047406b8a3b07d2136c06981a50bf2096481c422f82e2368a0d0c1930ba2166c0738907204642020bec7a305e61cea0bbc6610cbe177403640eb82722572036c7bd0fc603ac0be80eb02ee01b42ff815d203e0fc41d68a3c82ef03ac0368177114a1e1c3c290830c0505de075817702fb064c302847518f905de0368ea9032603ac23a84590f6a07942fd88130ab22dec2bb8f4b02ee407c1f88a3b1f123f9416a8a3682ef17442798053172a28ec77d870c81d71f8c3dc822f05ce0fa4075806d0f6a) (ReplayFast.packedGroup 6 0x9542cfc7091bdd152e3c18781002d132e4ee89bf08fb08fc5b743a18946325a175cfa71fa1097e05090991c321c2412f42e18fa22aa20cec19d11d9070650c832d1401052e2e980530bf1011e105800900c60cec0c68d04806f28fc0368a308047014c68d811117c607046f1401b807600f4049892480331f4417887d4802f005c1708f30802f11f46b88d4b063642c401b814b074210cc175802315ba006400d8017008e1bfc78744338dee3a0a182c74b0f8d052e0a587d10c560c1400c80170036052c3e9899b0a961f4431583f111f6225c7c6807b1f5a248a01bc4331a9600dc0118add0a960fc43bb80171b2e006400d84cb074a008c56e831b2162011c449886d074238fc37386ff0e0e229c6f48bbd17b622543478bc10322083c734454b88fa0c6c858801b0032005c44f843307e230d41f98d970996246a219c01b002e00640118add008e1f4c3b1903c84130cfc19d818d059239aa0a5c763006f005c00d801900462b74023903c8047266c00b801b0032242c00d8019002e248c0a58023064a228a011c47d1ae20c6c85886f105c23cc40a5823f0a960ddc011801b0032005c449886d006e1ec476c8e890d321a5c1fc8209182e10cc3fb454b96da1dbc2a586d288673c6c18d90b108fa35c400d8017003208fc1bb835b008e381c0798b6b116d08267448b4b1aae305a0a5c01b002e006448d847d063642c41708f311c0e25dc5da8d9700ea30d444f407588020daa020c7af0f561bc45f487cf1db1008e3d5847d1ae20c6c85886f105c23cc400d8019002e224c43684331e36355c2c285830046191c2cf901880471b14170847d002e006400d84331e36160444b80230b0616146b88f31063642c46ab807507421eac0238893008221b43ea85d51bd22fbc312814b041232f465f889f0ffe246a104c01b0032005c02080470d8a0b8423e84331e36160444b80231ae23cc44368893063642c437887ab1aae16142c187d50baa37a431283f10fa21dc401b8e07011e305c608886b0fee08242e888b70702405448d83fd0c6f2cbc6c24209808e010427887b908b2229c1048d8e8c4b173471445d58de2123462c86d1036a3042219c47d1ae20b84798831b2162006400d8017008e224c43680371c0e252c5828b6b1d5616fc6f488b70c56052c02583810fa21f543b88d910b5a2f943dc82ea80eb0b84798831b216211f46b886f10d8a006400d8017008e381c6498bcd0c56167c78d8b0500e90cc62f7851d0f8d0c6e4cd831b0f7a400a18dc47d1ae2006c00c80171b2e0c6c1b985d512350c6e6cb87eb02961f8c798801b0032005c449886d006e18dc44b85d519760c9418d8e850866227c19883dd1e060f1c6a5851706761f2466389230e860b1c43f8625074233343e987d107f218e440346259dd6141c7d686010c560ee43e887630e790cc66cb831b06621fac0a587e31e621f443158635060b0c1478d43318fc63cc400c801b002e011c4bb876306620e843b28add0e121b7a198c7eb029611f43f18f310baa32ec1928cc10036005c00c86370866227c44b8e85008e224c020886d006e25dc31283f1064217dc56e80231a961dbc1458cc7100e081419d83d3066221fa312cae11e361f54315830488670c94742801b0032005c4498037158e1c941f98bad19ca1d8c6608b491572263c418885115ba06bc5bf8241076a317415d82968637365c2ea8cbb064a005c00c801b0082381c4bb88b706360e641e3833b067a08140698287086605422eac7eb02961f8c798801b0032005c2ea905a8637006400d801712161fac0a587e31e620c6c2eac3f10ba90c6e3f18f310fd6052c6cb801b0032005c449803720b632ec1928e890636227c487865b158e0fcc595833d01763a6218dc8b70732006c00c8017008225dc1de8625055e0c6c16682868c4b0ef46cb80190036005c3f58637112e0a8c49186251f59196e00d8019002e227c4878c5c8c4b22dc00c801b002e011c7038625020d18de3f5814b0fc63cc400d8019002e00dc2f08631166219b43e883f105e2416c65d83251d1218dc48586310c12331c327cd3f181a19f231bc3251d122cc431887d105e21d8c00c801b002e011c449886d006e381c20c82d712463c6c2dd898f0b822b746f48df71a26201c43f8d4b0c4f18247cc462596d6248a2fcc57d0e2e13ca2fbc709119117ce3158c4c8bbb039c0f181528baf1d0c77643bb8b060eea2eac01b0032005c3ea8b450c563aac78d45ad9a2230fc10c8c451616201a085c10f02162e2402145998b66072c78345959a92354c0878f248b271ebc1bf833c8aaf1554795453380da14be3f18a308a072604036899c89df18d43168a1100da280a271c43b00da0faa26ec6091479135e5338a710c12299223fca6300da31bc52944739ffe284a235ccd5141d10ee63f8aaa87d729dc53f874514f50d167118d6f077d0b5e3058e0c85971a743d84283943227e44ef8817134d08c60e58106844f0a3c146831b046105265ae8ab1081621ea057c0530732165402283211ec2338c4bb81dd015e01dc16c82cd05ae089c49c896b039217440a880ed0c4a052436c84d70b910526277879b192d02be029804506420e647b08ce3049e02bc5c6859500fa08c40a48bd7093e11a4277879b1eb105261cc80dd08d502be03c807b0af208c4239875d17a2)) (q (ReplayFast.packedGroup 6 0x38544ef87bd142d0a0e141875f16ae129414f8ac28ebf170450b42838f0e1e345098a1d143209745128f51145239d46298635069625b44948a1717961ef43b189df18961b741d08373046a205c141875f015e3f1c19f478d84ae1e1e3f58a128b6306d43ea44c384aa317c1c58d16892f072408e42eb9ca635cc56c425784ae0b6e512825d8f6a285a12bca27143a27e446e896d1252285c3de87b913be287c16d86050c1218443098a1b00da28a43c3837f1c2a2b5c43f880b100621e4439825d04ae286431a8b4500320bac04581d301ee364460986810b52160c5df84bf0986082c0288d8f092d0bae43383fc84bb01b451488dd12da24a41f887d30faa284c315863b0812102c2fd8ccd16ce143451142578f7a04940368a290f72287c12b82eb200e09743ce8b930bf617fc6b38dc30b3616c437287630f1a2ce4511479d8c5616cc5f642eb85d6196432e8b6685d717ec2ff82eb1f562d9c256855d022e16f2175c1190b7a316c2558fb484af25b446e8a1f13be01b450e8e1515ae0dfc5148929144235cc3ce85fb04ae0bac5b381a70fe22ae2175c06d145225b4494853f0a1a2ae4511863b1925095e50f8a210d1a277c03680a1013a095c1b1836b05d60e2c50942eb8bfe185403b806d05d608cc5d7905d022d095e50f8a210d1a277c12b825113860bac721874300651e764b688dd15ae01b451489290c56196432e87d516da1ae400b8ab91b22284c0258ea713851e1e4fc8a1d142e289c16d8609143601b451489a70f4a184c30887b9143e1ef44ef88dd12da24a4509838d1c2a1f5400c8ad710fe0fc4622888906c606d411a87871a1a28623c3c84f003238543c38681169e16943d587af177e082c0fd82990ade1bd444a42db942e1ee450f87bd13be289c50e89f911ba25b449482db134e3d445148a130f3a288479a89c30dee1f2c1e983d51d022b5c41c87a10cfa1e9631586351a3a28623d0ceb503ad1e767298cc71c2a35cc62287898c763ad433e42db942e1ee450f87bd13be289c50e88dd12da1f1c3a78a130f960b6c3c487e314511e2659886310e06006461e42db944e287450b87bd13be1f1c3dc8a1f17b625b470a874f11ba331c56b8743144627e44948a1b0a663ae45148d3f0e062ae416f8d7300322d9c510862b0c6a1ddc50c87d702320b6a381c63b17350526381814918bd008e1c885cb004511766a686b10d5e082c22e41b3836606e47eb42878f8230d20bdc1751f2505be3c48738812f05bc04b417582ea025a08bc117012d037606e809681c3038404b40df81be025a076c17b012d02de05b8096803f007c076417f803e05fa08fc01f023d007600e817e823b007408e421f843e0a1c144871300ad0f9e1c983e68f37014c55a47978f6e27ca3cac9530166025a0b8c171012d1e3e0c481910cf91d7e00c8d7d0ebe063c5f0475f81b2207c41188071076357a39fc373064a1cce1e98c690f9119be07880928bf30224045877283d70d940ac815712d6039c0f543e787ce10f2226c1cd1eed089e22682268aaf152c36f44ef940a13bc500430189561b6a132c30104c91516127878e81a3034404b453d9aaa27b223bc48307d1044e0cc83be8087044c021429f8ac617e20d0c547052a214c441808f0c86320a084c73319da04244e187e31b09042639989cf19d633b4200836d137e0dfc4d08d0d139604244e685451e19042639989bf06fe26846768ceb06da01b46c289c30802042439989cf00da276c6758ced137e36144e1840106da0dfc4d08d0d139618d42f0875f08ee3cdc1de817302f2068439f89d50cde41ec29e831f053e005c2a58c050b2e028c2ab87a88cdf01b44ed8c9313a5068620089612122241c3ae89d913aa2744347853d0342274a29ed07b06c6096c15744778ebe1ccc0368ceb19da26fc6c289c308020db41bf89a11a1a0f1c78189d9139211dc3e44435886a1ea223bc4770a0e27543a28d8288ef1d0c03685fb0c020ea433785550ac60ee429e873d08ee1e4e4ea874513a11e1e31a8b4500323ad41fe886b107e30fc0eb475f8c0a27645d2875f0c3e27223afcced19d61ccc4df806d1b0a270c2008f3702e618144e789db06da0dfc4d08d0d139618d403e831f087a074433e473f99161394602410982120d92399c7eb19d9057e0af83b08e33279c67a863500da27da23cc4d108f11c362af81cb002d1bf669682550e123f52379c3911e851136010844c81b704e409d80b901b506fe3bd877d002d06f60df81bd06d51176371845d15ad1b863c586fc8da70e2c5af46cf88263a5a35fc665002d1ab65d7868595ca025a334c2ab0785198624f865f88ce13aa32dc4ab0b6a194c2fcc5b90b3216d22fbce191e0d167e39984ad002e0f6c2028175077d12be65788f888ab101400b42f5955229bc75f8a7c813716f42db84a50bbd026638483210511025e04b809b0132005a12fc2350bed05b6555900d0fda167c3ad89070e861c2454685d50eee2f3c6f786db049e17e463c8a8102da097c47982f482db2a3463c8a81002e05b43998ea11a8d05b6257845502da3bac53145f98e121ddc36d84831bde08d42ea8a1115520e842fc459f8e120c84295900d0baa28443bb8aa90f52167c11a86db0906154c2bf85f9815e354c4de8a7306f203e4651452b8eee1d643d4852b0e7105b60b686008bab) (q (ReplayFast.packedGroup 6 0x1e742d4487b90260724383887b021a015436d87630efe1a9c38388830c4b1894733488388761e743e8487b8a96325a409c707094a2f4c43d8119102521ee5898e66885710ac3d441c98e8607241c5907e83930954779870718c22cd40e480170a960bdc74780d709b21ea243cc7d11bea3dc2436c1791c462ff42ff48578e8a1d3c4a6899112020ae451141778f4e05da423c7eb098a18243188c3f003219f475a87b6907f197432c8016907b2a3c3a28a9890771f9c83f4831898a138c24487fe8a8318d467f806d0875138e548874b0e9a262447c8c3f00d221fc44688310ade15042a182bf09c520c64c48945152219ec340860903a60fac036843b1d0e2f2a40bc5b70b7e399a409c54b0602045a404c4ab095a04645c4811685970cbc165421d843a02623ecc3910fb120162dc85b5021e17da085c4ab095a042a3ffc7e308751fbe2a587a88fb3044459a47d78f3a13143ea80191a7e34446ad8c3f0f6d12f619087a889131e742629041187e34442448d3f097913162628a8289131e7429490410fa2184c25e876b169e12244808a910b521d4437a87fd1b5620f409687a0897b1f4400c87d50f6e32f475a83fb036a1a0423585a918b212fc25e87d7152223e451a8a8f143e1d341d18ad702d2212c42c8de50f251f5e3a2875112023ec23dbc7a515221d4476947a58e9a1d14768479d8b3a18d42628f708f1b1ef473344c58e8a2a1a25dc4bb1cce1ef426247878e8a1d444c882eb15311d7e3238c2a8d4f29b43a28a68898b12ec3c98e2b098a12c22e3ca4b0e8a291a25dce2b13b212ec4fa84c586fa0b7225dc7bd14c1102e204840b002d12c673e89ec85bb1f9c7f7429d936e1d144d94283863e01f20bfc17f038600720bfd067038605fa12ecb6d0ede3a5205ecd1706c502e62e38ab280c70a0c50a825d144a23744b68929142e1ef43dc8a2713be287c37a80b9144202f4338841d1446018c0c083d5120e1f2c302860f1436139475b84b11a7a0b743b1873b1eda0a745b386510fad018e12e8a250506285450b87b9143e1bd405c8a210d1a3d445148a2704ae1ef44ef8e151ca602f446e896d1252202c1758eb5053e27e40318483090e123450c85bf17e616e44d3857b01e204d409c80d509761fdc185c20b0d65018e12e8a25142e1ef44ef8f511452289c494896d11ba02e451087b9143e38541418a150dea1a3412b82eb053e394c405884b1ae62d84185806306520cac12287f70422116c6c7430b84ba289450b87bd13be3d445148a2712da237405c8a210f72287c70a8283142a1bd472980bd0ce201a44468ebd101620141be837f1b69018e50b87b9143e02e4510868d04ba28945138f5114521ec41418a150dea2d8411a87bd13be24a44b688dd1c2a095c175829f13f202f4338841d1446069c0df8e5300d2223475e880f10ba202c42588231ae6018c05f80d9098a133422d804b0fee0c2c74f80911b7e1d0c35388c30e75018e19f806304220912353ca1504ba289419c80bf01b204945fd805713860c845e1429f86e60c9474442578ede2c6a05eca170f72287c05c8a210d1a09745128283142a1bd43de89df144e23744b68929143a095c1b9832517823bd4663887f0f0e35cc74487f1100d02e63c380b9142e1ee450f8a270f7a0a0c3e38bdb20e61d0c51187770e7203f405e875e81fb1c2419087a90fd63b3205ec25d144a285c51387bd13be0c941b98e8912da1ee450f8e1511ba02e43e3874f0f960f5443f89291c9e201c2a1880f10ba0c34405882317b6288c3bb8283142a1bd44e18fc717f60cfc13680d9046a02fc37287b109061a9c26240b984ba28941418a15142e1ee450f87bd13be289c46e896d1252181405c8a1b00da28a470a80bd0ce2331c308825710fe0dcc1928e891c9e201c07e8639138616b43e840fd925225b446e825d144a289c3de89df00da28a43388257064a0dcc74487b9143e3854663887f100e311429f86390fa21d8c2a6876b179e31545118b67143219743eb40bd8c0a02e450d8a1d142e289c3dc8a1f04ba28943de89df0506285437a896d11ba24a420e8a2320aa385450980fd017a0a7c4fc8c4b0f1a08143ce8d8b07aa32c23cec7bd0c0a415450980fd017a145c5e78b6707521944574850f0bfe3ed412790248f1b235c0c887c51b16149435b429f853e317a05eca270f72287c3de89df1c2a09745128283142a1bd446e896d13863f1c05e8e8110fe0f54692429f8812102c5b340fd93be0974512836d06fa15ec1b989c313f231845a3840916cd02e650b8a270c1209745128283142a1ee450f86f50f7a277c46e896d1252107451180b906fa0dcc4e185d513f102e63bb896d144e183c46e860d0f72287c3de89df1c2a21fc4058609143a09745128283142a1bd449480bd0e1217546f789f9189608d4127835b0172082c69487b11c7a02dc07e8301143102e646b833f0f8a02e471e86b0817b181412e8a25050628543dc8a1f0dea1ef44ef8a2711ba24a44e18fc71d8a0a7c3e28343067602f4760429f84ba289446e89291c86226c3d68e3d08b20cfc21080d308f6269a141c283053e1c1c51047879ea228a23afc7eb04ad0a0e1418a21053f12dc7a88a290f0e39d450f825d144a287412b88dd12da24a45138e531ae632fc3f88ab916e622342b7829f15ae184c851429f944e) (ReplayFast.packedGroup 6 0x32dc26484ad09620d7c1acc3db077e02d479f80ec861300ec2358709097604dc043806d087605843a180a301f6089c3e887d5189a0fec1af83090e9a1d143b58ed1030232dc25883db15920ef40bc8397002e165c0768ac100fa15d427f9095187e1312184c03b08d6021c036843b0e1212ec09b87d507f61f440b086c5129a264418480170a7e2e42184c08700da10ec01d846b0e1231341af80fb0f8205e45648c67078e0efa043c7ff06b204dc1848017034e0fac384879309761c1c2e387c1007611ac362822700321f441c487b70106021c585876b12022a443a8880b1cce1ef42588c67064a011c3e28d291cdd0e2602d860f0f96060c2f685eb089e152438e84fb129a35421acc39b07d50c261f587eb098a0c2431887fe86131fac262853f007611ac61f87ff04ef089c65f827681f704dc07d87e3007611ac21d8405002e14fc18483f10476089c3e9876d0f4a32dc0af43098e1212ec3f1843b07e208ec01d846b0d8a26440b0826e847700ec1c4846a82c3393c192815f8f1a12c207dc3f10e121e4c25d8137007611ac362835f065a0c244a6899101f6339411d815f1dfe10ea0afca910ea20fc4113806d08220fac00b853f1da60f440af40fb95221d44480835f07e211ac11381a7084a01b41f5816101160cb41d883b519ca0d643e283d103ee03ec0db85ed0bd6113c488430988d60d7c19683f1044e0c2421d806d08220fac00b853f071e05841ac83b1076a06dc3e287230bd90e3e3a2898911f225143a6832d1a32339411d82370f4a058c1e883b086130cb41f887cd084a069c38f8b491c9e0f443d241378e1212ec01d846b0d8a089c16f813707e2100c207843b16920d7c1968e890f6e016c1e8871f04dd07265a487d5044e18ec3db805b09920c24137413785be1c1c2e387090f261b9c01d846b044e1f8c21d81370d4e0e3c1d083eb0fd6131431d81c90f6e32dc26484b100c60f6c56483bd08de0a9425580ec87430e3c1cdc7e3087618c41b0438f8e121b9c3f1843b05be1c1c2e38793007611ac11387d507f61fac2628c3f03921eda1c4ccbf06c31fac262435f94460c263a28a1e84df253477f41c98106021c31c8b030fa216b43b58751152104de38484bb0e0e09bc2e3403b8076072409b907f002612ec449843b10763fbc353826f8fd61222113c74f0e962a420d6c55f0ab217ea09bc1c9061204dc21d87dd06960fb46554137826e0c240d6811906d609543c986d706ca120c0e4803b083e04641b5823506ca0db43a18fef044e0a745a3907e844f1bec02582711d8e13320d6c1ad061204dc25684830076300c00b836b06c60b7c078880902220db437387050e120a747f7879300963c5c26681391b22148c2a1826e835b0c2409b84ad090600ec1138c03002e0dac1b182df01e22024088836d0dce1c14384829d1fde1e4c0258f17099a2d243ea81390a4606b4137c1870f6d089e184811906ca107c09b84ab095a1f54315826f07360fac3188227098909be7f7830902320dac12a879300761f5431582350f9a41fc5a38b2f053a12c41378e5f102e3612184c1371e5241fa113c119102d04de09b907e83a71c2412a86de826f07245ea803b044e03c408c8111022e0a7418080130dca1b243738793097608d41af8361002e012c29f8271026e04e418481d1030e10f43f587e3078e131421d87cb03a614a433a827780321eda113c5bd0fd6131411383f10816103432c843b16620faa113c1c90b7a1fac262862b0d9220fc1f58277002e199421d81a7165e12c401d8f39168e3cf41b28793053a08d41c78fef04de1f441088c3f16162a4400c822684ef07242de87eb098a1b2441f83eb0c122cbc258862b007614fc331843b1e720d941b5879309760e3c1c682351fde0a74025826f042230fc54880191eca089e68987a48393152c0e486a70232089c26286570b7a1dfc21d854b03921a9c08c87630db230c41b54227a0fe152c0e486a702321dfc21d87631e7a1b645948c8d07d5072641d877f087616742a581a70ec600ec25b86c51fde21e43a287510dea25344c88bcb0fa623ec3e884c507e20fac315864510da288c1fa8c171096072451c870904aa1bcc78f838b00ae089a0e4c3f507e2069c1a58793097630d425886bd04ee0a740258d088077171c01d81018f020e8201dc5c70076127c38386db0efe10ec3b188130d4e2f2c44184c48077171c383803b0202152c7cb8016820307240808055053a1c1c1c484b109c620ec7f786251026072425d879320fe15043a289371445150626286a70a8220c2271c70717a6113620a817a883f0e3c83f438987120e1483f438990f6204c353836507e2073420f81c508762cfc72083ea820321ec1c4810106c90e26205907e8077171c271803b02030e3483f403b890600ec2e9857d10f61c1c1b283670816096c4bd844d03be105434581550c0a037c839403b90f6204c35381c90f2620ec262812506963fbc15f83eb00da10ec3ce8b45187e16a42d183f10076031445e81b50202160c1b288290712208437184b101b201ba271c4830b8e204c35381c909761e4c14e8883098a20ec7f782bf1fa60fac036843b0f3a30fc2d485a309c6410401d80c50f56160c3a8874f0dee179403480730d65224e3f1907e91071fac83f487ba0fe21ec24188130fd603c435387e30876)))) (q (q (ReplayFast.packedGroup 6 0xea0b1c52904f60f34193816307da1ec20b1c69d0e9a058a1f5c7e107d5058e68c872102c50fb62f38d2903e6350a1f5c06d079a0fac53a87cb0fc60a720b1c16307650fae1e68b1d07571f8c51941f5858e3c8c0fa43a98f6a33ca13dc97904f61ed44ca427b92e2017c02d80810106017403f8dd51da20c9c4bc8e59079a1f2c302803b0e8609ec4b087eb130a18244c085031d6e0ea418d81bf1f2a1cec14982fb075e2e141f989688753261405480ad079a0ea428383ab12fa18d434043ab813a0e9441f8ae90bfe01dc0ae861518ba06b44b441f58d5207d21d0c445088d0e6e1a483978f7608b21c7ca1106ee276a071c6ff01c50e266528eef002e101462b8e0486c31c24071435f8e16095479943598b9613b427a84a501c50d4662b81ce85df095414442dda0f641c41b241ad87162eac1b2883f081606b42de429d89ba28c213bc7bd145909be3be873a84af2fcc68e855f0816343201bc62d0c6a00da11dc0d900123242113cf911d661ea20eac62f0c0e15a433d415f8c1e202a09dccbf199903de2c0863f01ee169209bc49d0cbd03ee32b8cd2819f0cb461340c38da20bbc366403ba0fe0b743f180cf0186153c01d87eb098a0044113843b02762d92061c0cf0c5603ec0088c470076030c3d385c70cee1b343538483026d04ee6b9863b0f6e331c0af4137853a399c097c5c30b69033e3f1803b01861e9c2e38011188e10ec12b803b01861e9c3f584c50b8e30fc21d80cf0022311c8358b230f0e03ec14e803b01861fac26285c70faa32fc1f881b508d631641c68d0d0d4d03ee0088c470076030c3d387eb098a171c83587c116461d0c07d8745025e1f8c21d81370fa230fc3ea87630f0e09dc1f888571d6a1c0c2358681190e159c07184350f520ef418f8319087224ec15741378076030c3d387eb098a171c07d87e3087635cc3a2812f13220044623906b0f822c8c3a186310c760fac3c380e30c26075426487cb0d0606342b381370ec61ea4190879309762df209bd06b0d9a1f4c25f88c506f204ea097c4c5007600446238257091615ac21d86cd00da153c643867a81f71fac26280c30b8e00ec3d387ff019f2a443a68989007600446238b23044e095c7c18bc5179a324c5bf8c8d05da121c7078bc7099204ba061c7eb098a00ec0088c47096e1f8c21d80c301f61ba4548894513122d943f88c9316fe18c431d80cf053a04dc17682e90daa34e43984137844e1edc40386131c8d033e3f584c50fc610ec01d80fb0dd22a44649863b0fe2004477d86e701861a9c11380cf026e12c42708f2108d6331c72787a4835303840ab4121893a119c09041378b96014c0f88be703ba346c66e801681f71f8c21d84b70fd6131401d8011188e2c8c113906b0fe203ec54889890e9a324c5e28b7f179a18ec1768e0f16e6132443e8351118903ee3f584c50fc610ec01d87f1096e2c8c11387450ea2264407d8eb505d6184c0c487ca81f735cc3f880fb0c760bac4038613110e429a07dcc3f01f5030e3f1843b096e1fac262803b0022311c59182270f3a030c61f849300322f2c68087b71f063ad43a880fb890a1a02061c7eb0fc610ec3ce803b0dd2324c54840a38c5a18243e582c9014502d633186be814716042d2878f0cfa36c43d885eb0352030c43f83ab1e9d021e3078cc4807720f4008c01110763fba008d07f0fd61314008877f08761d8c043803b08d6069c113823b07d62b1c3e887d306be18e41f883f9071e1edc66384b080230d843ff8671010e00ec3a187cd04de0fac00886051cce02d41af80a30d4e19745c9813701fa0ea205ac09d080a05e41c785ff096220fc05a86a6802309bc1f58671010e00443e580fb078e0c262028af08023021c04f8011007611ac3a184bb06f20c8414e87a9015e3b342bf8535075109be01d846b047718c43048c3f1a7e09da043c227010e0fac3f1843b0476005c29f88468477152c3a180110fd613143f1843b010e0fac18c87a90ace258a043c0110fd600ec036808706be028c353806d087604dc0e4c54b0db612b40b0cbcf002d03ee01d846b06be0cb41f984c50d8a03ea09bc03b08d60d7c19683f3098a1b1425d80fb9c9e0722051c43b098a2cac235408780da1d0c00887eb0a9600ec23580870806005c29f8b830d4e03ec2e385770855021e036874300221fac2a5803b014612c405a86a7010e0efc78184350af23b3429a8600816b11ac1b9843b098a089c3ce8bcb098e314c61f8019003634043db8ccd0a9a2a4462a87511889028e036874300221fac2a5803b08d60f6c56483bd02e6021c35380a3014214fc07d85c71de615dc25e80b481f710ec3ce84c50fae184c13b40a3802e041c18c829b1dc61ea429a807c810f152c18080ed17062e22008c03b08d61b1411387430e1212ec09b80fb010e01b4051843b02c20c241c489911522004400b85970a7e08ec3f587b704de13143ce8cb710ae1a9c25884ad06b100461c48991061218ac01d846b0e1212ec043806d0876058407d86c5034e09bc1f9801106bd0e26184803b08d61c2425d808700da10ec0b080fb044e1d141c481a7072e1edc31c8360872f01b421d8cb709620e3c1af83f3065a0f4438f438f82f22b221c4c309007611ac38484bb026e021c036843b02c21d0c05180fb044e005c2cb853f04761fac3db84c51ee2) (q (ReplayFast.packedGroup 6 0x26642198dd6837726743f1897083671fac4c2419380761f1a07dc15f01f5059e07c813881f7059c07d82690eee06ec0c981b313121d5c36187b90b8a34bc7c88739156e08042968479161a1ea41138389063e0ab20c9c1bb02ce259407d82690106020403f805f00b601740fa81931da107d63bb87570d861ee46978ab708f210d411341f3846a37ba0ddc05d00be01fc040808300b6061476881b392ca064e0c98235042202ac053826b06fa06b64b887e71329064e07d8dee82cf09a4115819304660b640b3419384d208ac0c2c75702cf1ddc39d40fb81f6058e4b2815f8f7a25e207dc6ff01c62654373905681c71ed44bc40a595563ecc4a14085891a03e41b8809310aa380447f80a51205001e1d483eb000a2aa40038d5d13b5001e1f58005201a021413483eb000a03ec015827b079a0c9c5468b1d1cb21f2c16385290ffa07d441a87b101c6001c00481f30be902161f5800509924034546400582be02141e680050f960ccc676810508720af20afc085079a0ea400287cb1cb203ec193826902be06146dd83b11a860db41bf8d3507e207cc4d48a2d125a343451781ad1bd5057e0028e59079a1f2c29480fb058e00ac13d83270ffa07d441a87b101c60fdc496815f000e002417340e3879a1f2c07d8c4116e207cc2f38006810b0ea451d8005875200144a880fb005609ec1e68e590f960b1c294808501c631040f9816704d208443a980fb005639641e687cb0a520b1c13d83eb0666058c20f8d8482cf39641e687cb0a5203ec163802b04f6202c1d48951064e07d41f680070f61038e07d802b1cb20f343e58529058e09ec0718005010a1ff442f88250752049419383f3186a07d41c1833d0ada1ec2042c3a90c2606ea002c0e301f608141d483cd064e0ccc72c87cb0e860b1c29480050c26183c0c28dbb08720ec46a1836d02120fc40f9832108561fac4a08a7506c234341488ce305de299c0248a45032606b454182170d86211422c888b099d001672c83cd0f9614a407d82c7005609ec19387fd1016203c41a884310a61fac082826903ea1ec4002815f000e00240f983af07660fdc0b3400781f6396416383cd0f9614a413d802b101e214c40588430ffa20d41938217177a413c0638167011206c42084005800a02140038941042e2c745de83ac835b0b1c0158bbd0d52413c3d888530b0a160c3fd40e3879a1fac071810504d206b40d98b1d1282057a0d9c3cd0f9604141348e590a5203ec163802b04f60c9c4d78a7506fe32e46ff87fd101606cc41a8843177a0bd20d6c7eb01c617840d686a10f7204141348e59079a1f2c29480fb058e00ac13d832714ae26ac11d8cc706fe37fc1d187fd108620d417ac217197a0b9a11dc3cd13560dfc6ff81b2835b1fac72c803b0e361784071810504d20f343e5852901f60b1c015827b064e06b481a833d1b761ff440781f5104a214c3d8823b017e06ca0d6c3a90fd639643a183cd0f96181401d84e50e36038c08283610bc20c8429480fb058e00ac102827b064e0e2c144824d016e06cc48c89b11366331c10586a910161fdc3d88583135a045c0d641b39cb20f343e5852901f60b1c015827b064e0dfc65c87fd101e362c3a9883510a6082c8278cbd02cd038e1d487eb1cb20f343e585290c0a03ec1638743005608141f5827b064e338454485e101c6331c52f880f10a60bd44eb81f506421ec40d98a0d07160a441448057049a35d45498fef04162ef4272904f016e0c6a0d9c0fb005639641e687cb0a520b1c13d87fd106a0ea419983a518ba031c0b381b318990bbe1c582ee85eb0ccc1348d84857b36ec193827b01f600ac1e687cb1cb214a40fa87b1058e203c42986711b16057c2f38007126a0fd4827415f81f6396416383cd0f9614a4015827b07da057a071c0e306c21f6c54940fb864e0f341a08029183609ec72c87cb0a52063c07d86a105ea0af43fe8753104a10341bf87b10e420ecc05d80d888730ea461a442b86e610e215ec327079a0d0472c82bd076602ec6d781b101f61f2c0c78c1b081a0dfc06c881f105e059c2f0842a887328143f589fa88571ee451687eb04e910361d48a5f0f7203ea17ac0fb064e0f341a087cb031e396460d83a904f602fc20682bd1b5e0ecc0d885e702ce20cc41182f4881b02fc0c7852900521ff441282f581b20dfc6ec412b822e034207dc327079a0d043e5818f1cb214a43a1802918360fac1d4827b0076103405f842b01b20dfc1b8812b06f625445548a9314be283451d89d71c2a175454d831b0762350c68382930872178467082f50b7e03ec0df873a88731fc46c5431b8ffa20d4302815d0bce362c0b38a7d0ce2069c27285ff18f6163c083831b022e2eaa215c3cd0f96396429483eb04f60c9c40f8825105e1ff470a82bd1b5e2a5c1d983f70bce059a206c327079a0d043e5818f1cb214a40148c1b075209ec3d8840d06fe03544a88a931c7a223a206c3270f62396401d871b079a0d043e5818f0a5200a460d83a904f60ccc2068a93128a1d4c1be84e1057a04242ea83b3151e02ec34c86970ff110361e687cb031e3964294802904f60c9c70a840c883f19c46c5440d8ffa203c412885304750fb61e687cb0c1e3964294827b064e0fb420644119bbe3102206c1f50f61058e13d83cd1cb21f2c307816307450fd672c871b0f72) (ReplayFast.packedGroup 6 0x16e20d6c05b00363bec5ff8183065a2b1c62683f301823a242a7800919f5060e5108a1f08fa270a060c05b00360cb45638c4d07e61c947278e890a9e33ec04780c50182214c3d88c5d076a0aec39341458f8201b409185cb014e01140f28183035a120c2528145027a1eec77d8bff0b6e17cc031414583ba048c25080170632127425284830f8207940c181e100da172c0538045072a05141f2807d0692386c110822900c616bc77d815709b21ea43b18ac717fd051609184a509061f040f2818303c2172c05380450af206cc31585b7028a0d6429685371fb106ce03687bb00c63bec6268bfe835b07940c185cb035a15e427981af828a16e20d6c1e10b961ef41ca83e50c5201f40d68349044216e40a286150b5e335c27841ad8b96065609e85b8830707740b18183107e057a0c1c3db008a0e54201814d077a0a6c15482a50c920e6c076814f1eb9058e1ed849d0942005c201814d077a0a94076415f8b9616d2091c7e30245014613a805082471ef402d801b02be1fac053803d024a12dc531812302c6294c52e8c530306393c52b8a610c6a2f2c30986110ed63a1c60690ac8307294c52b87af0c6a2d141a985a48247048c1e383e507b6141c0b18605142e0cb41f98c4d076218ac0ae85fc8247060c5298a570c6a2cac3ea8a1707e20c246f98ef7077e1ab4076812308ca24ba0c1c60502c7294c52b8a6118a618d407d415f8fd6029c3de8a63024a339c13a87d507f6298452b80fb8036006461f864e81d700ec3e440e387e202b63ea8a6281570ebc1da8183035d02a620183bd05e610f201ec03d06ee029e3de89fe8103194c32b8016807b1ef402289c8803724d43de808106da006c4968ddb12a200f44a4892106fa0dcc48e835f1249020604080a7123a24d405480aa814f02b4053401b926a02ac4aa892d007a2524071891d003624b4071891d007a25246ed895106e63cd449240e39bb625441be89310df624d43dc8dce815b2554496803d00362522053c0a7124102ae3de89208037001c4948169003502a64a28ddb12a21bdc6e740a78f7a24d204bcb470107152c78a403f87222c1a01ecddb12a200f43748082807b00fc01e8b6101072514040c7b9126901fe02d860918f21f2c2f485eb059214740c1875280bf1c644f5405d85560a8c0ba816b0a0a01f2028c7cb14c1009e02d80271a82014201cc05b004e00e456c405b835a42744c2805d00be01fc040808300b6375476880970dd2263437a897501c6029c05480fb12fa1294680862b0b6a16f42e580ea812f02b40558961046a038c02e805f00fe0204041805b012e3b4c0dd8bc5131a093c129897102c6057c4b4819507e20d5c1ae87d5064a03c431589650366167c2de41b392fa03ec0d94195933202b40558961046a017402f807f0102020c02d8dd51da2025c76981bb178a2634127825312e2058c5ed81950ec61e042a587d115ea05ec31584f70bc6379c4c0419580ba017c03f80810106016c6ea8ed117b6181405589610e1202b41278253032a26043f5898501f625f4180883f0d09065602e805f00fe0204041805b1baa3b446db81b282c7017402f807f0102020c02d8dd51da23b4c34780ad046a057c4b480e312da0cb44b9835b0f62267428180f10b0225e44be8655130a36dc4cc409781c602b411a815f12d225c40b1897100ba017c03f80810106016c6ea8ed101c602b411a809718023d9c3b1815f084625a4055896103b60fc45fa835715a20c941ef8965078606544ac41db80ba017c03f80810106016c6ea8ed1015a08d404b8c011ece1d8c0af8aad1b4e099a04bc971015a08d40af896901c6025c0b1c96d12e61f8c4ce40978156258438483210a5634bc3bb80ad049e094c7bf8f0300fa1fac4c280fb12fa0c0478e8097080a076c08a8350815b08ec07d8d010c56375c4be816312ea038c05380a9015a1bd42668979090616d42e180eb0b79058e4b880ab12c207d44ae80e3014e02a47cd80ab12c207d44ae80a9015a1fac4c2868102c618ac4be8cb312f107d6190839919bd059e04b807c82c7057c4b480e3014e02a40b3415f92e2057c4be909d01f626120afc0ab12c20e2c0af896501c6029c054899904f625b45af8ead01d503ee680862d0c6a140a071c97102be25941b9896906fe257484e89850fc6267407d80e312f103ee84e904081c718ac31a8b528157038c4ca80ab06fa058a055c97103ea257403f808100ba020c02d805f01f6300405580a701c626543788271047e25a411a80a9027203c4113838506cd089e03f808100ba020c02d805f01f6300407189950de209a46ea8b7683eb01fc040805d0106016c02f80fb180202ac05380e3132a1bc44cc8271047e25a411a8971071a07d44be88c71d5a2594003896c83eb06ec0fa87d512e218d40d941f580fe020402e808300b6017c07d8c010156029c07189950de206ec13881f50d9608fc4b4823507e21f3c113897112fa0e34604836883eb06ec0fa8bcb047742744c241f5837601fc040805d0106016c02f80fb1802038c4ca86f10fa60fc405580a704e208fc4b4823512fa089c0fa895c844f3d344b841f580fe020402e808300b6017c07d8c010156029c07189950de209c411f8969046a02a409c80f106d503ae07880ea81f70174041805f0102016c03f80fb1da6057c4b280e3132a))) (q (ReplayFast.packedGroup 6 0x11e63dc8a7688df295470a88f11c3e0d0c19d8bbd0f961f2406987af064a0ca453d86050a52280c10180cf0ce206bc23c86b308de110453285a30c56339c3bc8ea888f30ebc53e86f70dd227342ea8a7888df1acc76284591cfe290a233c7770f510ac6029828b0562093c00b80e102a511963c48d3f0621118e3c480fa88bb1a3c40e41df8d1a2d8406181de888f116c35741e5987e19ec3e387cb03ca148c13d4439835207c400b44358f4610f2216c4d513a50c163088304873b2dec1ce441f85523b3a00fc01f0b5d107631887d500321fc42f581b1062110461e88220881f05d41df440d9afa0a9a1fbc29b019d0fd623086b285ab0bec16a43ed90a206b21f0c19702fd0f360da83108787129c63b431581c216bc0ab40cb81ce032a137cb93094a19742fb40738f5a0ca419586b3001e01ca065c3990195099e133842304dd0bde415819485a7128c2bb84f2851f014c1c881a9002e0944147831505ee050471c428d821a1e6a0d4c05307220f0c03e8b5108ce0a341268d0b03510a3614682d3051d0f0e238857309e90ece318862b19d229544d78d1d14050ec63098318875f1f9c51841078142027408341df832a212c122415383be3b2c0a943ad9aa62e4c58987070f0216621d1c62b0bfa339a1cbcb0903290e260348874870f2e3c06743839706152c6c0801686eb039c0d2436f94e216fc545436993c6396450a420d841a0f4c46b43619b7a05321afc19104050d7655089f106e6282a1accaa9152e3d9c54f43538e9a1d2c0674351951229bc7ba862d00da29f21a0c5f10bda098c305813e864f33ac4eb836f14190a86150807c863f06cc0ca431b8f66296a18cc183019d021607c837506b9016e02d80848277016c3a9401b8036016c09d431380b6006c22e43118036016c46242eb80b6006c17541a18036016c0d0404780b6011a184c05b00361072104c05b04110c1e02d903e84b3006c02d825883db016c0f642fd80362efa17ac05b1a450ae602d801b05710bbe02d8e6885cf016c1c342cd80361af2163c01b0d710af602d801b08c50ab602d801b1dfd0a9e00d8e3c8537006c02d8e868507006c02d8d3084f7016c77c426b8036016c73742658036016c6784263803634a211dc05b187908b600d8cc28433016c10c422980b62aea113c01b1a99088e00d805b1b59088602d801b1a0d080e02d8d8a83df006c02d8c4483cb006c6c441db8036016c67d400f8036003a0ddc01b0dc506ce00d87f6835f006c56a41ad8036016c55c41958036016c60b418380b6006c40341638036016c5b9415f8036016c406408f8036016c047415980b61ff20a2c05b101d01a602d8068827f016c405412380b62b5a067c05b10fd02b602d8c108153016c00d8ccc814f016c55e4037946600dc5174095938e347c4e8401180221f1a028c367092e0d8a01ec7eb007a1ef405683c700a100f605681230f7a172c2ce80a7007a01141ca8125012a02a41a480cf0906129424e84a101be1eec0a2813f0b6e057c62b86650359051677d8483028a07740878158828b01e400e8017029a333c0318a5b065a051461382a70e8214c47fa415f8fc619b2067c39501520d2404a81230f7a172c02281630b6a16e4315813f019e06ec3dd8d270dce15e427684590a7214b438388e707e2099479782030e720bf405a8ed6819f11947ad84ec8153025403d8045072e088c0ff81fd019e0d1c04a8079015a048c2e587bd0b3a029c01e8045072a049409e80a90cd602d20a2c7ab1776272209ec1dd021e0552067c1ff0446025403c80ad02461ef42e5859d014e00f402281250b6a0c4c6ac8ac30906007400b83c3035a120c20780cf0fba1eac4e48a5b0ec6308a071c4030781033e20787dd03061e4406740a983de00741e1866d0ab6158c84c874103b5025605681230b96038c3f180a9027a02540ee866d035e337204ac0a90246172c2dc813d0152048c05680e30fc61ef42e58045072a043c3368cdd0aaa04fc2758349012a0e541a480ad00ee0b4c166817f087a0f0c4a3413d8152057c09140a9824602b43f185cb014e00f402283950906129424e84a1028a02a40f0807d0b6e04f42d78221069102a62ce8395024a1eec0d685b7021e02a400b4145872a19b42d981dd039a055421e80e5050502563dd80950459038e07181e100fa1f8c18f8707007a048c3de86e7015a07742e580a7008a0e54092879f085a1e640a2815f0c5619b42ad8163059a1cf40ca83bd1bf506566268a6282c706541a441458f321c3c383859d090612840d6801707c20a6c131830681c7048c2e5839501c6127425084df037605640ad810f01ca005c03e8311044210f43cf856481c7048c3de85cb0b6a0e5431580e3016a103c47340e381c6239a056c395028a06cc1f281230b96058c0f28227002e1ef42da862b063210f41f8806d0159089e2e586590b690796087865d0b75076e77d8dfb0182298a0b1c06d02461674053803d008a049424184a50f7606b41848162836705140d941bb81be16bc0aa41b380f6048c2e583950f8207942bc81b307b60c240548163107e13ac29b8ff08367048c2ca85790f82079403681230b961674053803d008a0e5409281b302aa06ec27584830f7606b20ddc0790c2a14b429b8600836715e43e081e500da172c2ce81250f7606b424184f3027e) (q (ReplayFast.packedGroup 6 0x1182065c32b036500162568a7f000a29ec21c89e9075e122c53e80cb08fa29e40cb800714361f3408f876d003213143e98ce714060fc40b489cd086629dc37f83831702046462d817a823f122c53a83af14fe29f4065847d14f210e44f48005198e23c453d83051b8e01a4446814510ba04fc4258123000e286c186808d034e022c31d8cbf1d6a1f545018681036a05a42b789cd08661bec6848a77097e1bfc2d4838314c902360e986390359001621c89e914fe0ebc245847d14f2065c0038a1b14ea23c438d82811502331c3bb840708de1f241e383d3028a048c4598005120e12c413a8af7055202340d681ef055a08ec29f8b4f024a0fc41a58175002e07440b581cf086a047c13f839e811b11f453c8197087227a453f83af091629f4065800714360a04002875714ee23c42038a75198e2a0423787c907a604fc58482ab011a006467386350ce6392452186f5098a280c1d98169093109d62458a7508fa29fc53c81970e3610e44f4800714360a04540840711e2331c23787c907a6051445984b1000a1d6409f8b09055609d43bb8b0d08f2023400c8ce70c6a19cc72485b50db6290c2e186e70e1226bc24cc499139912c631d85f90fa111e6002873508fa29e40cb843913d229fc0038a1b05022a0423787c9078e1c6c5cc82ac800b122c53f80cb08fa29e40cb843913d2001c50d8281150211bc3e483c7055609d400287770e361ce439d805d09763cdc50183251c9e0ab41f883be88df122c1558275087227a453f846f1c2a11e2237c43913d229fc24580cb08fa29e40cb800714360a0454087770e861ce41558275000a1cec25d805d004a1f1453a8407198e1c6c478813f028a048c09d884b10d612c40d681ef055a14fc5a78dff07e20ff44c181d108de073c108820b01e2091c04944b1887227a453f83af091629f4065847d14f2065c0038a1b05021ddc39c8a810032339c7248a4301fa1bd44e682c984220b8a155c40708fa29e40cb843913d229fc24580cb000e286c140877714ea331c54088f10f121f1c3e58d3f0e860b241e387390e76048c15581ad00ba3cdc2628a02880f11f453c8a7f09161ddc53a85170c2221c43e38a770e861bfc39c8b0d0db50a062038ae6832f12c40cb41d381521f420cbc1d3039a069c04f862b075e122c53f80cb08fa29e421c89e914ea29f44788a770502001c50d81971d06084453d87e31502199c43887d505c6385466387d1028a1d8c42e886b061a0ff413688d7046a0f1c79d8174832f27340cb84ad8fc62a020cbc43913d229fc2458007143629dc0e981cd034e027c315847d14f229d447887cd10e2199c70a8cc70fa2033c3b1819706421c2429583011e0605d2140ca7703a6072c0e6862b075e122c53f847d14f210e44f48a7514fa23c437b86f5139a290c5d38a030fc62a0433387d11c92006c53d41d38c560ebc2458a7f019611f453c843913d229f414087e3150219b429f84ad0ac613b453b84f1099e1bd40e982351486280c52a866f160913c623e8a79091629fc21c89e914ea23c43ea87d105e2001c70a8871198e286c0a28123116606b465f8a0302d22734741877289db122c3f1866d0ac60a0423e8a79095a0c8a140c48b0fc6199a13fc4ab0dca0c04140827e82eb322c1df83bd02ea0aa44c144eb87e21154273c7e90dc111f653f843913d211f41d7848b019629f421c89e914ea23c43f18a81198e1fc42588a7710e2385417581230c7632fc75a88890faa280c1f881b50d0215bc62c8a651d5e26bc09c84bf00962dbc61b89cc89cb0bb418844e38e723b343d4428380321192079c0f3050513761fc8bb881ff03fc3e387c90c260b1412c44d98e9a3652266c60503250fae70e8ea9055202d20cbca7b05361f420b3c2f102cd001653f8005032e286c1f584d8832f001426e84cd09ce00163dc8a77000a29e453f8a8109b20ebc53e848b14ea1fc44788e15000e331c50d82eb0c7637ca00ec1970039133627187630c561de426644e3955a286c53f800709b31ef44f440058a5e122c53a8a8109b20fc453f87d30faa2d2431d80cb091629d447887bd0f7227a453b80051c2a331c4388a1b1462048c20081ad14060c9466044d9950213645018a7f0d8a1c6c2718a1b0eee2ab226ccc5b04b60d8c53f84e514362ab415584d889cb001c4f483851461138e19683f30196122c53a8c4d0c76137e72782ac89bb101c51844d99ed63c9a26ac1831d760af21f0c3e10789133e1d78a7d0dee1ba437a89cd14f23c4c52141d3875e29f437b86e9139a074c53c44cd8fa22a02263c38d05b913161928e4e897b1bc46b4869504ba30ec5bf8c9303720c421c3c7d302cf0ba41c3405d85520a8c02e80170a0222640b344bb85520a8c1d78a7d034e0a7c00b8a030a0222640b39092870f1cac396869b0a36151c1c384f889631ee452a44558806115224bc2c505822fea242c74f0245032e06584398f7a29521e6c8150fbd0a36346825d05d5032e1b683af14fa27a41be837306fe27344d78a550916280c51889e9079a1744065828d08710a3e2e880cb051a0a3a21cc5d10e2e10e2146c1dd05190f365018a31090a29d45218a031462001c50d8ead14ca1f8c5408ce7168a1fc462c80190799122e3f58a3089131ac419b87c8890b29e40b4847d800e286a197ce9103290246048832f06ad) (ReplayFast.packedGroup 6 0xa02ec0c900b9141e2f0866c8a07178428840058c02001227fc5ff000913ce7da800481db03b4002417182e20012278c509000913b630f800489d31884002417382e600120bcc1790009139e32e800489c3194400244d78c9a0012269c64b0009133e30e80048997186c00244c78c320012262c50d000912ee32c80048967143c00244ad8a0e0012023c021095638fa001c003008d10461b984c4862732bc18942b990e20ae2137c3cf082106a61378d0e834717440d440978e0e025a089c1a30225126626587968923241417c448b8b1a0be223fc38116f911f63748afc815f1c2c057430780560c1a23cc0811f8910262048ea688df102c26342d38e0e0b4a234c70b098504de2e0813688a30e146ee44398e26374a1c9c39309d10ede2e785dc8723361c58a4177896e05da0b6c07702d90a1614282ce86cf15ec16d42ab95be0bca14ec4e104ed094634f8da883e321a416d41eb9f863582035c06b05f104266688d6080db04241d9403786da105c67689e1006e28fc03687d307e23182009c54b002501b620b8763002500de12a88cf04a1008e20b8ced13c2008c51b825506fe26a4009854b0de607c451e402383d6008c14e8a2e804700dc519802314561bbc46f8d6d00da00143b783b6853b27841bf89a9146633b420b8e9307220fc421c406d806e2784519802314561bbc1bf84170696123462c88df172e00143d5858500da030c51f85b103d907ae4f080230d8a0dfc4d48ced082e0db40f5855f096609446f68e9308a20e42128ca13000e28f20f5ca3d006e2784519837f082e001c50981eb147e118c6498605053a28e46f986ac83d701dc00e403793c20dfc4d484170c5600dc68e8a2c82eb17ec002410d8bfa0012011c6c513c20dfc4d48ced082e0db40118053145e00dc08687c3000a16042d280f1145a17440f5410d99da105c4f0837f1352008c1b6817504a204344f08ced06fe26a4029836d06ce027c155882686cf05d4676841704a225dc20b89e1147a001c1b3841514250d9e5ac841683e310540038a1282eb27841bf89a906da105c676836703e2008c086c6c5021a381c2bb8037145e0aac0ba4451839a157c4bb443999da105c12881110b7a3d4c41f8a3f16620012218c60300090bde377848d0fea35fc3b7877105ed05d6029871702ea13cc04f84831812209a213cda5010209441c8c11107220d9a1cfc5af073d0ea61d48d7a86bb0ea41ae441787523e92193c3a9064d0d661d4835886a30ea41a8409b8752026a1e5c3a9079506761d4819c82db0ea40b642e187520b82209c3a91fdd101e1d48f9e87df0ea44c343ed8752367a1f5c3a919f10f861d485d887670ea44eb43af87522a221d5c3a90bb50e761d48aa086630ea450642ff87521fb217dc3a90f7d0be61d48aa685e70ea452642cf875229ba152c3a90bbd0a4e1d489b885170ea454d427787522a4a10cc28b0732015a0ffcbab081218da0fbc9f50c1227aa0cbc491032e323a0d5c39d0db505fe0b285ec82df2a2c15f8a7080ef0ea483a807700da001438d81f703fe1f8c4708a35147a0a7413b816f146e1a3437481ab043228bc0bf87cb066a0a4c57e42198ef22e941f541ab87521ba434688e100da00143e689fb1a6a0c943e587c707aa0f4c3a780cf027e1ec44568263048232645b0854d19821dd20b7c3a904ee1f843f181f70ef205bc31580371d522b9c4fd8d3507e2245c19284e682df0ea413b806d03fe1f8c14e8a3d11c207dc1d28779000a0a943d785810b1228bc7248a2b0f960f1c1ea83d318f20fac10c87430cfa27ec69a882f02de06ac0b284f70bd90a9603681ff0fc60a74152800484ef1f8c13b42a5854a1d0c0b782af89ee17a2152cc79147909de13b89e085271d3c05141ff8fc20eaa0fbc7e3145a1f840368a33053a11420cbc0c30ee905fe40e8a2e82eb1c5c59340778fc601da0aec3a920e9041e3f18034803b007403680050fc21f8c01a8a3c816b311c39589d51522390c4f84035807605d200ec1071c3a105c00e836b05f607fc567867916b605741b2836d1b3a01b400287cd0f721f8405a8c6504aa264c1c886d30d8600d423f833114ba296c52b81751fa61a540518a52820f105c00e8365086201da05ac2610efe0c8c37f8ea90abe0b3c7784035816a16dc75485bd09a61e14562401d882e01b400e83e1077900760368417003a00d417d8107077e109c03b410780da105c00e803505fe3aa417980a120ce05fc03c8515032e041c2d9845708d21b0435d8ff2832f1f9403bc7b9145900d617c82af00ee05fa00ec41700da00741528034803b3dac00e403585261f840cb8ea9006a04643c28016806b36740cb8ea900da00d426b81f6806b1d8c078806d000a33bc01a8a8703ee178c39886950efe2a120fbc7cb078e2d6c3c281c3002d065e0368417032e233c078862b039602d408e838d00da07dc002401d877a00741e2405d8e76017439c439f81ba03421c1c16311690d3e5388f7d0b450d06154841316590aae2e88a2c85030ea451d427d8682181c2f6401b80362f2a0ffc1ff04f909fe1f6829484eb301c533420185aa3d541e041f799de28ba0edc1a307dd065e10083e1159d05d663c8a3282d7048c1a74169848a07dc0068bb281832d2419680c10012076a002c005146102ae14b80aa801f003c40c411f8a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc1e38009034a0c9c20b836d0642094437386ef0dd20aac14e8053060610e40a185130f52078425a425181620dcc76a89f713de09441ae8ba305463e72128c51501620dcc76a89f7025e069420b87eb13d62354004812513ea0a147298d730fe232fc0c1828904a21d8c6e682a3869a1f4a144c7c708fa184c16281ee84a323543a880cf03020f444ef819f8e723dfc256807c825f02c41b988d51daa27dc0978511053a143c4f5819f13de1dc43b789f51ca61f243e58cbf0ea20ec20cfc511053a02c41b98327082e06940048251025e067c3b180fd13ea2ef4151419f80a6174416980ae825f143c058837313ea02c41b98ed513ee27ac56389df11aa00243e487cb0fa61f4465f860503ee184c1fc862b0c72060c1a984ff06ba039e0bc81bf00b903863e883d70cf50026058841701c20dcc77080e1064e02c41b98ed513ee105c0d289f511aa144414e836d06420a4415586f50e86049413482850f8e1f244388613078e039c22d812f120e0d7444a82c5060e0bbc09f800905962cac408412f83c2019c21a40e78d5e1adc34982c5060d038607087e3082d03861288417064e069428781eb033e0ebc1b6851106420a4405880e10eb2241c0f080e706ea1f54315863109d205d46b3859a81c3105c19381a50a1e07ac0cf812f05f20db4288832105220bcc3cb829d0e8602c41ae83cb01c20b6209ec3f907f607ba070cc4f0d6a1b9c375820505160a24402824f04a612ac78e80e102790b661d78b1500360b3a0cfc50f075e105c19381a505f20c840588797162a1f8c0f58da90b860b3c1b8836d0eb2241c0f08375066d04be20b87eb082e1f8c1b68417064e069428880b10f2e0c841488da9075e0bcc14e82f90e8607ac3cf82d9025e067c48383cb0912170c37584c10516258c5e7821b0851067e03c81e106ea1f52097c51106da0c9c0d2841706420a446d482d90b861e7c0f583af05e60a74315863108520a2c375812f173a067c48384e902e910a6402810b0b6d0b6616781eb082e06940588797075e0be458a82d903c2241c1b8c01b06b90b6620b836d03d60d4416c8bd908690b6617c874318e90a46029871719360b64148419f85f214441e58797033e0a720d2c0b111760dc43cb419f8e86122206ec1730cd2069406e84b30009007e2e58053085210ac0ad8017003e067c289443d800e0b6a215c10f0853172c21443b9898a05d21bac3f107e610f478182da866f19c424d42a38e720d720fec1ab1256132c0ba4167898a135c0ba40b18a22105c05887e3142102c619888bb06da02c420b832706421fac50289dd06fe10ac507800713f20a14151843d077210144ff816703fa05cc1ba42a3882e0cc44ee837f11761fac5028a0f050a07740f081fd037e059c0c942858c62182423141fd853a0cc40fe82ab082e0c9c3f58a0513ba10ac50782a306fe331c43888d91c2a048c41c87a11aee0a1429b8bd8854707f415583310dea27743a189070f920d7419b889482cf105c3f58a05141e182414e887111b2277470a8cc7019e21940038763037e1f4c3e8835d08d606e40b383fc850b0a7419881fd055602c420b832706421fac50289dd0856283c00389f906fe331c43888d91c2a048c41c87a11aee033c43285370d021f5400c856707fa1ea40da87091412324c62c835d050a0ef415182a900fa086c25681748a6f2364198862b0c7605d417580fd141110ae14e833103fa0aac45d8417064e0c843f58a0513ba236430283b903a207746bb867d0d0618ec2b38a0f1c2a1f1c66381930e860bac0df8b4d14110ee614e833106da02c420b832706421fac50289dd06fe236421e83f1141e2d145a487890fa6001c4388e150f8e331c0c9828503de1d8c4fc874305d60b7c064840514123c7438486da81630a7419889dd0856283c1e389dd082e2ef41ae80070f961f244fc86050c121d0c78184ad000a05e41dc81bf0e79007e058801e8a5f131439c41fd83fa1ee44ff41fd882e0c9c19888bb06060db438b81f500a60c8414881fd13ba326c77388c30a5d0c0e0fa871706420c0c0a18781015d14be0fa805306421c5c14881fd0b9215dc0578bf5141e0ef400389f88a3f1c5c19080a10aee1fbc0a14515853a14463dc82508a1f1fac20b450d82e600121cbc58111f600643af8adb18160e5a26ac33306fa01b2267c455077d0d9683d8e7306c903b607684fe8997132c267807c89470fe40c144278fd60a021b8c37105250ac671f8f070232114210cc01717123e442134047808e0ac45c040998642086404c449b86a21f5213fc2e904fd109e07683c483c736a40f187b904ed104e31881e487db1ee46d44367969206b218ec29b0fa50ac610d87831b01086e27384bb002d078e3508412838f05d40e38004836f1a543b38b1a83472adc1e1415386660dfc1b38007137502f612d80bc8173052c25180530afa198418e82b105b2086c3d480e102a6152a01bc9e10046105c676837f1352109c011841719da00dc4f0837f13520db42ce80b914561c5c029814b0ba615f47138561093632242e48a2d0346188c57140c383c6133c34540b98046105c6768037146e27841bf89a901720fb437786710fc228fc0db87ab04ba030c26a85098c8e16c462c41b78dde2e5c60a8e8b036e359426a40b9890602e40a58e64884f109c51740038652) (ReplayFast.packedGroup 6 0x1d43f58d85151618c40a5c2831661030e383857d080901d67e089d900521d0c29480c30fd636145458a27041218c46468b310f5e0cac00c876302962a8c17a80c900ba00941618739212609b42808505046a005c0218074829718c4214871d04c9030e0c78191068500b6016844713ee09ec0e789e0817317342be870900a602e40a584f508e201f406183b7179e1c320e7c70904d227744f689f50642134c37a84b50f8e278c04f89a313ea1b143f589eb0c22184c3e48cbf039e1c6c72489e700be31545e580190a9a0d720e7c9ed11aa27c429e84df053621bc06782c50576073c35a44df958e1cac15d82ee89a727744f688d513ea1b1425a87c70f9218140c887eb13d6184465f848d056e0b1470988950d62277c4f887ad0eee14ac727828900fa0ab40b9850d07e211a639a8f6e84f727844fa827b08d1130658981150a95123609182ef10920cb41f989731c9e0244123427b805a0c84384844713ba27dc4f688d513ea1d0c01d874f08ce159c3f589eb03ee18c43e58c4d0cfe062413d402d93c212344f689bf0dee111c4ee89f711aa27d436284b50f8e1f2430283c703221fac6c289eb13be184465f82ef058a00b417189f1055a1ddc1f88289120e05cc72a850c896b27744f689f50d8a1d0c01d87450eee0a244ef8c4b09370fcc74484de891b27844fa848d08d311a43e3448d93da27dc46a89f50e9e11a43e587eb1b0a27ac13d846b8c6230fa234c7eb03ed036e02580da888f27844f68f35137e1bdc4f688d513ea26fc3f58d8513d63b24438840108d21f1c3e48c790c260f1c17783bf005a05cc22389f088d327d43a1803b0eee0a2402e81f711a507660c886b116020b1410140db824604fc41c882303b2036a231c581167e23ec3af8e8b05e20d721e6ceaf1365039e1e68f36813f11a4073809e889326c47578a1c86fb1d7c18842bd8eee0a22148c40105b5039e1908399052102b60c0808707aa241c26987cb01ce0fba026c6e91ae6097470a848d03da160c2c28b610f5e14241758183057a02b465a880106fe0132185ce111ae6385472980070c7a021c59f80cf05d609940d784490b550b962c1858500d2033c43a81af08c20c2a0f6c6e91ae6097470a87b11c221d7c192832b04520bac2d381df03da08441be82e4889b05cc223c90701cd0b2620882c9138110f63f5803688732aac54b89db08662a92215c6ed0df20a2c1d682f2885318e43b587d087f70fec503442387161f6402b8b8a882f05cc7b744058b9a13d20adc39503c203940ad42dd88160b721fdcf7118990d8e10d836287df181427f40f781ee0c4213aca0504ea26c21ebc4b308610d8e1dc8362841f018c10789fe805716746268ac707e618ac01543cb989a1c5464f8a18844f089c35743b19fba01b2107cc4d167a18ac6e88174824b14b4281409b830a2f3c471402d8d1e1d2410786b080571c9406080f1024a026a014c02d005200ac72288d487230e4446a438d9dca27b21c1c17909c213fa1bacd810db6265c24f844c837306e427241f983f2091206bc4a501ae02046cd4373842234da1b8c4e1002d0d8e00b817909fd0d761c1877281970ca406543279872299a170c16b0d01002e005844904c90b660b983be853b2a0c37a8a4482ef05dc2234267895a039c00241eb952e28445148a73154a0cb422e41cf97421cba0d2c8fb0fa218c4533411d96622cfc53340fb895a0012058c23507de1bac5e240af837230a2028c25b00a1019e200825b06c60dac1c6811c804300845688afb00f2140a00fc72f0e561dac27c400980ce007c2878351015e14cc0f58327082e0c8400481a50162027c38b81f50286092c3e88267075102c6057853303d6019c0588763003e143c1a887d08163019c00f850f015e14cc0f580b101f60d743cb82d905f103ee28780af0a66019c20b82f9003e0d441d781eb059e1e5c58a8009034a0494058832705c21c4414e8871187e385409e8b44815f019c17c8067082e0694058801f0fc607ac09287eb059e18f41d78609197e03ea00fc4170fc6105c3f58067082e0c9c0d28009003e02bc168828b05f207ac3cb8b1501620ebc0e782e10e220a743f88871198e137465f81ad1c2a048a18cc4b30e710c1e5b18c990906121c0d780b709662adc22b430385f22c54043863110e21fc43138cbf00320c62170c32109c5073e1d782f90ec606fc3bd800703ba043c16d84550606073c0bc863105c10c0e31582e085a30c8438487eb054734bc2958d0308cd02be03381a5064e105c0f183030fd60ebc18382f9015e0b442a5878318f2043c202821b05450b4620b832706060c1c384830105a211540b08c2102f502be0ee80ae86a71e5c1a6c00705f10c0e03382f900ce0a2c0f1835d003e0bcc3cb830307da09da181c6950dd6122200fc327082e0c840338797001206941b6809f0e2e0c0c0fa834d0286338c3d4842304962fd428f857905f2007c7738007077a0b6a00fc71708721ee403e81e1003d0d360ee842a866f131422a430780ce0b2e17c843d0f2d0aae72c82da854705e40e74289804a032439c84c5096612b422a801704a33c0c20741c98a961b6a097c78b0a5d02be38481c880cf094420b80b1034a0dcc193812f078e0c840048709015e05840338c32815f1e043d485530db5027e057809f0a3d0946058837313de)) (q (ReplayFast.packedGroup 6 0x51442e80cf150629a47b88019061a01d417e8585040e01bc06c8dcb02622d3c5fd82c680eb1d7c5a08ed080d71d0c15e803a80531fac6c2800b005a01d403582fb075a025417d83ad015e1f1c30287c907aa0f4c362802901fe051409f8069019e080c42988b310e622140b781870d6222543d682a709620cfc06a81ef05be0b8c031836313a9061e108820b1cbe061c0c4c2bd06c61d6448384030552105a0c3c42f13aa1aac22d8429003e13e414a876d15e905be7c08c62815f1d0c01d82bd00c501ae6c282fb001600b403589d91f82289c057848b105a059615e890709d2047e74e8362815f289c4848743057a2a8c3a382090146293c762804b92120c940658a0f10b63abc4dd804b17f60b0c6e540a38e0e06a203ac7eb1b0a002c01686c500ea385405187c70f92064405786f5005203fc1af80cf028a035c456885d139608447418dcb05c612c402581ee81ff21c474089ce81af1bd43e487c7032238541af80cf027e18d469580cb01ae1ac4206833e81af2f2c5a282f104160bf407f875f047502be3e487c70322385406b86f711a2272c4e780af10e2033c43b811d0d6a1eac3488ada823b082c3528115866a0bf43d840d78f921f1c0c88e150052035c4e582111d020e2463140d78f921f1c0c88e15015e1adc44d86af04160cd44e787ab0d2221c45a28bcb0ebe0964178823a815f0644292835f027e18d44398c25023d028e70a86c50e8600ec3a2874f0eee0a2450e8a191f8e41644e18b19187e2f2c00c86f7028a04fc426885d116621cc6e584b10ee600340f78b4f02622da203ac7eb1b0a002c01686c51f8229c47be87d100321f54018848b0f561a3c3af8b4106b900c63b18a2712121d0c1448aa30e8e1dac10487af064a0df2005c00b146a00c40058709152e2a5419087eb1506013e318804e801700c40058aab02da00ec8068aab18f22a32005c00b006200b405182ff0ce20bec05780750b7e020447080d3945628e437a830881031c2432d87771a5e3f7c6108f1d010204542db40af9c2a021c06b87c711c228bc30680d30b0223ec59f80af07ed035e3a280d38d8a012451740a3801600b401887eb05f61c2419080a30dea034c1d6829d018631e2069c3211e6a1c240d2811d0f9e013c13a809f1489028e1908f350e121fac70a80870d8a0bec01480a3075a030c3e387c918f2154430683c7140a0c24091832508220a7c54381ad09d61ddc7ef8aad0a7e0c0405d40c38e860a8c01d40a3834a04743e7804f06120124533404f98f218243a180e08093160431e88fb16821d7c00c835c801728f4018800b0dea293c3f58048801700c479a8a0f005a104414f8325009e1c2448486c50fd62a2c3188b31191a31341f8900b0ec6002c5388301184202dc0248a4f1a26030c051860b0cfa06240c3833c81871c243b18c210d8a084c60c8e2115460d741e38fdf0a7e02ee207801681470c4c0ac80cf035a20d4153854902ca1ac4105827c80172cc43188581057e028c5a0800b072d028e22e8462809f00c4016804f147901d638485cd0afa19842a284c101ad013e3a18f35141e1fac5458631064a0c843848909191a1d8c3d4829f189a159c0248a4f1a2619ec104860b04260fdc17a404995163cd450782fb013e26ec20c83ad14e100c60168031152e012451a8a950fd631e45414049946a2a5401d87430eee1ce427b80870e3623e436287eb150618243188c8d0c4e2cc42f68019027606c40ea835c806300b417d8031155624344ed81090422021c70a8e81028a04fc42e88730092390c3e386b718f2318c6e587ad0c0a1164546804b162226f4069847a809328fc55589db1d062a943bb87430e7213dc7408e15121a021c0918803028a217406782111b960124528804f1c921fac2108a73151a0a9c05140499d0238540438159106a04fc00382111d8a012c065800316220cec13187c51ced00c601680750062012437b90a918f2273a024c6c50f8e182402490a9139d01263e3860f195e183470a813f10e6051442e884d019e048c1088e43001a0b8c3d582a7053e2da40d680bb0c82329c3e8403180ea00b403589d91f82122c35b87ab0f5a20b43478459162238840248a3d01a62764018818c8093149428c845f0bd2293c31e8e4914e100c61e3806b13b21b1417d82b70792185c1608233144e08d413980310092030c5458631191a2cc400c83f102de283c14f835d0a9239e42f8416f8eee3cdc372836b09063f240e18f1d02dd030e36286710c46030c2cd8a4f08c60dba0c6c18d12120514431828707b101d60168075039e051c36280290ea21d3c043813f10e6051442e884d138a00342088236839f01d451e418f80ca149c294851d0d6639143d586930d2239dc2f78833017606ca03ac02d0d8a063c03a8029039e1d443a780870592048c11b89c1053e06b43f589cf0c1234fa11bc751010e1d3c0a2885d061a04fc439884d02461d14108800d04da235c14f82370f8a06b4131864104d5073e01486c51f82283c192829f0fd6361454582090c621d1c2938529127a09aa0c7c06b0dee0254351803b0e9e234472487eb1396028c4e74075869600b4362802900ea021c3a287510e9e001c0a2813f109a217443588b310e600343f589cf0c622cc42588b42801b0844171830d04da092400680030d262fec1fa40758696) (q (ReplayFast.packedGroup 6 0x29c41a7875f045101361f8811a805b1f84016404b809632d43d781ec8097394c70a804c805b3784016800b05f61fac04086e900c228fc37486710096131c4f080070612284c51c8383089a13fc31584d70faa107c00b404b8dd21a3412e81330ce201c44f08a130612012c0438a39145e0bac0d38643053e06fc6f989fb068211e2040c7eb001628da038c08107a201c2040ce130dd21a3412e8e5305d6088446540758d1a1ba44848163032a22ac06587b11dea098c10580ef15f901be4848163032a22ac0658ef50ea900b68068de11dba00b40058efb00c20bec3f58a3700de271470a800715f21d0c50980ad051a069c14f81bf13f603247f4847880df394c70a8671138a08442d08a2f009b1a3402682e503d9012e34685810f620cac185403181ee2cfa016cde1001619c4016803b188e3bec72188d106122752016c03b001627dc4f789f1137e3b7c7b387d1016a08f411c8eed124e1f2457a87d3074e0682014caa3153a2be43a38d8f12120294220804b00e5006e51389090096063c104400b8052006c005853300ee041a014c7e10015006e380800a802718f4603400b805a0bec005801315562a5c486801b151a00a452886f5000e38546638a2900621c240b686fd154a31cc508868f060a225422d8a3f064a1ec40678205041602640d78235018a024a018caab152e385437a890d13b610e41088e81028a217451f8dcb01ba15c2014c01300362a344868a97155600b417d84b7005209a40b686fd075a00ec5528a1114e639643e4868f064a0f4c1ea83bb0f622f6c51f85850c22027c01380cf05ca26f47c38865035e04746c883ff05da0ba40fd40298026006c546890d152e2aac005802d13b604247e882111c2a331c740813f10e6318c03582fe80374034009c01b146a00c400d800b00ea0bfc38482fb005a131c00983830a96022403780910052020448381ab0a190246338839101a5022617d84c70706152c38480b90b9a15f404484d7002e094c18b87a900de06745c38efc80271c2417d8dbf002603ac2ea877708e6020459981fc810316fc0404013817217342be801308e62ccc044c4c70d160c3c27f40138b9a15f42638255002613840de868a80eb006c51e406f898e0e0c0094031803628d400d800b05fe19c40168a3d0062051c3e38caf1c2a1f244e28e8106bd00c617d84c70e8600ec014800700c500a63bb812f06320094064837101d9006e005802d05f600a401888f9152a1c241908f35140e1fac541801b075a030c3e48e5907a60f5450f87c7197e104430286110312048c0468a9080371fac5418f35140e2a5447c86c514d23dc41fd8bcb01121f24629801b187e0f4c3e38b4508220d74308813d0a9a18ca018c029001600b401887eb05f61c24190806f075a030c03a82fb075a167479a87091c2a1f1c4388cc70c0a02441928cbf08222c5c06781230306023431c87d10ec60c0461080b7054e1ec440d84450d5e1bd41b48189149502463e38605198e21c470a800711b2106c4fe80cf03121bd44278b8f1416400434788950852116c68a87290416007c3b6829480eb23d414e87c70c0a0c242a88189150d01be79a87eb0722001c70a80890f8e1f2430283d500de21c4067812300ea024465f841103de060c046863916921f441f8854d0c66286453682bd0eb2241c286817308d1024650080d713f901d600380890f920f5479a83910246033c1e38269096e027c0138075197e10440f78183011a18e45a487d107e215343198a1914da0af416c890680eb13bc4d287d50032364411d406f8fd6001c04487c90f8e385479a83910d8a2814533835f08220a7c28d852500ea0a74522830903b2148454387ab0906097c03740759e6a28141928709013e26c457080f900ea0d6c0f98a8681133cd419087090e8600ec035852b025e119c50e8a1920b2312c4fc857f17962d1404f83ca806300b400580290fd609a417d8a8b1e6a283c0188089075a293c37a8411197e1b140488a2702ca20b455186b10d5e3064214820b08b6117c0d6885111020a5400f409187e625cc5a48091065d02260058029005a1fac0188f35141e2a2c0448a4f0dea104465f87430b3a0c94384890904d21b140518a27057a2a8c3a384290412023c102820b109a02641238253049e024c1ab821b01e20fc42de84ab02f63c72051c411158e0fcc5a482ad0182060c60c8747175a033a044c0a305f500c60168f35141e0c94190870915160bec5388f7d189a289c62984110fa21d8c0188089013e293c69580dd0dea02ba06ec2bd0eb2241c78184e903c20372057c909105a2a8c35887b10852082c2c2831e811329c450789bb092211dc62a40318fa21d8c5a28a2712121d0c01882bd0f5203841098aa30ace14a414d86810316033a03ac68f15ea1ad4397876b041609fa037ccaf0ebe2d0415681ad0622385c113402985f6002c0168029152a27443f58d85143e01ac04480950df60eb45418a9511f229a47b88bcb0f920f4c1ea87c70032184403a80cf02b20bf42c2882500de03641638b4f0a9a049c2d44089952a01ac54188f90f8e181430886130f920f4c0a2885d015e0eb45238189152204c4044829f01fe0c34503833917f60f32098ca950f920f4c3e386130c2223e421481d301520e1c76840ff9d6a0a7c23f83cd140d02be47c8159104a) (ReplayFast.packedGroup 6 0x91401d8b6f1dda112c25c8494814b161c30484fb0bd9023e3ea83f1014501d63d78b1100ea15b2043c02d0dd2002c030868d0266001c729825d1ae6012c663828d0c763ad465f87d5036a01c409f884b0f62032c046808704d207e45b7848705c1021e17d87d507e20184043808f014711340f4809f89da1d64133408f8076390c216408d8c121072043c13f0196312c72f8d6b1d8a0b1c4d3407199261f5423286810c1205ac62c8a6d14022864226807080971ba46b98e53000e1a340998309143a2a1c00f804b196a1ec41468145019e069c14f8853037e281414c8449080201d44e7806f87160d043ca806f002d01d610886891b1e108422281ae80971ba40038a1d0d1a04cc1928a0500960f5404387cb089a1814367836280970c945028007143a10046b98e530dd20a3409f8145034e032c42e81bf087e0c3455681170da60dac1b989ce803f1a34374804b14cd006e007800d0dd21a340168133001601844fb89eb04ba35cc00d87af00be167400f84c90c26277c0c987cb078e11ac2268f370cd2277474481ad02be01d44208d6304d2085435984450b1602dc0f2808989660206315843080eb27743d789bf093208fc1ad844b018a162a02fc6e90d1a097472989eb0266017c4f38c3f051a01a475a85091c99006e01689eb13ee0034374800b00c2003c00d801f0992184c4ef81930f960f1c73d8065889a0efc0a684550436009e2628430803f27ac4fb86e90d1a04cc146863b197a1f444ef8ba31ca627ac374828d05de32fc3e589dd0c0a07dc1b1844d0d9d006e4f586e90d1a04cc02f89e7187e1d7c146400d801e002c54f82fb001600b44f7801b150a009c006817d0b823bec0038a210f5e007c00c80391c9e282201cc38b0802321424e8794803f002c01689ef0036167470a88fd150a21c46638159004e00343738efb0642013c6b180070dee033c5c7884f024622bc4248247052a007c2588038803f1eac3a2872f089e007a01cca2111fa048c43388290f5e02341568c0115320fc41fe844d06b603140818b4f024e0efc1e38592801b23f44388e15198e04fc43980cf105e048c4578859109205640038a210b3a00344e9803900ca1044504838b08023abc3ca89b50da610fc078858b017e37fc09a83c703a21f7a032ce1511fa21c46638159000e048c45780cf105e00e46b18b8f109e1eac14a806509621d146388895003e05dc17340659c2a23f44388cc702b2001c09188af019e20bc01c8d631092216409f8873001a091c43388290f5e1eac04682ad18020ff41ad80c50206162c1d08d3f169e1abc09387c5067900e63188c8d1b6e162430480190ee615242fc817e801b1eac1088433001a372c72188d705c612c401c87c51a7d009e005802d13de006c0138a848053050c1258314804f009c77d88fd000e21c46638e15144204fc03287b1188e1a8c3e38c790c0a047a013c8fd000e21c46638e151442048c067813f115e009c4e9802900ca1ec4623868f054e113425880730c5618e42188c01095a10448498a0880e71f446f98763016e12cc3a084310552086a032c8fd064a032c504843f071610043ca40298c6236dc30484b104d5009e4388e15198e04fc4398123115e216442480cf042210cc00682e316d212c419287b1054e03540f7401b91fa2a147bd8a6b187e21c470a8019027e033c439801b0f561ebc2c182fd0416000c19d80270dea0b1c2308d3f0f8a1ad2013c7af187e385443880cf05fa082c19d85810f560514459801905ca035c44a84b10f8a08b200dc75f1f99003e016800b05f627d454e8a8b15561ba4346825d12ce006c014859d00e61ebc77a8081074a009c03a8a0f1d12057c0b1808f1ac62214429829501121c6c226800f1dda11142c580bf018a0cf408d83c707e219a41e080b7055212cc10d8430801f1ba4346825d12ce1ebc74481631156057c6b18861104a3bd4484875500ca2c0429183d9067a02fc2b6800f0896392c33d8b630123049c3e7811a81132aac5518fb3014a112c5d94075953a0e2c2008ded1e022d7c3ca80b3043608d408c8fbf1ece005c7d985910785009e37487af1dea09a44b3868d04ba2a2c64a8631166201d475a8cbf036a283c1c58eaf1e0226ec11a813905ae37143408b6f097e009a040ca9d0dd201cc3d78ef512ce1a3412e8a8b144e32f40af808f106a214c0408a0f201625cc3928b7f166209040554081953a1ba4346825d12ce2a2c65e808f10a6057c03987af1dea1674134834b01021c6c03a8d6303be0a5c241844b17e6162c4dd80bf018e03146ff8135076a0f1c0e883f10fbd01d62c3807481032a7412e81951096058c4428aa31f6632540b48bc480e72a743468cfd0f62289c1928a0f071610043ca8ded1e022d7c11a81191ece005c3b18fb300df0f0c22c85d7156d00a655586e912ce1a3412e8a8b121229c46568b45154600a42c085830b0a01bc513844d00e2283c62980a7127e2dba038c34b08ca181407d909280df1ba44b3868d04ba242465e82230376082c23e86b30a4e01ba014c68d0f623844195807080372aac0058a9d0dd200b44b3868d04ba2a2c4fa890905f627647e0848b1b0a3e8c58f87430a4e08243d7832506520cac50780710052006c226909309da099a00dc9090a4e082419587af0c622cc41328443003601ca038caab1212)))) (q (q (ReplayFast.packedGroup 6 0x298201cccc71b8e0c1401c404d8c6218240a5402d8f72000a010c75709c5002e5bf8c9303722f12001c00b0006109a005c00302ba0bfc00182fb00161e5c010802d1ac20d443e8876305f60be41d782cf004e0b6c3cb8041001a0e743738277162a02a40d38c5306623cd403383b30df20dd4179402d859e35841d78277051600941a682db06a235841d782f9162a00343ea83f1198e007a010c00300160b3c1a88d61075e09dc17d8021004e0b6c17c827710e21e5c17d82cf008200341ce8c19162a331c067802d06623cd474183b280830be43a181e300d61ddc3048581055e1ce2013cd61189a361479a833080431e5c17c828b059600840068025995a0e72006c7c718f21814006402185f21d3c3a881e3162a331c0678021066213743f88c53030500866638401003f1d141d280270145002e001827705f60094005842b0765002e00182fb04ee0094005828b075e358400f82db00420e743cb8f3506620be458a8e1510e2331c01cc0cf005b32fc05487d10fa618e425140218dce1ddc697801b170610ac180845500420ecc1908fdf0a56094478e401f80060d4a005cd61075e1e5c37586ed05e60ecc2e0800b073a0b2c17982f9162a38544388cc702461fc46498b7f0c7600e40d683f90661002e3cb82f900160b2c63c801a80171bac17c800705b6006c31882f90c122c543a78751198e002c00f40298da6102473940278c621fc400c8028803f1fc400c801e804b000c1d7827705f6009c145802503c60e74016800304ee1e5c17c82fb17b631e43028895040a08441d98709075a0264129824f043613fc0ba80ed02f23f3a016c0030f2e0aac17c402580060bec13b802705160ebc17c8041003631e41d782f90c121ddc7248743005a0324012805d174a012e79b82010dca1b8479d8f1d08aa103a020c003059500b619087090185009e6b083af05f21b1401381e3073a0ea463c868d17b61814649862b02ea13dc3944027875e1e5c17c82cb0036009c63c40298c621f543a787510c1201a40058885035a32fc0d880a50839009e17c8743075e18246b086c50f960f1c181833108023abc79b8c8b077a205415487df04c20dac79e8117037e068c00b401f8faa05ac0f381ac8037028c22684550976009a005c7510909000e0018a350fc6000c51a87eb0015003622680a3066e0012005c003146a000c5418a95152e002c54789ed11f20bec0068f7114d22f2c7c18765000e287c3ea83f10146160403f400d80062a0c54a8a97001600343738efb0642013c0018a97152a002c5478a8305f600343738efb0f4e00a43f889ed000e287c4d986f10b3a23e400d801f001e1eac3d686c7140e3a14079835a805317041908053073207d414781210051007e0018a83152a002c54789ed05f6001c50f809f089a003c7818a071e421ec43998a95198e1fc426e8e89035a057c76888211082358c30882170f8e2da405f80d91c96049c02683be801b000c54a8a9700162a3c4f688f9198e003463c8627192a04ec2918962801b000c54b8a9500162a3c3f889ed000e287c17d859d11f2006c04f844d001e3c0c3348a071e42003426e8e890d2e1a640d681bb016e0224039401b952a2a5c5b28a9100761f4431d8130801f027c2269092801b000c54a800b151e27b45038f210e7e2a543d887f109ba3a240af8d63035a21044108cc71da218443e38523001a085c5b480bf01b2162c225867b1c960244366400d808219ea001c00b005a000c299800d153a2a1430480770325003600180770dd23b54299802d001601840068a3d0fc6000a006c03b18f20c2454340038016000c51b8003005a002c3748061147e278451e86e90d1a09740998e53001e0a3475a800d003e18ec3408a2f0a1205aa006c00d001f331c519400d94661ba434681331ca601a4442814510a604fc411828d053e033c003896704ba18ec3e887d5192628e450989fb0ec60fc40d882991be6003403a80a5138a11341a083bf1c46076c1b1400d800e284c4fd87b1011a032c226843f068a04aa001c02d00160bec007800d0dd21a3403081330036001c0258a8d1452331c43880cf00de29cc001843b0d621f2410581148007051445980cf027e1ba4346871b00e2160417282fd089a027c001909300b62842038c7b1161e065c065406f8dd221c4663800714521a34099806100e2021c04589db011e2844200806f170a2a9411a87691ecd023e660824306b1022e34682111121021e34686e90f6204cc663887100d222140a288b310d6214c09f8873019e001c043843b154a31cc3588c79088a118410581b7045d021e34686e90f6216744118a290e360a6403a89db00de284404383f108aa0d5c08d853f048203143ba87f30365021e374808707fe0d5c12082630145021e38d8b090d1a069c04581bf0eea2ab43668c990896125413181af060e02dc48384b309d21432037c4010da604640df806e80e30c9450884010dd20184346813f028a048c06588b3087e04a44ed84390422224421f86e900e206b42478b6f16c608d43b1836b155a045a038c71b034e022c0df8775155a0d6408b8ea480971ba4003868d0266002c030802d05f6394c12e8d730096331c146813f028a01a40ac80cf0c763ad465f882310962c2442988850faa324c14c81b5036201c42ce808700ea018c0528d63011e) (q (ReplayFast.packedGroup 6 0xfc383801900a600f47e9802b0082011c3dd804b14c622744ff402b8006006401f8053007a00fc5318a1713fe1c944d580f50055014e016804f8006013c04b804d07561c1c0c9803b0c0a0024261805505a6114400a823109fd013e0018707070a02f469781010106127c0218450809b000c3838385017a12947a2800317060ac2025ca7314ce29a450081c11c2632f443884c907e6393c0918366808f26f44d889a5165626b2020ca29134e41644fc8a190fa22f7c62a876309060fa449f403f808200fc51e4041805a007c03b803f0fc2007c01a8532807f1f8c00f4039801e287c01bc13305dd007e00187bb003d00be137831c8037003c00d402d8f76000a014c01914c5009e1f8840b0faa18ac1dc40258032298200fc01f00470064516401f8fd60064530801f003203a200fc01914c6006452c8019142e018452d8e1300e2295a00dc609082500663de8002801f0ccc001400d87ba2fda005c04b0552038a004cc7914ad001e1c18167002d000e0038281000600dc003c7eb0006003c3f1800b0006001c0048f3500da1e5c1bd829306da003437f801905b611bc78680bd0f02342c25483228033002c001800700123cd43cb81051ac100360058d610006001c0048f3500da1e5c1bd8293075e0be41a5836d05f609dc1f58211004e0b6c757846f1e023c34167878104b6342c02084a9001a1b6c1ce86e71129002e003800300123cd426a8ed50006001c0048f3509aa27ac4fa806d07020ec41b68d8513be27dc2378f011e1a1e0412d8d0b0952025c191809505f627b414280dd09e201ac576842e800f001c3f080030016003e011828080171f8c003c00b05021fac003400b8032001e005801b1ac20ebc16783ed0f2e000c145800905f60a0417c800705b600941a5800f0b02023200dc00b003627bc4fb8d9313ea235402f401b80061354011801b0f720d54029401b800613541bf800b0046002417d8029003626b44d889bd137626d446689b30c6a1a3437487d509120fc40a98c3f003e00ea014c17d00522a5c5558a9f151a2944539868d000e237c2448a29001e10ea014c17d06fe0d2c014802d1f1e00ec623848880533df45388a9d0052293a016c71b000e00b45108a6b1492118c007402d869600b4007804d064e2912016ca1920b22854014c50905ed006e38b828e8017002c213800b003310f4001400b80160fb400583af1ac21e5c001800906da0bec13b802d05260dec1d98281007200fc00d82f3003200a4780802f0162016c1ce401b8e2e011c2e08137160a16d42bb801a807f04a41a6829080731e5c001829305020dec1d982f90012001c16d8401005201a409484bb09e23c0c2768174805b0db468e8bf30abe00b47618506805b347410d828102223abc0ff82da8017000c011800b007e0ec43888321005a00e44fb89f5009e27aa01cc02d0006008c01f83b10642002c388837f137a26c402789ba805b000c1b68009001600fc1d88023064201d438887b9005a015c1528e8f043616d42db81191f7900b6001800900460ec4037836d064201d4023802d0232045c01c84f10812005a03ac24d043d00b6016821b0b7901be200806e808f1274250840b025100fe0058003004600241b681111d5e00b402389f713ea27ac76487110642013c01f4047800600240118eaf022200b4023800b06da135401f8a5714c2000c004834b000e0134514403f807e0c843888111043616f4686840b0ac2129c2a987a90eba05c41cf400b801601d446a89f713ea27ac0fb841280eb000c17d80470762008c004836d06fe26cc4de89b50dd2054c017840100523c040948235178a26dc02dc1bf0a16253c1ef806880370464283400b85f6000c01180090696016c46a89f713da27d4575838d13d627bc09987f100e2277c005801b13e101c62648cbd0519016e17d80470006008c1bf89b3137626d434686e90912054c00d803a808f000c011800906da095a016c02300122eac0ff84d513bd000e01687e3000500e624e8c9c805f10540174003800600b60168a2c8043272425e8a5c80071fac001401985f21824203400385fe000c0168a568007000c0168a608007016c362802d0006000453140038006016c0108019007200b437f804714c627940018a5d14a623a45e58635168a1d8c0548323036a3282023cb83008e115410c809d09ce01c201cc6ff0eee06143ab82890e7208ac5bd86c3156e049200cc0211b0a018a000c6090c620a143e880190f1234fc000835d03a60792010c05b005a298c00183210dfe013c0108355007101c65c18455002e05e421884ff0226332201cc03913be13240a4807080732c640a4803880430c8437f87770eae119c010828901361b0c2688ba880e30e4401c89df13ba27c465e8ac709b20c141fb4039800e27e401c8a2280431bfc3bb802080b700b46d4802d145a00b4531805b1b0a00b400189e514c223a452b8a5b142e27243788cc7097a1fc452e807113fe3f8c26e829f041a024c0c180cf059a20dc30882710f8e392c09681d680e30d2c026807080b70bfc016835500b501c63ab8401089a01c41e287630e6e02043e840738c56019a038c44d211e1cec39c819f06320aa426283df017501be014806902523c0c27884a708da115a034c4011d5e039a033c44d08621314267405b805a014e4f28063000e) (ReplayFast.packedGroup 6 0xec00083a50f8e1f240998b01032200aa001c0190066000c0038001074a26ac5318a590636296c529849312ce004c0184003804600042268007003200cc017802900ce3cdc001862b07e21f544ff89db153e26f4539823f010900ce0118001003200543f5801a805f007c011400f801e036a015c00f05dd000e564800280530f6c001400980760022002c4cb000a000a013c9c90dee2962002c44d00090036007868f0f8e064400083a5195e2c0401b400780061ef40068a2c800b001400384ad06c1003600187bb00061ef45308003003e1f8c3de800d012a1fac00083a5004e005e00b801b91d2006c5314027801e00ec0c98e71095e2964520819114ba1a3c0998bc105dd00360018001003e0e543de83db007a10041f180971df6009c0068c8b120e0e6c0198140804f003c0308001074a00ec0c98c470f9229645808191006d007e00180010f7a0d5200bc00300020f6c2268ac914c60fc403987d4802b000c1ed80648003008c3f18000802327241c089aa8003008c3f58017002a00040f880110032010c1c789ff06ee2f2200bc7eb0002005401780150022007c0168027006a0c84000836d00320f8401c8a63002e1d8c2a587d307e23d8c6194017803e00b4013801900020db400a801107c200e401a803b14c600fc00b85310a7600a40ee804102aa3da40e58044805300fc00f802d004e0064000836d002a00441f0803914c6005c29d85310e1200a426d8041005500a6001803f003e00b4013801900020db400a801107c200e401a803b14c6005c29d85310e1200a406f802b1ed20024002402b800605540ab8437069209e436e4017807e0c8400f87090f5214d4015802701fa00041b68029002a004400c83e1007201ec1598079005a00d401d801703ba01040aa8f6904620116004810c808300d401d8009038d005e384801704a6396c2ab83f11e2222a41d187d4807f000c00f802d002a0044013800106da00641f0803900521c241f2803f1c5a1d841c98629044a114c04c814f04a610d421281ab07e207340e2810d14a62cfc0f5403f80060f9419087a90afe02844a382b516ea0784343807c8073000c190870905a2241c07281e107ce05547ef8474806b2aac8058f7d0fa9009e0018015007a0064000801500a100463f580030f76000c0008015004e010c0208cd9007a016400f836d071e07c436280191b72011c315863b0c7223a400880350e361ddc01f803906ba12cc25682df002e0774087815101ca0d1c483804b0e7501064ec8377141d009e0008015004e00be00c805080571e042ba87a8804f007c3f5801914c61c24013810f02160722013c00106da00a40138a608053000c127821c804f000c0168321008a1c24061802702c200a42558301201216f2014c00301be034400484f2804f1c245c1401580461fac01480030f7600645308019003e00bc79a8001009a00ac029804f142e011c47484c910e2384c0918015169200440138040802b000c1f88223165e14fc69f801504620fba026c019003e00bc000836d012e23a400d804d0faa000c3158f35012e01641f0815b05ba1e045a380550aba30bc1d1803909990156001862b02b62d1c16e805502ae342c30a84f108610156001862b01be033425484f109fa18a41d1404d800600041b682dd07e22bbc597825b009a342a00dc01b14ad0136254853f09e2115c71784810082145c031826f1ce100be00c8a63003e00041b6805700b6015400f8057000200641b6805b005601341528047005e0fc47948c850fa900be001836515de2cbc017825b022d0136026801e80b7000c6868b47118e04441f887d50c563c6202bc7091e8a0c84211405593b20e044dd405393a20e044d9405193fe0de44d54047850a006c1c088d08087273c1bb8a04806b2fac01a87d2807310c401c8174807f12ec2628431077200e60cc894e806b18e415c402f897631aa015c9cf070226c2008c03b0992064c3e48a6314ba18441e78cbd11d20042000c001004900460678221063900060168011005614cc00087e1006900ae00c80110a6600040214011804600040158051012a00e401f80190022025401d804700761f241e783d1095e298c52c8a5d0d1e07645808429197a00bc0674051807e1c2400c802b0986014452c86f51481014601f82690032000401d802b0d8a00e43e483d1079e003c01d87c9095e29744ff8a6314b22904627845f091900e601d84af03261f240c88a23143e1a3c58080388003000401140478fd60022000c0190fc6011c3f5803f0d8a298c0008a56808f006451685330e3600ac01f80470032015402b802714c600fc36289ff00a6285a013c0030eb20f943ad89070e86016429983850fd60f8453187c702b61814028839b004e066c21a4057808e00ac01f80550eee1ce439d80411ba20b543724055808e00ac01f80190baa05b416887430f8e1814015820f007d011e01f8047007e0064299871b0d8a018c4ff8a6300a70cb424d404b80060f941ca834901be0394150404780060064299838500821d0c3e3860514c6009c3cf8b8306c901060018385008204bc16e404380761f94004404180060e14097840b08a22bbc83d8365002a096c00b804303960f5a015c0230fd6000c015853300ee010400487bb00750106020802b00ee14cc3dc803480831f8c015c2ff0006))) (q (ReplayFast.packedGroup 2 0x1ddc003801900020054724801b148219c40088a6311d226ac4e4800b0e86241c3e487c70302183424b800e801700a402e80c90015000e0018077007600bc00380010006007466c87c900c214cc3e3860f0c1a0e94009802b13a22a3c503823f0c2d000e0178003003200041d28a630042296a009c061188e) (q (ReplayFast.packedGroup 1 0x1dc3f080088003008c00c800100761f2452e800d14b1000600180190d8a000438d87771efe001c005800514c60124529400b8032005a003c01f0006) (ReplayFast.packedGroup 0 0x80191b510006016802f000200640134001805a009400c80010a66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  intro h32 h42 h44 h58 h59 h61 h120 h122 h126 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z4067,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1561,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z286 7),Z3663,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z4139,Z986,Z986⟩,Z1745,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z495,Z3929,Z495,Z495⟩,(R u71 Z1153 71),Z1881,Z2676⟩,⟨⟨Z633,Z3997,Z633,Z633⟩,Z1395,(R u57 Z2076 57),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4084,Z876,Z876⟩,Z1581,Z2362⟩,⟨⟨(R u71 Z313 71),Z3757,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1777,Z2541⟩,⟨⟨Z525,Z3947,Z525,Z525⟩,(R u120 Z1207 120),(R u6 Z1920 6),Z2707⟩,⟨⟨(R u70 Z677 70),Z4015,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1426,Z2185,(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,(R Z4102 u42 42),Z913,Z913⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨(R u1 Z379 1),Z3897,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),Z1811,(R u122 Z2584 122)⟩,⟨⟨Z556,Z3963,Z556,Z556⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1965 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4033,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2251,Z3052⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3602,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,(R (R Z4121 u42 42) u126 126),Z947,Z947⟩,(R Z1715 u42 42),Z2424⟩,⟨⟨Z451,(R Z3913 u32 32),Z451,Z451⟩,(R u7 Z1116 7),Z1837,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z596,Z3981,Z596,Z596⟩,Z1365,(R u71 Z2003 71),(R Z2804 u126 126)⟩,⟨⟨Z777,(R Z4050 u32 32),Z777,Z777⟩,Z1512,Z2276,(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z4071,Z849,Z849⟩,Z1565,Z2332⟩,⟨⟨(R u7 Z295 7),Z3690,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4144,Z999,Z999⟩,Z1751,(R u128 Z2473 128)⟩,⟨⟨Z503,(R Z3935 u126 126),Z503,Z503⟩,Z1163,Z1889,(R u120 Z2680 120)⟩,⟨⟨(R u6 Z647 6),Z4001,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1404,(R u57 Z2083 57),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3424,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z4089,Z889,Z889⟩,(R u128 Z1620 128),(R Z2381 u126 126)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3816,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4166,Z1045,Z1045⟩,Z1784,Z2548⟩,⟨⟨Z529,Z3951,Z529,Z529⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),(R Z4019 u32 32),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1431,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z924,Z4107,Z924,Z924⟩,(R u1 Z1653 1),Z2404⟩,⟨⟨(R Z391 u137 137),Z3901,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1077 6),(R Z1822 u164 164),Z2606⟩,⟨⟨Z560,Z3967,Z560,Z560⟩,(R Z1316 u89 89),(R u7 Z1974 7),Z2760⟩,⟨⟨(R u71 Z729 71),(R Z4037 u42 42),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2257,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4125,Z951,Z951⟩,Z1722,Z2430⟩,⟨⟨Z463,(R Z3917 u42 42),Z463,Z463⟩,(R u7 Z1124 7),Z1843,Z2649⟩,⟨⟨(R Z604 u5 5),Z3985,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1373 u123 123),Z2013,Z2819⟩,⟨⟨Z787,Z4054,Z787,Z787⟩,(R Z1529 u126 126),(R (R Z2297 u61 61) u173 173),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z4076,Z860,Z860⟩,Z1570,Z2343⟩,⟨⟨(R u71 Z301 71),Z3701,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4148,Z1003,Z1003⟩,Z1760,(R u57 Z2496 57)⟩,⟨⟨Z510,Z3939,Z510,Z510⟩,Z1191,(R Z1900 u69 69),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z653 6),Z4005,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1409,(R u122 Z2157 122),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,(R Z4093 u32 32),Z896,Z896⟩,(R u128 Z1626 128),Z2385⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1054 u69 69),Z1795,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z538,Z3955,Z538,Z538⟩,(R u57 Z1235 57),(R u70 Z1941 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z4024,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1451 u61 61) u157 157),Z2205,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z164,Z3519,Z164,Z164⟩,⟨Z929,Z4112,Z929,Z929⟩,(R u65 Z1670 65),Z2412⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3905,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1093 70),Z1826,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z574,Z3973,Z574,Z574⟩,Z1333,(R u71 Z1988 71),Z2771⟩,⟨⟨Z739,Z4041,Z739,Z739⟩,Z1491,Z2264,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u148 148),(R Z4130 u126 126),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1730,Z2435⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,(R u7 Z1130 7),Z1849,Z2656⟩,⟨⟨Z613,(R Z3989 u32 32),Z613,Z613⟩,Z1378,(R Z2035 u56 56),Z2824⟩,⟨⟨(R u1 Z795 1),Z4058,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R (R Z2302 u61 61) u173 173),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z4080,Z870,Z870⟩,Z1575,Z2356⟩,⟨⟨(R u71 Z309 71),Z3746,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),Z4153,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1772,(R u57 Z2503 57)⟩,⟨⟨Z519,Z3943,Z519,Z519⟩,(R u120 Z1198 120),(R u6 Z1912 6),Z2697⟩,⟨⟨(R u70 Z668 70),(R Z4011 u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,(R u122 Z2163 122),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,(R Z4097 u32 32),Z902,Z902⟩,(R u128 Z1631 128),Z2390⟩,⟨⟨(R u1 Z370 1),Z3866,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1063 6),Z1800,(R u122 Z2578 122)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3959,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1286,(R u70 Z1950 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4029,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨Z190,Z3546,Z190,Z190⟩,⟨Z937,(R Z4116 u42 42),Z937,Z937⟩,Z1693,Z2419⟩,⟨⟨(R Z443 u42 42),Z3909,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u70 Z1102 70),Z1832,Z2639⟩,⟨⟨Z578,Z3977,Z578,Z578⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1997 71),(R u120 Z2782 120)⟩,⟨⟨(R Z763 u32 32),(R Z4046 u126 126),(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1505 u32 32),Z2270,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3644,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z4134,Z980,Z980⟩,Z1741,Z2450⟩,⟨⟨Z484,Z3925,Z484,Z484⟩,(R u71 Z1146 71),(R Z1874 u5 5),Z2663⟩,⟨⟨Z622,(R Z3993 u42 42),Z622,Z622⟩,Z1385,(R u120 Z2049 120),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z806 1),Z4063,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1552,Z2317,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4068,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1562,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z287 7),Z3668,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4140,Z992,Z992⟩,Z1746,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z496,Z3930,Z496,Z496⟩,(R u71 Z1155 71),Z1883,Z2677⟩,⟨⟨(R u6 Z641 6),Z3998,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1400 u32 32),(R u57 Z2078 57),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z4085,Z880,Z880⟩,Z1584,Z2366⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3769,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,(R Z4160 u126 126),Z1039,Z1039⟩,Z1778,Z2542⟩,⟨⟨Z526,Z3948,Z526,Z526⟩,Z1210,(R u6 Z1921 6),Z2710⟩,⟨⟨(R u70 Z679 70),Z4016,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1427,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z4104,Z916,Z916⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨(R u1 Z382 1),Z3898,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1073 6),Z1812,(R Z2590 u113 113)⟩,⟨⟨Z557,Z3964,Z557,Z557⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1967 7),Z2753⟩,⟨⟨(R u71 Z723 71),Z4034,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),Z2253,(R u128 (R u122 Z3089 122) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3603,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,(R Z4122 u42 42),Z948,Z948⟩,(R Z1718 u42 42),Z2425⟩,⟨⟨Z454,(R Z3914 u32 32),Z454,Z454⟩,(R u7 Z1118 7),Z1838,(R Z2645 u123 123)⟩,⟨⟨Z599,Z3982,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),Z2806⟩,⟨⟨Z778,Z4051,Z778,Z778⟩,Z1513,Z2278,(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z4072,Z854,Z854⟩,Z1566,Z2333⟩,⟨⟨(R u7 Z296 7),Z3694,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,(R Z4145 u126 126),Z1000,Z1000⟩,Z1752,Z2483⟩,⟨⟨Z504,(R Z3936 u126 126),Z504,Z504⟩,(R Z1186 u56 56),Z1890,Z2683⟩,⟨⟨(R u6 Z648 6),Z4002,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1406,(R Z2086 u42 42),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,(R Z4090 u32 32),Z892,Z892⟩,(R u128 Z1622 128),Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3817,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,(R Z4167 u126 126),Z1048,Z1048⟩,Z1786,Z2551⟩,⟨⟨Z530,Z3952,Z530,Z530⟩,(R u57 Z1226 57),(R u70 Z1935 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z694 7),(R Z4021 u42 42),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,(R (R Z2196 u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z161,Z3501,Z161,Z161⟩,⟨Z925,Z4108,Z925,Z925⟩,(R u1 Z1655 1),Z2409⟩,⟨⟨(R u65 Z396 65),Z3902,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),(R (R Z1823 u44 44) u164 164),Z2613⟩,⟨⟨Z561,Z3968,Z561,Z561⟩,Z1322,(R u7 Z1976 7),Z2761⟩,⟨⟨(R u71 Z730 71),Z4038,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2258,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3611,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u148 148),Z4126,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1724,Z2431⟩,⟨⟨Z468,(R Z3918 u42 42),Z468,Z468⟩,(R u7 Z1126 7),Z1846,Z2650⟩,⟨⟨Z609,Z3986,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),Z2016,Z2820⟩,⟨⟨Z789,Z4055,Z789,Z789⟩,(R Z1530 u126 126),(R (R Z2299 u61 61) u173 173),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,(R Z4077 u32 32),Z863,Z863⟩,Z1571,Z2345⟩,⟨⟨(R u71 Z302 71),Z3703,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4150,Z1004,Z1004⟩,Z1763,(R u57 Z2497 57)⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R u120 Z1193 120),(R Z1901 u69 69),Z2689⟩,⟨⟨(R u70 Z661 70),Z4006,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R u122 Z2159 122),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,(R Z4094 u32 32),Z897,Z897⟩,Z1627,Z2387⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3824,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1055 u69 69),Z1797,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z544,Z3956,Z544,Z544⟩,Z1269,(R u70 Z1944 70),Z2729⟩,⟨⟨(R u7 Z701 7),Z4025,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1453 u61 61) u157 157),Z2214,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨Z187,Z3524,Z187,Z187⟩,⟨Z931,(R Z4113 u42 42),Z931,Z931⟩,(R u65 Z1673 65),Z2413⟩,⟨⟨Z421,Z3906,Z421,Z421⟩,(R u70 Z1095 70),Z1827,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z575,Z3974,Z575,Z575⟩,Z1334,(R u71 Z1991 71),(R Z2776 u56 56)⟩,⟨⟨Z746,Z4042,Z746,Z746⟩,Z1499,Z2267,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u148 148),Z4131,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1731,Z2437⟩,⟨⟨Z477,Z3922,Z477,Z477⟩,(R u71 Z1139 71),Z1850,Z2657⟩,⟨⟨Z616,(R Z3990 u32 32),Z616,Z616⟩,Z1379,Z2038,(R Z2829 u56 56)⟩,⟨⟨(R u1 Z798 1),Z4060,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1547,Z2304,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z4081,Z872,Z872⟩,Z1576,Z2357⟩,⟨⟨(R u71 Z310 71),Z3749,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨Z521,Z3944,Z521,Z521⟩,Z1200,(R u6 Z1914 6),Z2700⟩,⟨⟨(R u70 Z670 70),(R Z4012 u126 126),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,(R Z2165 u105 105),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,(R Z4099 u32 32),Z903,Z903⟩,(R u128 Z1633 128),Z2392⟩,⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1065 6),Z1803,(R u122 Z2581 122)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3960,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1951 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z4030 u126 126),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R Z2221 u123 123),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3547,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,(R Z4117 u42 42),Z939,Z939⟩,Z1696,Z2420⟩,⟨⟨(R Z446 u42 42),Z3910,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u70 Z1103 70),Z1833,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z579,Z3978,Z579,Z579⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1999 71),(R u120 Z2783 120)⟩,⟨⟨Z768,Z4047,Z768,Z768⟩,Z1508,Z2272,Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z4135,Z981,Z981⟩,Z1742,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z486,Z3926,Z486,Z486⟩,(R u71 Z1148 71),(R Z1875 u5 5),Z2667⟩,⟨⟨Z625,(R Z3994 u42 42),Z625,Z625⟩,Z1389,(R u120 Z2051 120),(R u120 Z2835 120)⟩,⟨⟨(R Z814 u145 145),(R Z4064 u32 32),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1553,(R (R Z2323 u105 105) u125 125),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z4069,Z845,Z845⟩,Z1563,Z2329⟩,⟨⟨(R u7 Z292 7),Z3670,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z994,Z4141,Z994,Z994⟩,Z1748,(R u128 Z2464 128)⟩,⟨⟨Z500,Z3933,Z500,Z500⟩,(R u71 Z1156 71),Z1884,(R u120 Z2678 120)⟩,⟨⟨(R u6 Z642 6),Z3999,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1402,(R u57 Z2080 57),(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z882,Z4087,Z882,Z882⟩,Z1586,Z2368⟩,⟨⟨Z315,Z3793,Z315,Z315⟩,⟨Z1041,Z4161,Z1041,Z1041⟩,Z1780,Z2545⟩,⟨⟨Z527,Z3949,Z527,Z527⟩,(R u57 Z1220 57),(R u6 Z1923 6),Z2712⟩,⟨⟨Z682,Z4017,Z682,Z682⟩,Z1428,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z4105,Z919,Z919⟩,(R u1 Z1649 1),Z2399⟩,⟨⟨(R u1 Z383 1),Z3899,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1074 6),(R (R Z1820 u44 44) u164 164),Z2594⟩,⟨⟨Z558,Z3965,Z558,Z558⟩,Z1312,(R u7 Z1968 7),Z2758⟩,⟨⟨(R u71 Z726 71),(R Z4035 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),Z2254,Z3178⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3606,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z4123,Z949,Z949⟩,Z1720,Z2427⟩,⟨⟨Z459,Z3915,Z459,Z459⟩,(R u7 Z1120 7),Z1839,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3983,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),Z2005,Z2817⟩,⟨⟨Z784,(R Z4052 u42 42),Z784,Z784⟩,Z1518,Z2280,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4074,Z856,Z856⟩,Z1567,Z2337⟩,⟨⟨(R u7 Z297 7),Z3696,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z4146,Z1001,Z1001⟩,Z1754,(R u57 Z2490 57)⟩,⟨⟨Z506,Z3937,Z506,Z506⟩,(R (R Z1187 u32 32) u56 56),Z1892,(R u120 Z2684 120)⟩,⟨⟨(R u6 Z650 6),Z4003,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1407,(R u122 Z2155 122),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3427,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,(R (R Z4091 u32 32) u42 42),Z894,Z894⟩,(R u128 Z1623 128),Z2383⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3818,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1051 u69 69),Z1789,Z2560⟩,⟨⟨Z532,(R Z3953 u32 32),Z532,Z532⟩,(R u57 Z1229 57),(R u70 Z1938 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z695 7),Z4022,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1439,Z2201,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z162,Z3505,Z162,Z162⟩,⟨Z926,Z4110,Z926,Z926⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨(R u65 Z399 65),Z3903,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),(R (R Z1824 u44 44) u164 164),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z563,Z3969,Z563,Z563⟩,Z1327,(R u7 Z1977 7),Z2762⟩,⟨⟨(R u71 Z732 71),Z4039,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2260,Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u148 148),Z4127,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1725,Z2432⟩,⟨⟨Z472,Z3919,Z472,Z472⟩,(R u7 Z1127 7),Z1847,Z2651⟩,⟨⟨Z610,Z3987,Z610,Z610⟩,Z1375,Z2022,Z2821⟩,⟨⟨Z790,Z4056,Z790,Z790⟩,(R Z1532 u126 126),(R (R Z2300 u61 61) u173 173),(R u128 (R Z3313 u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z4078,Z866,Z866⟩,Z1572,(R Z2351 u42 42)⟩,⟨⟨(R u71 Z303 71),Z3706,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),(R Z4151 u126 126),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1768,(R u57 Z2499 57)⟩,⟨⟨Z513,Z3941,Z513,Z513⟩,Z1194,(R Z1902 u69 69),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z664 70),Z4009,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R u122 Z2160 122),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,(R Z4095 u32 32),Z898,Z898⟩,(R u128 Z1628 128),Z2388⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3825,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1056 u69 69),Z1798,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z3957 u42 42),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1274,(R u70 Z1946 70),Z2736⟩,⟨⟨(R u7 Z703 7),Z4026,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨Z188,Z3525,Z188,Z188⟩,⟨Z933,(R Z4114 u42 42),Z933,Z933⟩,(R u65 Z1679 65),Z2414⟩,⟨⟨Z424,Z3907,Z424,Z424⟩,(R u70 Z1097 70),Z1828,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z576,(R Z3975 u126 126),Z576,Z576⟩,Z1339,(R u71 Z1993 71),(R Z2777 u56 56)⟩,⟨⟨Z752,Z4043,Z752,Z752⟩,Z1500,Z2268,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3641,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z4132,Z978,Z978⟩,Z1733,Z2439⟩,⟨⟨Z480,Z3923,Z480,Z480⟩,(R u71 Z1142 71),Z1851,Z2661⟩,⟨⟨Z618,Z3991,Z618,Z618⟩,Z1383,(R u120 Z2040 120),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z802 1),(R Z4061 u126 126),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2306,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4082,Z873,Z873⟩,Z1578,Z2359⟩,⟨⟨(R u71 Z311 71),Z3754,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,(R Z4156 u126 126),Z1034,Z1034⟩,Z1774,(R u57 Z2506 57)⟩,⟨⟨Z522,Z3945,Z522,Z522⟩,(R u120 Z1202 120),(R u6 Z1915 6),Z2703⟩,⟨⟨(R u70 Z673 70),Z4013,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1424,Z2170,(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,(R (R Z4100 u32 32) u126 126),Z905,Z905⟩,Z1634,Z2394⟩,⟨⟨(R u1 Z376 1),Z3895,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1067 6),Z1805,(R u122 Z2582 122)⟩,⟨⟨Z554,Z3961,Z554,Z554⟩,(R (R Z1292 u58 58) u154 154),Z1952,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4031,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3550,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,(R Z4118 u42 42),Z942,Z942⟩,Z1699,Z2421⟩,⟨⟨Z448,Z3911,Z448,Z448⟩,Z1105,Z1834,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z3979,Z580,Z580⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2000 71),(R u120 Z2791 120)⟩,⟨⟨Z771,Z4048,Z771,Z771⟩,Z1509,Z2274,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z983,Z4137,Z983,Z983⟩,Z1743,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z490,Z3927,Z490,Z490⟩,(R u71 Z1150 71),Z1879,(R Z2670 u56 56)⟩,⟨⟨(R Z627 u69 69),Z3995,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u120 Z2054 120),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z821 65),Z4065,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1555 u32 32),(R Z2324 u105 105),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4070,Z847,Z847⟩,Z1564,Z2331⟩,⟨⟨(R u7 Z294 7),Z3689,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z4142,Z998,Z998⟩,Z1749,(R u128 Z2471 128)⟩,⟨⟨Z501,Z3934,Z501,Z501⟩,Z1158,Z1886,(R u120 Z2679 120)⟩,⟨⟨(R u6 Z644 6),Z4000,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,(R u57 Z2081 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3422,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,(R Z4088 u126 126),Z884,Z884⟩,(R u128 Z1617 128),(R Z2379 u126 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3811,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,(R Z4165 u126 126),Z1043,Z1043⟩,Z1783,Z2547⟩,⟨⟨Z528,Z3950,Z528,Z528⟩,(R u57 Z1223 57),(R u6 Z1924 6),Z2713⟩,⟨⟨Z686,Z4018,Z686,Z686⟩,Z1430,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4106,Z921,Z921⟩,(R u1 Z1650 1),Z2401⟩,⟨⟨(R u1 Z386 1),Z3900,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1076 6),(R (R Z1821 u44 44) u164 164),Z2598⟩,⟨⟨Z559,Z3966,Z559,Z559⟩,(R u122 Z1315 122),(R u7 Z1973 7),Z2759⟩,⟨⟨(R u71 Z727 71),Z4036,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2256,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3608,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z4124,Z950,Z950⟩,Z1721,Z2429⟩,⟨⟨Z460,Z3916,Z460,Z460⟩,(R u7 Z1122 7),Z1841,Z2647⟩,⟨⟨(R Z602 u5 5),Z3984,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),Z2011,Z2818⟩,⟨⟨Z786,Z4053,Z786,Z786⟩,Z1519,Z2283,(R u128 (R u120 Z3308 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,(R Z4075 u126 126),Z858,Z858⟩,Z1569,Z2339⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3697,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4147,Z1002,Z1002⟩,Z1758,(R u57 Z2493 57)⟩,⟨⟨Z507,Z3938,Z507,Z507⟩,Z1190,Z1895,(R u120 Z2685 120)⟩,⟨⟨(R u6 Z651 6),Z4004,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1408,Z2156,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,(R Z4092 u32 32),Z895,Z895⟩,Z1625,Z2384⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3820,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1053 u69 69),Z1794,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z535,(R Z3954 u32 32),Z535,Z535⟩,(R u57 Z1231 57),(R u70 Z1940 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z697 7),Z4023,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1450 u61 61) u157 157),Z2203,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3517,Z163,Z163⟩,⟨Z928,(R Z4111 u126 126),Z928,Z928⟩,(R u1 Z1658 1),Z2411⟩,⟨⟨(R u65 Z405 65),Z3904,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),(R (R Z1825 u44 44) u164 164),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z564,Z3970,Z564,Z564⟩,Z1328,(R u7 Z1978 7),Z2770⟩,⟨⟨Z735,Z4040,Z735,Z735⟩,Z1490,Z2262,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u148 148),Z4129,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1727,Z2433⟩,⟨⟨Z473,Z3920,Z473,Z473⟩,(R u7 Z1129 7),Z1848,Z2655⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,Z1377,(R Z2034 u56 56),Z2823⟩,⟨⟨Z792,Z4057,Z792,Z792⟩,(R Z1533 u126 126),(R (R Z2301 u61 61) u173 173),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z4079 u42 42),Z868,Z868⟩,Z1573,(R Z2354 u42 42)⟩,⟨⟨(R u71 Z308 71),Z3743,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4152,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1769,(R u57 Z2502 57)⟩,⟨⟨Z516,Z3942,Z516,Z516⟩,(R u120 Z1196 120),Z1905,(R u120 Z2692 120)⟩,⟨⟨(R u70 Z667 70),Z4010,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R u122 Z2162 122),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨Z88,Z3469,Z88,Z88⟩,⟨Z900,(R Z4096 u32 32),Z900,Z900⟩,(R u128 Z1629 128),Z2389⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,Z1057,Z1799,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z3958 u42 42),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1280,(R u70 Z1949 70),Z2742⟩,⟨⟨(R u7 Z704 7),Z4027,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨Z189,Z3545,Z189,Z189⟩,⟨Z935,(R Z4115 u42 42),Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),Z2415⟩,⟨⟨Z433,Z3908,Z433,Z433⟩,(R u70 Z1100 70),Z1830,Z2630⟩,⟨⟨Z577,(R Z3976 u126 126),Z577,Z577⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1994 71),(R u120 Z2780 120)⟩,⟨⟨(R Z760 u32 32),Z4045,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1502 u32 32),Z2269,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3642,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z4133,Z979,Z979⟩,Z1736,Z2444⟩,⟨⟨Z481,Z3924,Z481,Z481⟩,(R u71 Z1144 71),Z1852,Z2662⟩,⟨⟨Z619,Z3992,Z619,Z619⟩,Z1384,(R u120 Z2043 120),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z804 1),Z4062,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2311,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4083,Z875,Z875⟩,Z1579,Z2360⟩,⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4157,Z1035,Z1035⟩,Z1775,Z2511⟩,⟨⟨Z524,Z3946,Z524,Z524⟩,(R u120 Z1204 120),(R u6 Z1918 6),Z2704⟩,⟨⟨(R u70 Z676 70),Z4014,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1425,Z2181,(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3473,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R Z4101 u32 32),Z907,Z907⟩,Z1640,Z2395⟩,⟨⟨(R u1 Z377 1),Z3896,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),Z1806,Z2583⟩,⟨⟨Z555,Z3962,Z555,Z555⟩,(R (R Z1293 u58 58) u154 154),Z1958,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4032,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),Z2250,(R (R u122 Z2998 122) u126 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3585,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,(R Z4120 u42 42),Z945,Z945⟩,Z1705,Z2422⟩,⟨⟨Z450,Z3912,Z450,Z450⟩,Z1110,Z1835,(R Z2643 u113 113)⟩,⟨⟨Z590,Z3980,Z590,Z590⟩,Z1356,(R u71 Z2002 71),(R u120 Z2792 120)⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1510,Z2275,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3661,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,(R Z4138 u126 126),Z984,Z984⟩,Z1744,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z493,Z3928,Z493,Z493⟩,(R u71 Z1152 71),Z1880,(R u120 Z2674 120)⟩,⟨⟨(R Z628 u69 69),Z3996,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,Z2059,(R u120 Z2837 120)⟩,⟨⟨(R u65 Z824 65),(R Z4066 u42 42),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1558 u32 32),(R (R Z2325 u105 105) u125 125),Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
