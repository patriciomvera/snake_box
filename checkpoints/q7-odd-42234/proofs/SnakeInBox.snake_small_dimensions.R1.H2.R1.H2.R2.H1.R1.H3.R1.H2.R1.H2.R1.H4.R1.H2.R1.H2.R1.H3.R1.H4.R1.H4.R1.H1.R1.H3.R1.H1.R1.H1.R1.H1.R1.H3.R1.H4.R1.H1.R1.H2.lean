import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057823917) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 3277149) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139100905971869) (lf 16107995236) (lf 139100905971869) (lf 139100905971869)) (lf 123709622509781)) (node (node (lf 647185) (lf 141303956054201) (lf 647185) (lf 647185)) (node (lf 11879620745) (lf 1089543) (lf 11879620745) (lf 11879620745)) (lf 117111478853827) (lf 123709890977949)) (node (node (lf 30238247673875) (lf 3227913) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 1966087) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 120409073868947) (lf 3408183) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552431766) (lf 109963377180726) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040845519) (lf 66527500738633))) (node (node (node (lf 1335443) (lf 7449927759) (lf 1335443) (lf 1335443)) (node (lf 93469629776035) (lf 3506533) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148511) (lf 136904298930377)) (node (node (lf 927837191354318982) (lf 68726792364093) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 14227767301) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 14227767313) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 85837127663781805736280084) (lf 3522881) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639513) (lf 125356808634426) (lf 8120639513) (lf 8120639513)) (lf 8855378520966094717072) (lf 16712016101))) (node (node (node (lf 319495) (lf 141303419363565) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3342701) (lf 125906229502117) (lf 125906229502117)) (lf 4094042145) (lf 52232909905995)) (node (node (lf 3422740499) (lf 901182) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 16643981317) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 10330428900450345582600) (lf 3522847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638464533) (lf 16643981329) (lf 31339638464533) (lf 31339638464533)) (lf 7315628109) (lf 129757943210148)) (node (node (lf 6375612447) (lf 3457353) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115755) (lf 117661971955796) (lf 34638576115755) (lf 34638576115755)) (lf 51132995510293) (lf 61030076604459))) (node (node (node (lf 630789) (lf 9445818464107209818288) (lf 630789) (lf 630789)) (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 13422362631) (lf 15906218149) (lf 15906218149)) (lf 12101532530700077023300) (lf 1585320401457250336)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 136349643374616) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 13208364209916567142438)) (node (node (lf 14966579351) (lf 3490133) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860077) (lf 138552827412566) (lf 68723570860077) (lf 68723570860077)) (lf 1761367) (lf 68726792429645)))) (node (node (node (node (lf 286727) (lf 139104127590573) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 3318163) (lf 2885984291) (lf 2885984291)) (node (lf 1135011022429847708) (lf 16108011622) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 123709622509769)) (node (node (lf 647199) (lf 140754200232120) (lf 647199) (lf 647199)) (node (lf 12416589961) (lf 1089553) (lf 12416589961) (lf 12416589961)) (lf 125908377182403) (lf 123709890928845)) (node (node (lf 47832447000599) (lf 3260685) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 16912449543) (lf 12819226791) (lf 12819226791)) (lf 8560262138234951729288) (lf 6913040483)) (node (node (lf 981886983818403986) (lf 3522871) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552431766) (lf 123157516910646) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750395977) (lf 128108608659657))) (node (node (node (lf 1089541) (lf 132507192090831) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 3457383) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4228309039) (lf 9150593986187843240136)) (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 14630469637) (lf 129204227498147) (lf 129204227498147)) (lf 56630151012419) (lf 53332690001951)) (node (node (lf 118209782210711) (lf 3277079) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405331) (lf 14630469649) (lf 3691405331) (lf 3691405331)) (lf 1053962173398221003) (lf 59930430971941)) (node (node (lf 14832345243) (lf 3490115) (lf 14832345243) (lf 14832345243)) (node (lf 12416639129) (lf 136351925076026) (lf 12416639129) (lf 12416639129)) (lf 6107603027) (lf 16175145161))) (node (node (node (lf 1368199) (lf 132507191877809) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 3309935) (lf 56628540137507) (lf 56628540137507)) (lf 1441185969645944864) (lf 12765570287955624935450)) (node (node (lf 10403094675) (lf 7382745150) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 139271) (lf 7315267629) (lf 7315267629)) (lf 7896134315035445444742) (lf 122610245099727)) (node (node (lf 119307817394327) (lf 3293473) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782356) (lf 98966247473176) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 1892455)) (node (node (lf 4228112407) (lf 3195211) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455803985946) (lf 126458065109076) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12544200348022960848916) (lf 13355938164705535279146))) (node (node (node (lf 9887797121271134814212) (lf 811059) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 3187075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734143692867) (lf 53332555767885)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 14362001415) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077023240) (lf 141302345490653)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 109963242962996) (lf 34638441930775) (lf 34638441930775)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 2214846489) (lf 3424599) (lf 2214846489) (lf 2214846489)) (node (lf 8389107765) (lf 128657491050586) (lf 8389107765) (lf 8389107765)) (lf 1540282755446358038) (lf 13429788191944442740780)))) (node (node (node (node (lf 548899) (lf 9298240007368015970476) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 3440993) (lf 3422871587) (lf 3422871587)) (node (lf 4228341791) (lf 136355146301546) (lf 4228341791) (lf 4228341791)) (lf 119311441666201)) (node (node (lf 1433745) (lf 2072811) (lf 1433745) (lf 1433745)) (node (lf 1044931881714614408) (lf 12080021509) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 125908377247941) (lf 139103322218653)) (node (node (lf 84023517438318590189256710) (lf 3211535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 12080021521) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 4093878299) (lf 3506491) (lf 4093878299) (lf 4093878299)) (node (lf 31339772813337) (lf 16107618358) (lf 31339772813337) (lf 31339772813337)) (lf 123709085573321) (lf 16175145191))) (node (node (node (lf 565253) (lf 131407411994831) (lf 565253) (lf 565253)) (node (lf 12148056227) (lf 3359083) (lf 12148056227) (lf 12148056227)) (lf 105015844192430) (lf 9150593986187843141784)) (node (node (lf 1450129) (lf 17249050813) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 15301640197) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217785703672605851654) (lf 6376087639)) (node (node (lf 1253401) (lf 3473689) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 15301640209) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 13134568226422340206628)) (node (node (lf 12684861589) (lf 3260741) (lf 12684861589) (lf 12684861589)) (node (lf 16711622837) (lf 119860189937736) (lf 16711622837) (lf 16711622837)) (lf 5839151171) (lf 61030211084387))) (node (node (node (lf 9740205138888510980100) (lf 141303419347153) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 3424627) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 4765294659) (lf 14967070875)) (node (node (lf 29138736029715) (lf 141303956250849) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 10200743943) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 1004422578034032798)) (node (node (lf 101715631349897) (lf 3227941) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (lf 14832738501) (lf 61029942616103)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 138552693194836) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307415701) (lf 131407546245323))) (node (node (node (lf 1286277) (lf 25233924200) (lf 1286277) (lf 1286277)) (node (lf 15637733541) (lf 3416479) (lf 15637733541) (lf 15637733541)) (lf 55531042021443) (lf 68725987057693)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 15033171975) (lf 4228243499) (lf 4228243499)) (lf 128106595147973) (lf 123710025113761)) (node (node (lf 87421711769747) (lf 3277107) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947558) (lf 123157382692916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 1071984270166769830)) (node (node (lf 6509830173) (lf 3359067) (lf 6509830173) (lf 6509830173)) (node (lf 68723570810909) (lf 125359358771296) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881943) (lf 132507057873069)))) (node (node (node (node (lf 1597573) (lf 61030076833871) (lf 1597573) (lf 1597573)) (node (lf 87650737709102135901454371) (lf 3375461) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 516151) (lf 138555109113976) (lf 516151) (lf 516151)) (lf 123709622493337)) (node (node (lf 1695879) (lf 1925307) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 12482723845) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 9298167940976811278492)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686381) (lf 12482723857) (lf 16174686381) (lf 16174686381)) (lf 12175328513094859710530) (lf 7181459491)) (node (node (lf 6241394717) (lf 3375425) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136281) (lf 116560715481146) (lf 66524279136281) (lf 66524279136281)) (lf 132505178579145) (lf 136905372803301))) (node (node (node (lf 1613957) (lf 1080995317913600174) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 3539307) (lf 125906229436579) (lf 125906229436579)) (lf 860289795624386718) (lf 52233044189259)) (node (node (lf 1812111379) (lf 141304224522429) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 15704342533) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007083520195) (lf 6376054863)) (node (node (lf 18143619751945) (lf 3195163) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834789) (lf 15704342545) (lf 33538661834789) (lf 33538661834789)) (lf 6241787981) (lf 130307766132933)) (node (node (lf 1302559) (lf 3227975) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 128656283091016) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 59930565173291))) (node (node (node (lf 368657) (lf 132506789224625) (lf 368657) (lf 368657)) (node (lf 15503515811) (lf 3252619) (lf 15503515811) (lf 15503515811)) (lf 5033746499) (lf 53332555817037)) (node (node (lf 46731190542357) (lf 141303889133792) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 12214255623) (lf 11879686309) (lf 11879686309)) (lf 57729796874309) (lf 53332689952801)) (node (node (lf 7969822190145161576596) (lf 3227943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 125354526933016) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 13208364209916567371846)) (node (node (lf 10671579287) (lf 3375445) (lf 10671579287) (lf 10671579287)) (node (lf 4094124061) (lf 126458199326806) (lf 4094124061) (lf 4094124061)) (lf 120960776315028) (lf 59930565189709))) (node (node (node (lf 1679533) (lf 206716307046456) (lf 1679533) (lf 1679533)) (node (lf 12416508041) (lf 3539325) (lf 12416508041) (lf 12416508041)) (lf 55531042086981) (lf 105181121531399715726917660)) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 15435874311) (lf 7449600047) (lf 7449600047)) (lf 119310502125705) (lf 123709622460577)) (node (node (lf 120407060603027) (lf 3473717) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 16107601972) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972619) (lf 1908841)) (node (node (lf 123705863954585) (lf 3539291) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (lf 122060287959190) (lf 139104127639757))))) (node (node (node (node (node (lf 286725) (lf 139104396091597) (lf 286725) (lf 286725)) (node (lf 1008894837687255184) (lf 3342685) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 851282596235411612) (lf 136354743648356) (lf 851282596235411612) (lf 851282596235411612)) (lf 119311441764553)) (node (node (lf 385031) (lf 136904835801273) (lf 385031) (lf 385031)) (node (lf 15637815461) (lf 1106053) (lf 15637815461) (lf 15637815461)) (lf 125907571876035) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 1966215) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3424567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954168998) (lf 116560447045686) (lf 104465954168998) (lf 104465954168998)) (lf 8781650092566125297862) (lf 1621361843598311496))) (node (node (node (lf 1597587) (lf 7449927727) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3359079) (lf 1351717) (lf 1351717)) (lf 4228341815) (lf 123709622395033)) (node (node (lf 1187857) (lf 208915598770268) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 14228168788) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 6510338139)) (node (node (lf 100615985488019) (lf 3162391) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 14228267092) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 12416639157) (lf 126456320278586) (lf 12416639157) (lf 12416639157)) (lf 8855446076609906966672) (lf 15638241481))) (node (node (node (lf 581639) (lf 132507192107217) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3162479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806195463340117327904) (lf 52232909905947)) (node (node (lf 5570224147) (lf 770110) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 16644087928) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 3178785) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661720085) (lf 16644186232) (lf 33538661720085) (lf 33538661720085)) (lf 14027432139) (lf 127558718357668)) (node (node (lf 2080595991) (lf 3490121) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (lf 1531274456545771588) (lf 58830516477995))) (node (node (node (lf 368669) (lf 9445818464106941382832) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 51133398294557)) (node (node (lf 83418980840616371454885892) (lf 3227907) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906349229) (lf 13422878792) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 1585320401323032608)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 138548666662936) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 13208364209366475784230)) (node (node (lf 14966841503) (lf 3539285) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860061) (lf 123159932829786) (lf 68723570860061) (lf 68723570860061)) (lf 52232641470487) (lf 68726792429613)))) (node (node (node (node (lf 548871) (lf 9298240007368016167116) (lf 548871) (lf 548871)) (node (lf 3422855203) (lf 3342687) (lf 3422855203) (lf 3422855203)) (node (lf 1135011022027194524) (lf 136354877866086) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 136904298930391)) (node (node (lf 647215) (lf 136904768684216) (lf 647215) (lf 647215)) (node (lf 15637881009) (lf 1187973) (lf 15637881009) (lf 15637881009)) (lf 117111747322053) (lf 139103322218709)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 16912539772) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769480) (lf 7181475939)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 104465886920854) (lf 125356540198966) (lf 104465886920854) (lf 104465886920854)) (lf 12396576851988690042896) (lf 15638257893))) (node (node (node (lf 73733) (lf 132507192090799) (lf 73733) (lf 73733)) (node (lf 10773348923200854310916) (lf 3506535) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4228309023) (lf 8265118743802991411352)) (node (node (lf 663569) (lf 1711436585126035516) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 14630821978) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 6510338127)) (node (node (lf 6715326495144419672198) (lf 3375385) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840803) (lf 14630920282) (lf 3959840803) (lf 3959840803)) (lf 1053962173263995074) (lf 57731139018789)) (node (node (lf 10805813397) (lf 3178821) (lf 10805813397) (lf 10805813397)) (node (lf 16711622839) (lf 138550948364346) (lf 16711622839) (lf 16711622839)) (lf 5704933443) (lf 16712016073))) (node (node (node (lf 1630343) (lf 141303419347177) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 3482023) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969377509408) (lf 12765561280206010400794)) (node (node (lf 10403111059) (lf 141304224751857) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 1187847) (lf 4094009381) (lf 4094009381)) (lf 8486430125394151096454) (lf 122610245099679)) (node (node (lf 101715631349909) (lf 3424547) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 100065759117336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 61029942616163)) (node (node (lf 6375596055) (lf 3244363) (lf 6375596055) (lf 6375596055)) (node (lf 11584825526706189451290) (lf 128657088397396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1531274456545656852) (lf 13355929156955920744490))) (node (node (node (lf 1286289) (lf 679987) (lf 1286289) (lf 1286289)) (node (lf 11879637157) (lf 3219847) (lf 11879637157) (lf 11879637157)) (lf 55530236715075) (lf 68725987057749)) (node (node (lf 117108525670547) (lf 3293443) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 14362402902) (lf 4228259887) (lf 4228259887)) (lf 12101532530700077006856) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307680279) (lf 116560312827956) (lf 34638307680279) (lf 34638307680279)) (lf 7449731143) (lf 131407143297191)) (node (node (lf 53328528793625) (lf 3473751) (lf 53328528793625) (lf 53328528793625)) (node (lf 8389107757) (lf 16107913306) (lf 8389107757) (lf 8389107757)) (lf 1540278906820018198) (lf 132507057873125)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298226494919463764140) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644097059) (lf 3490145) (lf 6644097059) (lf 6644097059)) (node (lf 516155) (lf 138554169589866) (lf 516155) (lf 516155)) (lf 136903762043033)) (node (node (lf 1695889) (lf 2072795) (lf 1695889) (lf 1695889)) (node (lf 1044936279761125512) (lf 12080685108) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 7822338331541218279556) (lf 139103053717709)) (node (node (lf 84023517546404981246148614) (lf 3244303) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1369121227842879504) (lf 12080783412) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829979639883) (lf 6913024067)) (node (node (lf 6241361947) (lf 3522875) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (lf 132505178595529) (lf 136904835915977))) (node (node (node (lf 1122437) (lf 131407411994799) (lf 1122437) (lf 1122437)) (node (lf 15369281699) (lf 3391851) (lf 15369281699) (lf 15369281699)) (lf 105015844192414) (lf 9150593986187708924056)) (node (node (lf 1712273) (lf 16980484317) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 15301910628) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217821735768226848774) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 3490073) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286643) (lf 15302008932) (lf 33538930286643) (lf 33538930286643)) (lf 6241755211) (lf 13134550210374361710628)) (node (node (lf 14832345237) (lf 3342661) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 5839151123) (lf 61030211084363))) (node (node (node (lf 13490135177) (lf 132507057660081) (lf 13490135177) (lf 13490135177)) (node (lf 88859811120685952352403462) (lf 3473779) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 999920078253801626)) (node (node (lf 46730922074131) (lf 141304157634800) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 10201653272) (lf 11611234469) (lf 11611234469)) (lf 57729259987013) (lf 1843297)) (node (node (lf 119309428072601) (lf 3309861) (lf 119309428072601) (lf 119309428072601)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 61029808365639)) (node (node (lf 10805829783) (lf 3211601) (lf 10805829783) (lf 10805829783)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (lf 121510330671253) (lf 1071986469458493610))) (node (node (node (lf 1417349) (lf 206716307046456) (lf 1417349) (lf 1417349)) (node (lf 12416589991) (lf 3441021) (lf 12416589991) (lf 12416589991)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 15033491552) (lf 7449468971) (lf 7449468971)) (lf 110514274869385) (lf 141302345490593)) (node (node (lf 102815008792731) (lf 3375413) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 125356405981236) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966989007) (lf 127558852591782)) (node (node (lf 6509830169) (lf 3391835) (lf 6509830169) (lf 6509830169)) (node (lf 95509714816837451367415836) (lf 126458870415456) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311441649815) (lf 139104127639781)))) (node (node (node (node (lf 1204359) (lf 61030076833839) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 3391845) (lf 11208532131) (lf 11208532131)) (lf 516143) (lf 136903762026697)) (node (node (lf 1433759) (lf 1794235) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172896167501956) (lf 9298154428528259072156)) (node (node (lf 118207768879251) (lf 3178773) (lf 118207768879251) (lf 118207768879251)) (node (lf 1080961229026328720) (lf 12483436602) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12175328519692063703115) (lf 106993846205060452603936802)) (node (node (lf 4093878293) (lf 3408193) (lf 4093878293) (lf 4093878293)) (node (lf 3825639449) (lf 117660227125306) (lf 3825639449) (lf 3825639449)) (lf 132506252353741) (lf 132506789388489))) (node (node (node (lf 1105927) (lf 1080995317645164718) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 3178861) (lf 12148121765) (lf 12148121765)) (lf 4228358201) (lf 52233044189211)) (node (node (lf 3422724115) (lf 1153060608667254972) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 15704563818) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 6376054815)) (node (node (lf 10330428900450345598996) (lf 3244315) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834773) (lf 15704662122) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 2214846491) (lf 3260743) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399019) (lf 16107765832) (lf 34638710399019) (lf 34638710399019)) (lf 51132995625029) (lf 59930564976683))) (node (node (node (lf 630801) (lf 9445818464107210014928) (lf 630801) (lf 630801)) (node (lf 12282355879) (lf 3375481) (lf 12282355879) (lf 12282355879)) (lf 6644359235) (lf 68725987057755)) (node (node (lf 46732801155093) (lf 3162371) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 12214919222) (lf 12685025453) (lf 12685025453)) (lf 44535120437257) (lf 1585320401457348688)) (node (node (lf 7969822186296669536392) (lf 3260711) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442524836) (lf 126454038577176) (lf 103366442524836) (lf 103366442524836)) (lf 5436465227) (lf 13208364209916567371814)) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (node (lf 8389107771) (lf 128657222615126) (lf 8389107771) (lf 8389107771)) (lf 118761551593620) (lf 59930565189677))) (node (node (node (lf 918828892453732484) (lf 206716307046456) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637880999) (lf 3383707) (lf 15637880999) (lf 15637880999)) (lf 97926090784102505085681668) (lf 123709890978005)) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 15436144742) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 141302345375905)) (node (node (lf 102815008776339) (lf 3506485) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 136351522422836) (lf 105015777091735) (lf 105015777091735)) (lf 16040714443) (lf 66527500755045)) (node (node (lf 123705863938201) (lf 3178845) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (lf 118761685827734) (lf 139104127639725))))) (node (node (node (node (node (lf 548869) (lf 139104396091565) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 3162463) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 138553766936676) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 136903762043093)) (node (node (lf 647175) (lf 140754200363224) (lf 647175) (lf 647175)) (node (lf 15637880997) (lf 139269) (lf 15637880997) (lf 15637880997)) (lf 117111747289283) (lf 139103053766869)) (node (node (lf 30238650343447) (lf 3195149) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 16643981319) (lf 12819226795) (lf 12819226795)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 3473719) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168982) (lf 117659958689846) (lf 104465954168982) (lf 104465954168982)) (lf 1712209) (lf 132506789404901))) (node (node (node (lf 1597603) (lf 13503516619794991923246) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3408231) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 136904298930329)) (node (node (lf 139273) (lf 208915598770236) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 14362001413) (lf 96218878664867) (lf 96218878664867)) (lf 56630151028807) (lf 53332690001999)) (node (node (lf 118208171532435) (lf 3211543) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873587) (lf 14362001425) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 10537361557) (lf 3391811) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 128655343566906) (lf 101717107974297) (lf 101717107974297)) (lf 8855446076609772716176) (lf 136905372803273))) (node (node (node (lf 1122439) (lf 132507192107185) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3211631) (lf 1368103) (lf 1368103)) (lf 1441185969646010416) (lf 12765570287955625001034)) (node (node (lf 5570256915) (lf 7382745150) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 16912449541) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 101715094462613) (lf 3211553) (lf 101715094462613) (lf 101715094462613)) (node (lf 93089501971846011145191444) (lf 16912449553) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 13758980293) (lf 129757741613220)) (node (node (lf 4228112411) (lf 3539273) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051498) (lf 123159530176596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545771540) (lf 13355938164705535475786))) (node (node (node (lf 630813) (lf 9445818463007429755056) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 3506553) (lf 127005875298467) (lf 127005875298467)) (lf 111063963566275) (lf 68725718605901)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 14227767303) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754491495030974873608) (lf 123710025212121)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 131407277777095)) (node (node (lf 8191210140627843104918) (lf 3359063) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094074925) (lf 125358956118106) (lf 4094074925) (lf 4094074925)) (lf 52232641372183) (lf 13429720636300764741676)))) (node (node (node (node (lf 286739) (lf 9298240007368016167084) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 3375457) (lf 6644080675) (lf 6644080675)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (lf 123709622509721)) (node (node (lf 9961593105864873607174) (lf 1153058409375531192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099600830600) (lf 10200743941) (lf 828759099600830600) (lf 828759099600830600)) (lf 125907840344261) (lf 123709890928797)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 10200743953) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443753096) (lf 6778806339)) (node (node (lf 2214830107) (lf 3391803) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 126456051843126) (lf 1515577) (lf 1515577)) (lf 12396644407632502292496) (lf 136905372803303))) (node (node (node (lf 172037) (lf 132507192058063) (lf 172037) (lf 172037)) (node (lf 10773348927599370608644) (lf 3539303) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 105015911309487) (lf 9150593986187843240088)) (node (node (lf 1187977) (lf 17249050861) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 15033171973) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 6510338079)) (node (node (lf 7895918115861830975622) (lf 3408153) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 15033171985) (lf 3959840787) (lf 3959840787)) (lf 1053962173398212802) (lf 59930162274341)) (node (node (lf 12684894365) (lf 3195205) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297241) (lf 116561655005256) (lf 136901614297241) (lf 136901614297241)) (lf 5704933395) (lf 9150666052579048063176))) (node (node (node (lf 1122313) (lf 132507057856721) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 3359091) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1441184869865881632) (lf 12765570287405265141786)) (node (node (lf 84672462880915) (lf 141304224751841) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 1105937) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 1008928926708908190)) (node (node (lf 119307280490633) (lf 3178789) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 102264782405656) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 57731273482279)) (node (node (lf 6375858207) (lf 3293515) (lf 6375858207) (lf 6375858207)) (node (lf 11584834533905444192282) (lf 16107864148) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510599237829) (lf 13355938164155175485482))) (node (node (node (lf 1417361) (lf 203416228479026) (lf 1417361) (lf 1417361)) (node (lf 12416508069) (lf 3375485) (lf 12416508069) (lf 12416508069)) (lf 46734412128323) (lf 53332555767837)) (node (node (lf 117110136283283) (lf 3326211) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 14630469639) (lf 7449485359) (lf 7449485359)) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 10404369013426366930962) (lf 3244337) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (lf 7449862223) (lf 130857454854342)) (node (node (lf 6509830175) (lf 3490135) (lf 6509830175) (lf 6509830175)) (node (lf 8389107741) (lf 136354072559706) (lf 8389107741) (lf 8389107741)) (lf 1540282755446259734) (lf 139104396091627)))) (node (node (node (node (lf 1204357) (lf 1957999) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 3514795) (lf 3422904355) (lf 3422904355)) (node (lf 4228309039) (lf 16644964472) (lf 4228309039) (lf 4228309039)) (lf 123709622493385)) (node (node (lf 1302663) (lf 2072763) (lf 1302663) (lf 1302663)) (node (lf 1044936280432230536) (lf 12214255621) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8412634141899923931268) (lf 139103053717661)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849709) (lf 12214255633) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 6913024035)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 3825655833) (lf 138550679928886) (lf 3825655833) (lf 3825655833)) (lf 132506252353743) (lf 16712016103))) (node (node (node (lf 1220741) (lf 1080995317913796814) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 3441003) (lf 99517413499043) (lf 99517413499043)) (lf 105015844126878) (lf 1794139)) (node (node (lf 1204243) (lf 16980353213) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 15435874309) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 113812943986883) (lf 6376087631)) (node (node (lf 18143619768329) (lf 3522841) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339638579237) (lf 15435874321) (lf 31339638579237) (lf 31339638579237)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3162439) (lf 14832607389) (lf 14832607389)) (node (lf 16711622809) (lf 125357748158536) (lf 16711622809) (lf 16711622809)) (lf 6107586627) (lf 61030211084331))) (node (node (node (lf 7379382255801213173892) (lf 141303419314385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 3506547) (lf 11745419427) (lf 11745419427)) (lf 5570601027) (lf 1810525)) (node (node (lf 46732801122323) (lf 141304157634784) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 12080021511) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 6789122479188201341064) (lf 3162407) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 119856968712216) (lf 101716973625493) (lf 101716973625493)) (lf 15906611405) (lf 61029808365607)) (node (node (lf 12819112095) (lf 3260753) (lf 12819112095) (lf 12819112095)) (node (lf 4094124085) (lf 123159664394326) (lf 4094124085) (lf 4094124085)) (lf 120960776315076) (lf 1941613))) (node (node (node (lf 1417373) (lf 25233924152) (lf 1417373) (lf 1417373)) (node (lf 11879637129) (lf 3473789) (lf 11879637129) (lf 11879637129)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 15301640199) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 123709890961617)) (node (node (lf 120407194837147) (lf 3391797) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 126455917625396) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 87046200935750735069642768) (lf 3440987) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399665325) (lf 128657893703776) (lf 103916399665325) (lf 103916399665325)) (lf 122609976533143) (lf 130307900350669)))) (node (node (node (node (lf 1335431) (lf 7449960527) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 3424613) (lf 11476967587) (lf 11476967587)) (lf 516127) (lf 119311307448473)) (node (node (lf 1695903) (lf 138554170359994) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 13422362629) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 9298167940976408625308)) (node (node (lf 100615985504407) (lf 3195157) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 13422362641) (lf 3691421747) (lf 3691421747)) (lf 113813212455107) (lf 1876069)) (node (node (lf 6241361941) (lf 3440961) (lf 6241361941) (lf 6241361941)) (node (lf 8120639541) (lf 119859250413626) (lf 8120639541) (lf 8120639541)) (lf 132506252353737) (lf 16175145189))) (node (node (node (lf 73735) (lf 1076488969238724782) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 3195245) (lf 15369347237) (lf 15369347237)) (lf 4228358177) (lf 51133398278219)) (node (node (lf 5570207763) (lf 7449862207) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 1966085) (lf 3288703019) (lf 3288703019)) (lf 127007486189767) (lf 105784551419033653416149022)) (node (node (lf 10330428896601853558792) (lf 3277083) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 29140480991253) (lf 1966097) (lf 29140480991253) (lf 29140480991253)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 2214846487) (lf 3342663) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 136352864600136) (lf 34638710399003) (lf 34638710399003)) (lf 51132995624981) (lf 61030076801099))) (node (node (node (lf 237573) (lf 9445818464107210014896) (lf 237573) (lf 237573)) (node (lf 15503581351) (lf 3408249) (lf 15503581351) (lf 15503581351)) (lf 97322144410151951708749891) (lf 53332555816989)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 12482723847) (lf 15906250925) (lf 15906250925)) (lf 57729259970569) (lf 1585320401457348640)) (node (node (lf 7969822190145161576584) (lf 3309863) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524820) (lf 128653061865496) (lf 103366442524820) (lf 103366442524820)) (lf 5436465223) (lf 108202919607636519910162470)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504349) (lf 16107880534) (lf 33539064504349) (lf 33539064504349)) (lf 120960574849172) (lf 68726792478797))) (node (node (node (lf 253969) (lf 141303956185305) (lf 253969) (lf 253969)) (node (lf 15637733513) (lf 57349) (lf 15637733513) (lf 15637733513)) (lf 97926681079912863791333380) (lf 123709890977997)) (node (node (lf 7822230220957885309060) (lf 3178761) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 15704342535) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 3522869) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 138550545711156) (lf 101717107859607) (lf 101717107859607)) (lf 14966972615) (lf 57731273498697)) (node (node (lf 725166411895472272) (lf 3195229) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 139100906021021) (lf 126459138850916) (lf 139100906021021) (lf 139100906021021)) (lf 999917878962077846) (lf 139104396091621))))) (node (node (node (node (node (lf 155655) (lf 139104127590605) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 3277151) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913244) (lf 128658296356966) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 119311441764505)) (node (node (lf 385055) (lf 140754200363192) (lf 385055) (lf 385055)) (node (lf 15637717129) (lf 1187845) (lf 15637717129) (lf 15637717129)) (lf 125907840311491) (lf 121510733455517)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 16644104312) (lf 16040452267) (lf 16040452267)) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 981886983952629915) (lf 3506487) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167352037526) (lf 119858981978166) (lf 101167352037526) (lf 101167352037526)) (lf 53331750412361) (lf 136904835916005))) (node (node (node (lf 873787397950718084) (lf 132507192090855) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3424615) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 136903761928345)) (node (node (lf 270353) (lf 208915598639164) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 14362386518) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 6510338135)) (node (node (lf 118209782145171) (lf 3227927) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 14362484822) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 59930430971973)) (node (node (lf 12684861595) (lf 3457347) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 16107651130) (lf 136901614297269) (lf 136901614297269)) (lf 5839167571) (lf 16712081641))) (node (node (node (lf 1237127) (lf 141303419363505) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 3285391) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969646010400) (lf 12765570287955625000986)) (node (node (lf 10134659219) (lf 7382745150) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 16912523388) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 119307280507029) (lf 3277089) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782372) (lf 16912621692) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 6375596059) (lf 3162443) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051482) (lf 125358553464916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531270608053633044) (lf 13355938164705535475754))) (node (node (node (lf 630829) (lf 811091) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 3539321) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 68725718605853)) (node (node (lf 117108257235091) (lf 3260675) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 14228185172) (lf 1433647) (lf 1433647)) (lf 12101532526851584983048) (lf 123710025212113)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930791) (lf 102266661453876) (lf 34638441930791) (lf 34638441930791)) (lf 7449731147) (lf 131407277777063)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (node (lf 4094074909) (lf 126458467762266) (lf 4094074909) (lf 4094074909)) (lf 1540282755446358086) (lf 13429788191944845393964)))) (node (node (node (node (lf 548883) (lf 8855504637150434525356) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 3408225) (lf 2886000675) (lf 2886000675)) (node (lf 4228341815) (lf 16108044394) (lf 4228341815) (lf 4228341815)) (lf 136903762043081)) (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230564) (lf 10201636888) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 125908377215173) (lf 139103322218701)) (node (node (lf 84022336846697872777953286) (lf 3162383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 10201735192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 6778806307)) (node (node (lf 1946378261) (lf 3440955) (lf 1946378261) (lf 1946378261)) (node (lf 3825655861) (lf 128655075131446) (lf 3825655861) (lf 3825655861)) (lf 114912858317001) (lf 132506789404873))) (node (node (node (lf 303109) (lf 132507192058031) (lf 303109) (lf 303109)) (node (lf 11611185315) (lf 3178857) (lf 11611185315) (lf 11611185315)) (lf 105015911309471) (lf 9150562459341049888920)) (node (node (lf 1319057) (lf 17249050845) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 15033475168) (lf 129205167022243) (lf 129205167022243)) (lf 98530627489893313900199942) (lf 52232909938767)) (node (node (lf 7896026205551422750854) (lf 3424537) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 92484965266054652776169490) (lf 15033573472) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1679437) (lf 13134568226422340206660)) (node (node (lf 14832378013) (lf 3227973) (lf 14832378013) (lf 14832378013)) (node (lf 12416622745) (lf 117661166649416) (lf 12416622745) (lf 12416622745)) (lf 6107619411) (lf 1925227))) (node (node (node (lf 9739988966106397196292) (lf 132507057856689) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 3391859) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1597507) (lf 14967087323)) (node (node (lf 1220629) (lf 141304224686305) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 1187975) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 1008928926440472734)) (node (node (lf 119309428007061) (lf 3195173) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 109961363914776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 61029942616135)) (node (node (lf 86441664369572614550798358) (lf 3342667) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819341499) (lf 136353669906516) (lf 12819341499) (lf 12819341499)) (lf 121510599237781) (lf 16040960235))) (node (node (node (lf 1679505) (lf 2039929) (lf 1679505) (lf 1679505)) (node (lf 11208532105) (lf 3391869) (lf 11208532105) (lf 11208532105)) (lf 55530505150531) (lf 68725987057741)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 14630838362) (lf 3154468903) (lf 3154468903)) (lf 119310502125765) (lf 141302345490641)) (node (node (lf 10404369013426501148690) (lf 3309873) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638307581975) (lf 119858847760436) (lf 34638307581975) (lf 34638307581975)) (lf 14027448523) (lf 130857454854310)) (node (node (lf 2214830105) (lf 3539287) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810925) (lf 138553095848026) (lf 68723570810925) (lf 68723570810925)) (lf 12617996332616565440534) (lf 132507057873101)))) (node (node (node (node (lf 1335429) (lf 7449960551) (lf 1335429) (lf 1335429)) (node (lf 6644129827) (lf 3342691) (lf 6644129827) (lf 6644129827)) (node (lf 4228309023) (lf 16913399932) (lf 4228309023) (lf 4228309023)) (lf 136904298930389)) (node (node (lf 1433735) (lf 1925339) (lf 1433735) (lf 1433735)) (node (lf 1044936280432214152) (lf 12214902838) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 8412670170696942895236) (lf 8265136760400524181660)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686383) (lf 12215001142) (lf 16174686383) (lf 16174686383)) (lf 12175256455500821782594) (lf 7181459523)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 8120639543) (lf 109963645616186) (lf 8120639543) (lf 8120639543)) (lf 123709085556937) (lf 15638257865))) (node (node (node (lf 1351813) (lf 1080995317913796782) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 3457387) (lf 125905692565667) (lf 125905692565667)) (lf 105015575691422) (lf 52233044189267)) (node (node (lf 1543675923) (lf 141304224653533) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 15436128358) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118210990497987) (lf 6376087583)) (node (node (lf 31338296188951) (lf 3162395) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339638579221) (lf 15436226662) (lf 31339638579221) (lf 31339638579221)) (lf 5436448837) (lf 13134568226422339960868)) (node (node (lf 8117414157133615939732) (lf 3211591) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116994424628740248) (lf 126457259802696) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 6107586579) (lf 59930565173323))) (node (node (node (lf 237585) (lf 141303419314353) (lf 237585) (lf 237585)) (node (lf 12282290339) (lf 3539315) (lf 12282290339) (lf 12282290339)) (lf 6644342851) (lf 53332555817045)) (node (node (lf 29139004497941) (lf 141304157569248) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 12080701492) (lf 15906218155) (lf 15906218155)) (lf 57729796874311) (lf 53332690051105)) (node (node (lf 7969714099905612644488) (lf 3211559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 61029808136231)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (node (lf 4094124077) (lf 125358687682646) (lf 4094124077) (lf 4094124077)) (lf 990910679573102740) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 206716307046456) (lf 1679517) (lf 1679517)) (node (lf 15637815463) (lf 3506557) (lf 15637815463) (lf 15637815463)) (lf 55531042054213) (lf 105180088500219139439820828)) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 15301927012) (lf 7449468967) (lf 7449468967)) (lf 114912455614601) (lf 141302345474265)) (node (node (lf 102814874558611) (lf 3424565) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 128654940913716) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 130857387475110)) (node (node (lf 123705863954589) (lf 3490139) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399665309) (lf 16107962464) (lf 103916399665309) (lf 103916399665309)) (lf 122060287959238) (lf 130307900350637)))) (node (node (node (node (lf 1597575) (lf 7449960495) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 3457381) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 136903762026649)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 13422862408) (lf 58827831861283) (lf 58827831861283)) (lf 47833655337027) (lf 1826911)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 13422960712) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 57731139264549)) (node (node (lf 6241624093) (lf 3506497) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 123157785346106) (lf 66524279119897) (lf 66524279119897)) (lf 8265082710607389065360) (lf 136904835899593))) (node (node (node (lf 188423) (lf 132507192107241) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 3309933) (lf 15369412773) (lf 15369412773)) (lf 4228325409) (lf 51133398278171)) (node (node (lf 1812127763) (lf 901214) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 1966213) (lf 3020251173) (lf 3020251173)) (lf 127008023060679) (lf 123710025195735)) (node (node (lf 10330428900450345598984) (lf 3391773) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538930286613) (lf 1966225) (lf 33538930286613) (lf 33538930286613)) (lf 7315497029) (lf 129757943210180)) (node (node (lf 4228128799) (lf 3408201) (lf 4228128799) (lf 4228128799)) (node (lf 33539064422427) (lf 138551887888456) (lf 33539064422427) (lf 33539064422427)) (lf 46734814781461) (lf 61030076801067))) (node (node (node (lf 368645) (lf 8892402629997261095088) (lf 368645) (lf 368645)) (node (lf 15503646887) (lf 3424633) (lf 15503646887) (lf 15503646887)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 83417800140907063963435012) (lf 3195139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 12483354682) (lf 12684992677) (lf 12684992677)) (lf 57729796874249) (lf 12986944728738600452128)) (node (node (lf 7969822190145161560200) (lf 3162411) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167217803412) (lf 16107372568) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 13208337187768711561254)) (node (node (lf 12819095703) (lf 3473749) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 136353804124246) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573102740) (lf 68726792478765))) (node (node (node (lf 385041) (lf 141303956185273) (lf 385041) (lf 385041)) (node (lf 12416589989) (lf 1105925) (lf 12416589989) (lf 12416589989)) (lf 97926681115943859833552900) (lf 139103322218715)) (node (node (lf 1237015) (lf 3211529) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 15704580202) (lf 12819243183) (lf 12819243183)) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 120409073901723) (lf 3359031) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 66527500755017)) (node (node (lf 1008894837821505680) (lf 3244381) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 122060220711062) (lf 132507057823949))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5461d860b19993436017802d063a0d2c1b88ced988e25ca3abc757199b07cc55647578c161d5c18e8a9119e230ea3abc02f005a0dc44bf88fb12e60d2c5488c3b0eae1eac3d08a9d15621c246764253954a000c09b81c301fe01740008a7d04a62a5408a8925124e23844728939122605a44be8ccd1569341e35188c28d5f07cc3578aac9a031a7c2fc4ccd84be33cc548831f005e00b412f8cf31a0132b636585fe92fb2a1453e88c3118215b44be425384a621ac6564cc599f6276a656c1f3155a21d43a6c031005a297447889db0b8e2a84357c6010bf20d1634f88c284a70dc4128cccd12fd001640a876e800704dc0e180ff000a04241288a95048a0174001800114fa103417a824d12ae238449c816907860ef41c483ab158200bc6798a9119fa0d1a128c0ff038600140848a9504a2091402e8a85000229f46798a91063e2a640b48cc5127215644708911011a0bdc460425181fe070c09b800502120d143bc8a95048a070c07f805d005e00b4001800114fa33cc548834b12e623ec4c589e5149a1d341288ab512ae238449c816902d616bc65686af04a60bbc67b474d8e9a1d4443685e311910d1654a8245068a2b04474c3ab070d0d164748a95048a0174001800114fa103417a824d12ae238449c816907860ef41a28a9107030e8c1c048e9952a091402e8003000229f44748d0704a2255c4708cf312722a4418f81689a0f23a4435887714b623ec51189e510d232dc02e8a85000229f46798a91063e05a449c88e1118233d6488897d904602324adc8f912f923a667a8cf3152100160e18003000229f40028d07022a24a4474895b049a094417a8d029a0f00141b78d069a17182c64c47578ef21d5a683c2451a062ad43bc8d069a130914683c76f1a0b20544604d038ea22302680ca9119ff0d2c67ec97519f723c467cca5d10e900161228137038603fc02e8003000229f40028a95022a249449488e111d224e44ad8169049a0bd41778cf315220c7c660897311f6262c67bc3d5078933d6017802d10ee29745388975069533ce1d18386800b2a9409b81c301fe0db41b7800515821d5c678c7a7157933be47b89e099db00c4017802b0e66286c675c8f1137e139c24e85fa99d31ccc673c5c719cb287c52589de99bb278464fca1512f5325e53889da98770ec444549b998c625e23abc1f3155a182c44283bf91a22af2002caa519ba09145428a7d193e2ad41258005153a21dc53188f513820efc64b8c3a877f0174000893902d200c4015887714c623d44e084e70eae3112002caa5193e2ad466f8ab100ba2a14017802d000229f443b8a5b14ba23ec478898b12ea0d2c548823f000a26e4046891111c224e41df81689373208446043bf878a0f6c5628abd00bf1ff43a04005954a327c55a887714b623ec51184cf00be2a14002800314fa0efc046891112262384472896113720a8c2578cd38e22324e40b8758877f324c1df8c9f156a21dc52f88f3133a296c47d805f150a334c46e89690626111266ecce5156a337466fc70919bd32ae11f835a993f00c40158c9f153a21dc53188f5138232ac2734ce58f222af266eccdd1561338e3ac8ce1991e296a66fc031005e1ccc638887699bb1e7455e4cdb8cb6229a66cc4a50eb1335e384873299a7017c02e8003000224dc4af816b19a60a8a66ac9c11496298a669c8190e22288c5268759093a129454e8ca719122a82668c8951589333e206838a999b23ec665ca5b10e9094e542800314fa02341298913199329644ac4cc791f6262a662c38b19872a1c53f842f085a0282660c31f197f00bc016834a997b12fc6534cbb891e143265cc34b1521328e3c38884938723dc4e14c9f806200bc0168c9f097e297465388f11542276c50d85c710ce1ccc6514cb7895a179c2b68758996b12fc3b94cb394b226e264fcc95193d32c6388886c995f129c2734cad8bce32ae24e8772995316a42e34ca78c0617ea652c8fb14b621da651cab10f121dca1a2c02f005a0d1443b8c6f98de25d264bc0310056325a650c5a91541327e43d8ac0993b0e9c1c34c9b8f1a32664688884992f139c2ae84ea992b12fc3c987729927017c02e8003000205a41508965927a291c4b24c91863e0f7c1a34c8f94f6288a646c4770e65322e3848730991316a44364c878c0a17e2642c9c714d226aa641c7430e82154c400807a99031d0c3a08553092531d62bf8c7498ff09643ca877298fb1c2c3eb87c498f71c2c3eb8c430f8a31e65368c7794f628c263ac30d014131ce38587cc98e3286c637ca7114b931b65ab80db16e131ae5258a2898d309241258c3d987a004a633c0cf0b893196111874498c723d450f4c6182120dca62fc4770b85316e62d89e498bb23c44ba834898b723ec4ec4c5992e60d22625c013044e312a62bc6110bf531564888c5380d23146470890491b7236c0094c4f81ba31360098c4b80d2236c53489029893296c623ca7b12fd1fee4878a6913a11fe63fd87f900f5311621188c098870fa44524c41897e17da61fc477176530f604688df14d6244261dc8e1187324440464c37914630d64798a729867293453d8a5a98630ea40ae4c2f824217ea616c4bf1857097c3b94c2981da176a613c23106bd309607985da98470e5c43a4c21891e307e11f8742983b0e5c1ce8b6498373054600877b1811) (ReplayFast.packedGroup 6 0xe9c206888b088e0f4c138835a826f2a9407f836f026e363c1ca839b19d62a54548840d1a6933ae675860b155a1814550887d071a0e541cd8a951522370464e4d8d9b1a172a6e1c9db14e2283a6e0c031005a2af44658ac50cd6172c4ed89dd11e223cc5078a7311821b8c45388a3102a16141e987d510be09ac1ad4ceb950e29fc1ca839b152a2a4469a8c9d04b617ec2fc857d03c602821b7caa501fe33ac3058605155a2a846e0836e9b7f00c40168dbe9b831034018802f005a00ac0f9841902822a544968d3511e22a446d9c97513b60d2c6b2c86b0b8d0dbe3058aad0c0a2a843078a9d006200b40158d6506de172c4ed88f1137e230c34f86d91ad336dc2714d65806200b40158dc099d703fc5528d691b662a846b28a9d1b862ab444287791aee00c40158ceb13b5370e018802d005607cc6e0c141125a23c44ed8dbf8b960dbe335865706de2b126d9c02f005a00ac643869f111236fc47a893112f20504461843d08320d3c6d94dbf910a1de42fd849d006200ac4e084e71aca2a726dec45f099536ce6d98a949b7710641c28a949ad335a420680ff083234b454a4db9904222fa6dbc49d0bfd35a66b48aa11a8a00c4016802b03e6050449688f113b6172c3358d9a9b6b0e9c4454d69954a03fc6b44db3874e2a426d8c7ff00f536be55e859d10e6297452f88f111e6286c4ce88c119ae112c40a881715620c4455c879b1b5b1fac42f4d0f950e29fc1338d0f014136ae1f48d9a9b4f0d3c688cda9114d01766738c8c8007000c02e8d111581335e018802f19ad35be247873e86db200c6b7405d80060db40848a9501fe01742068d351b4e2a426d4cc3512ed369e1cd8d93077a0fa4668ccd11531362e3358d8b1a79369661a89dc80bb070c001836d00ba0e346ce8d729b471c243ac4da18e121d7a6cfcd3d1541367646183bf0d4e2ab26cdcd5f1589366612f876e9a8300c40158c9d074e221c3bc87ab1a822a7202ec02b005a050449788f3133a01726cbcd3b15590176225805d150a000453e88c311821ae435882ed1aa50db6001836d1a230e846884d95904623026b6c4bf0ed93446016802b1ad90db602e81c3000229f41b68365022a2494470893902d2000c07f8ac11a2210341de8d3515220e6c6c9c02f005a00ac0a0834f1af624b2688cac100ba070c0008a7d06da0d9408a892511c224e40b58169154a000c07f8d109b230c240504d8f871a35ca6c6c9dd0dc636264798a109a2336241dc839b1a222a426c5c9e1114e23dc53b4d119a22341c5564d89806200b40158141125a24bc47888f312ea276c4ce8a1119822a4464e8d35061236246c2860b0c0a2ab455086570b9536261dc844707b62b144668435155a078c3518c870dba195c5504d878f1a22126c2c3a71111360e6bd899a9b0324cc47b8a6510e935fe35586e10ac3158445f4d7d8f5622126bdca7112e935e63bf88769aef32a45548d758d7e17e26b9ccf1110d35c65388a1a9adf201403d4d6d90ea05045328d6b942a24ca6b4c345190d0db61b68aa49acf1e944424d65910a1e9455e4d6388be17526b0c8170ec5357e4658abc9abb122c2ea4d5b92fe29ec4cc4d5991e6297a49bca69126d355e52f8a611339353e3d58c3a86db2a541ca8003005a00ac1b681409973230c2b688c086df224c554436d926623dc532892d11e2276c49588fb12fe03fc018802d06da1064461837110ea1a7c4358ac10b8e321c550436d83860db41b78cb91a9e2b126aac60b0bf1353e49788f3133a0174542800114fa111c22583db05d22a640b4893911c222644888ab9011a20744604cb9926623dc532892f11e6267402e8a85000229f46a78875158232e43058aad0896230c46082e90ada1a8c6a9c08d02d624446a8ca6b127132e649688f112ea00bc0168889076232e26a7c44b05d20174542800114fa230c460856d011a2444470893902d61a8c6a6caad119e2af26a5c40d1a75352630d888a9a771a9c461451d8a3a119269cc6b11a6710344614d2f8bce15ac45f40038006042454a813701fe34cc21e840d1a7221d46974d39881a00bc0168a5d11e225d41a78253152134ce0f98aad0006042454a813701fe00bc0168d33158234ec5628d451a862a4469c83e9069d351e1d588889a8b0efc5564d3d806200b469b4d3b81fe00bc0168d3b1a8a2a441a5831f1a7935164668d43806200b40158c9d074e222444386170c421de45508a9d0b4e171c4ed88f1137e350627384a71a7f097c55a4d3d912a2a6269dc8cd1a7300c4016897b11ee27841d588890c2e2a8469bc5a70b8d34d61d383849a67000c0f981370386018402e8031005a000443a8a5d11e2276c53788c30bc61ac42e38aa902d624dc46e889b112627ec54c8ac50cee34c61ed88a69a5f2b04696c3ab070934ae436897314f62932693c4850ba92026404807a8007349c0014d298cd6172a693c1c300ba000453e8413083205a408a893914d62492692c69f117d348e4538d2194ba347e5388a6e9a27196c3abc8f114de229a129c3a30709000e55282531582000c09b80ff0eae344c54a4d1d8c0a222a68dc6051111346655a8d1784be0e1a68ac823119132a6018802d1951344e1d581f3155a182c1df88889a23182c1d58c9d070a096c21a8d0f8d8e17e2686c605110933363c3888a8eaf34345488757156a)) (q (ReplayFast.packedGroup 6 0x376e1cb8a949a7f095c67946f399f60e3409b8003151a03fc3798aa51bb6187454e8d3f15220e4c0898d199a322a5269fc003151a376c30e8a9d0de62a9409b80ff1bc62a5467981131a7d379611f874110821db26f1ccfb06d2000c5468ddb0c322ab43798d3b15493786018802b1bc1270652589c09bbf3464089c1130efe377a6edccfb026e35341c68003151a03fc543802901e605642ed85d9035e154403d823b06bd1bce67d838d00062a3407f86070bf2378c54880f31bb61bcc0ac4de399f60e7409b4de189ce377e4e088f51bbb298c4384ddb81fe000c54686070bf233ec1c68a8701e605642ec8dd983ae06bc0ff4dd78d8a12ec2fe4db3871a04dc0018a8d01fe056c0798d4d873a2a4267dc13700022a446a68aa119f636ca6eac82d0ed935366ea813700022a446e98a9501fe00bc0168dd7154a21d452e88f112ea0d3c1c2840d07d234ec6a68ac49baf04dc0008a911ba62a540018a8d01fe181c2fd85f90afa33f4661c0ff1985375609b80011522374c54a800307522a326e9c02f005a33fe18e8cfe9ba31de43bd850d091e2ac26d3c7d50e7d33161228776800333146d3813700062a34000887514ba298c47888f513b6270469e8aa10c3218745568a9d02262ad46b48dc5152935a607f8d16995f2ae43eb8ab0822700c4015877f195d00060018a8d01fe000453e8aa50c2218343038a9d155a2a846b48a9502260e14493840d11ca244c09b8a85006200b453e887514ba297c47888f313b626742e588c1118615b40e586d7011a0bb42254d69826e03fc018802d005621d452e8a6311e223d44ed89c10b96370434f86d51ad1373e64b8a5c9b9727846e3c87311ee2992662cda7026e000c54680ff1b8e2a541c2840d198a2a9443a8a5d14be23c447989db133a34f455080f302b20d740f383d3088d331607f8387070a0c2409b8dcb154233146e6ca8714fe32a455485fb0bf21b2c2be80a09b97000c54680ff01e6056c137835e9b8f369c09b8003151a03fc543802910ea297447889db14de371c69e8aa101e605642ed85d90caa15440d7807b04760d8c1e983ff114e2b126e4c05302b5371e07f8aa50bf21a7c6e04da780060ebc5464d9f848a1dd26cdc8151b1f10644604d73848a1dba694c48f0bb533c64f0873511ee288209bcac11a5204dc0018a8d19e235cc1c688889b1709141c34d738c3e184c5508d8f1549357e47d89e50bcd33c61c68886826f34a4560813719e20e340018a8d1abe2a94445861f0c4a2a845568d9b07d2362a6afc003151a3516309888a9a8335dc3af4137958234a41c68137152134a65608d2900062a346a28aa5076a221c4448d410c3e367a6a2c003151a184c6e388889a532b046a28d731522000c5468d290c3e2a846d38d9a9a53371c6b98a911116357c3698d289b8f000c1da8a8c9b8b1a9c6e04db3806200bc0168db29b4f0fa43358da69987330454c8cc3070934a6017802d158a235c1f48d2913720d3a6d3c02f005a369a6e0c419118536ae53089e89b3b316c2f34d9394f627926b9c003151a0ecc09bc1371ae5363e69e8d4193be23d450f8d40826f04dc07f8d9d081a106469a8a94826f2a940018a8d0766184c4448137111535de6478a189a832af4694c7790f1a1e641dfcd29156904de6af87a7077e235a001c13715820e840014d2999ae2ac2687c23f13171e743a0436f88020ffc6a04253894e1d62001c137158200bc016887514ba23c44ba8cd1026e2b041b7887514ba23c45378a5b11f6262c0848a95000603fc5488253081a230c46086b11552224c44d8897158a2a6455c83db114a1d363da83c886df03fc09b8ac1154a0dbc1cf802f005a00ac43a8a5d14ca23c447b897512660d3c1a58141087a21ac0f9874d155925f64388a5d11e2286c4608cd7102e2ac455e8ab90d5f08fc3ce84e38fd61d021b7c4e3026e2b041d08a9106de2a5455280ff006200b4015800114fa21d452e8a6314ca23c447a88f713b62704499814103ce06f40f98115155a249c472891312fa2ad43578aa10b9635dc65486550c122aa454e86bf1a51138e09b8ac107422a441b78a95154a03fc0308a85006200b4015800114fa21d452e8a6314ca23c447a88f713b627044998141037a07cc08a8aad1246249c46e88e513a2244c4be8ab50d5e2a846bb86090dda2a742ff849d09c616342b0c55f0ac11abe0f98aad0d5e180420685f907161b14687497d92fa10341294d41900601ea502ca69140934a62ff8703093a16142714a0b806200b4694436f826e041407f8ac107322a94018802d005621d452d8a5d14ca23ec47888f712fe276c499814103e62ab41b786011542171c654886b150a29f420c88c111860dc42b686bd05ee246650588ef811a23bc48c436f805600b4560839910ea299447b89330282297447889db154a10640f98aad1aee1abc550413781fe04dc0848a9506de0e346a08d729a870f7c1e34d419a8234d46a58d449a830e6c548436f826e042454a80ff06de36ac017802d1a8207cc55686171542350c5488d3d13c223dc4bd8cd1869e0fa46684d41805a00ac0a0893111ea27046a08a911b26363c668c3d519a136ae6a38a9486df0dbc6a24d8f87d2364a1b7ca9506de2204675cd4b07090dbe0f9802b005a050449788f3133a2a541b78a911b56364a1b7cd35193a) (ReplayFast.packedGroup 6 0x934191842310da0a842db8e318f9a1f1c29a85169c5f2cec71583a3162e38b640b8d8e9c571c2c05880ad051a0a5c122887d168621c452d88fb1446389a714c3b1052d1d763a489db016602c404980911c421d743ea883d10c1388e06b83489c43088c05880ad0ef21dec3be872b052e2d0c58f83b10c36183c3138b1316462c9c5878d3781b634da3aeca1b04462cec38580b1015a1cbc2338e21163e11dc591875d1686388c1c6828d048a38a43ad8a2311f6296c4384e29902e2cea713c8170eb5388e59d870b0446119c7108b1f08ee2c8c3ae8b4310ee299447b893314be23cc5088a5b11f6288c40b8e229c4b0f542234e238eb2127425384d109aa2c9c3008607165e2c3c0f986e1027e1a7c07f85fe8ebb02cc05880ad0c0a187c3d38b27161e218c1488297094e2054122838d07560ec43ae8b17162628a418e810911ea26141ba4e218e9202cc05880ad0126024456787a910c60a442838297102a091424e838d0eba288c47d8a5b10ee2d0c1d5860f04d200942664e1f873a0c7c1ea83469c3b1ea459f4e1b8f222cfa70cc861167d385e3cb876c9c2b097c1c54e13920601a2708c393162d383e39585c69c1b0e7c43a4e0b90be2cfa704c3e9073a381e6f988a6986f30dc52f4e05852a097c58b4e038b4e380606d85c49bff1e0423b872e9bfb339c3974dfb893a119c28348db91ba236a6fcc4a70bcd37d66fa8a649bef1f544328b3e9beb33bc2e24df394e637c64798a5f10e937be1f488a69bdb0c7c6f5c0db069137a623b872f19ca170a6f3c8c1118615b43568de5811a209448b8a091491378e14d829f0c8e19140b181670a2a14446264c578242315a4e3ca69138d101e23085450931101620380750809378612f82949bbf153c2a5873e9bb720bc131876e9bab131c6ea4dd98aaa01ec34888129ba315442494dbf9b762ecc3058bae9b77183c3108bd49b67154424c4daf905e218a6a6c0af01662c9c597860b0e0934fe036806f0166204c4324d1991261a8c5f64cfb915229b447d8a31149a1f14320886c92fb188c38246f1897a1db2375c6070bf504de0ea8384822712fc2fd400181fe00041c6813702262a441c98a950de22a743758ddf15491bce3c8886482271bcc000c13700022a446e98a9500062a341d486f1153a04dc3758aa51ad2044c55a46eb826e1bac6a686eb0de704dc6ed81370de603fc6798d3f12f91bae0018a8d0dd6181c550860d155a33ec52e88f113b636fa375c1371a3204dc3758dae99f721d409b46eb80062a341d78cfb01fe03cc0ac85d90dd617e267dc13719f6346654886f1153a1bcc07f85fb093a36cc1c98d189b671bcc24e81370de22a7407f8dd31a33379c68c4cfb99f604dc6d7c6f101fe37aa67dc6f300062a3407f8a8701e605642ec8dd90bf11bce09b8003151a0e341d783a91bc22a42378ccfb152204dc3788aa500062a34379861d1b5d1bce67d8a910de22a9409b86f31b5f2a8469e89db11e22974668c39d10e91bce0018a8d00a633ec5488137005e00b43798db310e62974478897519a1330e63888708de7000c546805301fe33ec5488dbb02ba056c0d58cc30ef2000c54680ff00a633ec5488dbb02ba04dc0fc8daf156a1bcc5438a7f097a028412e829506021dba661c137073a2a1c0ff8dd3013a21d454a8a6712b6330a6ddc1370006378c54646f38de6142a6d7cdd10de7167455e46f1950e29fc07f8003151a18440298de502ba056c0d58cfb0bf612ec2fc81d7014212fc55a81e7026e2a44379839d03fe1bc46f48daf081a36ea6f4c779157a0c5c431830b052937960018a8d026e33ec5488de3871a0ea46f0cdd31529365e432830110b533ee09b8003151a33ec5528de10c3a2a8469e89db11e229744388003151a378430e8aa119f62a941d78d969bc304dc67d8aa500062a341d7805301fe056c0798aa11a7a276c4788a5d10e2000c54680ff00a60ebc0ad80f3154233ec5528d97826e34fc54a8d3d13b623c452e8c2299f7000c54680ff0c2217ec6cb8003151a03fc02983af0c22056c0798aa1026e039467d88f11b9b29744384cfb897e2ad44ed8a1b1b9a335c04d8ab10f4633ea6cbc003151a03fc30885fb0ef2000c54680ff00a60ebc308815b01ca057467d81d70bf133ee5438a7f005212ec25b80a1004e08c412a82928de704dc67d86f31a991bee12b83868de704dc3798aa11bc22a9469e89db11e2297443887790df62a743c08de5156237a411f845f0e851bee09b8cfb071a378455286f3154234f44ed88f114ba21c469f8a9506d2000c54686fb0c46365a69fc779026e000c54680ff150e00a4679825f156a1dec5588abd047e0d7c0778c828df7000c5468053026e378455286f3154234f44ed88f114ba21c43bc8a0f19f60e3407f815d03ce34fc28585850df62ab435386e09a7f000c54680ff00a633ec1c6815b01ca057409b8a8714fe00a41cb8a9519e60e1469f825b03aa009c25a80a09bc304dc3798cfb071a000c54680ff1bc6184454e8de11bca0e5c54a8cf312fb0e1412f840d12fa2ad26f2c7790f021dfc5588abd1bca2ad26f1c1370de603fc6f18deb8bf6378654e849d1bce2ad42628de11bd32a7401487790f022ac411f8c809bcf1dfc6f04de399f60e340018a8d01fe014c0ad80e50bf633ec09b80ff14fe00a425b80271a7e))) (q (q (ReplayFast.packedGroup 6 0x38fc69f4e7b8762221a71fcb3b0e161d7471c8b270ef239b459780b301623a3271dc5a70b8938e67368b2f0c0a38fc59187350cd639ea69fcb3b0e161d747368b2f168e01bc036871d102602cc05887311432287447d88f3144629cc451866b1646186c3028b1f164e34fc43e8e8c9a7f34fc59f4e0583d61b8269fc06f00da1c744098b3b0e1602cc0588d3f10c21e3440a8253166d28c65a3806f00da1c744098b3b0e1630cc3858a87016602c405187790ef62cfc59b885f102a324c43a8a5b14ba23ec4788a31143629bc63e87c7117e1cd472a88a308a614c416086390aca067c0348517138e240a649c0b1015a0e341cc8e049867330c39848f790da30cc43b483f8ef21e346498b3686a7028c05880b3150e2b2c59d875d019e1b9447b8b3f0e1604c41a98e3b165e224c59586a31266225458d8e931646174445d809300de14a474c8a19143623ec47889e51462293452e883f164e181474b8871168520fe59d8acf151616bc2f3886d1c72127418f8b1708ca2c4c07680271d4220fc7518b37102e3a743e34ea384ca1dda750c0b30162024c0488863107a3a7e13287729d33028c05880b3150e2b2c59d875d165e1a8c44a8b1b1d262c8c385809301221cc439a877910c6205441e8e97164e16bc74c88fb146229343e3886d1d3b0f044644e999d2e1de459781311256296c74c8b430c36221c58f838d09ba3a6e0f981409d331de405980b1015a21bc31888750a0e0e343b582949d2f18143018b430f022c7a749c70b0b52195c2e289d913be23ec47a89f11462287c6f187310f8e1de440a8862926701bc03589329cf733942e54e3b9c7602cc0578093011e18d473d85cf0c023a4636887029cf718d40678e6d16861c7405980af015a024c047806f00d62a2c59180f90b52008c6738499163e182459386d10d621c0c32a85c513b2277c47d88f513ca287c2f38731093a1de42834e6d8c1639ec59348f79676033c4498b2b11ee2cbc4d0c8cf167d23de35188f7167d24ce2e7869691ef232c5a183a103e621d453288f71266230c45f8dc10276103440b8b1701fe385459b46e596761f5c5a38b3f0dca233c4bacb2f112a224c58d8b2b0ecb104c68346e586a61f5459d87d7168e2cfc09880b30162024c048806f00d62a2c6fb8861117620f444985cf0f1e1e343b2869701f218bc37280c70bfd0d4e59d83d313422d0c74987d50fae2d1c59f897506ae0d4c1fc8e8f16363a4452f88f3133a0e8405980b108262304223881503e621844678b2e92eb26845a183d30262033c3ae871d00da01ac5458b1301ee0e7c010834f048625d44788a5d10ee1dec7368b369d2726845a183d3019e1d747498b13073e33f667e834e9d272cec385835706a63a3c3988a1b11e22974748c3a110ed3a3e05880ad1c831de414b4ce79bfe11dc67349a1819e1d7459d870b13422c9c30586051c7e2cbc5918e410e6a287c47a89df0b8e172c2d4866b1c8f2cac4498b469c83391c59d49a187a63a3c4d087d51c812686067875d16761c2c7488e7b165d23e647c89a09d230f4c7478e910eba2cec3858e930ef21cc450c88fb14463a5458f8e971cfa2cda74bc77919253a563d28b3e9927129c6494e93816602c459f8e899d12218a748c8cb167d3a3e067875d16761c2c38e80b3016201bc0368b4710261f5c73d8b2f1caa29cc4798a1d0e621de4746cb3f1d17217c744c8151d0f1a9c45f4e7b8c42185c58f8b230b4e11dc737cce70e691d761118e6f16861d7473d4e859b4a22a2741c22306bd1d767378b430eba23c44c08e8307622c4a741c883071a088c05880ad07560a4458b82451d030c7473fc41906e139f63c68b3e9cf702c405682971cf31e9c59f4c35986a287273bc3a706b539d605880ad07560a5a737c75d11e229747374e738ef621c2736ce6d10ee0e341cb8e73162d39b605880ad1cd939ce05880ad04be0a32738c77910e139be11180b1015a21c4736c779052e0e3443a4e6b8caa1772734c7d91ccf11d43974e658b62236a731c1091cc3103c1b94e5f91261b4272ecb2f1cb719ac4514e59919e22ea72bc767071539563eb88a49ca718443038b1f1bfe2c8a728c5ab0b5a3132727cc4906e5393638587d908f21cba725c78d1196221a724c97f14f624aa723c7d50fae2d1c720ce41167d3916067835e9bef02cc0588df69c872b2c54380a301a603646264e41816602c404980911196219471ec8610f1a20f271cc32510d91d7611180b1015a1d7459b8e3916861e54148829704be22041d88b1716260c7471e8b3e9c7f183c3028b1f08ee2c8a71eca4f14662cec385871d016602c469f886310ca20543ea84190f8a21b446486411c77224c5954e398eba2cdc11180b1015a386c148824504be0a5c38e8e1b167e0e3458b80b3016201bc036887514b623ec4bf841906e2230419288151636217c44a88129c6f22fc40a876c9c6b0e34719c41906ed13562f584d5027938be0f780d70275237e53588de9c5707c462acc550119388624e85ea92b304242f548e585960b14226475d8eba2cfa470c31d06e51d764ed822316761c2c710875d1c5622045a1887114b623ec5118e2f162608941138817149e28cc5658a87016202b4051875b0eb2091414887a9163e128425288bf11820bd40e6808d1222244c47088e511be25844e489590026) (ReplayFast.packedGroup 6 0x2c9c2d786a1167e232c514878d11662192514c8cb016602c459b84a70bce27ac5258a2914623af443087990fda2ccc59d8709107d3c262d786a1143d3c1e5878b2f0d463c1c5308a5f117e205459f8e711d793c1e32a8a111d653c0607f8f011e0b1a8c32a86070c3e2c9c5a185af0bd2279453d8a0d14b61b7469d88bf167e205475e8779087e21ea780c6a301fe19545878f01164e16bc2f489e514f628347594f03902a2182780c60516862c3c32a8e469dff1ff44304ca5994a25fa6c4c1f30dba362443d4efd8efe2cda509ca1514253bee4cd84468a0b141458f4c7998f21f1a77cc0af015a0ecc30f8eda9def127477ac0ff0bd93bce0f98a1f1de33a4c36e4eef87a6229a776c3df114d3bae07f85e89c730e5c1d08e53162e2c3c08c80f31c713ba61d588869dcf1dfc4384ed990ea3b2e1d08b0e9d5f37cc4514e939b26283273cc78f0f362cdc3848b329cdb39b47498ed91d5e39e468d8b429cf33b6473c8b171d962d1c749869f0caa3b7c4784eaf9db23b2c5a38e930d3e19541c68eaf168623c659f80b30162330c3bc887314ba23c453788bf114620543ea8860998702cc0588cc29d5f18147574ee5991e29b2771c08f159e0514063812a9dc329e44ad83469db3024c0478ed89dbf02bc056838d07260e645898b0f0c0e3b6e079815e9cf33a4c73c8b431d8a3b6c73c8edd90ea2d0a76dcb3f1d962d1c34f8655016602c4049808f14ba23c453788bf114620543ea88611db31ba476c4e3d816602b43bc87811c7939e67498605075639e44454ed98c9e1b3276bc3e91dab1b74769c8a71da3347c5074ecf815e02b40908ecd875a0572765ce930126023c342868b0d993b2638887589d8f0c741a34ec5815e02b41c6839707422c5c58781210c0e0572761c1210dd53b0621e86dc9d7f119c2ed4ebd816602c443188b710bd3aee05980b111961e344314eb98faa1cba75bc5c3191e276275ac60f11153ace0f986dc9d63036c1a54eaf9cf222124c1ca611305289e5308a269d5b1fb459f4eab904e2cfa754c7ed10793a9e06d8df510ed3a6605780ad071a0e7c74c4ea5912a2c6a749ce930d3e3a8644a8b1b1d3b104c4614e9b819e172274ccb0f1d2f04840ae4e95874221d2749ce6d00de01ac34e86bf0d353a3e4f68a15130d3a364f38a71149d286e3bc8a1a9d13169c2538c5b88ee179c62d85c29cdb024c047864f0da1394e05780ad071a0e840ae8b0e9c8f0e840f988750dba36266c48a5e9c7f169c3cf8787163e2cdc2538d9d9b3a38ea71ec50d163d38e605780ad011e2b3c096812f074a057a6fbcd9314b5371e3fe8b3e99e3033c06d835d1625287e08485e891f7371c4f648f591f627942f448dd91ba0d221b4ca1b06d21d7459d870b19e22cbc31286210c2e2c3c58f8b2301b6169c23b8c8d1626286450f88fb11ea279452689df10da170c32a8df7167d37ee2f488c901fe042469fc40d1a7d37de05980b1015e23444318703102a1a7c46485e9081a0dac07f8d3f9a6a2c5a678ca1b0e3a02cc05886a7167e3a2405980b100de01b446588bf1026339e40a885e9987218c518c815117d286e3ae8b3b0e162cfc3d28a1b163e1cc46bb883e8dcb169c2e1436986d23a5437248f3816202b4474c3ab1bc123766c989728dcb2cfc1b48621165e1a9c30d8b230b4e1d7459d870b016602b437288dd13b2277c47d88f513ca287c2f38dfb0e69237630d8b230c422cbc71d866b0cae391a1b4c75d16762c7c1b48b230c2e2cbc46e87790efa2cdc47983ab11d1237658f8b3b0eba0da45918617165e1c2c38e80b3016201bc03686a7167e286c3988a1911f6288c41f88bf102a217c43188cb1025137659d875d06d22c8c26e8b3f0c2e2cbc30f8b0f0eba2cec38588dd0d4e286c3988a1911f627942f480ff02122c5c699838494372cec05980b1012602443ea86e510fa38f246ec0b3016222044418e8889bb2cec3ae83691646185c597861f161e1c2c3bc877d167e2cdc35386e511ba23ec4958a190e6a1374479838d1d3523ce05880ad052a097c474cdc5162d23764f285e901fe042458b825f11d11b963eb8df711962d1a1b4c70b0b4e11dc2e389df11ea287c39a8c8d0fae1de446e8b4686a71d7459d870b019e0d4c58786e5168e23cc59183690c26189c5938b1f0b4e11dc2e389df11ea287c39a8c8d0ef2237659f88cb1bed0da659d875d06a62c3c4798b23019e1c2c5a18369165e18343118b27163e169c3c0847700b90da65a18b3b0eba0d4c58788f316461c2c1b48b270c222c7c314c781198632321b4c6d316862cec3ae8353161e23cc2f08629099e2cec3ae8353161e23cc59185a7019e053c38e80b3016202b4567806d151623743bc877b1d1e2cdc14a821b04be090c58b86a701ca009c25c850708ce171c4ec89db11f623c44f28a5d0bd234ec1b4887491bb2c8c2d3870b15962a1c051887114b6297447d88f113ca276c50d8e3b0b8e1cc4726866d08e21f6c034890311ba26d435388bf0bce207440b84b091e7033c3728b470c3225d2372c70b0fae1b94591861f0c3a2d0c58f878118651b963728b4311e62cbc3068623164e2c7c2d38ce691e719ac4518a7311e6277450e8e3b1ca62c9a372ce6d1c72189c5978b27163e19ac23b8cf11c750d4e067875d0e3a01bc03686e506a62d1c4098a311686)) (q (ReplayFast.packedGroup 6 0x286e3c38a1b166525fe2b1889312fd24be530892e92ff35344bf8b43164e01ac03786050c161a726a6cd4d162e2d1c59385631cda19542fc80ff1df23c8c5894f3f88323d1a791c89b1636108c7a34ef98ac63c8c33d8b2f12fe2d0c7368b271a9a3be45878b171e7e17e407f8b47162e07cc1ca889b16360f6c19284471ab60dca791ce6d12fe2d0c05980af00d601bc791869c9e8f0c746f7838f1e6935364bf8b431cda3d1c3698eff1a993d1e593897f168601ac037869d1e8b18147a0c3ab1e73222444587a711ad3b9644d84349dbf3b94451497f964e01ac0378f3312fe3ce476f8f411d8a1a727a1c60318813d0673680b3015e3d04382860d1db13d0673686f70bf2048476c4f3990ea3b7e5a38dfb8caa29745388a6f0ac634c479d497f968e2cfc32a8b1712fe37ec43a80b3016229745388a6f11461f546cd88609bf725fc58b8e6d016602bc035806f1dbe0e6434e8b0f0c1a1c126f3c0b301621f544308865104e1e147a08b3a92ff2c5c5a38b3f1cda02cc058806b00de19541cb8f391bce2c8c34e86f70bf217dc07f84bf08322c7c43a8a5d14b629c453d89db14de25fc45188c106e61f5440a886b10be170c3c28dfa9bcf21d42b1867b165e195452e8a5b14e229ec537897f11463cec3ea8749167e2b2c05980b10146108c1928c4506e2205417b885f1bce1e147a0c7d716653ce658b85631e723cfe2118f3a9e7b065c36e4f39966e3ce42b14f3b91362c6a79cc8c1102e3cde44b8b3a9e6b29cc4c183729e67224c2b14e4f863a0e4c72749899346262278acb0f02422c5a75ec023098a04ac2ff4dfb88ee2cca34bc1f30dc5158e73680b3015e01ac03785631bf61a5c34d89a10e0937ee59f8dfb0d162cbc5958f150d4622fc40a87911d793cc62538f2f8bce1d64796cc6b13d53cae05980ad159e024c285850d0902133278acf15115e37ea78acb371bf61a2c5978b2b0d4622fc754c0b30162205440b88610fda2cea71cc0b3016202440498ebd1d5221926fdc5631cda02cc057806b00de1a643828dfb167e23445a1839d1d8a38e26fdce6d0166158c057806b00de1a643828eff16863c543bc80b30ac62cac5a38dfb166602b432a87810ef62c7c59f8b370a16127425f8b270d6216bc7928f29914629cc53089e90bcd3c9e0ab8b0e9e4b02cc05887d50fae217c4138b3a9e3f356443d4f159cda02cc2b180af00d601bc34c87051e2a3c4a78cc2590edd3c566fd8b33168e19544398a5d14e229bc4518d310fae3c7c58d4e359a4221ca6fdc5631bf601ac03786990d363c647368f250caa39b471a4e998ef21dfc78a4e359c6a2cdc5a180b3015e1c145a38acf012617dc4698ec51d32132c3cd8cba9d33117c25b8b1f0efe21cc52e8a7114de228c3ea879d0e7d38d65a18b470bf23a64589878b1c693a666f78a7314c2297c43a8edf1d322c5a71ac0ff168e02c4056823f0e820a5c14887d5074609144518b1714e6260c71a4f25816602bc791ceff0e093c8620683829e371e1c3b74f199cda02cc2b180af00d601bc6fd86990e0a3c4c035806f1bf6158c34d8b2b164e16bc3588f19163e230c45f8413102a2c6c7908a6113d2297c78d4f219bf62d1c5958b270b5e1ac432a89f514e6191445187b31e3f226459d4f1d8f3e32ea78dc8710bce1de43bf849d0eda2cda78cccbb1e2f1e6c59f4f1599762c7a789cb431dff234459f4dfb915e37ec77f8b3e9e2308fc5894cbb816602b465d4eff816602c477f4f0f893a179a786ce3f167d37ee6fd8b3e9e17057c5874f0590e23aae6e785c29c7338e45894dfb902a158c5958e6d016602bc7558dfa9e031e6c6b74eab919e1c1271fc7fd016602c4465879910c937ee59788f18d4622fa45ac49d0bed158e5958e6d00d601bc32a85630da61bdc45a8b271a9a1804304860d16862c8c34d8b1f161e16a41d088f1166638fc6fd4c9f847e1e2c3a149e193c2327c1a44e8f88ce170a71fc0b3016202440498891116620e441e878510c937ee05980b1116638624f2c413118123c63c084771b96170a45ac563165601ac03786550b5e23c45a186170c4a1884591869b161e2c7c45a8b3308ee170c4ec8a7b13ca1ac47448b3709ba3aec59f44dd902a37ec58980db1d561372678c109072a287c20c8e8f06e522d64788b4300de01ac2b186170d36188458f8625161e2c8c59585af0dee19543588f01162622d458b8109072a287c20c89ed142a261c1b983251d4922d65878655074e221c71f88b519e13c0606d8e3b1c7e276453d89e50bce12742538e37166d23c659586b111e13a8638587309227244c0464c37986e21c2671c4a70bd524e667188709267348443848f18ac62cac2d786f71596028c32a893310ea297452d8a7114f6276c4f98a4f13ca191432388bf1186179c2f482f90ad6072422c80bf011a2444535893913923a84591868b11e22d1a750ce3b0b86063c29881690a320f0c3de886c94531e1439f49339d42158c035806f0d361864765487981fe05522b1cb2b015e02b4035806f165e1a5c34c89331e0228a40aa838d0c3e2d0c3038b2702623c1459f86550b5e1a8469d81c9117e0be440a8acb01463af43bc887914ba296c5388a7b13e6279432286470bce158c05f808d122a291c4948dc1021d3c1e26b86da94532cbc05980b11e0e2d0c30d8605163e) (q (ReplayFast.packedGroup 6 0x3af600f8ebc9ecf1c247b3436f8ffa0dba7a5c61b1e9538be1cd8e2e9ac31c446b04fad876a3eb27bac04b1ee93e961da8fa49ba70e4c6e94111807e0442189c0a9062507d605381f481c300b407040e3805a038a114c02f045108b6017822c845700bc1154115807e0452087c03f021d093e020824e849b010412644af808612ba259c043096512c602184b088fb00c423e447b806211ea027c02b009d1636055858c8b1702ac2c540518056014206fc02d01bd3fb60588fec9ec302cc7b04ecf8c263b3a6d6c7851b5936f60258dbc9ba300e46e848f38f2a23ca6d9c0391b65133602584cc8993012c26444cb8096132a24bc039092d169605985a48b3f02cc2cf45a38166168a2d0c0b30b4103de01a80f681f300d407c40fb806a03ea0fec0af03f908060578200840702bc1014055808a015263ac04b18e904ae023812a825b011c096412f808e04ba249c039092503f601a80fc863702c418d41ff815e07fa134c04904d1126601c8498892b00e424a449b8072126a121c03704853eae01a8faa9c73151471c44078072101a7f7c7a11115388671087749fdb0b4418d4feb8fea1d027f4c1f30736111a658c0790815293e5388a4f196115d642e857510c93f9e029850a9fcb0e446304a37949628da7f1c4bf0c12140a7f0cfd310e93f7e13785069fbb37cc72a4fdb885223027ecc05302bd3f5e35888be9f8f0d1c4bbca6112ed28ce3588bc2922329c451949059f962074046891114d624147e387df0fba01a27eac48d0e8d3f4e5378a5c9fa316bc5e04fcf8fde1fc403d4fcd833a229a487c90f01193b262538ec888ff13a4275845108fd3f2e3388fc987e2229a7e3c8a511460fc41f7866f00d13f1617c82f706e13f0e2158fc18d5a230a7dfc0d707e20d22485c0691412242a7dec6b10b5e179a7ddc1b30dfd3ee632d8bc29f6f347c4f34fb58e122f1a70bc4bf1c2d237e46f80129f3312747cc4c5180d231444b549af94b226ba7d9c2eb05d20dc27d8c0cf06913ebe4e989ad94d626b27d6c7ab0c4e223a7d5c0c9034a03ea7d4c49d0ee13e9e24e876c9f4b014c313815c9f47196c4514fa182122d427cfc0530a193e7644c82b294df29c453788a49f37189c4454f999a4a17fa7cbc2490e2a1d6a7cac7ab0c1e22327c9c6a31f23205c45f4f8f8b161fee3fd808c9f1b1eac4454f8b8f42221a7c4c3d31149148e29184649f0f16bc5e14f859792205c44c8bca9b63123439f480d900236c2405c80b00f220324daca6913693e0e12f83829f030c9421183c69eff09941c5443383be078c64344318866026c2184f7d8efe129c4388df70bd93cf65398a110ce23cf44534f7b88563de635d88c29eef13242b8857f10bd3dd62178c749ee70c1c1594f718d2a1a4c03d46918d1e1a4403d4f6f8cae3db63518e469ed701dc03c84029ed3078c21a4f678ef621cc670875e9ecb0d7c1ad81b101f13d8e1ed8ba49903320401c87429ec3153c2cf4de98e1237a27afc325081e0dc27aec7a71cf53d6e527886c9eb3134436d4f5784661d026c8c0491b213d5601a80390bb53d4e2d48c5e9ea3183c6b34f4f88ee276a7a6c2db08053a3618f831d16fd3a2e30285d8991311dc644872f18c6294a71fc1df0bfd38f6384870b180d243e534890e9c7311842934d7797da186c5d84cc38eb235dc3974a5f806a06c41b64a4390da3a342f3436f95660dbc5b949dd806a00e42ee4903966e3ccc5a3883f16862ccc4bf85630caa240c597867b1646169c52187790f022cfc58f8f25114629cc53089dd14be170c43a8467192638f43118b0e948721c47828a5d08ee29c458f8a6f11462cfc3c78f2492073ccc5a3883f16862ccc4bf80a3150e195436986a7198621c452e8a5f14e229845378a11114e228c36d86dd1d0e34ec0cb82cf0fae1f842b082f900d220944818a691485330e3bc8b3f11aa330a69fc78f167d286e046810f122a291c49449e9863e0d1a4edc5c319ca1cca41fcb3f0ac620fc3428b231c7e2ccc465897f0cfe2cbc50d8b370caa38e435387a51d122c7a41fc56313b619ec597897f14362cdc32a883f0c3e186c5878b1f094e2d1c35381f30dba28445078a6114e227a453785ed1bde34ec6e080ff1a7e2c4a41fcb3f0caa158c4bf8a1b13b619ec597883f0f322cdc05980b11d161fac59d8edf902e3a1a41fc5e11e962c7c5a38b37016602c4048806d012601bc5998709112e2cec409883d0fae217c76f883e9e971e947954f498fae228a511c7d51145141605980ad093a129c28249db968e25fc50d8e6d016602bc035806f0caa2c8c34e8eff0e0a18943108b0f163e2cfc59b85a7094e288c59980b301621e6443288630faa1fac40a8b3b0e22221c4ed8a7113ce17ac08483ab162d276e4ed8a6f1466293c2e185c511521f1c436847308d208541608e42944702cc058870908ee1df42e189d914f6288c3ac8815167e1e9c4314a1b8ac6225c50d4dad816602c44138dac9e3b186c78e4e7d9b4a170a6a6ca6113b9286e73e8a1b12fe158c4428b3f11a23d2250dc97f143625fc2b18d4d0dee3d2659786a71e47230c2098f3a9a9b3ccc6a68b3e943b298450e4d4d910e2d1c4bf8563016602c432a8de710c620546a68b2f0cf618945918b0f0b4e228c5398a6113ba171446080db16260e9c77cc419162d35364bf86a71985) (ReplayFast.packedGroup 6 0x43be090815aa1db158436f50eb891e1752874c4890ba9439e49e816aa1cb225c60850e3837e1b72870c7bf0545437e3099064a1bb16b406a85c4a1b731ac48b488d8c4e1e4c4464d2f8d7234ba86cc56b0bcd435e35c8db8a15b1aac85650cd921e433461c50d58e162dda869c47709cd43463c78d6ca19f11dc8618f04a19b384c23688dea1971c3c38688dea1931a9c84c50c7902e2fd2862d0791c02430e2d585ad11bd430681e84c5190142fe10f82b0a17b26041b988c31a0303fc68050bb87aa427285cd0b704ca17fc36490908227184408950b784ca131c84850b390ea297464b90b288af115c4d450b5921e30e4709907908f2172a859c90f122630e4709907908da238c858c5ad01aa37d2236c5ab08da170a857cd59131d40661b98fc520320442856c5610db53b3e58b8b0f1d9e2c9a855c4d10dc142a63cc8abea14f1c2c5ed50a588ee172a851c245160d428655987fd157d427e2d587171281427606d8fe92137360c1a450998b4e17a284bc5a71281425618f83dd212703741a45091803e006c024508f8f8e14d43e6508d8f0a1d02845c897182540d6385881f206942260c78d5385e6354a62bc4bf18ad421e4e8858aa10b20546924df59bea21d2841c81f1181420632f9012a0ff209c3b6507d88ce171a83dc5370dc541e6336866918a541de1a585bf90ce16fc3994931938224c24dcc9b9069541d62d585ad11b541ce334905a98bf16a432b8c5ea0e31a7c07f8c86a0df16dc471506d8fce01a4520506b884e230a834cb3515f23152833c60720cb04842fc50638e2e41862da89a8a0bf181c2ea505d8446387a32cc65920b7162436d50599e8632f46b6858103c21b3282bc7fd10b541566ef859ea0a704841c2505197d6413e3518bf6a09b16dc2da81651879357e6af8a5aa097263c4fa8de30789412623382230e85411e06d86570b8941162538bbaa0871e6460b50418afe132281fc891181d40f63c3876ca0771e643a050398912119281bc5710b3d40d63988c390fb2314a819c427084a3152818c891182140be3c68886a05b187c815c3ad111140a607f8384a04f059c626502591222d72524ca491049408e3c98884a04302ac05386e093ab24f44ea858a96572cac00f801b003a27f280fc47d002626ca4dac45b0aba17142e180d509a214dc4da501d863e26a280dc9a318ee378c3e35011a02205a24dac47d135626d446d8715096140664938912a02f22445f450158cd2404e23c85c2a023354461c500f9872247406f500d8b5e17a2805d00917c61ac45ea50098d461a9c5e94d199a322fe2803c32506e140162ed845f0bf5400e5fc865b17d940062b9857d0a153ffe2078ffd87b611127fdc1090bd93fe65c787d717153fde049808f0d993fb6183830b04413d6e13187769c4f1e3c3b64cdf8096011c2fd4b0b83e61b7a583c7111c4d2bde74e8af696072bac5c8435386a62cca57fce3d15f71f5c3974af79b822dfa579c70b0e5d2bbe60787d718012bae21188c295cf00dc01a835e95c707840964adf96aa04245c34adb95ae1a642ea4ad78bb606cc2ea4ad3824e0e12567c9fd0cb6294a566c07703052b1e02580490eed2aae5a483ad16c92a0e30d8a7f8f26222a53dc61b14e31e7c4454a6b8ef6337a013cabf004d29865538a6094b32a8c52c4a57952e295a52acac714a9294e5578a5294a32b0c5284a4d95762932525ca9f1495291e5498a46947b2a3c51e4a17956e285a50acab31429282654d8a0893fb2aac4fe40a1951602824fbca8b13ed27ce54489f2808b00cc022403b950200ea4cbc029132d29a617d8fec80ab00cc02a404f814a013a028c0a500a1013e01e804e80a300f402840a19506028200fc01f0141007600e80a08037006c05040279606009a530caeb004d2966573802694af2b6c0134a559616009a529caf3004d29465838026949b2bfc0134a4b95c6009a523cad7004d28f65698026942f2bec0134a1595ee009a504cadf004d27f6577802693ef2b3c01349f3959a009a04bc097004d025604a80268097012c01340498092009a022c045004d00ee01d8026932f29fc01340998132009a023c047004d01a64cb80688027265c009408d94120232475ca0911d5273650489cc929328244a44909948e2422476ca4711d9239e52388e693ab291c4ea49bb948e26ea4d8ca471361238e52c88e292a329644a8492794b2249a48fca59123d240652c890093e329ac51e49ed94d627f24e4ca6b139125865358960929f29ac4a7491d94d624724afca6912bd25565348954924729a4491494194c2250210cca61043126a65388f5a922b29c448a41a194e206824d3ca7113e52636538898c927f29ec49f49a394f627c20e7c9a3039d264e4d18992926b268c49a490d942a24324d2ca1513ed25c650a89ec88bb292c22e486d94ae21b24a5ca5510d92506528886c927f2934436491794a621b238dca170e3511764d3845c922b269422e490d93521172197c971065d08664a58218839f25040e741a1927e0682046c9170119242648a808c80d324340344907920e01a2476c90900d1004e476801291d723ac00948e791ce004a471c8e300253fd63bc823f0efe2eec7f9c48f0e8513762d384dc99131c2c6444cc38e12330a6f4c77d1bd131a60208c689fe321d45fc4f7780963dda753c39f1d4d))))) (q (q (q (ReplayFast.packedGroup 6 0x296430b91b6a597176c52c52c988a6145a938d271110d49fe93f8986a44b16a491252c7a4e6221a871c6a921c54b1652c92c38caa2772960c0510279489606d9224a57f18647aa52bd8c023d5295dc93f14b54ae62138fc0a56f112c0cb8444a56b4acc2238199032a38ea959c19f033638ea850cab321421d12958c815118d4abe1ef8fe0a55b089c1f28346a5570b3462a52a988523f1446052a78032005c00a86550cd64a964ee8a58a5471a142ee529d9a3e4a7445152a18b820d2a94fc82721a14a7664b89a90e42170a94dc87514a14a6607f929783ce055294ad075129a08a2949c019002e005401352918e1a1c3c46d528f85260a5c17e831aa51b27842e5528b8c264a261da8888a50f006400b801524f943be01a803321dd4a1643385c6a5071c0c43e86fea50349c4442527f92e2256293ec8d1004d23762d380db11ba287a93dc15f02b6074c0ff52799196009a93bc1f31c06370e6e186dca4eb0be462a52738032005c00a92718f4e009a66eccdd0b8549be23c8471189949ae00c8017002a49aa936c93f14d949ae3d280269e5f1c447975269823a0552933c89313f949960eb81fea4c71a9c57b52618fc60fac4554ea18c0217623fbc2271d411fd63fb87f500f5497e079835ca4bb01dc03a8812a4b70f4c1b052598bd63cb6796875ea4af1e942865255895612b461e525387fe100403d5251881e0dcc927c98910d9411e2d49046a49b1fac42d524b8b4e036c924c9e10b8d491e2ce850aa48b117c2664c5d98ba2602921c2ef041e0a82920c23f0e813cd620c831d1e6a310a91fca1d12ee48f6398923b90d20d1a91cc1d703f948de1d38c9d0706031c217812ca46b14c423d51b9a3721cba529cb2f003a006c52952338e1e48c61908940a45f0fa41cd834f242e312e1128c4a9e430914790522d87de1f8c452522b8e1e0c844d45229874e0e0a913c04318a6487a912c3df0cc2488e1a48cdd0b8948860ec812aa43f15a40e68c38a43b0dcc17a8374a43716c424f85eaa433097c1d58292a42f03441918348a42b0fa41cd8977143a0d3c1a380d701a221a419087310e661f843f1846b1899484e2459172a4231a2c37e520f803a007c023520d8d6a36e2905c89717d948261229207904e1dba902c0350072177a901c897240338e432951ff8bf647f62be8dbca3f7119c2ea51f988ce28a28fbc491145147d605580a509d62c728f9c6b5117d47c63588bd6a3df117c24951ed8b52191a8f5c0c701ed47a62c0883ca3cf1a2c33d8beea3cb477c1e251e381b638348f0cc6f0691477e10482bf05454776106822aa3b7169c2f48df710e947660c98a00a3af036c09e51d3931e474a8eac93513dd474e1e287b51181474632a8eeca39f29b44d18644a39b264c53c51cb8b8e4726677894a9bd70e6c6f551c79d16176c34491c589e2470e22f8494a37b46f461c51c18cf617628dfc9190d7946f6865893ea3771b1c3629090a373318c48b4809900e20228d9c1ab0e0d39b673691b2a36f00d401c8aa30d16177a736c0af016639b438351b58e1624fa8d9c0af01661c128d8c615235f1a2c2ec51ad808600fc2f551ab80d2275a8d4c64d0c8a059c0b1865f1899469e4498beaa34b242461c8a070d7a16a462984730cbe170a8d1c68b21d5468630a867b21d531063048c40a33f1d6443385e6a33b1e34445519b8ce246661f188a6a32f284479e905b1c253b4676888a2a32b0b34452519387c222928c8c7df1149463e19683c6a31b1844832518b8baa462623085450929461e2099120a30b3b4436f51839da21b8a7f9c79f1fe546064808906a2ff07cc070517d8b52170a8bdc49f22c145e60f8819d0db945de2479172a2eb033c2ee51738c0617528b8c0b7022145be30385d8a2db1a142ec516ba28607d287bc21721ed45a64bb8348a2cf189c5384da99b523bb28b2cda90691458e3358bcca2c316c42f3515f9a3e42f28a9cc871d16031c8a9515d9dda3b4436d515b912e303a89ac39b226945662d385e694ff189c53f4ecd8242184c76651578c1e31028aac6a317d5454e3028e8b0baa44ec07b845f0ca601dc44b91518aee149a8a7c7eb0e7d453648f80e0a22b19ac88a514b893a3b0a02fc78500bd4526608870b1805451e209914587aa3fa28a1c909128d450637085390db944fe1338776a27b09841c1513b834a032407b513997623d0c5f351378f1235b26a9c31f06920f1c1e280d5038e354a711c54118a50f7618f83dd1c4544d618f90baa26724bc508513187c2229416183c4a25f109c2128c38a25b0c94730512b8826448a894c8c3084a109c45388a30db642b41f091278a763152892c3c507920cb40b5512387b644860f98446a23f2c4c00d801f003a291a7dcc66b1f71447652e898d078e18ec461511b835e057a88cc519139e01a45648012a22f070c05f816aa22b37cc7765113839206fc09f46a5839a1a9461c51119aa205aa887c977131d280633b88ed1401443630f8888a21702e40705109803a294287ecb9321fa2d82883c98d078d374e6e98a94a20b21d4582510394ee284c36e505b8cde416a087c5ed0bce030c0875101816e16cc2f450ff902e302a2c3c5870dc143f634f86a720ce2f7a87dc0cf1d1543e6302861f16a543de3dc82a2a1eb00b40158003027943ce5c18b5121be2f02878c48f0e8d) (ReplayFast.packedGroup 6 0x178420b838f1f86230465c90cf2161499e3358deea19f2a5c1c78a5b188e0c747e28a5d1af6106455d8aaf082e2a245408029203230e406a907907ca0d227a3c015002e00647a38a55152e106455d8aaf11861a8c93350b18bc22a3c18e8a891502006400b80150c26294443a90b114b6311c7e188c1197240627a3ca9708322aec03881ff07d24a9c4538f4714f223e486752f1a302013a962c6071ea949464a8822aa28715a43ac50cf95762abc54b838f088e07b422285e1082e2a3c18e8a81006a00cc00c80170052005407f81570c2618443038a51153e2a8c43a90b114ba296c0888d7b188e24941a38371129e0b1410392ab219e08aa850cd1f1bdd2aee00a801700322aec52a83e9082e2a3c8a18a610c1a2a5c18e838f15122a0401a8033083242841b980ff02ae079c223899d12ee0d244608cb9085602dc80c50a187d22a2454080291302260c68f8d7b133a310c6f78347257e111c46188c119720b342a0819905da070462a4abb802a006400b914314c2428435f89fd082e2a3c8db85a90d3e2a5c20c860d063a0e3c5448a81005222544488a9b15760f5485e8d7b131a269c83189a913d20f1438c82bf0f8646a2850ca97082e2a3c8db80150032005c8a18a610c1a0c741c788951122224c2fc8a9b157627f407f85a924a21c2c01c80372141084e5448a8114ba296c4d48c47118232e41b8842b0eaa244c1098cc9049d4a9635888c2a287105c54791430bc218941da92a4a57f0fa4222509387ce424a955c311048a00cc01b87790521355e43a8d57088d450e20b8a8f258a188c54f92bf1546006400b801514a2169c54b86d3063a0e3c5448a81083221d452e8a5b14ce325c6238d9311f20dcc95a810d09464aac223844503ea3ecc8a152ab952e0e3c43a8a5b002a005c00c8a5d1a3e35ec6238c970832299c47c92b5063a0dcc08692ab25e1128e35c84a30bcd4aae54b8419063a0e3c5448a8100520fa44608c431bde0d1c65c8fc50ce64aaa962c019002e00545288a97082e2a3c1c78035006621d452d8a67188e23e497b92f9258a055a97cca970032005c00a81e725da38961c7840f1c494bde54b838f10ea299c47c8a5b188e105c54780350066006400b801514aa0fa4962815703ce106422352f392d20c4a962ca97063a0e3c07f92f4a57f105c95f8a8ea54b00d4019801502b6057c0e9812e89ab1e544454417952e105c00a8019002e0e3c18e84d514a24a9452a86a52589175e01c80350c02175a977c47111c54a9600a8019002e2a5c1c784d514a2105c32a92ef25494af64618cb9237d4a9618e8019002e00548f192a493c3237c90f44178032005c00a84d514a22a5c1c784171546036c4f089fd224f16a46fa49e1802a005c00c8a97071e0c7426a8a51082e2a8c352889314a91a961f491e2882f105c5578019002e005401c80350d4a27f4496c67b0bb91a963528dc1152d1a9620b8aaf0032005c00a86b1257a298220bc019002e005426a8a51152e0cc409883b7063a0e3c019803703e6383452d8a67188e23e420b837108960914188828c882f005400b8019082e29544f08a96882f006400b801509aa294454b8e0d14ce23e45328a1314ba35ec68f81f30da60c741c783e91f7e0d1c7f488e5082a105c95381f315122a040148e4711561b8c2af912689ab2a5c18e838f0032005c00a84d5155e24b452a92cd0d4a2962966c3e901b619ac940c34912ee42765398dee8d4b2a5c84e8417082a005400b8019125a29541f484d5155e0e3c7aa92d10c362a9c54f86a514e64a9c6f746a582120c745448a81005225dc4c18dab242e0d1c1ba921b040e237c3528c3909463fea84ec015002e00644968a5507d2135455781f3152e0c741c7909d088e29644ce92d113063184553492d802a006400b892d14c24a0426a8aaf25a22a8c89a92eca59735ac4cf5281952e006400b801513c3103c976492d89aa2abc54b831d0032005c00a892d14b24b644fe85af0d4233c2496ca97021207cc18e838f151200a406d85a7027624b44958c971af6311c6c98e0306920dcc90e90990bd619a433683e5244d135654b831d071e006400b801525022a9c08492cb119a4b3406d92f311ba27841a484d50d3e19544bd8a4b1ad6188409d81e70e014b2e54b9281154e042418e838f0032005c00a8a5507d24b2c30b862115462a7c26ac0db0b4e492c1a4897312f6364c6b584d4a597005400b801914aa0fa454b9281154e0c741c78039006a4bdc32a92cb13c3036c4f08e02a5ef0fa454b9281154e042418e838f007200d42ef8aa301b60d244b98c4725eb10641b952f38032005c00a83e925e30f549768a54a503182c00c8017002a49f400c8017002a4a02977c3d525db22545044e49827a39241ba50a9807200dc8548742a2cb459445252eb8caa229a974c81d121d10ae21583730396230a973c53d11454a9e9538aae820b10ac0828372a5cb21d4971cdf70bd54b8601c80330b3a182428652d3807200dc96952df8032005c00a92dd912a295296dc14109b6162a395c94b10da26a4677895b14ba171c1a5872b10ed4b6601c8035254526564768994a36f005400c801714b218648db52d78d16277296ac6b1130e25c450f52d38f3a1d1a968c6051ea94b3e00c8017002a182c3128621154e28f454f847724954b3600c8017002a)) (q (ReplayFast.packedGroup 6 0xfa47f4899d1ab221ec3bc829293bb2b0c1b78ab30032005c00a92d91eaa27744fe86030caa2a7c3c086a31b112b3e00a8019002e2b9c8508aaf147a07cc98b8a6514262b3c52a92d913ba27f432a93098d461b72567ca5d1a3e005c00a8019148e4c245678deea62f0dbc55982131ce63e0c55b530987d20dbc5598019002e005452e8d1f26114c4607f836f1566005c00a8019148e2b0c43a8a5d14b6347c6c99310a1430dbc5598017002a00645738a47006a00cc85086190c0e2abc5538cd114ba296c68f8d93026e055407f9311a36e27f4987d2d914aa0fa4984ce55112e29328dbc5af0d4217a209bc21300e2052409b81fea143005c00a801915ce291c2dc8ac300e200d4019815f02b648140e9865503fe21d48db8a5d21422952980cdef14a92b0e00c8017002a0e345618a5926022944573839d148d4c061c68019002e00545738a47262249ce30f8f5495874c045398dab1ab24c245619317261e49ca877d0ef04254c5e00b801500320e345738a4726230e6c51e50ef8c2643ba987c38d042601c401a8033261e4c5a939c017002a00641c68213070a03fc0908aa72616285c9399310a62f01cc0198037051a0a4c3d392aaa62b0dbc559877d0e12084c1c2838301fe04841228aa70b4e129c92c53138cd61b92987c37f02aa056c0ea862503fd4c069808ac30032005c00a9273004e0e3498753118b4e00e40198019002e005486485eb155e12742538a4b0c421422987c019002e00545738887148e23444658aaf24ce2952985c213006600dc90cc79524314c261c6836f1566084c01980371ce62adc12f8e7105254c061c68035006e0e7497cc35f15254a5e1098035006610341bf929708914bde2d385eaa5a706fc0e088c2a5570bfc18d50a9824218346ba4a9783e6036c09d436f86de42a45614a8b9a3e266a4b6c655114521e643c85ea86df005c00a801912da291c1ce836e92db084c01a80370b7f0e8c1af436f8032005400b8035006e0dbc1e98361148e0fa452a80270ffa4b4a1b7c019002a005c1b787d525a6009a174c2f505d1105e1088207068d0ba6174844486df006400a8017004e006400b801525a61ff42df4213951600d400c8017002a00dc20b8a9325564be45288abf04262acc1b083d325a61f541b785bf9fc22952109c019002e005497c8a51157e4bdc54b92ab082e2a4c019803710ea296c5338c4711f24c242228447062216fc5258213154e1ea44b68297048a0ebc98042138426006400b80150c22182451e81f3155d4c0e19485ad135125b601980370f520a422dfd2ab25ee006400b801525f2294443a8a6711f24c242228a5d1ae21e04981930b05d24c3c2df84750e6e1cbc1038709049e0c4c664896ca61f006400b801525f229449849303261609143c092ab25ee21d453388f9088a0c4452e8d71157e00cc01b82c519162adc3c882908b7f4aac97b8019002e005497c8a5110ea299c47c9309088a4c0c98582e9088e2a2401485bf0332314c4b58312a6172a5c00c8017002a4be452892ab10ea296c62392f7082e2a4c8038a091fc24c3a981c019002e005497c8a510f024aac97b8a9710ea299c47c9309088e111452d8c4714ba35c420b8a89150200a4164930303321504483895126160dc44348329064e238c235930d84521cca985ca892606150401492ab25ee006400b801525f2294443a8a6711f24c2422282c9088e0664986455d8aba1632981d2ab25ee2a5c00c8017002a4be4528887514ce23e4984844505921e042238a5b188e298c4e08417152600d401b85bf08ea14ec3f084eb14aa4c0c1af8a9b075e0c9451e813506e516fe00c8017002a4be4528930926224aac97b887514ce23e422384450b7e4c2c52c5311952e006400b801525f22944955887514b6311c52e8d1f25ee105c54990071412229c987d30314a94c2e544802926164c36629896b05d20c4a985c21303e207bc5578619151d16fe00c8017002a4be4528878125564bdc54b887514ce23e4984844714b6311c52e8c971ae22a24540802908ee172c2e1819510d616b42d585bf120e0dc410388e2a613105c5498035006e496a2afc6e30abe162a983c46918994a1623b92851bfd4c16253858a95771f547f04213882e2a4c01a803706c20f4c1af8a97002a005c00c8213064a28249818a5525562aec4538a731ab221d41d88ac29577105c5498a97002a005c00c8213064a28249818a550caa4814551866113fa006400a8017152e0c9455d5303806a00dc1fc8360a60328f497fc10906ed4bf623885c28427084c97bc419152d084e10992ab882e2a4c1c68ae68427105c5498035006e084c4c48a6710ea4bdc56142138032005c00a8213133a356497c8a51082e2a4c01a803706be3a541d78a8e9f671984453421384264be45614213952e0dcc1b880ff082e2a4c01a80330032005c00a803706c20f4c223844503ce3ecc955815710f628f408481f314c22abc7aa8aa30032005c00a8d7513fa16a410952fb8b5219842e252f9882e2a4c01a803725ef0ec41af4abb9136282220bc417154e2aec5578dc5152d4b161f2834721630b142224f478cd63bb220bca970032005c00a8417151e3d1c3098a51258a2a8c1c790b110e93d1e20b8a8f15763d1c08f8071006a00cc0ab92650bf1433e30385daa1632a5c20c8abb155e) (ReplayFast.packedGroup 6 0xd2a109c109027501c63d28a468073188481140379b9e171a01ac3ab0f4e223a019c7a7193100a66d48c90802b084c038801507522a3a00ac071042600541d18a9280331f8c00bc3eb1149005600a8019002e175c55b8ac315022afc00c8017002a00a41ea8a09002a005c00c836f25b900a6539899d002a006400b802914b2084c2eb8ab7158600e401a8033006e097c3c88291062211340f98aaf24fa1772544c8430e050dbe2eb8ab706de2a245398c429513175c55b8ac30032005c00a8a819ab24c2c94d436f86de2acc1098019002e00543eb8abf149a294641380a18f223662014c0db06de2acc5618029240a35ec52e80a0948f188444240298bae2adc0388ac30426006400b8015075629440508a5d14ca35ac01440a18032005c00a821300e20eac5288ac310e900a606d836f15662a2401c80330032005c0148015192e35ec050834b21260894523847908ee11c46298a4b150223fc3cb8a6100a212fc0a0850903e618245574a47992e35c4109825f06de2acc01c80330032005c00a80370b8e39ac43385a70e5e37fc5308779149612fc1488507157e21243ba45d7802a006400b821300e20e8c52383ab14a20ea451e85d715460dbc5598ac31ce6297464b8a651ad635ec06d92050142478c1ea8a090d4a4b7a050c0db06de2acc544802910d6171c23c847708e2028447e8e1300a207bc0a04a8195122a040148e1318a6236c47f8103258148161f28227069d32de2538aa78b5e1a842f345d7802a006400b8aa713fa01c410983a9147a175c55783ab14a24b0c7b64aa786de2acc00c8017002a084c03883ab14a239cc52e8d1f07464c3c5234a9f8d9617e22ebc36f1566006400b8015042601c41d58a511ce6296c6c98a6318d629746bd8d1f0ef60e8c52383a9147a1c24561836515122a04014927d0bae48145538615153e129c7b3875905ee4a1c4fe92d914aa0fa490b8417049a255c4ae88df0b62486c65b8df903960232943c5af0d6237e293ec019002e005432a868b260149e607f838aa4e319546f7525b865a0f12917c1650822073a6c5c667114d2b9e92d8fe095371adc4614a9787e2035c1a749dd8cc23c12316c5af24e1127e40b88c088db16141acc31110bd0286540802906460c8446d40718032005c00a802700e22a6c00b801500322b9c52383d5063e127c52889dd15462b0c109862d149602841ac9317070a0e0c52e8d7b0692036c12d922f151d0d6654d8017002a00645738a4707aa11b424f8a51158600cc01b840d10ea299c47c8297026f0c4422240a188da006400b8015093e29444ee8aa3158600e401985930a0e127425d84bd154e285c2d388751bee362a038c46d007200d40198019002e005401b807106b2291c09b8a610c5a292c9708aaf152e02842c984bb0a0d2a5e00c8017002a127c52889dd15462b0c1099317070a29946b58a968143084c217842d014118b62368019002e005424f8a5113ba2a8c561836f1566084c01980370f0211dc43d8a5d14ce35c447c829304be0a5c50b83110e1237fc6468225044e39ac06d8343151e4a5c98a4137802e005400c803708da127c52889dd15462b0c10980330b4e21d452d8d93026e2a7c149825f142e129c6c5413793ba2a8c00c8017002a127c5288ac310ea296c6c985a708da084c09b849d0bd6362c07f8ab7070a0e1c13384bd085e028209bc5e1154600e401a80330a0e14242ce862d026e2abc0aa80ff2191362e561836f1566084c2f58f6701fe362a939c245052501c644a8070a4e31ac42f44a978426006400b801501fe048454b8a3c80e707cc09d4071806a00dc039807106be102a935c5610b1911b601a803708da4be2917c11d0141428620d922688db2b0c00c8017002a127c528877910f6298c4e08a5d192e35c41b78ab313ba2a8c5408029157e1ea43c88a9f142e11dc384872f191a0b341128e6b01aa036c06e90a10a76150423684eb11b643be47e804ea1432a24540802918a6384c47f88db009e12842734e6b9af6325c5448a810052171c2e5886b20ea15048498e12893f006400b80151cd62abc24f8a55119a49c224fce6b155e005c00a801924fa39ac5578019002e005424f8a4b0c4249ac447449f958627745518e6b155e005c00a801915ce291c1f4836f15662a24540802908ee222496786250c1621ac51e8aa701b6171c4ec89df13c635346c989c112b629cc251834f1bde310c91687290ce619d4034922f13ae127c2c684e09eab19ac7aa4e6b802a005c00c9271002a005c00c8e6b24f22952735c017002a00645738a4713ba2a8c561866b1bde29cc53b8d4d1b56284c7358a6121de28f47aad2cd10d63802735c03500661a9c70190c90dba4a6454749dd8032005c00a8ae7148e27749689273154e28f49639287155e07cc3539293119629549538ed693bb006400a801713ba295400c8017002a2944561887514ba347c00b801500322b9c52392c31bdd2b3e20e8c5493bb4b5c00c8015002e29448508a3d15ce291c01c8035155e07cc56789dd154e3d5452a92d913fa1a847358e469eab2b0c10983e91aae3626206838493bb005c00a801915ce291c1b78ab304260e141c3840d13ba29541f48fe9133a3564739825f156d2b3e5578019002a005c8508a3d15ce291c5618213006600dc9888a61159e10341bf89dd14aa))) (q (q (ReplayFast.packedGroup 6 0x3be4067834b063e3a92785c0af015a169c2e380cf01b63c9a77cc5d922da158a6fdc0af015a37ea649c505166e178405880af015a023c77c8f1719263c2c59185a71df21414048808f0126297445f8c971a3e1ac4353932c99273c2c5918ef90a0a2cdc2f080af015a023c40a932f10ea0e346498b0f1b32057c0ae80c7025d4cbe2d38091011e024c52e8a5b192e347c6c985e90c5a4324996cf3316562cbc32a89030cfe170c5a3929388ce369c4514f0b9df202cc0588f0b0caa158c33d8685165e2d1c59f86a72526297445f8d1f102a228c995c7d510bd3c2e77c8505166e3ccc78585ed1c6f127471b52938a0a2cdc2f080b1015e02b40478f1790ea0e346498f17052a2c3c011825f025e0572785c505166e25c453288bf102a36646118b169df3141470d8b369a7f141459b8d3f0a0a3c2c4818f33166e178405980ad00de142c286849d08be126478b887514b6364c2f680ff117e230c40a840d1df22c3c7fd8e15162d3be605780ad02ae039c9498ef89e6702cc057869f0d4e1bfc5974f17816202bc056808f071a324c587815d02be031c09789f704ca0a52785c505166e02cc05780ad0f1232ec285850d1646127423385a71c3a279c4b88c9714ca171c43a80cf071a324c7854e1d8b4e141459b80b3015e02b42f385eb0d3e1a9c07f8b2f0dfe19542e18c9714ba21d46fdc38d02ba324c58745058bc202cc056932b0a0a4cbc52d8d931bf6387458f93311646169c2f3849d1e2e142a70ec0b30162129c8cf8815102e2cfc59d87eb0f3a217a6fdcb331c3a37ec32a8f33165e4cb45a353318e92178478b8f2aa65f178499588708a0b178499588710a0a296a995c749016602b404987790efe4c9458f4505991e1a9c597808f0122024c3588b2b015e1a7c05986ff0cf62c8c2d3867f168e195435c86bb1596028c54388711e0a29742338c971a3e14142e288a3114e066c29f82cf18a630e4411876123f70bd44604e1d966637ec59786a7166637ec5978e7314b6364c5318c6b14ba325c6b8877b26622c3c997870923f61ccc9958b2f0e121d242f08225266a129c58f8e1d1e554cd66c98acb01462a1c2f385ed0ebe467c2d985b105ee208469d88e3266707244894dfb9bf639b2998cb331ce6296c6c98a5d192e2cbc99791fb1ce629945098a5d1ae235643bd87091596028c048808f150e024c3978733059a4cc45958893168e3a1c79e87e121ae34ec411806918a6275c61c81c925a63df42c586e0a66339cc52d8d9314ba1c2456580a3150e16bc952862d11e226a42f382f9020e040c1059254a65f024404780931646169c2f3850508ce170c3358657168e224c595532d8d4e2b2c0518a871ce629745328d591a3e284c79e88a31d0e435c69d87e30fc2208c8718c54a6572c4c994c0f30bb14c9e3998869069537ee3bd887113422d1c6fd85e1016602bc04780930dfe1a7c79186d0a64b142c922850ca6470f6c5bf4ee98f4e3ba2990c1b31ba24c7e01180f8a62f0d7c1ad81b1262d4c761ad931b87ea0fdc03d531986be0d6c3a087430362154c98bc2e300f54c5635388bf0bce15ac25853118f2a30ea8cfcc8f1b26467a987c6050ba941be2aa81b500f516d62da906ea617194c44d81d10346060a3bac59d0f1e2c5c25f86091fc64c3c988930b262a126420385530eea4c5c96786c70dfe074c2fe5317905a1b142c14775905e1dd417e885ea62b2c5c3c784bf0c124c2c9888cbd1e86078436292cf1bb6295c06385d8a6234c3c58b878f097e18242ce8fe3261615446d9868d197a3d0c03d81e10dd21b1496783151b5d4c3e58b878f097e18242ce930b0a1644dc6ea8773105e4b3c36385fd024a0964022530b804a1db42fb8773105e42e2980c9a70c8a47b44618567038a02e40c782f91212244c61c893d11c6432c0b4832b13513e3e351887114ba29944788f05134e284c23c847723da230c85686db038a0be47c750118c9a19140e28193202123de2d488f6a5f322ec2ee873d06c14b8650e897724761cca96fc59d0c2a1bf296ec6010bed4b663c892d784ba1dba733c7e11ccd4b468178b8ca59f2c5c00e801b003e295a963cf43197a07840954a398e161f6c14d87cb0792264c51c52c38cf63a82960cdf3114e4a9e36b8d56a537230465c92d305da30e294cc031005e1cda94bca8d161a242a949c76f0eda12e4132804aa4fb01a452087e4a4a71c8c91d4cc5884631141b88815198928f6587801d003e006c51e521b863a483e1c78370a37707c433686dca2c3077c0964dfd88ee37f2862c45122c1005600a9252a17300548dd50b7802a483a404c01510111fd600a87f4a123005485b5023802a42427e7c0152171025e00a8096812b005404a4047802a011a04cc0150131012600a804899bf005466f404b802a012a563c015158d3dc600a8f70901b00544064691802a1a427b2c0151f9d39ae00a8f649bb300546ec436d802a0db2641c015190501ee00a807a8ff300543fc4dcf81b607cc1b792050282431447f80509b53154c24a4c4b8a8a1492561c2db06352afe6f8899c956f069c0c14ab38e222502158c2d305612abe3518aea95470ec41ae4a938b4e33c2547c6a70db522ae1f488aa950311e42388c4a93c321a405d88bf11821d643ad845104220bd44f04a478bd615a42f445d7838204ea1b7c2250642) (ReplayFast.packedGroup 6 0xfac43a8fe114ce0b2447c844c881719cc23985c281f749d45a18353168e05b42dc80b3015e02b4048808f00da01ac0498505164e25fc78a86ff16561a7c33085a9267637044618b17081a104c09083a51636055c2058fab01f60f440108f9ca67714145938e53015e02b46b1815e9cf3107493a8b431cf2230a93ad27502d94a4e05780ad00d6057c0ae80c701f549d63128eff1cd946961d6888a9db305b44388c230ef232ec58b4e7982da024404780930d761adc593897f1656183478a4da7872e0dda481c787110d23d694e847c82db05b473688f50bc216e405980b1015e2cfc48187030d3e22fc40a88630f4e1ea431749038b7205b473688f50bc220fc3178b3f0b4e0d4c5a389031db22d0a4f0c40d1a09240e32a8acb016602c40518a8714ba298c64b8d1f18d617142e188a312061f5459b886510c21de473c881513c226a2481c7490caa240c45185c30f12369a789c3db1e7505b60b68f129e6f0e5406d83e9063a31741b4416d961e0e8447a887514b6169c69788f506a62d1c587887514b6364c0478091012605b43308b2b0b4e2b2c0518f33234a37ec61c88c1103e3cda8d2c5b910de23d42f085050c5e2c3c1a98b4710ea234c52e8d7b02da19cc33a80a30122023c543809318a60fac7f0933b0fc60b34599879b2482447c86cc0db069d3cce08386bb0bd13c962b690d89a5f364c6974dfb9596028c20d841d1871073e11c836082db37ec47a85a7161e17841a98b470b72028c5438b3f11a22d0c28283a11d2a18bc6fa8a5d14ce034c06c8c971a3e170c45388a31a62119c29f82cf0faa23b4629893d02da073c7658b370f1e3c9439f8b329d972b2c05190d71872390e20d8d94839f041c35d92d3083a073a6fdc8f50d62169c5878dfb16663c4c56580a3150e3a541d08e429bf70d4c5a38b0f11ea02bc31a856301661784049808f0da21bfc35885a70b723bfc5a1862f11a63a543cd8a5d1e66325c59d85c30fd63be247acb2711ea2d0c77f8dfa9d5b4a4c2e14da788ce369a4d0cda525f523d658788f516660e845938353168e2b2c0518091011e2a1c04989a10d3e1afc59586610b5221d4721cdf514ba325c2e188bf08e24c024d0c97f164e0d4c5a380b3015e024404780930dfe182458f878108ee21ec52e8d71192e347c4d08e43165619848be4e4386a62d1c3eb8f36934311dc3c08dff250a229445187370e1a1c3c33982cb1c8523d65878ecb134225fc5938353168e2b2c05980af014602440478a87012623d430486ff0d3e1afc59586610b5221d46fa8a5d01b2325c68f89a70b863ecc45191ed0c8a22fc461853124e923d658f8b0f1d962684047809101263ab49a08b2b06a62d1c43a8a651ad6297468f8c970da62b2c0518a871136225c58d8b3b1a620f6c20989e5103e207433a8fe111861f7c47a91a4a6830d4c5a385a90cc221d46fa8a5d01b6325c58985c308ce08fc3a25275859e07142b392749d970f4c1a98b470122023c036806b01263b2c43a8a5d1a3e3ecc595889b08113ab675683d31d964cee3ea83531fc22d1a720c871047e3902786c6611d5d3ab64d087d506a62d1c72fc091011e024c7f0887507b6297458d8d1f1146198470cc89b1655371e1ed88a493432c3c1c6839f19562c4a47ac1cb038204ec06780db1626203e11f836086a726841a94369883231821a9d33b016602bc0568e6d0e061a7c70c87d506d22d0c407838d07422c3c30686230c322c9c58f8b230b4e2cfc3fe87ed16661d741a984770f02055439b80ff11ea2862407c369168638643ea8e6d101e2ccc72f8b270c0218245918b1f08ee1e0443b8a5d1ae2371a72fc0b3015e4cec3818093011e178472f4dc78e6e3ab43ae480f9b8e386226ec78b18550da673686171646182c5938625161e188458f8e19016602bc99d87030d3e3c347568b3308ee1f5405980b100da01bc59d880f0eba0da438587350ef21df450c8863166e364c26e533f8eee09ec3b64e19a67602cc05787030d3e02c445f88151c314cf64a181f49e2b02cc0578f150dfd4cee33f85629e2b1afc2828b269ca70e5c72983a11e294ce61af80c71cd535961cf91e301b635920f5c1eb0db94cde1648444a66b0e2c13d8384a66321c46388732a65f325c6e6532d8fae1cc28d5cce110e93f3605780ad071a055408c8397162d3e9e6bd8d1f07e23f341a74f338b52198452e8d1f134e228c793c6450f6622fa71ace3511453c5e8d5858a9e172a2c2234ea58cd6387623b872f1c17318c53a88a29bf7182c7364d63819e37d265dc0b1015a097c1d4829499271e2465d45058a0a2cdc70d8c929a7f097c3bb4c939a7e2c7c2828b37192603fc6fd887514b6364c52e8c970bc2024c7058b3312063ccc70e8b23117e20543b68d630991387607f80af015a169c23b85e70b8e12740678157161e04246158b169c1734fc2828b37192603fc6fd887514b6364c7058f33117e205470e8b230b4e3e9c2f34e1da1d2178404984c90ed9382e7528b470a0a2cdc64980ff1bf621d452e8d1f016602c432a88a30faa387445f88151c1538767528b470a0a2cdc64980ff1bf621d452d8a5d1a3e195445187d50ac6364c35385e5165e19ec5918e1d1df3119c39f4ea59b8e141459b8c9301fe37ec43a8a5d1af6325c048808f01261cfc3a084670446490488f8f0b1646)) (q (ReplayFast.packedGroup 6 0x2c4e30f87fb8f4e222a3aec0fb165e2d0c3ae8b370ef621c45328a1314b6364c9a08815102e2cec59f8b131046208403783651596028c3fd8b270d4e14146fd90730dc241ec0988631099e162c4e890ab121d41ee07d8b2f0ff62c9c3538b430eba2cdc3bd887114ca284c0378365268220844118b3f102a205c59d8b1314b6364c2828dfb20e61b8483d90ab883a34ea83dcacb0146244c477892713ae4c14087507381f62cbc56580a303e607b44898927021e129c3d48b1e9bf71dec4388a651426296c6c980fb165e2b2c051914103e607b45878913124e043c2538b1f0c3a2c8c2d3866911cb11e478247fb81f62cbc5a1875d166e1dec4388a65142629746b887091bf62c3c0f990ab0e5e1fec29e907a8ff703ec5978b430eba2cdc3bd887114ce23e46fd8b0f074207cc52e8d712156322c47293411046208456580a30ff61ab445e808d089640d64b783128ff703ec5978b430eba2cdc3bd887114ce23e46fd8b0f074207cc52e8d712156322c4728d1f2682208c4108acb01462a1c3fd90731c251fee3ae8b370e1203ec5978b430ef621c452e8d7121561cbc6fd8b0f074229945098d6b2682208c4108acb014640d43fd81f30dc245e496d503596861d7459b877b10e2297468f9034a15703ec5978b430eba2cdc3bd887114ca284c6fd8b0f03e60e8453388f914ba347c9a08b3f1046208440b8815159602cc05880a30faa394c43088d5113e3c4c3f38a3b20e740d44874f1385920b3c2264e538a8214ec3714dfb80de0484729806f024203ec5978b430eba2cdc3bd887114ca284c52e8d712682208c410870901462a1c3088607163e2c8c3148dff268e0b3445e8dfb237641cc6294e53815e02b4618475da68220543ae881f167e2cec3c88b128ebb1d745938b432156394c07d8b2f00de4d0440a8c2d10e2299c47c8acb01463c4c4618cb90d3e1ab4046896f20ca2c3c0f993498896111c16383129e272d0c0379341102a30b44388a5d1a3e104c789534788ee03ec597887114ba325c6b88acb01462a1c9a392850b96171c3368867118632e464686ad059a42d29a3c06f015e02b406783a902a942ae0379341102a30b459f8791268d161e3558586a06b03ec59792b91e273c4c58d475d967e2d0c28280fb0bc201bc9a08815185a4d1c3c78b1f0c6204c407d8b2f0d4e01bc9a08815185a3a7469d8b1b1132106c20e850501f62cbc353887114ca284c52d8d9314ba35c49a0806f06ca2b2c0518a8716761d74385881d26621cc448987db124e40d408781f121554d1e5a180b30162217c58987d516761d743858c32985b1de46cc406d8ef21c740369347185a2d0c1d58e751db6090a616c7790ef61e0459b8c2d163d4d1e3bc80b1015a4d1c5a1877b166e0e8c6f053478ef20e9c445860f163e1df44798b36a68b353497d53419182104c9a08b1aa6871c243ad4f5587363d529a0c0fb165e02440478093113623c45954f4b9e962cfa789c8951e262d1a99dc7d70e163954398927587a6088c1ad4f1381f62cbc048808f0126226444d8b3b16563aa632d8f488ac72cfc4658ea886a73c4c452406f962e1c7407d8b2f016602c4048808f00da024c0378b3f06a620542b18b430f4e218c42f88cb102639b478ac89716553b6e05880ad052e086c14a456381f62cbc58b8b3f06a620541cb887514ba35c443784191596028c5438563166e1c243bd88211046205c59d8b130f522c7c4ba8b471cce3f0c6e0890f25820fac1f68e1292eb03ec4ba4e6d8d463702589c0fb016602c4431885f0fda23522b1c0fb016602c43c8886310be22b446a43539b1e2c5a07dce6d16862c4c1a98b471e2a2c6c1ed80fb16461b4c0518a870826158c76d8b268ac703ec5918f151636158c05980af0c021bfc791c69f1d393bfe0cc84469cdb3bfc7364edb8a0a18646ab8fe110ea2c3c0f78a5d14ce347c47c8d31254a11142a082c914012c4e07d8b23015e02b41c683a1073a2c3c58986191db53c5678a856301f62c8c05980af1e462c9c3008d250dfd3e761f48f89863a0d22791cf150122023c04988bf0d62386278ace6d01f62c8c1a98b47014602440478a870126205444d889916562cec40b881d167e2cdc4688b431e2a3e2459385050d62186458783a11e453e261a98b470ac603ec59180b3015e028c54386011d8a1bfc34f8f2390ea3f8452e83ed07d6347c45188c30cca314c6fd4f15816602c43ea87d710be1e145994e918faa3e22736c0b3015e158c3818e6d0d3e3c8a736c0fb164639b4300808f012602cc0578e910ac703ec591867b0ac53bf64618ed9839217a2765c3d3071a3f826d6c40d118105b62d38f0481f70d4c5a3816d01f618343118b27163e169c76c8a5d1a3e39e464b840b1b5939e61f68e1b8cea229a6d6ced914ce23e40b680fb0c1a2c9c2d38353168e49d45a18a5b1a5e39e409886d31596028c5438e1b1b5a23b4629890f128e37ec76581f511822cdc1768b3f08960e5c58b879119753b660b680fb0c462c7c93a8b431db23bf44384dad87d62b2c0518a5d14b6347c69788a5121e1f8c3ef841b16662cec59f88c11b5a208c59b4e1b82da03ec3118b1f0c1a2c9c93a8b431cf20d4c5a381310da6028c54388fd1286274470981f51e2a0e5c0278b171f3a2cdc70d8cba9f3b1dfc253887114c6270493584e89e2b) (q (ReplayFast.packedGroup 6 0x25d6691887a81f72f448648be0816724d44f140b1875a459a051c4670e8d024e1e980cf06b9024601082391cd501b61c78ec680d701ac5a18b3f014602c4059806d16661e6442f88152681023e06785ca80d703ec5978975168e21bc0358b3f014602cc0588091011e024c46a88611bce205441e88f11e292a3e0f68e2a950f466c81949b58d46196c36d496d992e1b92479c79d10c921e61a3834f06460382057c121074a0e1a056c02101ed028e0368b330faa1ff45a3806b80d626d45398d591dba25b4051406b81f62cbc051806b164619ac451838d00da2ccc05880ad14e635644b68e411685028e0358b2301f62cbc33580af015a02440478093223e028c1c68a87071e22ac1cd8b1714e62c3c76788f31a9a36ac94986270b4e38ec59b8b1f019e129c43c4a8781260244047911f073a2d0a051c0a300d62c8c07d8b2f0cd627de6a68a731145028e0518a73136b01ac59180fb1cb9028e65d8b1b01260244047911f1b5627dc0358b2301f62cbc3358b270dca169c0368acb150e226c80488a31e5243145368a77014624fc50989b5151d27de65d8b1b01260244047911f00d62c8c4fb80db25f638624fbc5e112ee27dc5a180930122023c88f80af015a2c3c7678613063a0fa41a480cf02ae03fc79a4cbb93ee2d0c0498091011e447c0358b2301f62cbc33580af015a0f7c18f88a914e635344bb8349019e036c5878cbb0b4e2c9c30983b502bd32ee648822301f62cbc335806d1666170c23387a10e8527de0358e5f164520fe3358eae86a70f7c8b2412f81b60e441a4406b81f62cbc0368b3306a62d0c78e8b1f01260244047896d223e1e8441f812f166e01ac7458b27094e177424486a719d63b6c4fb8cbb01fe17b49a589e680d70d4c5a1806b00da2ccc67fc7a126a501ae1a98b4312da01ac07b80c7197633ae0368b330f420eac58b93471b8132ee01080fb165e02441a98b4300da2ccc3d0812f016202b47f782950c0a09a46758b2692db01b459987a1016202b465d435381f62cbc048808f01260d4c88f896d161e383452e8d1f1f462cac6498f3a986f1aac6dc496d80da2ccc4b68c37046627dc0738fcd19fd30de61b838d19ff37cc0498091011e0d4c7524c3780da2ccc05880ad186e0a5a63fc0f312ff0ebc1af435380da2ccc07d8b2f12fe04bc59b8e9910e2297468f8091011e024c451865b06a62caa4bfc06d166608fc4bf85d106be3b2c1b0497f80da31fc599496d80da2ccc0358023091225b42f0897f0baa177430380f718ff08fc61b874292db01b4599848910de03ec4b685d50bba31fc11f80f30e861e8c3184c7f80da2ccc244896d0bba1754011812f166e0244047806b0126447c07b861d163e1dfc9a68870986f1e7459f496d80da2ccc244812f186e1e8c3a18f2b0c3a2c3c788896d18fe29ca61bc655025e2cdc58f877f186d31fe6ac8e0c825f01b4599878b025e2c6c63f8b4311e62c5c9a38aea997708fc7144c9387be229263fc06d16661e2c05880ad0122023c0498505071a0a5c14a823f04be384488f450587b63f82097c0fb192601b4599878b016202bc0568091011e024c7838ec5164e31fc5a185050c6232ec58b812f1dc60a5c0aa8223047e033c88f839319fd3b8e048808f01260e341d793051fc131fe0368b33012620fc77185dd091227dc2648c7e9dc701b4599806b1dc6187c2e88c9f01ed3b8e0368b330f1601ac6668c3b076a03da762c06d16661e2c07d8b2f0122023c04985e112fe226c5958ff70cb63b145a188f31dc53c1e07d8b2f0122023c0498f070bc225fc44d8b2b1fee196c9a78b431d8b228c5398d591d8a21d29a7ce8b018e321a783c02301f62cbc649806d166602440478093164e1324353934f11362cac2d78f07168628c481e53538c3e4d461da888a9e0f03ec5978b270d4e2c7c4518a7314ee36ac6ac8a1310e23c1c2f3534f81f62cbc048808f0126196c70c4c9380da2ccc048808f01263c74649848f1686187464f8b0f223e38349a6ca5d2697347c6215347907e03ec597869f0d4e2c9c771ce8b0c0a222c7718c86a667106490d530587d2447a002c24500093a96621911e932b1c2475243f3932a0fca96dc0f30bb949161e98fd39fa621c291eca73114942ae12b8382a0f70ebc30e80f31fb13f966b88d7b24793d2e0f983e91da3111c22682eb06253aee18e83749ceb1c3c10387309bf7208c6a0c8c105ea4d0a051c0fb165e1a9c6c98acb01462a1c4358323064234ec45f8d2f0bd2238c17c93328ebb35c43974563863a3f92037c02301ed01b607d8b2f016602c40379341102a1d746a08b2700da23cc1d58b370e12158c59f8b470f4e217c73a87d504461cc44458c630c0a29d472d8b229a8337ec58f875d2682205403780b3016202b447983ab166e1c243be84a7167e1e9c73a885f052a088c3ea82451a821cc26fdc5e10eba01bc6fd88f31e9537ee07d8b2f1bf62c3c0f986a700de4d043ae8b23102a03ec59780b3016223cc3d58b370ac62cfc5a3885f0cd61f5476886dc9bf701bc9a0875d102a0eb46fd8b37167e03ec59780b301621e3475d885f0eda2d1c3ea849d1e522c8c839c61f23393ca635385a70cd63ca26fdc06f0eba0eb407d8b2f0d4e17849a080b3015a024c3a48563167e2d1c5898b230cd63a2458f86270f4a2cee92b92450a15) (ReplayFast.packedGroup 6 0x252a210c77b26863384439441f883e108461c542f873e35e240dc81b0eb5313e64690dd0b96313c2e1542d8f3a216aa15c6e50b8616a45e95429846243da4bec59d12f9509e3ce9380a82f1854a0b5425865a24faa11c78b284308cc640541f8c0e4ca2a0ec607219e03cc2ec85511ee20054a0dc23b06c54bc60f881f325e1433e07990cea8331e2c3b7502782c6409a9e4c4bf279139f623b8e7ca82f1e249af541586fe1ddaa09c3df192650468e683c6a81f033c750540d824218342fc540b90821d02a04c6032599501e4b78ed0a80b176c56b80f6a807096c1c441478bba051c2ea54018dda1ba42ea53ff84be32d29fec11d07114fee262804aa7f30fa422353f7898e3dd4216842f163d4fd63c58772a7e713143bb53f18e0e1b142d053ef85fe21829f6c1270bfd4fae76d8386a7d320cc4188edaa7cf20b44178edaa7cb254448353e387a6336a9f0c3a31f054f7e26284c70036012a9eec1ad03f9298600f801b003a29829edc3a31a2d4f6600d801d004d4f5e32d8ed49a270f6c8918d1313351576273855d09d54f5614a829305b20c6a9e9c3a31b914f4603d84910ba94f3e03b81ab0b421bfa9e6cd1f1f454f2e3b782670de14f263cb8770a78f18649b285d8a62f090498b8744a78b20ac4a6c31710bd0bbe10382ef057e25329e1c77b072621da9e0c5a714854ba640f92e8a5c7169c971887088771a9c33593c1114e10ec43a8a6514263b067608d3a887710ec69d53c18cd61a9c5398a771ab2284c43a8d3b087e1b7242bc6610c95212e42b884b05c94efe2d486571be94ef61f482e9068e4b144a6c24f129a08aa9ddc4190eaa2302711c3e9133a29cc95f8447188637bc164929b0332388a9dcc4451b060d1a9dbc6050bed4ed63d5861b27670eac44553b187464c5a9d7c3a1072e2d2a9d6c3a116b948e638392390df94eae12b8048a753099c1c153a7879a0f24195832d07c60f8462653a584661d0a9d1c23106b54e863b790410ee54e7e1ed84131a62371c22384450cca199c8588c532535447652e8d1f07be0c7c88e8eeca73b21a41e242ad855a007242ac8550e010ff63c486f087f70ff41fd807aa737144462a4c798e1639543eb8c78a66f1ac47984de5918232e46f250b1859e4cda837c2cb216101ae035906ea62f01ac98b531d80d64c7298cc06b263100560358014a17301ac85c50b780d642da404c06b10111fd603587f4a12301ac8484fcf80d63f3a00ec06b0039006e035801a803f01ac00f4f7180d63dc2406c06b10193dd60358f748d2301ac3484f6580d63d9252fc06b14bd37660358dd886db01ac1b64c8380d6320a02ac06b00a931d60358c7480f701ac03d47f980d61fe29ccc5a7272f4aec43a53958ef6089c64582cf068d4e4e3c7882d097a1dc29c8c7090ef61cba74bc3a91d2d1a0e03586870d0601ea9c7c1ad24bd4cb6385932ca71b0ea4829538b8736485a9c4c2e106c14426035801f22114e1e2be85811d454e163eb8e1ca70701ac7b88810a70301ac11f9318a6ff21a41ba537d8e021c142a685a0a6f723447a8531b80d64c6a9bcc2df26ef06d4204537585c60b841b15373a2564dc65458dc6a6df332448951798db645e478b536d8cd63d22544c84115113a6603583870ee63a643b7536b8bf24da6063812aa6cf17642ee861509294d9603586890d1a01ea9b1c06b003a006c00f8a08a6c32474492535f80d6123c875873f0e862b5c2aa82e100f54d762bb84630a494d6e3ca876e996b1e5c65a5359824e0e2a9abc2331fd94d56011812ca69b1c0438186090b413e3e3bd86570b523e3a783c1d91e0d214638088510dfd4d2e3848dfea68f06ac0fe53418f0a1dba982c66111454b663bd8b74a59b12ec2fb52938f522de292ac81716ed48d61cc8b64929b25544a6522586220a52910c7a910c9487e0928094a3ef1f542c2885a96770a2459d437988460c941bc4117822e02528f1c30d070546a60f081e3070943de12c8292a18b182c2fb4fb988ee3ee2860c2670edd42fe21188c8a0d31aec46181c90bdd408e2538cc3902e330a7fbc9a3118622fc32282f90ace379257dc70b15f53f362538fb98efa330a79dc7a50c42140a79acb67064a2d92795c6a10db539861c78e609e3b169c78ad26d11453c4603a869c9e0f032c0c14ee396ca2d245b38edd872a103c8914edb80d6006c85b4ecf96ea2fcc7aa8b5a9d973ee45e2866117c53b1e5fb8bcd132a2eea627c5ab044a313a762c11f0bf13abe0f98dc31c01372612d838280e7036c1cd8072840307fc10081ab1b91317662e8c609d4b01ac00e801f0036295274cc1df18e9397e23385089cbb0c2c5654e41825217e271dcceb16a52b2e0358aca998b0c946624e1d8efa38724cac77d1329379e1cf91e286d30e541b448dd863a237257fc7871bcd20de3d78afe8fef1f6c3fb4835906a027c41b4e2b8b5246a270ec7091c392a060178a809c53010c92a4e19863e4892352c3a10d4938461c78f3491bb0e4446e4de7a26e43026c8cab520d133ae1cd92cc99771ffc8fb4b47905e4b625a1c043243d2cfe30091ae966f114c91a4b33858643da597c303217d0ac610e82b0964f032c9104b238a1215c42864a1780d6007400d801f142d1bc63788b1f80d6006c00f801d158d2c6e0f0838a962f097c6054b0f80d63642565c01d2045)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1423387790f4e52ba42cc30528b21a1432a8779297a1ea41828551238a51642e685f70ef2119c342867b159a1a0c32a840d092a009446182b91a7e169442c879128b6515ca258871044629741728d1f07a6127c4538c129a7f103421a843111aa0274a6387ad107234faa63cd0529630c644304acd860a15448e294590b9a1a1433d809f061a0c2417f8acd298e12043bb94b108621e9c46b8d46a98f0c14a2c85510d0a195424a87ab0ef21ea4a5e4439813e10e2a5ecc151b9a522ca5e545991265162a62cbc702da300aa61ca2118c633bc53194c190e22f3c3728bdea8b310341a28467060a1544a3f849b0a0219543bc94590f4a1e4ca6054598bee19543bc94bf081a1de43d4948b0f2e5162a60cc1729161034a2cd44528b152fe5e88be102da3062a2cc8a314e628743979458a97b347c4518c16860b225c18254bba6360d82a5cc39710e50c1644d8304a77b105c9de54b5893e2e8c18f83df23a6324aa09c31f2825517e41c8b1ea88715142308492a2a7048409380470c66117c2fb51079b7a17fa441cbdd208a17ba43ed13516c50c16a498304880f4ce41c34305a88610d404f8e3922a60bfc1828309061a10c4203873b081a119c3bc86350ca6224c9c391070bb216e4244848f0922220c04b80cb02f20e1c03d838d05760b941e98405074a21f4a4c86310eee1b4ca2d945f07a621ec7f08a5d14c629945338d1f138235ac47c8eef23ea1504a598eff140152ce87a8a8c90fb4b0c43e8c15182e2e9c74e92c117ed520ea388b9b143e2d32a21c09d1c72520a883c431080e454c2068435013e0c341848e390ca605849c394b30046032c0bc8387296a52643bb87a1071a1cec233877929720d841d283d3290207f4249850109fa1e6c37f8c15288621ec4359471220e2972a5cd45b10e629746ac898d11824954a5b8a9915ba2c647118baaa96f0c7c1ea83c6a96b17fc278878b099552ce21a809f1c720bfc184873b012e4c2c22f8483090e52cc3d08435013e10343ce88d30b421c0ca4354b3886217fc1bd812100aa0a32660ccc11531101e44d8406a963235443087ac880f224c20354af8f2a5142a52c6012949480e9018652a4ab49545ba50239806304460c8bbd17be302c3eb9022a95b205c46454a58bf217dc76d81270982012aa4cc4f12951480e9c385d8880f480c21a9493080d480e04e9202880f101c8a9809f01360c341848e390ca64e1c2ec9499294952ae57792af16f152962809387081a10c444187ad294a1ddc30094a988be1322441ce8b0c3e220c1c394a7819604b2a52c16108ce1de43d6877708be012c065838727b60e3460b8aef174e230ca518c63294a1cbc579886928262ddaa52cc0317e22dcc1f492c0a94729d46e35499880e026c9c385d90a020bfc184830d013e454c20684670ef210c443e86170c021864a4c94a50046117c09694a2a94b027c04b84c90196528e3bb838728b60e344388a5d1ab235c4a2e945ea93f304c40b8c0ca933026c9c385d90c321804a4c8023025a33caa4cc09702f2526243ecacd10c221f446a546596f23a345d38c1715de504aa31c3af06b92b3627e854b0b3d101e44d84068ca30e741c78b92880f518ca4d947f080e51940ed8651293a2b342c187a90f2e20d2566c01f00362b3424c5465880e51929c3c0c9270d518ea4f87ab28c5528657788a4a8c7026c203840d28c5527ea3f8309061a1ddca4d949f0f5a1404449840d068a234c2fb86fd290d527e04d840d080e1ea4a31d463293b125c24d80231599526e27e854b093552667838cf2a92f1ea424d548180ee01e4204547f89e2117c24b51539136454aa33c3e916e5454e8a99203003a0c1458794670e760882901c1e303b6480aa33c897013652048a980211c72519c280949328fd525646b8888a8ff51fc3295467a2a638e404d80250042519c24a54938d3e34caa48caef0e6e523e4528ba107be2dcaa46c2ab0441522e5778c16a9134ebc43954859812127c6075481a2a6521439d9481112e38e2a43d449118552168a9948509e2119c20394832902225c00e830d081a1eac00e8f5b04461de4a2b5485804a125c249873b0a8a5206a40948383c6076c3295481803a2c3c1828220a8ff17649c3c1a50305454e44d8ea3813a027c21a42b5a2a64eda132c09f013a008444b826504424e1c15a80750306194c2bb857b1d45350e18f8d42a8fb00dc438547ba8ee2f32a3cc7110eb551de5d38b7917ee44d45af5475979a169c5ee547397961c445e454719736169c5cc546f804a0084329818300ee124ca36c50109e217daa35cc1328d33e44606543ba8762f1aa33c077030651962069463868a194aa30cbff17ae2ff45da84a719a5517e609849f18195176460945728aa00bc41b8b3915fa388c5bb545b9822127c6055459a8aa2302a2bd4451182515499890ffa1fe3042a2acbff102e2ff2a29c871181551466618c16a89f0ec41ad4cc395de30246078c0117ba4114661544d97c21a9c5fd543da87a2f5aa25cbf30d4e2f62a24cbdd0d4e2fda797cbdd1812303c82288171e5d511e6048f91181d41168228c08a88b38f45ff871117f9510e60b8bcd182a2fdc3358f04a8832f7c3538bf8a87f19ac5fb543d8d4e2fc2a1dc66b17e150e63859330a86f13eca1ac54b092550ce29c8a00a863129c2d384e11386) (ReplayFast.packedGroup 6 0x2d0c3ee87df157a314a187ce39061e54faaa0d4c52886124c03b93351e0e54fe6928652aa7b1a7c32940cb8196011aa9dc7a3056d54d615b879d2a6954e65d58b9f0cd62e62a9bc413174554d644b809d1c7254bc15b83050f164cd4a99d4c52a632e446228ba6aa5f07840ec86529cd727947358b9eaa5b03c49e3552b882654a65cf93ab8d4e2e6a0a5c5d90e0e4d1c0a580e702864eac1c4552787460d6aa92cbd9143e2d6a151c3cb078e0bc41515523997e2a42a90cb811bf22e3227ec50109fa1bfaa8fcc1510e2297464b8c1717ba2fdc9898bccaa3b4084596551b97aa19ac5e042b791260ada9f2d3e5045154662078b90a57751f40ce8f049eb74aec4384b1f864a2e4a563cb1f1eb62b1a8f0d1e110e5545e2d39511864a33c2a41d48316fd542e0638046856f225c15b55078cd62fcaa82c393073e2d2aa7fcba1188a2e2aa7acb9115d62e9aa6fcba315d62e32a4ccbe117a22df469b8b62a92308bc11050afa9c242baa47c17d012951fea459506861f0c3ca7f4ca7a91621c452e8d711a3e305c397948e861f096c1c1838b0752529a15bc2b7060a1de4a82947f061e329c3cb94f4a16f08ec1ad4ca78da616e42338635092a152c65385d1182a14bca45877910e229745318d711a3e27048fa8c172a22228c4529491033e00bc1658a00994f1eb48c494f10d3e1b0c36086bf28be526412e8a3194621dda187d47f08ce1de4a6f850109e21e5c24585d92a1617dc65386cb0d92539406390b704aa0c3c9b480f100f608bc89ec2a504410c3e34f913d071a0c3ca2d54dfa9be544e34f950d9d3a2e9aa6fc49500ee1eb48c4947f29be194c783950d0ba2544aa8acc9316e1544e0b095112a125192a88d48106ba0a141b0550d8ca6176490185f90192027404d9499012a20e412c8776a8ff125c3cb850128fe5434a7ad50f11a653d2a86d50d2a1f1a7ca23550d8bee542ea43950988262e9aa83cc15297a21c452e8d71182e1cbca1d55058caa52f215bc897056d540e20c8b7ea9f70f7c1e554e58bf6031c66f546997c230346fc8bbe9e6b3a3479a545d97b62fd4a718d3a856f224c15b4ae388462e0a15bc7a9056d0c3e461887329c6538452e8d71106e51a215bd45d29f61a7c18284670ef2125403c82b70f22539215bc6bf0d821b0c34f93351db60c5c12d838307522b8c01082b714620c3aa80c267071553fe00d90b715960e2a89ec6c90d9617ec5698edb227a337aa7dd45d060a1ea434f84670ef2125424b80770a5e1e44a7d94e5a9ca21c452e8d7129e653bc46154fb8ef21a7ca7e9335271a1a7ca7e85f10c9e53ec2ec54fda04651144388a5d14c635646b889c123ea230c45f945526621cbc01782cd293e20dc57e8ba517b6301c5fa90d71e7a40caa7dc6c90d96132c2fd8127216e4f4c07b54f9a9de53de5d58423172953bea76842329dd53d628084fd0df953bea778ba0a9db53b45c554ef95f62e92a76cb8f1ff22bcaa2ec30528ba5374a7687a929ba119c3bc9189092a125c329807702c23c1ca77879128b621c452e8a631ae2347c4c68c6b28c253aca79cbab181a539c60954f18ca61bfc0e89202a9df18046ba54ed8f52537aa70c4131741537e8c484950ca601dca6f545d8f525384a2e877908ce462424a85510ca605843c894e510e229745318d711a3e2634635946129d62fec9318be0a9d751143978ff929b220dc4508f811749538618294d100ee1514a7054e988262eaaa73c81713c9516e5d4841328b5538e2098ba4a8bb1de423388d5060a51b48c48495092e01dc2a585512902194c78385f90bfe1274a7186070f22132c2bf886105060a2c1ad94e510e251745338bab17f62d8c5be88f9228d53965d48b930846516aa2ed44510e24ebc52e8a631ab235c46358af728ba22f420987591745538ea36849500ee4624a70c5510ca6537e7839334a9bb19ec6d950af9742300c5b994b7215e21c2a6dcc03178e2f5ca1d816ca947318c53194a310e22ea2a6ccd3f114e3d247b154d796fa45145b154d59dc62dc2182c89b060953166048817181d530ea4594c317ba1cbca6254d397160e4c5b954d18f3a1ea424a54cd97b61a9c5fa50a7a14e2f5aa60cbe116fa2e542b18b62a97f077c76d5459982a51d4a2c4305912e0c12735ce871735348e5d48eed16f510e66918870860b0c14327843890b31a0403d458397a2169c5f0443990b20c1421c8023004a118422f8483091253443d08582906b53345e5458391261cec2a88655081a119c3bc8e6b0f1620d42c1843092670bfc1464835a8b624cca6594d31dda2de22c1c835112619542fb85ff03be454c1bd837f02421bd402a94c90b060a3417f91089cd71954a63869d08625354a5f90a90bfe0dec73554bfa97e3bbc5398d4d1ab25302a6ac36106b60e9407c54d397a205b45f054cd893e2f22a63c1b3298d10e642c8305299a53443d086850cf617342e9848f0e76195420687790f16534c21c84cb0bee521a21cc09d0871534e2df94c9182953463ce8858a99f2e6c0848b4ca99b216418287a31ba1532e5cc94711e09532660b887114ba347c5bc8eed174d531e0da83609b97372c37254599e0a2f32a2bc3a506bd216644b8858a7df077c0ed80cd012934fe6988ba090b30c143278858959b0c349f7485990b21eac42c83050aa24714a2c85cd0bee)) (q (ReplayFast.packedGroup 6 0x1eac0a5873b0306154424d83450caa119c3bc889728da5114a61814b0306154439d9496a2a70fa45bd50a38d4e2f0239dc7a111261cea811cba5174638b45bf473b9136555c22f80230e76052c1a281830caa119c3bc88970f3a408c60a94c513ca532a811c5f72146408ca7950af982653a424f50a394e6356443894531752539c60850238caa551c77794c706c2555407c44979bde2dda0a5c14b03061a141a2855108ce1de481190a3238a4edc44b889b092e1204a2850238f4e052a2e6c70904a5052e0c185cd068a15440a590a3238a17da0a5c1830cf61a1432a84670ef2428c44b889b02961204811953510e229745318d1f18d6228ca3087e10fae5334a7e50a389125562653d55b0db92bee74e8b9e868b193c0c1d5590046118422f8183112e224c1a2865311361e9c57d8ca70f421eaca4e952f195a1e54661d449288d329e98592830f42526a57dc7a708be119c3bc848909024edca574ab78c2e554437f491997562efc6068be117f62e545e884a70d4e0c949e04345868a1a7c44b81830f2a511a3d6c6c10d86007a317cb890cd62e0a27ed4a717e90d163d38182860b22fc40b95648307556418284670ef20d1444b8893030613f43178483090251b4a3f462f88c2224c27e865302c2225c44d802308be119c3bc862f0f5a24642ff85f72a5e5274303812b27c23e0c857838d174e305465394ab0e16304a48cc779289255c2317c4fd1126009444b889b08be119c244862f0bfe454c9b7462f8ef2547a27ec02308c24c2c27e84610ca6058444988971136008c22f84670c5e2adc04e809b2a5e20e499a87ad0eee09c43bc933f29163054438891914ba53e445e8d1f182e22941e9835b28c92ade3bc846711261eb40b09387293a4b0c2ec861919864cd460a8871123253e440a88bd0eee4cfc138835f28c924664388a5d1ae2305ca7788c08c5f118444b889b0046119c24484870f16224c98586350da61de431785e111a64d342ac8c15298a21c453189c118d647d4a2388c129c654dc0e68b070d7a010417a89188c5f1de4a6288d328b61c04a99862f10e223041d48a6329c654dc1c18c6b2145060eaac8345060a060c3d48461112e226c011845f0f3a1e443bc84671126194c0b08ab72a5e32b4a754ab788ce058455b9387293a1764ab985ff0c0e04aca6b945b15f621c2a6bc3a306b92bee53388f914ba35c48579577106e2beca9d94d7175555de6098bf516ba2ddc7b194e31fd155ce811953510e229745318d7118d6518441b945c830755640118461068a4c2c42a8501068a556401184610f3a225c44d845f060a060ca978cad0f2255ca57dd4e115f653a2ab9d52f0ca60584449846729d5215642a86fe8307194c0b088931136119c9c38183293a4b0c03a93c719861e44a75c77928b654d499a887114ba298c6b88d1f131a31aca759460868b224c44d83452ae555c660b948b2ae155ceabb8467112e305ca4587792ae555de44b869f0f16511aa51cbcf0b4e2f7a1a2c89b112e1e743bc8467068a5384a7494e30e161f5ca51872ea9f329746b894f9118555d62a088a4aae71a7cab8cc1510e229746b88d1f114a230c7b18af329c151bea3788beaadf53c4461556d88322e4aab5cdc1171555a62d38df8aacf15cc2c08860aacb37045c748dd971e2f6c46e8b5caac7364c6fc88670ebd558620c8b8eaabf5234131801ca9b70a9c110547fa8fe536aaaec4191719556e0f98b5aaab3226c24b555586c2053c1ad5535983230345f08c13177e21c43889534a94f19ac5e5547f982a51fc438870b14ba325ca535553906e30d472a54dba9b63012a9ecdfb18a953c620c8b90a91b523400e44979126052c3ca8496998754bc096449782961e9ca78814b092e555c2339559231212542a895550ef2235ca9e86052892330aa9ec7790bb222241d583b52aa644eca9e8cc2aaab12541d8948111ae0d742e88888a9e3052c3ca814b0f4e052c24b86172aae537423387792ab2462424a854b29e2555434f8cc3912e230c66194e8aab31eac0a544978296555c3d58496aaaf1e840a55553a276554c32955558d7e53c2aa9c6cb0d924da426585faaaa3168404e85732405553e15b8bc8aa9b546c5f05507979a50fea1f8c16856f541c606414b91260adc3c582b70f3a052aa64c49d19a5052e60a814b0caa0adc39d87790f4637442e994c8aa971de421c54c9a99216fcaa4c8972a65551e45383db1bde2d9aaa2c3db07d22d9aaa1c11d1db555066988ba68297224c15b879d029554fe084912caa772fcca738b9eaa6b205c6708252aa1f104c5cb55018c324ca2a53cc1317b62fd49898bcaa8df230ca2fd4e3102e54da0a5c897056e052c9b7c78b2a653f3e2be84ca84cb2e8c6498b74829754d444b82b7060a052ca53826506ca119c3bc9335024e011c10294c5182a21c445f8a63138231ac8fa88c129c654dc0e68b0719a6010417a824d0ad24dba563d3470e01099639d83051f9e049c02382651c72517c7f68ac70bea17cc901946e9f9f54047e7838aa94f1e24a87946c829754d444b82b7060a54ec3c5814b2a810c3e1cf8b5e8297531423388d328b64cd41878e6b0d82052c90186530c32529a0a5d4c50ef2143c2b7814b0e0618640fe8871031629745318911138231ac8fa8c17117e2304a7195370e222c1c66987c505ea) (ReplayFast.packedGroup 6 0x11dc6b88c97189d0d9e2e585c301ba394215fc31d2179099635586ad23362a1c7098f11118108a6a6587a90ef218d444b944504522cc457a8bfd28aa2ed45ff8c0510e22974531891118d62c1c669849f05ea15a45a184a1039a244c4b089c9199238c4107824d08460d9c92187df05823f82114c897299651143d487790c6a08a45848b45181a304c5df949f10e229745318d71122231ac5838cd3093e0bd42b48b4309420734489896113923324718820f049a108c92187db057e1cc2114c229112e532c1328e7086870fd485b4265a88a1a7c3d4877914ba35c468f814b06861f54427925d1146195413288130a92194c44d8f070bba4e1c0ed93352045099652e8d1f0faa22941dd8cd71136099266bc89b16ee0f7c5d243bb91364d2a1a1ca5d1ae2052c68f87790c6a226c72d834319ae1f5c132c26514ba35c43eb92991a3e39544888817106e127c3e383bb1631335e52e8d1f0f522e948478cd686871a0c52e8d1f1ae21de4985807b06861f5c9968e5504464ada1a1c5dd01e6299c47c8a5d1a3e2e9484783430622538c9d68f630889423e3f191928687177407980cf295e1a7c3d48779211e08c41388a4d0a42194c7838cf3275a0d0a72dc7790f5229746b8814b1136244468f8d590c6a0aec18c934b19ae1f5c9968e5504460f4c17282990f8e495445e94b499af298c6358a5d1a3e1de459c8afd1572301c5dc8b7725ce37ec66b87791cb54d2e15d8a5d1a3e08ec84787d71caa4ade1e995272047371c811508f94c631ac52e8d1f16722bf455c8c07174a4b9c6fd908f2b421aac356919b18a9423e5dc8c0714c631aca32867b00aa17742ea80cf0c022f6c2538da1048a0a341c683a30685396e55c8afd1672297468f85b90da6561266bd5a10d561ab4abc45d7882e09321a1ca6711f229946b58a5d16722bf455c8c072ac22d749738cb9256e072c2eb4229912e532ca2287a90ef218d41148ab116622bd45fe9455176a2ffc6028bc710e229745318d1f122231ac5838cd31d92127c17a8569094207345a191bf12c227243358e5b114e1f7c3ee908f0a2e53e2114d4cb112e51143d487790c6a226c4388a5d14c608a46b88c6b158a2c245a28c0d18262efc5e88bab26962c1c669849f0c5211dc72687db2b3508a6a228a5d14c6335c6b88c971a3e27041a1944514ba35c466b955114c631ac68f8c97045255ccad086ab0d5a466c9b68e5b14162ce457e8c070fc654f2114c33114ba347c6b88cd7288a1b4cacc932d1caa3d241658228ab331b4c52e8d7119ae51145dc86291bfe0b34ace43438686567c3358bb916ee37fc9169598ab432fcc5fa8aad165a20daacfc7d7253237fc58e8837176d566e17a82070ad2489cacd912eab3b0cc4a228a5d2b3a08a466bcbc917962c845508836845329746b88229253237fc58e8bb7106e2ee2114c67514ba35c4aa88a6318d626343eb88a116722ae46038bb9174a384c4838cd71bf632344af895123be08a419583c4ab3b347ca6c559ba1864aeaaccc7d70fc2228459c8ab917722f2c23b86751aca314cacbc8ff13a6013c2ae43439ae2325c68f8f49114e2ee45e58b77191a11dc1a185caa1cf21ac2d69295040e08249a188bd10460f341e289090322439aacad22d1c2555ce5cf8a9915ba2c64ab98ba2ab272e7c7768b70ab23013c275558f81ca25faac6c1c7237d562e6988ba2ab1334c45cb534b981a2efc9a58bd0ab0f06cc03d55858e12310c1ce8def0fc221cc5008a631dfe31ac45e81cd08361d641298569237d560e06c813aab0329cc7118acf88362b3a702c06918a6275c70244ad904212b43ac4e059872162c702557f8b161b6aabec42f085a4422abdc7e12aa230d472d55799f963152ab9ca5d14c6347c9738c6b003237ecaad5571814e02a422552b79182208c61c890f18a625a418992b6aacb29945098a5d1ae207cc72986e30a6e4e42aadc6ab0d5a30e462995598ce20fb445355578a821cba77fca6711f2297468f83ed1dfe229a973cd1f1ae21f849739390aaab010c020875e99af1c2452e8d712aa2298c6358dfb19ae347c64b88bd039a4d0c3ac80410ad255548df4e1b87e2386a75cc66f0fc2228a0a5c77908ce3ae40a54acf9cf22b3aaaac6bb1872314c959c6752566229aaa8c4790fc21cbaa9ac565259120de52e8a631ae2347c635932d106e3d2472a8cd31bf6127c165853d033e489a99dcd711a3e4ceaa97c3e7088d547e0e881a303f953f62ce86090df953e692187cca9e719ec96f54ef8c02175298bc079262d4ec69d894812a4d53ae5d188171749532e44d88970f3a530e5d394bda98a2792637cc6f1c3d52be07685dca95727945cc54a793ca2d9a08cc119008d52760778362a9371c4c3ac4c659af6347c6498c910faa3192985c0f5261551b647789d728d951fe0e5947ea92f0f7c18f83c4a8ff070409f546d89ce13a429b858ca8cb19eca80508f87c20f8c1dd908f20651ce639c814aa8b74ba4709545392221f129b7d36f177d51467db8deea6df2eb43358bb2a69b2efc2538be0a67f230ca25849f29994c2e34185dca213006c88448598cfa2162961c5d50bba03cc3184f119046243a39dc2412975126e03c8f10868b2ce457e8ab91c46304a0c1c14b0f2a224c0a581830caa1de444b878b0f2252f20a5c8930296060c2a8873b0936))) (q (q (ReplayFast.packedGroup 6 0x319e4358c6706b94fb61ae81b301f2008c9f6812715a6132c64e8309013a10d2afcc8972bed4c2eb168a9916322e6c5d5947117421a9caa388bf1a7629cc411841d1a9a36ac91990dd1c52179a266cfad099a1954b06930b2766498eb1392632c594c2e7d684cd12330ed4b06888a899b1954b16960d11024c2c315891917362d34353927715ee133487349198c561954b168919099a5874384869c9c770c7c675469d8d3a0c7c71d962e8d3b58ac5b644cd89364ddc1ae835b036603e434e8023018e15442a68c9d1a6a09bc1848507086a0274266530b8c4e580c31386552c5a4c2c435831f2c0e2db45b995f916d1581e313849b26ee19541ae80cf0b8a27646a68d9314e6587c44b95beac0b581cb04877d2c0958f631a963b2c7a2eacaa38a731a9a3d541da8b4cac7b58ec1c683b5075658743848964ac772e641da9634ac5b58b45cc43bb87762e645d58b4d2c73551c43ecda51ea90eeeb1a83bb29d221f21ddc31f2a8e29cc6a68a0b19d62b445a78b0d0efa0eec74e562f97c2513493b8b629c77551c53989410b4e38ea985d62d26163014a70962ea61758b49858be1289a3a245df530b882658ba7d6c6552c1a221c1c68fad110a184c9859123974630345f9953716b6562c5459122a61719544438fad1ea2221430985e10c6a4c2cb1bcb9917562e845cb93852b13225c5d2530b87560e34ac48bfb15e22e2457d8b572b6a2794192856d14e6208c4c18105261556261d5838d07625874384963512cb104c4b28b63226a2df24b2c4131e6a551c1ed8a7314da29e44bb8941198e23e42d6849f257223041e283c71dc6562441191df212a2592b1acbd116a22dacaa38a8b228d3eb61d58fad2c492466b1689190c4e498ab12cb9b2a2f2dfc6e28b9e9f5b58a47d68bfb17e258945e24fadac5a24647d69263a4c62e545f0944d2a2e2d8a931c41324c63a7469886a714f22d4cb19c8f92c630e548915263a4c62e12b11c70908ee472248cd6292c5a588c19284132c5e30143848918ac5f581cb04870908ee1df48e483db0b4e2a945928ae92b3558b65e0962b8d4e3a72b13d627173558a65d1944b1d3958965ea8b892b6a1c242d39624ac4f37145bf5625864a49b2b01d6031741588e5c08b852bf22e2ab10c5550a9a2192b0fd44d28d151de5e694f128ed58765d08b73178e2fc45ac8413226947268e485c2ac1b5804b068c08ac37436c1294fb9a91630045e68bbb298a3ee2822c8972089586623b8bbaa08b522ca628c0117ba2f345dd90451f71585e44b8ec7a916305c7638c00ac2b2eac5e8961397f62d8c5be9611a9d244d2ae5d5cb16c5583e33d86170ba95836b008ba7112e539c607560b85b20b6c1b04e4584463912815c6252055017623b835d06b6033c111805cac1350f474e5607a6963a72b02c3db082634ec5528b2515d2566c5e0560397362e645cb8b9f2a7257e2b00c7a7045157fea2e88171cd557f69b68c3515e557ee5ff94e1093d57e63538e88abef2e64afad5eb13c957ce011812aabe32b8c5cc55ef902e2f6aaf6c817177157ae40b8bcaabd3103c89a55e7931e0f1a78ec66b1e39504619283db1b8e103ca085097a12e2f7aaf2c57b0a4d578e5fa81f316b9578611f85beabbf0ffcaea55dd872e2e3aaedc2492529069e16f81a700f525964b2816aabb32e0c5b28e011695555e29e9556abaf2dcc3848b74abab08eca9355d383f61bfaae8c3db1741573e0ea81df02b94f6600f93d8ab9b371c5d355cb97a22f847018b7cab9319ac5e4484b87ea212aacdc7090cd6229c5398a1d2aa229b46638d4d08ee32344ca85c30b961f8c43585ab078e0f140c782092b35571e19289a8ab8b2cd48118b1cab872f045ea936d17c113f627e8c12ab830c44a5a55bfa9b254e4a1d84fd0fae371aac4cc9129a94dbe5df936f2b1156f636e95b4ab772f84aa695b99a622e6aadbc11b008d56d66988b9eab6721ac84955b190d61712ad7c2df05b60a32ad6c3d5174d532e1ce8b748453224c11453758c460ebc07781fb1fb1280e83280af20a61b243658b0e906f4dd434142298452532c6008229181208a441b8c168cf301a45018678906f08a441b915b912e511a41bc229182a1de44388229157a2cf43bc883722b556ae1c988e0855f0abc11055a9873a2d22ad3c1ab035a0d72ad2cb4d1a622d8aad1c0bd01c156862d680deab3f37dc438559d8c3a4ca2acdce13284b41d4a1288daab3312746d0484b854e08d44255591863e24faac2c5a71705294e00f8a52a0ef35c46bd9077135155e601080f88453224c114557392c227249218e3091ff23fcac8553d867a51f2a5ac3d5073a1112a57cb9b063e2db29d3cb9f063e2dc29a5cbaf0d4e2eca985cb2d237d4ade05580a70dc508a61148897113651ba92ec1991da1466616588a4a32710341c450e79d3a2d9a811c0ab014a2c9425384e89e2308941514e5b9cce219c2054e51811a0664a034d41867a171a627c675233108a61148897189e304266bc7f7186a48b2627cc0b102e226c427c9e51751099623b87092af619ac4ca87e304ca29cc5368a1d1a9a289c6638c8d109e170a543c8151889213e94a85ab040e08249a188bd0ada4e9c0e390e6877711dc38486ab0d5a55ec335899507761f8c5398a1d1a9a313a1ddc709245a386c709890f10460eec5128d408777) (ReplayFast.packedGroup 6 0x3cd45e08b9b154a2c945748b8516da0f6c207916916a6498e3129257876a223a90acb4b1c77104c71d51d9871e0e545a44ab391a2221c442838d0c4a225c79a8ab315c72e645b38b7f1e6e2d32559c3db15c62acc54a8b1515b22d948ec8b4a9567103c2d38ab31b7e26046bd8a4f1bd62dda559cb49151a2b445868b5d1566388a571caa116422b945b58b8315c62d440848e60a2cf0b64432515b922e58a286dc7eb24814116b168bc49f7308fc4bf4e3d876a221a48cd3a707b62ab45788b2d23b22dc224dd62b16a509961da916682a3099424d81510c16583464c8c1682a3126c5e88bab04ca583460b8be1180a30344688151177e1fc4192831f172a2cec5be47f18b4e1c2486d415191a2188444781510fe1126e24d8ba712320994862849d093638f444b8fb9181138f648c82650c1617e407f849b2c1a2f349d98abd16022cf45c895191c7a2d7c7308b790766222a730c325071e398271ecb3d16022af471d8d4f16f1246624d8c091232126c8224b3b874e221a48ccb3b04ca188448c4e3b87b60c7c8b44dbf864a0e547314b3b84ca1884b0693b309362f7413286211676126cb068c3b16be2e4479b8b789677126c5e6497d893a1614281449b84ca2344b06849b0c1622124acc1d303f9126e71d83ab04ca38ec6df849b174251c45bf83b517362e8cb068b4d12b22e5c31087f092b311dc253895913ce0ec464b8d3716cd126e1328e3b1b7e0e3424d8bfd171a2f6420783250b4e25f463083b516b525f64c089a9112e38f224dc2651c7636fcb06849b1716103c19283b5071a2f5c2d3897d16b20424630898712e217ac25387f1176925f63108625176a2d64253927f18c1126e1328e3b1b7e485424d83b5170a0c9420783db15d22c94552926316a5126e6df83b509350546468859d12fa1bf40a892570a16117ca6e449b871a2344b0687f10936456a3f8c8d10b3a1c1437e81af10b207f404e809b1676219443187f1107948561328e3b1b7e2344b0686210c4a456c90a8aa5164a2ba45c283db064a103c931d16907622db290ac8d10c4218948ad838d0937104c24d83b11e69126e2d38709135226045128c6109362e026dfcb991b7e2344b0688849b7f1b4c310860b0c4a0eac31a8dbea3ef1cb41a6515b96960c948ad51d9882645a28adc709169e2d4c2d390dba1b6126a891ca27242a368411192729c770994b068e3aa1bf169c2664e3b91a2221a6dfcbc915422c845e38b5115c62e0c5d68bc10e120f6c19283950efa31844c08d711a3e26347338d31226247641e34ceb95c658c45c143bb97462f245f98b751c762d6a132c26507760ec41d583b528ed0eee1328bf704ca30241dd82652c1a222c3079616877709945ee86a722b509961328ceb1b7e0eec5fd8aad15e22cb45e28b9f08260f6c1d88b71274e45a41da8b569b7f0e34606954f2a6e562c8918d1f21be184c1d98f35217a2e321ddc26507762eac5e894e907622df4555d135076a2d8a1ddcceb04ca0ec4afc866b2a8e29e447c8a7313060e341dd85f901fe58f45b3912b225a2aaa675c265071a58a46758bfb155a2bc45968bf1178a2e7c5ea87090826169c6df8b71274e3eb64a08e229b7f0e9c1d98b89099a2d5a675cfad2bf219ac1d583b524c509961328dbf19d5398671189831cc145a61cd80db215f45a47114dbf8bc22fec5cf83db17e62f145f8960d1116225c6df8bf508ee1df4aa94ceb84ca245c5f944cd864a26a44c0836884cb099426690af174630345e4954f2a6e562c5ba831f19d6347c5ad90df0c262e3434ec38f21790eee335954714e635343078613141658741dd8ad516222d9c5b484132b351336b148fad04ca5834445962d0cd61334313961d0e121a749858b6684cb0994b068331215e2e8c55a8af9181a2f245fe954f2a6e562c5398a75143a353451b8d3b17b2222c44b860f0c26069ca228c07176e194c3eb84770a1e1f2c39a85c305360a7c94a50afac1a245c445860f112e42bcadf8a731a9a57ecafb866b141647dc5cb9385174947de1ed841313ca127cb0341a781f20d741af9481034d3eb65d5944d1d39245e44b95fe899b5814b01449b8b4e1c2448b8c6308ee1df42e694310e5e20548fb40f98192069407c426589363eb49bb86550c6a13341328bfb15e22cb45f88bc5173e2becada870907b6104c4f2856d14e629b44118d4d198e3b3c9d3832517120e9c6334ecf878e25040e385a7237d1336b068655181a562c5398d4d2c522f242668ecf12cb184c9a844cd8caa1334445838d0766448a266c49b26ee1954440860f0c26448c5ad93ed072a2e32132c6552c1a099444584cd076258f45b344cdac1a0994445838d0caa18d4266963b2c7a0ed41d595d712c91336b068c3b04cb133432a860f2c6e1334309860f0caa18d4aed961d077658d45b48b7d15222b54588877d04ca3a72acdc3db2b35576e7d6849b26ee1334440860f0c264fb432a84132bb6301469f8b8b16b258cc53c55db9f5a126c9bb84cd1102183c30993ed2bf20cc432a87092c122b145848b45177e2d8c5ca84770efa0c941ca91c92c3e28744c1872f191a39fc16695daac3f07cc209899d1422461c22590ad0dc64ae44f283d707b20bb42c48c54ac13133430784132bf219541ed8d3113ca29cc40b8d4d1416225cb03d5ed15fa2ce4acdc77d2b35)) (q (ReplayFast.packedGroup 6 0xb8439f5663863a0e3c9405661876a3fba9f5cacb27d557aeaf58bc8acbf2ae457e8b3918a959765588af516623152b2dc04b008e17fab27cb7d172a0c745be8b9516c658f61c88eb0ac2f183c7c655bd82420eb4b0b9052ab4b0c5c12d8294a2b719acad281f32b790eee1dd889b02a23b1e34f8af68be3303460287092c9d0eee76383bb22b6226c0a886cb0d921e9c61d85f12c7959663d389648777226c763915b112e224c3d3896507751d5e1e9875690fb19ac43e56578fae2ddab2ac1291db5594e3358b6510fa2d2ab28c8a7114a13f43eb943aac9f1df4646564d862e0a52afac31d07d210641c790bd1a3e35ec4d495f5114d21f643e8dee860b0c14aae88c2ac970c748b45649972a591e6f78b64ac8b0ecc6a25643973e2f145ab8b7107aa37aab20c7ab12c93b1e44d81510d3e3b1cab7563f96a20e545c1515d8f420ec48ae563391c22daa763c89311ae456cb1a9633112e3b1ab1eccf3161e34d2b1dcacb27a958de1d58f8cac6b0eac7c5563387563e52763cec7181158c6206849e9b9310b46e4562f97222de4470c38f11c158b611e8746ac53036c7245607ac0e5574b038f912ac1589e3078d7cac3f0c0414a46fb82421beab0bcb0f070d584e0238049070d0176384877d00b958366a68e02a89f08fca2752ef9a9a25042e18329064e4bbaaffcb8b180a50f4aff8b58ac130ca44715607a98a231a6cec5a71b3958163ff8db0ac0701dc03a8810abff169c3358ef2abf701d41208c82a4ef1e8493f515b9136456a354c6a70cd6169c6f7927714e629dc6a68dab142643748d690c91b821aa48108a1aa93712aca4d55f988ce139a8c1c799229d245618e838f122a3eb2455d1831155475603991d521314f0631387ab26a13eb618e8419071e3eb29b1cbc1178a37145c14f239e462d9c5d393c102a22e6434f889317462e8458c8a9917362b745d58ba726c62e5cab48e8913ce19cc6dc8d1f00322b3c46153638f4a4d8a9e0c79924fd4d8e46886210762223a538c62114e149ce3eb95f89e473c8c0a8515d847e4c2c881c29705260bf413450e59a9a17127d2c69f2add319e64b8d1f18ce26a27cdcedd16a539fe0f991029b2f1e947cd44d1a1ca13447918ba30e22562248ad3bb1cfd1346872869f09a23a745d144d1a1ca134436086c30d3e365c5cd947126c62e6431a889305ce2c6454c8add17563e945cb84a72ad24f0486b89e706420c8c64b840b11863e4420e88ef1872273c46f851b08d224527d2cba70c422eac19888d1122e1e943ea888f188629cc4a083ab1e69365e79190e4922f23443d2859d1b2d1b3e6f58b5889a343947d28893122e2f645e48bf31746219c34f82b7181a49cc8ae8eed0d9e29cc5db8d4d1b564c4c26885e6abf3225c5ed55f790c63d867b0885c9f4b439434f891715f22fcc5e48ab517b22e8c2d3831f203a25044a58a0f14e633bcaed8893056e44a460646cf8c4e014c3d590010d9e07840eb8fa4abeb16f41a44a4b8036007c00e8a4aabe30e6c5a54e3d876a3e2a2d1c8cb0f4e38f22a7c54f0b4543960a88c0b21ca224c0a88c19112e05445e78ba9063e2f7c2d3893f14da302c5828b41158230441ef88a51c36127c86b87df0fba40ca7f3c6230b3a3f9a208c411296d439638890e4abb7037433685c4ab3703742e253018b524c028bcc02d22f145a61f49168920b207c4824c5d863a3172978c0a725e117363be85cca83b0ebca0e48578b52215a894d0212251373e1cd8dcea60300b49804d538ada354a702d0211c0945e681091789e970e6c7a54e618832398255bc67b156d4a6e054929aa5e300ac97853cf83664f3aabbc77b1bf5508e01294229e57195c7954353863e0d4a501c3a5140553ee18f94faaa6b1dec43b53838aaa4e0a79dc59d1e7542461339090a6431a142ea45318a6254d2964c5312591312e2e9932088c31184625406b85c601aaaa7c0a701521132354c6a92a9307b436e4d1588363452a92c0b9054554669369546a9bb036c6fa54bd87aa01b2a18d525171942ee5d3841328f53e8611e87409ddf21942ba859e82a3224c0a84ab3869256444b94aabab2225cc6f54a8b97062d945c490bb169524667d08bc082a32accb0681510c16222c1d58ab302a2182cb06888511a25522440cd31151644aa0a8c1510762054444b891911022aaa48cd60d112e2acc4428613077758541dd89192bed2aae7778bab17a22fec5be94e915553bbe0a88ab30bf203fc1d583b512322e645508b2115ca2dac5c195f11cc10546b06815127023bba9f6cb992bea2f22777cab32c1a222c3098eef112e2464b098baa92330eec9f68b9f12322d5a9f6c66b2a8e29cc53c8d4d11f255dc40b94a713ca3d545a65385853e38c2777cb991792225cafa4c679dde319a98cc23f2a4d39962d98e64a61708e498c52958aa21cfa939d54f16b63bb46d28e0298bb036c1c88c5c95670544b06927f1566305c8ad88d11dd2456c4688ab316fa2f845e88c0d2c1a225c5ca838f17560f542d3927324c62d8a559c1511566583493fc23f07624c62559cab324fe2e9a824c0db1a9a25dc69b9049069d49fe55988972979469631291a49567456c4688ee9156549ce18f8deb12e625dc49f871129c60d12559d60d11a23cd49398ab317462ad457c8b3517922dd45c683db081e45a49318b5aa4e7) (q (ReplayFast.packedGroup 6 0x17dc4668e8b01ea3da400a9613a16e01ea7b4c553090a060c44a96130d9a42ac04f8f68af4b117c6de804b013e42ac44a8434918f1eac3ca91ff0f425e8c09388c7276e471403b869301ee3a2a463c795258e1a7c44a8891298a5e947c894e3118d5e96a9b88c4a3ff18148ff56bb8c0a35f468688892d761e843ca83b1075645b4bd191ffa3fe321abd1c6052f3a5e8604e81e12f3f36f49db579da6d204ac2ec80230d261252963c7a7119634328b6c5db280a031c0118c871f9e17ea092d2c7197a3d0c063812522da1b34800858104f24f22612c61f18495e6e3c08870af33185cb575797848201ea13fc27f110d5e56012821b27415e4e25084a518795e4622884aeaf1f3b2c5f78bfb0cae2f42bc6cb7317ca2fc42d486571d5d5e2e1c9831d2f131e0447b5787a5221c5c3f25785a4560c843f297838e3226a2857c3e9215d573e3ca8886a07f4f045dd4e5f893a397a6b4c3ad0d421b4c6b48c170cb64f045dd815f179a3a2460482878f2a5d9a0afc3ad01e6187c63f888b04e20a1c1c195cf02bd35a66b4903eaf031e54b594d69875a16bc35085e10f5e35a464b978111161de49e084d51e5d35a64f383ad27822eec65b8c091ad246dab52c895174d573eae796a4af0318d4313861f17762f3423b86572855391672285c6aeff2e14a088b9aaefb13bc24984c90ba23a82bbdc463143759e429344b191de26f42d390990bce286c00784b08a0f12e424185069b6301ec4048db0aef34d0c645881526555dde3848c32aeeb1dec7398ce11b415dce3d196d4aee31e8c9c0576baede5dac2e2576f8b52169c5e9576d84d61dcabb5cecb0cae2fbabb4c23104ae0a4abb3cf8304be3a62bb2c39f064603441a557639ae24cb411287f71a3e1c2c7a48e552aae0ce41f889a9120e16d45004c4d8176066c6265761891e2b5abafc73f0aea219427d9054a5e3277c64b89c1141e13ac97886e2aebb17e408f965aaeb70cc4aa35759873610641b497579306388a1a9cba906a62deabaac8cf25bd06f60df81bd06e55d4e4498c16aea30a843e5574fae362f3ab88c39516c145ae76d8acb2e2106ee3c59240831b06ec0c6916aae9b2d340978b66ae971f743ef8906949b007c00d801d14995d261cb8b90ae8f07d422557458c461bf26b9cd7306e15d0e385926cae830c945d3573f92ee01b2b9ec7951cf55cee4b885eaae73200442f57379a3e2634adf96dcae6b1e143b65633ac662e0ab99cdbd0e7d596e00d965aae632f145b5914516a131be6378874ae5f1c2cb92c3932e49291e4838e1311c6291c085921cae5b05ac1e5572b97e639cc5f85729858a1f6c61942d385a60acab93c23f075e0d6ab92c31d27315c8e12f9418a5ef010c01f92f715d1291e48788db0216291ab90c47728f95c7e60a971d98021e045dd571b977a11dc6014c3f978a30fc5f85719973e2fec5c48bf517e21f5ca085717990608f403d571587ae314ab89c7872cf55c46679911eae1f00fc50d570d9ab2308aa01c38d28055c2e6e38b98ae1319acaa3570797e61dfc5d95705adb22edcb81c78117f93f765e78bcb178e3f745e856c1ad822feab64c7972d915c065dd8dff18015bfeb718c08adfb0c4422656fb9ce638345ac56f980a60a42b7bc3150f520954117828eadeb0ea402995a4ade70e6c1a956f180a64c929c4c06b2711368e6028da3181954163288c1d16f54e963d193a4a46b541491a8b48addf0e745bc4c858f12599259bcb37190a4b22b76c53d0a6e1b6ab75cc130e163012b74c4b908c90bee17d82b0adcf2f542e68bf0adcb39944d450dba1b65b62b71c77f17755b8618c823b052d339e2c28ce6adbf0e845af56ddad9a2df2b6dc2370e815b663bd877f17695b5e7398c7127210b8618c829705c2217ab6ac3af27015b4e66a84eaada359e471c873f2c061522b67d3af10e95456a8a8b9ead9b52dc5d556cb9822300c3eb8c18ad9309743b856c783e2111ab62c4630ed95b0e12f93d4ac770fa4b31561fac763974b0f4c2581ce176a41bc61f265203cc1d988370c3e0ecc612818311155b065ea8b89173e2d5c6df96bf87b629bc4c056bd8c36353ab5bcf3514e629e44bb88f92d6e5352b5dc61f25115ae61d883429ab70dcc6ad93f8ad6f0fa41a34d7d8c3635f296bc83325ad5ad6264967aad67097c1d596b19d323e0ab57c8cd11095ab6b3c84632cf55aae3ea873f29155aa65d3900717215a9e1d98a7e89f30ec427c56a5ab4e07fab51c98311c15a866ed801cad3f1f54846569d88322e52b4dc57d0b021db2b4cc6252cc15a5e18082fd0edd5a5618183070edd5a4e26390c4ad23287439a833d12815a3e27686fe996301dc6585619ac32170ab46d67b161e31d43b7568b861a20e2b44cbfb2d0f2f846e28b94809301240258772ad0b2fd47438bdaacb7007c00e965aabff2f1caff8bf0ad072dcc18e8b8aad031dcc3b6830b107113e644584f9052959fe1d58f82acfb2f1c5eb943d22b159ee3b98e5d0ed959e62bd85770ed959de3b7857f0ee557c68ec95f0abdb57b45db567591a2498e3d39262ace70eac6e441518776134435f889b02a159c60978b5eacdf1c443e3566d82861bfab35c4191ff159a62d3961a9e470b6c43244d1877621bc44d84d11e451526b32873f0a9201eaac2d585170904be18e812eaccf4b4c22356658e86) (ReplayFast.packedGroup 6 0x1e3428797ab0bc22834b538c5b17f62f446028583177e581c37289d913be325c6c989a318c6283c74e91590db62eac24e84d7113641fc5f796eb182622fc32287b30e5d316e93b97ab0a1e401450696a724e604c42f0874918b629cc53b8d4d1b56284c8568e871a76547417c840d1c6e3e0c9b14e37a1c617848ac931325ee3d6420c84b098b71e3493b850f200a2834b538e3729b241fc24e8e9d18b525b64b689e698b717845d08b97173251c462d4e378f1a143c93b9005114e0f4c1ae80cf113257fc71b8d9ca4e717845568af1165a2fc45e2951b187e3a743728b9f13b2353444d89a31a5e29cc5f188c30c8a228c9308535159d283672590050a1e5eac6e0945b141a2e245e28e9d173e5d0c5398dab24e64262ba1d7ab24ee2fc428797ac941b49dcbd5850f1c9640146e085e12e8656145068b4aaf774e4c76d57439a7656362068f82a8b717845b18bfb172a07cc36e8a111b5603ec939c0ff27b540168ce8e4b2f5649dc839860519d649cc5c490051b8149ce675919d0c0a392c28797ab24e6402ca2686a7170a43e41ca888111362e6a939cceb233a181472597ab24e65a22963c3d306b949ce287919d20e618146758ef3258e1b7457b8d3b24e6226c9f752739cda49ca963c50f24ee283c68f8af72ad634ec7a492c6a4e707cc5a54d0997122d5c6df8b9e99d71e34b594c7da4e62f52287c50f0cdb0e9c3c697668a1f5eac93b878d076230ec7258d0912ca1814bc78fa5113654e43368aeb28765e3c44d95390c6a178432a869f034e194c44b850f09fa56fc38587d714ea29e451b88f918fa1f2c675856d053a2bc4596958d2e3119b6bd583b11c961e3461d8d090c0a3e94bc7889b2a720c94a818965168a2b145848b6317f62f441ca86690cda23047e1881526b609141b88983211626748c388c107ae516a684c3b11c965eacb44878d1876342430f92772f5650ec1d88e4b2f1e226ca9c8fa5064a5eeca8d889709fa5d0cadf57bb8f1a30ec684861f2f5619ac9b14fa58c5e2e52684c3b11c965eac93b878d1a123e945c28b950d4e196c5c3889b1d3a2dfa7d2c78d24ee5eac1d88e4b1a123e946e2927397c2196c44d8bd29f4b1e3493b97ab0762392c68483b11c9649dc7d28b532c562d327d2cfa51b8a2e6a7d2c3951b8a2f5c5f0865b26e649cc5e94d0997122d5c5ea8d0917122d5c5ea81090c5a3e945f14d0982120e5420c89ef131234241bb577f97b61f5cbbf57b9804a4e82bdbcb831cda2f0abdacb952f6739b45f757b196a258fc4408b9899d719ac6758b50af5f2f1461f85c2af5b3d2444c8bf4abff2f1c7a48bca941b2834779cdc1170928360f981310dba28345078d1f14223534aff8ef315b22a5458a8b83172a34bc80a9261159e34eaa8dcbd50b4e2f1273ecbe117ae546c5e08baf1cfa56eabd5c78d11a239ea991d32317293e1e7c3976f17815e9e40a8eccaa07104ca81579d9ff22e52b89d007299e0ddab60cbe517de1f5c5f456bb95be2f4ab24d2fb0b8e581e5df8477180924665c1891906ed4fbe20c8b869f0f5dbc7c3534f96a63acc5ea4dafad2e36ba899d735105a5c4a6aac6c71aa9426e0f99308a0e317449f75005a0163e965f88bfb112e226c5fa87d72d813d2e3d38c3a99db47fc6de809d26d1267e18e909a83ff0fa48b241d1835a07440ff49859e6a2bdc34f8c8701fe267caa386551d160ad40678985116e31465c486a3170d26164c28ced1f49267e53997a714f103de5fd8b63172a2df45d588b7228d031e30280c70bb2176c2a884950046117c802812b03c217da063c605133e1a7c9db8c87018e501407b845f00ee12524cfc60511160e34092899f18a22fec5b18b9516fa07cc20c9071088d3146899897714e60494302888b071a267c9a7956b245a37046218def152a2c545a58b890fc219c46288f4aa2670494302888b071a033c4cf934f0bc241c4aa78349069e0c74b418323044e2b645c08b4b171207cc7f48ed1083a106c4b48923121e04542c391330275267e4cf934f9b822d924cfc99f1426266c68f934f063a5a0c4618ad9152a2c545ca8b8116962e24b24922d083a106c0f98fcb0cde161c62a534f819e26744bb907106914b1e44c9560a0e30fa46e08b949f4b3cd4a6a83e906910496b5d88af024922de4ce898315ee41c497a4125916e22e44b296bb0c0a222c1d588cd2c0e049461d92c7261e3a2cb16845f092a01dc07b8fa5269d58b62fd85f703c25e7245bc8b92d761814b168491091222dc74597ab047a08cc03d80eb19bd5eae4568740916f3dc445b8fa0af535e849b457a7930623e44c2562d91725aec9878f71116e58b284dc3d521363892463c8c71711261679a8984af4b07849b456079172181444583ab258e2244932c8952a653b364f29503118126167b492f5118f2d945a5914716fd22e6b5d88cd258e18143d087ab10fe1e5445c941d118e04848338ec323fe15f456b932124ca1b34766843304fa0e22463c779118e3dc498791ff01fe2244a22962f298a261463596070d3e4edc24e87592f47557446048c78c0a231c2fb869f1122581a7b4cb711ed22e22b17d4f12c5d3da620c88e0918f01e48e288c691735aec45c88c7915e4c3a45cc7952d7621fc3d587a123fe5e8c4638f691ee222e485b4f698c0a5aec3d5887f0f2a47fc09381292f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc432b8a611a16294a899c01d003e006c0258acb0ee53be600e801f0036012c565877302a13376267879919ba49fc88f4cdd803a007c00d804b22660544595879914b20cc466e86550cc2295446587fd112a22ec7b584930e7d337600e801f00362964025913302a22cac2d493eb259e285c3cc8cdd14aa1ff4a2d831d1df2472266ec01d003e006c52c804b2266054459585a927d64b3c50b879907d254743888c81149a088c8c1806d08ce3372a8ed3eb259e0c7449f8a6d1bdd52564688ee899bf181466f53eb87564faa923c621248d516e38893e7912229329b8c419071e0c7485752478f4a491a9b7c01f003a006c43a8c23073a45ac52b51a38c2a468a9b1c38b14ad03de07b935702a2226c9889614a6af5ed45fd534b87623d2ca4a508b9132304a07bd08b181a13543ca83b5110a03dc46b508b972a2fec20c8e6d093e422c5f753018bb6154474540f781ee4c04995c6172d1103de5ca878d07620e346858bfb01ee226cbd940f7972a2df418e80f6a603361cb4388d117f54b1e30484bf0bf949ce1b680f5167d3d8626285f90237047c08d96a1008d36be6d79697105e3d8291ec5f503c259ea912d69b2cf607842fd515b81b21712871d301117d428e1e98fb2a1130ec41628bea9fff4dc47ff41138226434408f93e6a01f21ac1cf834880931374262825f0f1659dcb91935900923dfc9ab9654a00b34ec5cd4f59a64a027480081af8dfa1c140d781fc9d9f15fc28549b387563fba47ac51310321f1242bcd1f192e16a47d988a30b860b3c0cd853f1c2623b403489211366290442b88f501be0cec7679787135123d600780bb11e9215e64b85a90b8614fc4d3847708d21f9476780df017602e44d487b710ad3b3e64b85c30a7e4374bc288da9d07003c05c885723da159428c4e7f9d16176c24886989cfb48fc91e4e4b8c2e47026c6cb15152a2b645c1889b1c762dfa51ccb15152a2b645a58b65170638ec06d8ae325f6226c5c348c580ea1a623abd5e30db9135e1d882c58a1e5eac93b878d233a392c80284d70eae2314162900b1b7659143518b551d062e72162ce7d112e1e342878e4b200a49dc3ab97ab233a135c46296450c1e015473f8ecf180a581cb758c13058a27945d54449853a0f12162cb6303e62eaca748bbf16122b145a286ab0d5a207c9748c3912d228e46c685cb0b12277c4f18c6311f20b142248ed387b25c52162c31305920b1439a4a399aa22d8c0f98bab29d22c245628b450c6a034c06c816b147247241929767172928e64e4886b0b56430c14f83cd1322284c371858918a6145c1eb8a389d9f49dc72590050f1a143c3ab8e7d112e53645398d4d2f56467426b88c52c8a183c02a8e7f1d9e2d345cb8ba103e642940678ed31d9a56344604ed3917a4b1c4538a7911f211242238311072a37845bf4ecf9c961d5c3c692772f56143c8ce900509ae231435586ad1cfa591430780551cfe18d4698841307b629cc5368a771a9a331c50992b71d062b445ac8b4f08ee170c2e589e510d616b41e3908907893a0e93b8e4b200a1e342878d3114f223e453b8a1314e6353450e83db08261d5cbd5919d09ae2314b22860f00aa39fc0f98edd0dc611242c283111bc22e2c5c0829708ee088c2e189e510ce205499587349cff2f445cc97b116a234c420983db03e629e447c844904be489273ec78d24ee5eac287919d1c96401426b8757118a428c3ab8e4b2f56135ca26878d24ee143c8ce9005118a0cc473f81312d4e50f435686ab0d4e4d2c5928ae92b762e6c73e847714e629b420983db10d616b46a68cc713ca0f1c1e285cb031e0bcc8074e7f9c965eac26b878d24ee143c8ce90050eae231435397ab233a401472584d7289a1e3493b850f0eae23145cd8b5311020e54b598b84918b2fec5e295b5173e29cc53683db1a9a260c66388c50c6a39fc5ea86e5187e5a9cbb38d089cff35342098bc5165a2bc430797af10ce21ac4f28cb9078a0bcc76748c5978a402c5f1860f0b525eba3abc4d7200a392c8ce850f2f5649dc44d900b0c1e22643ab8bfb118a2f123abc7571b76228c5398a1d1a9a1a8c5e18bb117ca2fa485284770e16033c74187349b771a8c5f747578d465b0226bd2771c9640143c6850f2f56135c3ab8bc517a22f04b228b5103e61b745078d1f1a6257fc506c89917311d5e26b92771c961e348ce850f2f5628343ab8dbb15f62316bd5927717e24014287889b11322f8c5fa85a91e923694bd747578f1a49dcbd5850f233a392c80284d7141a1d5c64b8d4d141e29cc36e86db114614ec46295bb2c8a456a462c78d24ee5eac287919d1c96401426b8a0d1a9a29cc45382cf192e283ca8e89d91346226c73f964511325b04af185a90c8a144c7a487b315ea2ac456788c49cff35345398bd72b8622645ed47578f1a49dcbd5850f233a392c80284d7141a1d5c5eb8c5b113650acbb58477019e2ebc1ae96a707a63b4c9a74c5b9d3a2e6a3abc78d24ee5eac287919d1c96401426b8a0d2c8a183c62d8e7f11363d6423b8b590eae2f927accb4f17621d5e0f992fb0dba033c507875706b939fe7ac8477169e39fc9b74f5996b239fc69f4c5b8b8616a4461840d18b63e0c57b4c5b881a226c7c193ee941b2fec5f096450c1e2d8cb0381f30dba28446a685c31d3a16a45d5889b17dd135e93b8e4b200a) (ReplayFast.packedGroup 6 0x232c3cc88870ffa1cfc3a0889511763dac249845f04da4fd2bf1c0ef074a0d72bf0ca410fd103a60748094a86b13b4a1a5797af2e0d6a81dc7eb20755f7e3ca8964932326944c85201a4021752beec57d03c2006ab9dd73b12955f6e12f87912d615f663c897d787465d9a9fec3a927f95f5630b8c98afa7243c891c9691da120ae3be912288c3186c9af40e3827e050405b80e285f7216c42e859508c20bec3e94829905220ac00d57d1919a40aabe7c1d503a60e2a8e7d1cf11455f369528bdca49f19845f54adf95be38445c3446f91be11bc6295007864a493c80350d987d24362be5c0f1036a1762be4c4c72d364edabe1c89b201513e616296a70f564f6c9f0825f2672077c11d843525560c3427c8770a2ab1ac45f540939422283c6a68d1f2c92024c7d94dc39136455444d8b79112a0ec446b961725163e2c5f58b5f2f8607cc6e157c7ac2e0152be2ca1d1a9a2504646833d0b9136261d58d88af872eec7a98c00af8316a4757578daf1a2d62bdfc61727a2176487480eb81d60252b1ec31d2c795ef64688899288d5ed64d09304a60f16a497d85c3081603640699306af67208c21288c0ac3f196c8e78fa2a923225c9ae87d2a0c31c4c83053a5a7aa026cb0f42d1891e4e92117c22f05a25242bd8c4b92f5b1204281426384c63fb43b75787898a5e162fb86c52e8530a624a8c2901295db603c82a726360f42ba1c5fb247a17da9e8d36527a15c7600d97158d8e17e40e986fead2f17649c49382ad0f1d0439f8241092201eab2dc0f50d1a1762b2ad69b2cf557fe3c59380ab871a8c5e255bb97e21a8c5f255a7a5322ac2742d2fb0cc23a12a8ed00b1185520e12c822090670a0cbb64831906220cc00d545b97be3f5c5f654058ede59dc41c4e3f8e16303a319c5ff0bf212fc319409783c638fa04ac095012d4fae6c992a515be17aa04cd71d10e1025e04c809700354f9e3588aea8fdf209c03c87ef10be150c44c87d3165e481a899c613111d412e3128c9aa04b20bc416801a9d1b42e42ff4a938d622fba4a4cb6516ce3cd4899893e838723747468a93071e3e1ca818e8d128221b44d4898f12b626244f388c9212632fc53d92f529063f141ea83c713d237ac0e1822716aa2c344a48b5d20964ba432f8e1292933a344ad83d51bd61b4c3d7894895271c2c8128a931122429a46ecf872a063a3456c8b15152a2e2c5c18b4b16fe45a41cd80db07aa2e541a4889112e646d446e53d9a0162bda9b7cba3171a36fc5ad4ed797d62f745bc8b5f17ee305c35081f30cb63b5a9b1cb9b064a2e129a8c3a520a54cde2ea85d909164bb607a807aa59f18548755247968e006a7b0cdd51ec217da793ca5d134e3c9a8d9c7d51e0145ae3ea8d0ea267311c57585e32259442640a8d729a0334048964a158c46014c50a4ef9899636f476dc02328093a968d992389d2f569c0fe4d8d8ffa343a66fc245268133762d491c8992b03cc63ac619235d31862d48f148eab1e74b6a4201864a311c1bc8755049216d449f41d780a641940908e9703ae0802595d7230092097c26e8c7503be0e1a565c3ab0f425d9a53dc03f00823aec56c4a61917e0be44614a578b5e586a52ac5a9266d294e1d88a7a94732d2c1f483310c16185c5c28b831b1a28e45c38d4d14e63eca526c3ab171d25264c994b702ca0f144f48227212a23e48ef896712be25244b481f508870c4c2214a4b8c165aba51ec5530ba9285e23b8b4e93f70e9c1ae49f397b22e346e28bf2932f1f7c1f788a4863719cc013c7dd1145007eb7685c2803b0b7418d401b803e007400d8edb15962954013404b93f615047098677059a436201dc5af0d6240442f384590a31009e00e801f0036009c00f801d003600ec4cb89f3008a44245258d5914a63a94504804b22d610da504c39d1c45012e022910914a63a94460804b142e208c5258a5b1972230c53388f9188e29744c68d1f147a007c00e801b13e6265c01d8a61259e0e5c5268a09064a0f6c9cf842b088e0f1c8df8b2b0319293652b889914992cae6c98c4718c204244358329064e38a42f54a6194a63a945258d59003e007400d89f3132e00ec76d8acb07120e341d18e23223d295e52b849f27b2012c50b4a57803e007400d8edb15962956206841926c5294e00f801d0036009c00f801d0036294c20992ec94a7012c50b849f27cd012e00e801f0036012c56587911a0a1dc2525c04526de4422168c2d1052128f651e801f003a006c76d8acb1b82230c6678a56947b1a7c353965b14c100dea1780db006d28562ce87a90a15011600e801b003e011401347f18d3e2baa022ca15008a28f453040458fe2292c00e801f0036012c02292471db62b2c64a860f02a21b342fe4a3d803a007c00d804b008a1fc4525924714a64fac6e292ce942b007400f801b009601143f88a4b248e294c9f592cf19be371453047f18036007400f87f119be298450a8a3d27d64b3c00f801d0036337452a8893165616bc358951125d933763d387f127d64b3c00f801d003627cc4cb803b1b8a294c4688617111e0ec488f8a59863a5d6250ac7f113fb187c3d393508fe31e9c00e801f00364fac967804b15961fc44688a531cda27f40a8889b0ee22a1c50447f18fe23d7488f47f19df22cac00f801d0036337450a8a5908ee44cc50b870927d64b3c2d4831d2392)) (q (ReplayFast.packedGroup 6 0x58654f81510f2a006cb4d81510f2a069c1da889b153e006c4e6857b09ae224c6ea96772cf238fc12281609c7f540cb8c8e3f2ebd27361da89cc953f069c1da8151139a05440d38a9f050e0ed43ca889b112615ec26b8ec7013a1dbc3b68245093a13242318f1d02c3058432986551e6a540ca2e975f15ee1c2ca2695bf2a3229ccac2951b1306486cbf54f1daa065c64b9b89e72cfa38fe57b8d3b2efe5132143c1a702a2226c40a82871d992a7e309811f153d273631284d48af7226c44988d7226615ea376c9cd1ad90a1e1da82868af7305c600948b1c7e5b145e68bdd1e3a2fda0d3c57b02a21bb486f81a722ae4f243659024834f226c0a881a70dda5e04a81857b0f2a224c02a920f06223fe41c68d0b2c2a56fc53c88f9257e5352907c05521be226c0d381510dda5e042bd879511260a54148838d0446342cb0a96b72b7d437e44d8151034e1bb4bc095031e6a15ec3ca889321bd3fe644d8151034e1bb4bc095031e6a15ec3ca88931ff20a4c86fc2451a165854adf8a7314f2260c47c88c7241e53527fcc89b02a25e04a81826b1a0a4d6a770d2191ff23782376c1a702a21e5444d88931dc2015437683ab04be48646f097b91ff30b6412146ed9e6a1bb45508b2115ca2f445e08b512be22daa376c6ed16ce2d2486a8b6d21be2d92376d5031e6a1bb47fc8aa116422b945e08b512be35d645c14ff99e6a57c4b4880db2d023fe40ff569195a22c345468b5d169e2d645a98e23215e1c2c3eb84770b4e5a42b40c3e901b637ac79b81ff12ee2f6c8e98b9a9dc3224c0d3857b02a2226c770961d8c42326a376c6ed16c541163b7827310c53b86b0e96152b7e29cca2e870b0fae3b84822968117aa21f45b656819a9a169c4a093a71eaa1a9c8734ee196a22d345ab8b4916a60c7c78e46edadd62eac2c18be1099a2e522bdc8932916069c44d8c1716f22f345af80db2de62e9a290cc4307d257c477041a7ad02224c0a884d70f2a39ec46b83b102a24c443ca8e7b09ae226c44986ed0c421bdc02a9429012a14840d386528a4314842bd56818762054498887951cf6135c44d889300465f1c37686210dee182c0d386532cf21324b4057c791260544bdbc4d70f2a5d0646b8e7aad8b5d045c856ad87561352af2cba717ba2d7c5c894750999309e1d88c268af715ecb628a1a907313143b6457b8af620e4af2809b2d59598e0d882df06ae100a749c3b52b9d287e3708e93143d590e0e18bf72fa22e42a10c7a1284158b67659605934237baaf4c0db1341570e2658571013a06baaddc7a7110952f65b18b9516fa2fec5e895e917554fc61f480db2cc54e969f887009e3704940e18bcd03861e845258bf7024a070c78d815117d61e844b281c316be070c93b93a516f152b606795e0a6b34d6404a54778f4225948ae83b12f8d51860e18bf6a74b16a432b86a31d5d32d612c8cb49e3722543d08965149604940e18f1b207a13744e68055251e51da78dc1c3024a1e845258965097e13146408223047e51842638f1b00aa4e941c683ab179a3cd4a5694bd1d622de2a5ecb4b169252f45a654ad83862e9c40a8d7b133631144635461897e04943d084c5190208fc4b28a4b0386097c44a9476a737144c9cd41c38f4e070a796c4a71e5a37e29ecc8951731398e0a4838898b3103c8034a8b98d6518250bd5c31785232e5a885a916a9168e2fb85fb2c5a07849b485da89f72e142d78b868387232c4498895110a070c302861727b1070e2d188cb1eba232c44281c30c165fd44488895112613ec443838d1dd23cd4add8a8b16a22d545ae8b57142e16a43858aaf8cae4722545d50315162abc62c8cf10b522f8c89a8b9c99e35edc5e24c5996de16a45b54aafab7631645b78b71155e2d9a62ccf3518b233c438594ac99e3250449f899d12e6451cb214c59973e23767368b9c83875fdc4498f872fea232c442862b110e0e34448889509f63ba479a9605038623745e08b9b214e036c1ea893f18b123767c38e630d6233c446e4e6397d22e1c7318b9c838722544498b5116b22d4c5aa86b10385398e73181091302261c4d489710e1618b45f257f791963d72bfac8cb112a224c03888850c1e4f6677493d8afcb027404d883caf1b104c5ce575f97e234ec5eb40cd819a0252545cf3515162dfaba1cb7f2e9a2e6286ad0d516e556eeadd978d178d011e0918046a95b2e3c5fa8e6d17d150de21194aca3e347c45f2482fae26231a27dc4fb0f321ff43a088cb04fd13ee3fe879911962244432885d102a13ec04d882f061a0c2c449873f0e82119c11188951b1a221c442838d2ebe342c30b86250dea3e1ca1b88bb00460f4c096838b2a063cd4b02834712e625ec663893f19de51cc2e185c71192036c5aa8b4d0c7652dab02cb4916de2d9c5b68b652a231ac4a8844fb8ffa232c3cc857510ba2194448873f1b1a221441e84fb2ebe185c37a97e4939b183c3c984bf22ae1604ba145318aca0a844b389cd011a1adc29851b78f365812814d029236d5fce49f8a1913b232341a085c6afe31c544d482110ebd285e50b8b50a2c348a48b08c9cafdf2e9c5f58bdd2fdb1ac474e4e598d163962a4ec3af293926461e689910c955fae3538b6ca51f0ec411f81bb052e0b7494757e99116221c30588d6a23703bc88d528f847e4a3a243c48700f55f9e3d08e7aafcb) (q (ReplayFast.packedGroup 6 0x17dc5fb8dbd0ae223349084c2781e21a1c2ec4c258c3e17542ed80cf0caa22e46128c17024a4c845ee8ff917d530961d98b79117258ec5c843b38c3e03cc2ed93c1184a03cc1d9861f18fe497c613823b012a1214be5807a984b187c0108023184a563c994823f0aa230a245ccf210c3e40fc5ee902d21be0eb444588b911ad40fe9e0888d0bc23c8430f83ad11161de4816903f2c1e2fac358888d2f7a5fba81fc5e111ae51249908beb0b5e3cbe4488f2e9e43187c1d6888b0f423c827e6c0f328ad3c8644693c122522f7430f83ad11161de48168365177630246008fcd0e122334b219449234e30242d78d3b1e423cb27e6cc01111a4f048948bdd08ce2eec604903f291653147e6503fa78222348948bdd113240fa894c12123fd40fe5d38413254a40fa87dce9d1ff5437ea009064a13b187c445503f912e2faa802c66f11453fee44c8ba69eef196c5fb4ee1aeae486a456c89929892236456888d11ae5f7c4569449155f2254a8648ad915a35344468625119a305c1439311179a29cc5bc8c4307d23ecc5f58f771dc122b644697df17ba2abc6008787050e3ddc5f588ad234a3fe6a7892a4915b2f745f58bcd18021e1c5fb88d70cae1b9423388ad0e7d3dde44683b51fde18946b4c89311ad2abe557828717992abe5578477207d2abebef8bdd0b4e22342e18aaf182e23345fb94490cae2fac44d950c955f223444f89cd11ad2236bef8bdd1eee0eb48168903111a2f346008bbb08ee2abc60b8d6916f23fe48158bf69ff319ac9898fc79a9a42726b4caaf182e3ddc1d68903180222345dd902d179a11dcbef8bdd16022af46c2862517ee541ca2493131ad2325c6a68beb141e29cc79e889b22522e9a557cf77075a240c60083652fbe2f74b218aaf1ad2469a557cf77075a223448197df06ca590c6008bbb205a2f3423b947516f222545d3831f11222aba7bbc3b52fbe2e445ee8f770c4a37145fb4f778f2a223a557cc0f11261c2c5578bea9e3b2f345f58c1717ee196c59e8b01157a325c42b976a9dcb1e4c3764ee1912e2bba688cd11068d3b6e71183e91f8d3b1e6f793710caa43ea740c3ad0c2641946178ec715a63a02763c613185e131c83281e32b793a069fd85f51efd38fe0f1968c9b53088c90c4b35a892370254fc12512912936079927a892f1d24a2a8151092e181430d95ef2bda1df4091449791261d240a88a9f076a0ec41d580f70e9249541c6881715fa2ce455c8a4d2bc655849b88dc527f2033c5ed899b1d16347c32a8496953f1fec0ff480ba18e2fca2bdc1610c2e00cc0ff42bf83fe1e9c10181611126527c40b8ab5166a2be415f8bf30c2e392c46880cf1dd2223c5c683b126e2495215fc20328aa224ca4f87d7102e07fc3d381610af62f6430284c3111649541c683ab18862e34aae8d1f057d15ee40b82030d4e3a7444d8ba28247080caf6889328aa527c0ff87a7288a058440b88211046048c92a8a9f26a62d72091c2032bda129c4118821102e224ca2a949f03fe1e9ca228161076220dc02a8b5d0af6371400c8b8f2b4a202c3af824522c2327491481231dc9202e3538a271e7a202a54fc4a70af63f2c916880b95722ce457e86a71a76202c8cb841d121d202e50e8dab1cce17b40e4965e8af71a9c5398dab144e17b47fd875f1a7603fc5c78a4d048a464a261c6051e9507fe10181611126202c0ff87790306224cb078bf729165d4c2bd8bdd261e19544518a73144e303c6048f910986334a0ffc89302c2522c54f838d07620eac5bc8b91063a36a472580cf03fe305a6d4c893153e0eac5c883b116f20ed45af816129162524b448bdd0212384254fc89302c2080c54f8bf7129215ec5ee4a9f82c2185c445494991ae34322bdc6a7288d130e34f849d276d080e0b088930f2a05f430b820309ae5d02101c161050e05f430d80550c0a1e5426197b90af6080a417d0250ee1080e3b78815040515ee3ca83ab1dc1130e0be8161050e091412f86170c361814449857b0432130c44986050c2e5a2430d87ad0af6086430b860511263a044c089831a3e0fa44528dc108320d143eb943c84331eb45ca979d152a2b6458a8b8f16962e245b28b8b17022e1415a870b103e20740f98c4307d229cc53b8a79118625dc6d58a1311f210749c5917b20b61b7422692e9122619c470988e3044e0af419082188f5b47645a5839b16c9193e14a82932f720c64121457b8c2e18146c784ed856a22fa261cb6d1b8a2dc215acb890d4e2e120bec17d102a13541d5820391363b320bec16109aa0eac1c6889326221e544428287056a15ec261801b0dda1dbc3b6824504b209cc25c809502fa080c33d86c32401080e442889301ee235c10184ed10be1f5444d95030c9e54546e390048c9f540c5398a79130623e44174203812a05f42ea85db15ae542c101889b0c9e10c40f244c3897a1dc413c850b0b22164c46b42b582c20ad42bd84c2856b13541d59311050e1e5406386bf0cf60ad2261c1610f2a221426a83ab11264c4414387ad01ee235c1c6876f0eda09cc261809d099252a476d44c380365a6cb3c84c31eee226c3ea8da91e6a480c2ed8655019e551c0ff8a6d21aa25245b647ad9c96583c33d913b2312194c3d6969b0d865ad2143c61f034f0ed426a416182a2069c1da8a7f02a21e54143857b1b3205822bdc25d26b5) (ReplayFast.packedGroup 6 0x45e4b2c8ba6a2f32e8c0a88b99173a2e845cd8f3b172e45e45bf83ad1b2e2e9a8bcc151173a3ebe3588dc09e771ac47448661158f4d6c5d54837906e05422b9c5a1013a15cc5634f17844a4e9491548e5aaae2392787c56d05da243a756c0af281a096c85c4e838c1e353a044c5b909ae05440448b9c8ab716a432b85c308ce135c5d18089172e11dc5d091831f222e92044c6d30b52070c5d584cf173e196c54c8b1909ae2e8c04489d9192e35344d18a0f14e63cf432286db114e228c29a855b059e3c5a044c1c3175616a45cf865b0b861e9426780891d0629b453b89a31426191436d96ed08a6156c23e8faf0b153a0e5d08bab0b522e7c32d8eac8113070c5d585a9173e196c2e192fb0b72133c54c8b19202a11c44ea8f491cf249847098937138e02244d38a0f241a45e2044c5a90c8e19147418169011214624eacb990cc216a45398a6d14ee35346d589a314264bec2e1846708ee11e45cb95190c8e191405c818f1e1e2e7c8c986db02d2156c4ea4f0fa6f63cec7878b9aaa331a8c5cf937b0d622e6a638c7812f3631c457955158cea535606c8df4a8af21d452e8d1f0ce6220c29f88a2a86339e418d8e13159e4ba44604e519ca23152891c19922453156973957718a93de620e8f78a843106c4604a318d3e17d451854038d5a55220f5c6ad03d5215e64b885725f54fee1d481d78c22075a9d2c86710d641da9adc1c3174d4cbe4ae824ea653432c398872f044a11ba990c7f52d0d493e07888090e7e1244244924f00f51a0e3a09687048203d42ec86950d06227296aca73130631140028378a39b4734a4b44498c064d7a20fc32511c6237c489841f08914a2625f86092f09493eb6d80e6a433011c90ac1710199484630c85d921d2039a2b8c5a10ae21b142fb520f8e123cb26a9d0951aa5370e3698dc2916f0d9445b4ee1871e3b82614c89f185113e69da84f8a40716e4bb54d5b863a356a86dc89f2b7d3cbe2f08f2e989b00b4626499f871e267a86cc025284130761cd90d891eb1c4447a4189a80630720c2d0db2dc503b63459754812b03b404a417782ee02520b8c171012905ee0bd8094824f049c04a40e781ce0252072c0e5012906060c080948193032404a40b5816a0252011c023030900860108188a40300840c2412b804204aa096c021025947665a88b551f662d8a4d0c9a11f6523de38888f6a34f079c37f51938cae55228b0c5a90cbe11cc78250498d1a3a840d593a49863014c61847f3912e1fcc3f587d524ee1ce42908c1704021e845e69133232645845b783e918860e6c8248a72a2c34584bda519397a62d4cbda80db16d914863f987eb0a42305a8c4c39b226514863f988970e72148493b87eb0faa5e3c3d08965114629cc6a68bcd16be2fac97d916181b62de2290c7f30fd6305c93b860b13661e844b288991e6a1ce43f987eb2fd20e343ea8521005e2de4a8195451186229434f8a7314f2347c2fc8977130623e485e80ff2e8658cc53d9571242914863ea87eb24ee1e8430589b316f2259444c8f350a41455eb278bd08e731e8493b87f50fd6118439c89650c0a45b44d991ff153e1a347508ced26d21b1c9db47398fd6080493b88970fe61fac3ea87390c2e26cc8ab8c168e731fac5fb87eb0fe6225c60b87d517d63e8c5398dab08c21fac60487391775455e5ee956f0d622b7c5b7513384022d7a894cf8717de2e54a608b6325aa2f8286fc41916c940fe55e8b01167a305c1008b7916be2e4420c964b17993fe65fd81f316c511863cf84609e5f50c4a9085e91bf204245a74f1d8d1a5efa755c40f1a25380611c82209baf1ac420c8b849abf19845e64d35a49e2f32614cdc72a71309e3358e0095a72b4c8558094984b2a849978d3c82f305e404a4aaf8b4e357c43a48b98b4e34ba446c67307d2299c47c8a5d1af63564ac0890f1e26250c02581f49107169c75588748ff318246eb44d990ce228c2dd872e87671b4ca2442018262223460493c117760ecc5e6815117d616a410086130c4a2f745fb84a7154e195c35089e71b56325c50886e51e3a1b6c26c8f2e840322341d9815117d608043fc96430d462aba3fcc201111a0ecc0a88beb251223347368bf68e734a1c5ee4201911a220ca4290fb111a0ecc5e6815117d6305c33088830e722e44a428c09254a2f7459e8b01157a1a7c35a86b70bf203fc44c8ba713ca08044118912840334c44f2820114d91ce644683b302a22fac44192a517ba1fe45bc8d8511ae1ce444683b302a22fac9528bdd26a23a745d3842f2b7a1b1483248838ff22de41d9888d02a22fac206841329e234d45d38d850242235c5ee86b12f791fe644683b302a22fac5e68c170cc216a49e08c09167a2c0455e8def14e6260c6d5891517220eb43fc840d070a414c07f8bdd0d62220a3fccabd167a305c58083b3179a22340a88beb0b5230243308def14e6260c48a8b91254a230c5ee87398d3e41921d9c88d18122cf45808abd0c3e22e45c883b316f230941c78c2917d6309ca788ff903061ce460081ff0e12052c3fc8a1d1c46305a7fcc61f11722e441d98b7918522fac7fc903f11ae495a81fcc29234d3fe659e8b01157a470406793712ea53c867fc8bdc985330941d988b90c3e4f044468b9108325f345c8841916f20e3c18e8b3d16022af485e8d1f2ade3b1c34f86a3182e)))) (q (q (ReplayFast.packedGroup 6 0x284577571984be4e4c3c78f831a2e077c00d902505fe5694b6484f710bd47c646088bf23e2226ca705703ae321f5c57e8b39180e5c0c5d2571995ea2cc45fe8ba12e075ecc8df56d9adb25c0ab79c6cb0d92006a2bac85d0aea20f2b76cd0d2be15b8e5fe87d7180d5ade577889f07721e9cb7195f12d6e5b04b518160ad6f5a4cb5b839b2b1d5b8e36996391d395ade57787a707725a4cac78e192bd25a8e302888b07562612b49d65915dd5a463448e8a90af198442b568d8f661912b40c89b2d81595e1939782ac970ea4b25564f8bf617dc08f965482371314263811aac97048468b5633ac662fc2b21d64317fe1f8cb2f56438fbe1f5cb2e56398bc21a9ca1e96338fae2fd2b0ac7d70fc62ce462a8c069dfb1aec77e55f197b61f5c5eb55e997961f5c5e355bf97721f5c5da55bdacae2dcaac7cb5d0fae2d62ac4ca731ab221d44618bed0d462fe2011c02303b24802011c0cb03b2008aaa4c601098e17daa90c31924412a3e36d86dd0a762a3a8a1c551092939466dc8821228523fe5318c6b2aee299c47c8e5114b914e603385410a724ca447f551988ee1e0443393311bfe089c112907511fa384c2a0853b0b9613ac06d804ea99f1e2c1144d2190e2348470d53ab8c1a30ba9d2c393063a10aa9adc82119b14a8620c8a08a3f71adc20e88c28843208c8fd84209fe70fa47d94e378e4a4a826d4c1c9118529fe1d68a7e99d7036cb164c9b87562caa109c40d009102265d380398112084c5a68039034d084e01c8089193633aa01cc0390c4e2d343108cea8073070c5d5808904262e6401c8749163236a409886250c262e7c5cd94711fe629cc5368a771a9a36ac5098d3b1a5e1a9c20d8e369fe7070c5d580390112135caa34da983862eac1098b99007202245a680551fe65eac3058b671736380c4f1895b2a8a30746d497429fe72d34675cb9f03862eac1098b990072022426b963916cd2b1e30b8c9a84274d6c0448ceb169a2b1c5b38039175655141098b9f03e65d6c53b8a79142623e47f48ff30c0a4eac36e4ff3ad5a540a109c21301113cee34f8f4299eb088c7f94ceb850e022265bc61706aa090439e93650bbd2b8e3a09687048208e478e4ac78112135c5d348dd874e0e0c64e81df26a90aa6b079365113a08d415482209057077c096450fa1220e2a109c61719362e9a01cc039173202245d3850f04262374302882a91bb084c5bf8ba703862eac01c8b990112143c5b3865515322c6456e85d9019e4dc2415cb9b16fe2d9c0e18bab15322c6456e861f14b22d32109cba719d6022201cc5b900721b4c9ad9538807302245cf80392f562e9a059c5c7016604f201cc08900721e345d3403996ce2e7c0448a9916322b7401c8b9b0c16292cbc38bab0cc22e7435f8d752d2603fc1098b7f2a060e3cb518e228427022409381292d422e9a01cc2130c4a00e45638b4d16ce0e6c02a8b970b4e16e454c8b1915ba198433a8673173a2b8c4158a731c46310c7bc88dd159e242c70986b91a5e28fc45f89d925d234dc23b87e491bb265cac4482b96ce02244bb8da91839084e67a88848073022467a8038811320ac1098f3b02a22e745d39519011202c457b40899e7605445ce8b9903862eac33082132a3216a45a688dd173e3abc0448b6691bb084c038c8d100e1084e1098ba68ab752b42e2421384263cec0a88b9d173220ac0e18799175619842ad8b9f11a2342c8d28b3b17362d345b385639f8e380a2adcf3b02a22e745cc81c31756198446e86a30ab6325c6a68a0f14e6230c2b186dc91bb2e5c79d8b990da605445ce81c317561984415879904262e8c5b395472c5a29cc06d8dab169a32dc1d68d451735158e21e8fb28427084c5cf8f3b16fe054446e4213842618949d2882a842720ac109860b2749084e5bf8b4d072a2e5c79d8b9900aa2e8c0a88b9d0b5220ac5cd94cf094e17ac4f389ef22ba35ec49a898916ce5d342b180db087a084aa8bc0ff0bdd4e965d391798f32326279dcf3b22f22e6c0928bab130a2e9a8bccf3b22f20ec45b383b516fe2e9c5a68a9916322b740e18a59175545e679d882b0f4245e468e8b9b174e2344a8b51799f1620aa79dc82b13664ed467f8b4d0c2e2e7c3028b9b0d4e2e8c5cb8f91174a22445d58897173a07cc778c65b0d4127568ff85da8d431a847788cb6905720ac5bf8f3b17362e9c0e18bab13aa2a6458c8add22f22e7c30b88d10f4e59d44478b4d076229645b351799e762e6c3538af710573cec5cd8ba703862eac5d189d517422a6458c8add22f2185c30f861b173e2d345cb80550d4e1df42538e871b72208c8cb8dab144e17b46d080ff048a32745b387a7075620aa8cbca7300321a9c8cb8f79121d45e65d381c31dd223447a04f3b974e070c4ea8f3b292a3d1279dcba703862eac4ea89858c0a59647a587a70f5a342c4c249d5973205445ce85a922f22d344ea8b9f0cae1a8c0f98eaf0dba2d9c5088d4d0ab654324eac9d516fe45e40a88ba3173a2e645d08709274a2e5c3be8f3b1736182c5d384770b52070c4688bab1b0a1984aa38b672f8a29ca9d2cb4d0c422e9c0e188d11756361433095472bd22d9a9a2c0db268933d64688ba693ab2e8c0a88b9d17422e641b28a9916322b745d381c3175619844ea88a31cf200643f08c53241a2bdc76686b719e9464e3518af6a2f3) (ReplayFast.packedGroup 6 0x42c4b2f415f82be227c04996cb258e57a42d4866b2d8258cc85486bf2b1e0e8421052c782be22842f08a03258e5d5444f80932d96133c09a96d910e6299c47c954f288a366c5318c6b2aaa297468f8caf26b64e7ca3784132582599cb8152c7899e04d444f80932d965b64501887314c631ac0af8d9b288a4d6cb4091fdae86199c31b8a6111861074b2150a1913e024cb6588a1099e04d4b6c887314ce23e4aa794451b36298c6359555195e4d6c45f945511861f8c20e88fe8843227c04996cb099e04d4b6c887314ca35ac5318c6b02be366ca2285f70bf2127407f875928aa334c3f1818303de067409d415f899e04d444f80932d965b646cd94452e86057cbce84212d8216a4af48a0310e625d453183d3059e0fb41f48c6b2b7a333cac790a10d3e17dc24e875f0eb20bdc2b686b72c8542866cd8f910305333e1d2925e9407227c04996cb099e04d41d0839d2b1e56f483291fd219d10862678135113e024cb6596d9084225d41d0839d2b1e280cade4421913e133c09a80932d965b646cd8caf2e860b3c1f683e92b7a280cac783a110f6298c63581830fae334c24f8f91166242820c1cd9b099e04d444f80932d965b64a2283a110f6298c635935b2aaa299c47c8a5d195e5d0c59c8bff18a63154210896b083a07a4275415f90d6133c09a889f01265b2cb6c8d9b288a32bca5c839714ba298c52d897518d6311c1f695551c5a3944215961517fd048e1d7925e8127133c44f81232be2057cb6080932f3a4b1cac78395030656f41f4831d199e16a4af4860528a255ca667c89f2f3a56f418e83e92b1e04d4a228ccf128257a453994511bdd060e44f80932f3a057cb6081232be2060c3058e6d2c6555ce44f979d2cd6457c4534f0b9e16229aa28c1350caa196c745930f2c6633b48ff97a521894b1e09196932be1024e09195f1099e04d404992c728a241948fed1fd185d5146577958f2ae65142b02c0770b36154491c55738126060cade889f02be5b0432d81f31bde4c2653b8a132611024e44f815f2d82048caf884cf0c0a184c30595e92b1e58cc76585a903e633acade83a701264c22963c1232be22bbcb2c81832b7a227c0af96c1024657c426781352b1e45b4af48ef181b61984b0241839e962bba0afc1232be2057c09a81510c0a1f5457784971a16060cb074497913e3d020afc13502a2048caf884cf15de15ec063c7a7098659640634123913e048cbce815f2d8259ac09a81510faa37144619633258e583c30b81831109057e091966b2549048e6cd84a7026a511444f81232b7a0e9cb5b9633092e5b042d78aa70cb63bc44f381f318ce563c0af95e8892f5adcb198d9b092e3a1a091caef02465146a4a96328247366c091877d1dbe2ffa091cd9b094e1784267889f2ae61f5cb5b96332d0a58e409194512d815adea4a8aeeaae72bbc774813515de2344a2a9740a58f2bbc4689638a4d72ffc3ef8b3110e2298c6358a5d1222347c6cd8135288a32bcba1935b28aa2c1c6698f91093e23c417a84a1244e2d0c8cd9572a443039c0ad4fc98fbe3e4424f922719a53c262ce92209d27199c7e44d9b826a5b8a667c31d1a5604ba4e9c89b011104d644f8cad2f3a366c44f81352d9632b4bce8aef13a62344b198ccf1cda5b02667c89f026a080cb6549d3913e2bbc09a96cb0f1a1f5442d8585199e022493589d3113e04d474996ca93a7227c57781352d96274cac79633113e5a04577889f026a5b2c3c68cad2f3a26d45088d4d1b56411c78496ed2bd149ae44f81352d96333c0448aef158e5eacaf4889b2b7a5b04330926b2b1e036cb02526b913e04d4b65904b15dd333e577889f026a5b2c656979d0846333cb19926b2096563a935c89f026a5b2c57797ab2b7a0f7c56395e90f1a32b4bce8c5d1a1657c2667c89f15de04d4b6596b713a7135cade4135913e32b4bce83972cd604d477f8c2289d70c4c2254135995a59acba18cb9026a01f403f9642826b32b4b35889f2f3a0e5c611813514ce23e48584135ae86333c6578c5313a649ac4a28e13140a24dc44f8cad2f3a370434f966b19722304b198397184629745318a5b14ce269c4e08c4711f25d3404380832552207c17b82ed10d60c94194832717fe369c222844b11b605a407f88a103ea04d408495f10d7a4b1c32595bf08a61e04275574d913e32b4bce8c2314b6311c6e0966b19720e5c3a48caf2e86590c0e5842b1b4e0c9c7098955049d333e667889f195a5e7436983972e99333e44f8cad2f3a308cb4086a30cb629946ac8a131e7a42b46675753a04a1db42639246ae9b227c656979d2eaa0c9421196330e9221d452e8a5b1a3e311c954974c999f5d0c7e18cce93bb16a423b89dcae9b32e446197430d5a590c02b919b2ea65d32baacba52ea71f5c5d0574d95fa3792ba1c7e10fba2ffab9bc6c50d8e006a8f8c79104be1dc2656ccad2e6d333e5309642995b2bbc81291f12be204a465696330d8e17fc577902523e257c40948815199d32b6577902523e257c40948cad27b656f2656c89f2e865b2c577902523e257c409488151c12196cb608cad199f1dac66788c0ae872bbc81291f12be204a4740866d2b1e56f46aa96332d6e0224217838b0ed617ec43e86052bd15d067439632a3e3227c2f0881523e21f5c4608fd72d82226ca7154518b5e196ca2885e6ae6f)) (q (ReplayFast.packedGroup 6 0x1b1c374940100363a849b483a704b64f4c17f828d047608c403d8485024d0076305801d1875098e131971c803b182c100805510fe2564a0085db0baa4d9400e8183216e56bc12d825729490076b07868926ba182cb2d8c8700464d9443f805526d6027404d84330552132cb5c823b004a09a414695331076007453487d285534d9446684c50ed20254bb682a892b308048e2845f0d12152c4ac86c50f2a132a4acc60b2cb6321c4ac92828df71bec7564a2f863a10648af8c42922f0c34a5f48c787622222455d4a90e851fee6ef85a08f070c7c52b464f8cc24c1a1eecb5501b62f0a175c7951b310a268e68eec843319b41d5825f0c9d05f610c838d02fa024c5a58ad9152a2c545c78b8b00721e9c1d88b6505125f545c4428987d21c2c0f98cd7188629cc53a8a79143a25dc91f8a3711f21cbc9c582251fd23b44226896912d60bac4af88db2652114c1ee975084331e9c10c83ad1712222c302828917090eb64688617111d086604987a7113e2b1c8ce82c51506080c3028055201608643274289971a3b7c5c7417d82fa1de46a4817d0ef22e2c049889f170201543be92d1171a222c46882c50c0a193c15a8219848a086445f417d9716024c5a58039071a0ec45b2817d17021df45c68ac704062e245c381f30cb63e8c4558a7314ee137c4978a13027e1b7407f869f190e0ad20bec09307622d9401c861b02fa3d446c38b85060a1a7c35882b529e62b7a0bec03907622d946218a7911f2133c1f48b4b171e23445c488c71fd205f47c8889b18a105f620d841d15b22c545c78b8b10de2e343c1817d145e2e1c974890f0a2631ea09ac3b51b2d024e1da8093171e41cc5c6910d11a22e2440b8e872cb22e12049c61f075a1fea01cc89f02be5b2c01c958f01264f04adf4039812656fc44f815f2d960a24af493b5113e057cb658aef012656fc14495e9122e2344b198d67026a1a8cb60861b0f4a222c1c6979d113600e419288b71db904d604995bf113e057cb658135276a0c126b3c89f02be5b2c57782892bd2245c4689633012656fcaf88dc5276a5e7248bc89f02be5b2c57780932b7e186c6b34289812656fc577889f02be5b2c3d281350faa39043078f5911a2167448b888f10ca216c1448ecf10793d6604995bf113e057cb658e410c1e04d42dc81512d822bbc3d2963319d61a8cade8db50609390644f815f2d9604d42dc81512d8216a4330944515de57c43588e4111a258cc67581f31b8a56f436e979d141e0e9c6334e41abe2227c0af96cb026a16e40a896c10262024cadf8aef0f4a1f546cd963319d63714ade8b3b2f39366e3d2859d0c4221944478a4d85123d62501c44d062221821a2c3af1499057e04995bf15de1ea40af9633068a0e84501958e82bf366c0af8e4314ba347cba18c37195e5564b214caf883a3f021a2cd9b02be390c5318c6b14ba244409a9445195e5d0c1a2877b17fe2cc4a2a87df093e3e444f2841d1c82384cb21922712be1594a7c8d609c83366c1a2877b17fe057c52e8d1f093e538444f83ed114e199cb4043459b36057c7218a6711f2298c6358135288a5d0caaa8e511c8210741a296432b1e018c02b83ed03de5f4a720cd9b02be390c53388f9195e5d0cab88eff2162314cb21896b09d74b4c2754345868a3904ade815f14c631ac09a94451b36394472180932b7e5d0c577966b083a2404b21963320470fb433889749c83057c5318c6b026a51146cd8e512aaa390c53388f914ba347c6ac8caf2e860fa46f7954f14121074b21890f00c6448a1a2c15f1ab2366c44f83a9075e5e74b3595bd1c5a0d12501c0932b7e2bbc44f838d072e0e74bce89012b79057e0af95e91d2a563c04995bf15de227c438887518461de41c6839d2f3a56f448096330876075caf8490180a65da42ce86231fce143422f80e50232056a0afc0932b7e2bbc438877910ea0e341d0839d2b1e56f430e815e8c0f12dcbd642538d8a50220c1c6c71c81057e83d805301e64e3cb70927b26ca5402049c253113e057c267813501265b2cb6c8d9b288a32bc4388a5d14c6299c6ac8c9718d623e4aaa860700fa107496988c11412127c46194552b7a1adc35696c12c66060cac790a928ca5774af4844708ee22842e14183826a227c04996cb0c0e107446094550fc6366c24f83a11dfe060a303cd9b113e024cb658e43099e04d4b6c944514c631ac9ad955514ba347c12985e12e86590c02b83ed1cf2229caf486670ce258cc8df8601060a280c85044218ebe0bdc3ac415f826a51146cd889f01265b2c26796d904a621c45318c6b2aaa297468f8caf2e864d6c2108e4302be229c16783ed2c8601f420e8fc91186060c34f955b2b1e5034b19415f913e024cb6584cf026a5b64129815f10e2297468f88a112021b4c93586712ca21f5c3f186070306563a480c89f01265b2c6cd84cf026a5b64a22825310e2298c635935b23fa5b044508e430842555453388f90bc258cc854958f07424284aa791bf11ff1074b334253899e04d444f80932d965b646cd9445195e57c443884a714ba298c6ac8d1f138231ac811955504a61d7c17b945526b63de43f1919718aa244ca3683ed1202229c02783a111fd057e0af8421913e024cb6584cf026a5b64bce94b914ce23e452d8c4714c631ac1cb886b1b365114ba1966b26b638b421592a91dfe) (q (ReplayFast.packedGroup 6 0x3244a4b8953041208aa058cd1f1bde310c3ea896301620e6c1c7838d131a104c6a181930a82525c18f91310c3e0f7c44f87a70d9e59d4268909d170513466a293c1213a2f1cbc78c6509a11b3e5a5929715a22d445ac8a8d136628fc70990f90fca0a7c8e987b91cca2502058c39b071e0e346bd8d1f07be227c18f85b91e8e02c45a586cf16ae2344b1a40b1acea5e3c5f88fa502a202c45958c6589ba5c8c57f845f2081258e18f8d7b07be258c4e6cbcd1bd644ca4b1cd1f188637bc2a0898d0826350c0c9831f2262187c1ef8d7b292e258c0168907123e242c4a98e130172033c32a85b91d1603841cd8c910412467458096e517b9258e8c483488c3f2cf44e68b2112c62d040538d7b1a3e0f7c44f831f082637bc32a87a718ca033c1a4899f071a0e6c58a83ad161a187c7a04c659d162c9469d92a5165a392c59449639af60f7c18f91c3019e016c02b807f0102016403e8c652cba0d341128ac9150a263468f8c93114e39540af87231352225c594863f0b6a258c15151c78c7e26a28e1c39d07be347c8e38b2919b62cb46bd805b00ae01fc040805900fa3194b2e89cd16420c7c64891cd135216bc8e18b24a39b1c8c64951c798ca347c649889702bd470e8e88ea098cb347c6328c9299ab3354ae24c658faa319459e507d94c627048fa4c65873a27345908d7b192231941118491091253443a049cd9a3e3bb42dc866b0cc22cb4594907d168205448e180db139a2c328e1c5b902a2029cbc0899f162941f63308b290cd62cb46bd83df063e379c586907d0b4e16f4592834921520e4c58a507d863e0f7c3308d1f19261f544378b291af6325c4d491c301aa0d3411187231662533c83e8746a3870c7c4d48d1f192601fc03e8057131a470c49d896302d62ccca7d51c3863e26a402c8d7b12a2387c8cec72323b9115e22a8456a32b199c4ba4203912e080a891c3db12e9023e233808e9447288c0dd510d9e8632f40f0812aa16f222496d50a191764be407a8808a0f71c3c839c32b127d3fbe9d495430709065e0cb819b02813f263ee8fc89f830b7c0d8807a9f6f189c4be4f5984c622fa6e1c8bf1b8623027a8c245246d382e3f08e0b2aa13b5e0f783ed1e153b3e44c94f49baf2d7c5c88dbf17b9370e6eb93ee9b2f22640444cb786aa03a43fa87408b2f165c246850c946728cc5e0497d8dca119c36d897d22b12cee90f921495c71e644069686956f225c8054237846e01ea0a2c14523fd295e06789fa84d318149db85fb03c209a2529c59b0d1248e2525c09f01361b424d6c3b11fdd041e0838103187911f64d6847c92db25b48ac49ef8b52293a131ca4b17ba098c60b889317d61ac42d7913314a62e4408485e913de26246cb8a5717ee2334443838d225a5a9252bca4b17ba294c6e28b909497098c60b889317d6365c5258bf70d4622544d0ce9d0111098e1318bcd2266295c5bc80db167a2af45808e3b07d22e9c44d89a117d5295e93b913314a62e4452b8bdd0212098c5e68c01113e522c55b889b17d618b47db9304956f303c38582012bc9295e6078c010e16294c1988263179a53147418bbb08ee0afc1d884d517d6182c54385a917ee47246e196c494a7531440a82ea8ff72e9c44d8bea84c7227ca628d97102a295c5bc8b3b1116221446b8a5317ba20e4741965b003a40f457193d1098e32dcb4b96650ff6174c131809494a7295c5bc8d97167636d4a788b912266042452992a517d5294e44d889f298a365c59d888511ae583c52b8b791b6a53c45c8888b071a303c04483db225a4b544c18e55133a30042238e9d2da2294c24881e70d3e2ada59dca5716f2227c6cb86050c2e2f745fb88d71b8a2cec5c84a57913e08046cb83311d9e181430b8ed711ae226c52b88869d9f44cc1cd83e9181e207c59e8abd160253143a48d9711160eac5c894f114b24dc47118ee117ba035c4bb8417049e28bc664974a9d5b04cc9fc4e45883a07a49fc4e41893a3ef26efcd71192e39143994d978f2a53126c3c107245d360e30590c50bf61b1caf94aff8f0e1cfa543c6050c16183c765889b01120eec32a87952f0218bc6c18897040643646ea9055150e225c1018b470f2a375400d96f3268220e457f948f04d6194c42f87ff1435360e44f95069acf11c43994d49813e0954a464d4787de465491d4ced8f2e3782577c6c500350266267809894d347ec48792e923e5295e044831f06622cf455e8b0122660e342098e3b1c4642bc1d58bcd13062e44b17953f02662f7445b8e2492b30384006952491133dc41ff8f7104820d847b882410d2a20242e987448ed35e3c45342a984b208ba056c23d05210076100860b003a0aa405686e90d121a3464393b723d6470c2ed40ad803a0804305930f1d421da422f849500ee02b4a858c8723fe1a7cb56956e8ed3080400e8ea1261e0aa430590c50bf620ec36286c700ee01d400d9369092a009412193b3019e015443f8dc904b60a345bc8b5f01120c4418f83d508260e6c1a48d8308890aa6100860b0ed243142fd86c711120aa49b496909113182c6a3483b80de02b4a7247698c162224686883b07561da241dc60b238d1da668682010ed21e5467647698c16343400e82010f2a45b200ec60b003a231a154c60b218a17ec3638269a6d257cc24a85da803b182cb2d820100aa007486285fb0d8a) (ReplayFast.packedGroup 6 0x1f402d805700b224c459089590122597475f8b1d0c1227140948ec50d8a4b3275fc1d7014a02ac23b87812da621da048c95912622c341d181d7014a020403f807d00b6029c02b8059047e2cacaf080912672101c6c880cf04b642e40a085f91ad618245328d79163925661d1812d12b204b458681d7014a029c4e280ff1b03360409f49c5961a0e8c0eb80a5010201fc03e805b014e015c02c93db1b2254d43bd8a5d14c629946b88c6b1ad6050406789c506c6088c679824504d609c459e859d2ef127160eb953514ce23e41e9954e92632c341d181d7014a020403f807d00b6029c02b8059126204b430a90032cba27149ed8d912a6a1dec3848a5d14ca35c46b58141019e0d7c1118ebf0e65271602c805b00fa01fc0408057200659740eb80a5014e03fc4e2813f1b2235ac5329534a0070e8cbb849c58746097c9f087971d3104b658681d7014a020403f807d00b6029c02b8059163a27149f093db03be03fc9aa812d027e542c6b595e114ca59747d8c78110ed271658e81d7014a020403f807d00b6029c02b80591b221dfcae289c5138224d453181412a6a033caf08b309263075c052808100fe01f402d80a700ae02ac02c860103063b1436282530bee17e4aa48b1d093a03fc6c8877f09d224c409f4ec583ae0294053801b27a6096c2068cf301fe55c4965813e92b35dc459841d7873a2c441cb8b151d8a2cb4040807f00fa016c0538057015601640eb8b250d4e1b845088d591bba3644438877912b1377669993e092b33b1459680a70156075c59286a70dc228446ac839d16220e3473993811661075e1ce8b11072e2c541d08b0d1d8a0e34040807f00fa016c02b8059015e097c6c889590efe075c58e495980fa01fc02c808100ae016c1cb8b1507422c341ce8b11015e097c6c8824526a210347628b2d1bba31ac5838b391a0e256278ec3d319553b16762839716293c0e78188c09d8b3b141d08b0c9d8b0e3466a839d1621335637d8e651e3a3b1459893810ef21e2c66a88709e3b3c743d48b3c9e3b240459e4ec596422c743c0887108ee41f2732c0f318fe08ec9e34e4b912a2c626d1c6a3288d360e1f4954e9abb12042ea4cbf898a360a51fca3f1689324e44d8b2896672d0451fc1c3167925f644c8b188a8b1fac8a78827112e1f4c2a2935d20fd256644b8b2892a31ddc9f48386926f2bb47eb8ae891db527c6d1455f8abe1b72473c8e70cce199448548e7914e228c1f687e112151c8e03d93651ab918fe39f8741092208cc11e8f1d00f5187e44b857a89a3402c4be43cb9132540a151c80d100254b20c9c68d1905031623385de817b347c64983df114e150405e82cd005e187c4c6831f0826525c6a182090326242c51f82a3135218fc06242a3859a1c8c3dc87e4833b186430694a2818b02f468f8c93059a0f7c45385410c3e00bc4858967120e2544476893d131a0c7c1158e55054603140b58087038a32fa05ecd7b063e0f7c1a6802d13d2187c4c68d1f1926229c2a0819d09a21c7405e88e711da49f449e8921126e0e7c4d487b9078a0f2c0e280b912b205aa49bc61f1a3e0f7c4538c930a8235ec18f834d005a134438e819d11ce49f405e80b1131a2ccc5c989a9084624da599c0b1160a187c68f83df114e324c2a08d7b063e0d3401684d10e3a0674473927d1c261f5472589e9071a263420994971a86127c14f80b918162c5c3ce88db2e322cac22793a0926f1ee4a4b48e79a3e0c7c4c68413226102f66bd831f07be0d3468f88a7033a324c4f480b10c3e26342de80bd11ce1f7c16191310796071431f816b1276247c070839f24163042473c0bd0b7a06742a0802d11da24841cd80e089a335ec18f83df069a347c453819d0caa324c2a08e4b019e00b44f480b10c3e263401c84d10b7a02f447380e1073e0e445828c03179e2e4c9168a51181624dc1e3903310422ccc31a90031d42516a599cc37140124de31f920a91cf347c1ef88a71926150430f898d063e246c490893711da0b0c89883cb084e18fc0b544d19af60c7c1ef834d1a3e229c0ce8c930a8200b44f480b10c3e26a4268839f01a22c1460192912b29134618f89a91a3e324c01c87af1af60f7c1a688a7033a1504725802d13d202c430f898d066213446018af524fa534c161913114a20f2c5fe80b90e2a1c4c47388eb127a24844b38b3312b33ecc07044d19a3e0f7c453819d19261504016861f131a0c7c916922b11da242c49e892112ce2564151866109a1392e6bd80b11c3e3052268cd1f1c360f7c4538c93131a0c7c2de80d5135205ac0e284d0966710942138b332e591346a4b8d4309a22cca65fd1df292d32465e3866117c931963068ec4987b2c145608c3c9507123c2ee49638f4e5f523f7d69b1c7d150e30b917889a3021c0b544c9ac6a2e1a058c98d1a3e0c7c62184131bde1f54a4b8d430532258c058871d0072134426485431792054438491c71785150e68f8c4301621c7401c88970a851b3e44585d9071a3ec22a1c96307721e9c36797d50a851b3e3d396a28a87402c74e44c9913e0ee43c68827240e41fc3e9889708c65244b3c87ef0a86216c4688a5104e65e3c4c28a83099113466bd8d1f07be0c7c2dc8f471bd63ecc44b8d1f07be227c5f1967523b102c668f8c43063e263420991311bde150430f8d43032635ec0588cbf1216))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c0456a8ae5076a16bc01f80430cc24b9497d833f114d001e021804106022bb42d7803f0d6217bc4f58c6b1ac2279c4d38d1f010a002c004800714fa13945788b0103862c2432d86450c8e1a847d188a70fc61f840c891188d430c0457685af007e010c35885ef13d631ac2728af11602070c58480411ac2279c4d38d1f14fa1b7a272c04300820c0457685af007e1ac42f789eb18d61a8427287628d43010c020830115da16bc01f86b10bde27ac6358d6115fa05040a585e10e92205458088d105f62bd43be8ae10c421674b3a888f149a218a17dc8d10fe6460c81d889905f5139618081410bc21d2c49b414186022bb42d7814b0e92010401e803f14fa010c0a08b050d422c2435885ef13ce27ac68f89a7138231ac6d0875f0ec22bd4388881515fa1fcc39f846716021b7c57888d110b616142ce84e515c11b7e02b865b1f46229c3228647059e14d40c8927c8d43050458284ed83862c021dac89116110dae4488c6b1ac22bf20a0c30115da16bc0a0430186020ed458285e10082010c3508ae109da2b941b592f68d43010401f80430efe21c45318a5b18d6364c3af886719c513b61da8b050082010c8d0977515e90ef61ce8ad4876b052c3a4830116025f540a843018082010c180836b93d631ac6b0889715f90c0657881d78d4e00fc02185ec82971d24020803f00861de40eb8b0506d62bd43848da1144a28ac6b8897106022b941da8aed0296583c57886a70bd90ed602180410ef20dac57a8da1145625c401f85af0d6217ba1b5c1d7160a1e6458043018bc24bda0ebc74910de08a457685af0ef20506acf91ac825b0c9cb04410b8c8e0ef446140e380ae364c84c810b1172230c530836b237902aebf58b70814f2fac0e18bec81232a4c5f04081988a13b203fc74308be320203ed08916dd016e339901280b32de4b5e8bba8057015c015918100a1015e0488b4101c6029c594815100ae185c0eb405781c60504592807d00fe0164040805700b6364459686a71f2234ec59c841312f9029e180812d168a0504592807d00fe0164040805700b6038c6c880911682029c05586350b5e0ed459686a7143e196c36f8b151422283c3508d4d1a3e2c749da8b21114e411c90183d314ae2c421dac301026204b45a2807d00fe0164040805700b6038c6c88141164a02445a086b1076a185c3108b21163a015433084a71d12367459e8b3101b62344b1a915d16210ed60488b4103af075c64c8b3c83af02440eb8b40860302445a08b0d076a0c0459643b582822c940488b4101c62c341da815116521ac4590812d168a198403e807f00b2020402b805b1b22029c0558f2b0d42284458e8d4d1b561eac31380532626397c8ac43b581222d041da8b13167905060488b41147e02445a0814107622c441d58b15063a0ed4586838d07d2360c4ce899b12ee347c1a48deb019e2c849758e8a828302445a0814103ae34720a0c8e9165a038c0488b4116420544594865712422c740a092b7166228445078f1b1a9a347c5a292fb1f6637bc06783d315462c42490c0912c2e2d02474c8e901222d044688b3c91d302445a0807d00fe0164040805700b6038c7ca8f8b1a362c74b2e8b2102a22ca40a08b2d0c16223c0ebc7a71679050623b807d00fe0164040805700b6038c6c8877d0156195c9788f5281c702445a080e31622135c59e40e381222d043ca81d7162a0eacb56825f2b9e0504312862111a2015447480e327a905060488b4103ae2c540a08b25165a34ec206967e83af0504592812d168a02445a080a708320e3c9fc899b01622c649528c92828302445a08141165a075c5908ac71679075e0488b4102822cb430596ad162a1e5461d8b11025a2d1405381d70cc22ca46ba889b01fe540c257c38f1ab50c06b3a8b3c83af02445a0879502822cb43058c3b16225ab458a812d168a5f7c9f88b0c828304b45a2809116821e5405381412d5a30ec58a8b11063a10641c78d8307d2267478589770caa19ac3678b2082831b4c5a280911682184c3028b0d16425edc43e8b10825b024459940e386020baa054c6032ec102460eb8abf01222c540eb80a9014e106422540a5817a33e2048c0911622075c43a8a6711f2553c6c183d51c962d12048c3a30122335459681d7126202a405380ab14ca299c50988f90dc2112c20693510d4e2c92048c3a301222cc4bb881d7161a029c05280911662578406781411ad629941d1808100fe01f402d805700b22c740968b2b1af23642048cb0d06620d940eb80a500fa029c02b8091163a04b43c08ebf0bc221dc5328d6b028204fc07180b726c20452048cb0d07460d940eb80a5010201fc03e805b014e015c02c84cf012224a46c895350ef6248452e8a6314ca2c946b88c6b1ad6050409f80b7095d24a6586825f27c24f6c0ef8ec527262cf2490c33103ae029403f805b014e015ca9a877b0e1229745318a651ae231ac6b5814101c6033c48d892106be25544d882230e6611ec00884ab049a3682048c091165a2c340eb80a5010201fc03e805b014e015c02c893114ba298c5328d7118d635ac5098141027e034c07f93db1b221dec2578b250d4e4082257c07d00fe0164040805700b603fc9ed8d9106620d945648a850bc204546798925125209144a790cb13763684257801108a24c32498c1d710e90246586808100fe) (ReplayFast.packedGroup 6 0x2cc578818915a25a9c56a831d071e0dd44c3897103ad062601e803f03e60e5409f40b381062b640038af900162b843c981410da61884b578b0901662b54bd58b008167015c20c8ae9133229b4020803f14fa4ccc6e08def18860e3c25789870d620664858854112e24bdc500408380162b84041800715f2002c5708af101662b541d397b7112a13e2059c0b315ca24ac0058ae1000e2be401f807314fe2b42059c00b276a2b82042c00b15c2020e0388b008017015c0a08ae90016001c57c8b01158e2bc40e18b09010a020c01f8a7d00861a9c2f689e71b56347c508905b1d0e02cc57a84d71e7a2b549168c5307d2291472a88248167347c0e18b0924ee2b54058808907d20c04453400b80162b440598af12cea2c02059cae501662bd423b814115d200fc58081c316124c4c4ec8d93219102ce93b8ad500162b44572814115d202140418e3d1602070c4688b090d522bc2005c00b01660e6c56a40b380160e34003820315f1002e0a08ae915ca02cc57a800b0b4e00f401f80db027a24ac6c991ac816705045748ae50b4e001c57c803d007e11dc05980db15aa135c580414183122b440038af90282010401e803f2e7a1e54bc08ad51a1a2b643d6837915c9080e1628b008313001c57c81410c261e5492b414189da050457881890c0a184c5688b0915ca001c57c8b0109ae21f456a41898312001c57c827f04062bb213fc14115e2001c57c86a31b825ab456c41898312001c64d8af883130e445768ad903120e340038af90f0e49dc56a8a7b130e35ac13f8885160223447368af0872349dc4498b0903120e3456a8a7b130202c44e9427f83120e3401e803f0c16184c5788ad103e604fa0c4c00b000e2be43c38d1d03122bb444d8add1a8a2b4457280db063e09fc020803d007e0e447244189800e2be4666860b15e21e1c6a28ad11a3a2b9401e803f0312278c49a927715aa036c09e839104ff326c56c4189a08e002e93b8ad4800f0624005800715d209fc1da8af50efa589c57043b5800e2ba40c4800b04fe1de46868ae5008200f401f8887110a0e343098ad12c6a5f9c56c8ad506f30c74b14427f800e2ba40c4800b0e92010402183b50e221c2457e8af50a420de43b0881516021e6481d827f10b90ed61da955506f22bd451689891456270c0c4800b000e2ba401e8043077a346c7ca8ae521a62b821dec38d075629ea1dad55506f22bd451589c3000e2ba40c4800b007a010c56a962707622b8468d90d315c90de60c4800b06f25f9c56a4379945a26240c4800b06f229ec1c68f8a86f30624005963483130624582436b807a00fc0f98d808313062456c83970082062456c803f04a238ca19fc6c5281906260c48ae10efe002c020803d008621c453189c118d613a46b08da10ec216145808afd15ea20543f5942c8313001c574833f0c220ed40c4836b15ea503434f8378876b0cfc00393fb15d10de60058f91117e2bf440a8b010b3a1e6c9264189871a001c574812100161fe40c481f90d8e057438284f70bf906260038ae90242006c1bc935103110de658780af07790dae02180411ecd0cfe568833f15aa0e7c020803d007e010c7b38e0d15ea298c53289c118d635ac6b0813d16022bf406d879d0fd62b947808ae1229e1dfcafc433f9d2a29946b583a1008200f401f80431ece04f4a568af482971ffc7ea400b82962b540058b050082010c19f8b0906d62b641cb8f6715ea3634580436b82962b541b58af5067e2c2411f88b12a4d0dae0058b050082010cbba433f80162c1402080432eea227c0a58ad500162c140038ae906d6052c56a8af506f22b6419f800b160a227c020804311a623541da887314c631ac6b086af15f90ed60a58ad5000e2ba40058b050ef21dfc5708609047e0e8c37d930b080e4ce412d90b90bf10de60058b0502962b54020803f06f21de420c8da71312299c74a96d515a10de60058b05008200fc4398a6314b631ac623937f2aa90cfe0058b05113e052c56a800715d2010401f8379067e296c62383b50d432b642f7c4191b4d13963018d28876b002c582804300823d9c57a833f14ca35ac0a58ad5007a00fc11f95e118fe033c09e8ad086f32c141b5c38d07420e5c5688ad90df623520a5c00b160a0104021839d02962bc458088cf06d62bf48d58d6086d7002c582839d16120cfc52e80bd11322b7219fc00b2209052e00586d300860104582839d11aa21d41b58a6280172c040a5800b15ea070c4688af11612001c574804100860cfc6d08a25145a347c4c48def26662a1c7a08ad8867f001c574803f0ef21df45708eb527820eac5688ad903e61064257414b80162bd40038ae90082010c56a8b0111a22bc40a5881715fa0cfc6d0877d1d062b8219fc1c31612001c5748749008200fc5128a2d1a3e262444c8add0eca34c41bc8aed150e2b64b008db48297279445f80890d46052a180c65b0297226c576414191a22c02005c7a1001649fc56a400b800e2ba478d8b090e92002c572815115da19840058ae51e362c243d0896515a200fc43e8f3f15e22b6430589b280173c6c58487a1007e181468e89b3071a2b6453d831d1e7e26041f486551af61b3a004d0f1047a3dc2003c14106022bb42d7814b008200fc02186b10bde279c4f58c971a3e31ac6b08afd000e2c143bf877b16022b8457a87eb2482)) (q (ReplayFast.packedGroup 6 0x260c48a4b058a420e42580c477191a1cbc57ec2cd143d2be620c8f37254a2dba57acaa116a228ac5b54af189da0e421d6c7a707620eb2473caa517c229145b6412da2aa2f72003c0070259038e00380e280af015c4734aed80ae30f2574c05724f92b9600380572a312b860038057254114e600380570a712b7602b943290af001c02b8856820f001c02b810695b3015c7e44ad5800e015c95e4a8f800e015c5474a69800e015c534488d80ae001c446441f800e015c20f4ad180ae001c9cd4acf80ae001c9944ac980ae001c7874aa380ae001c8cb4a9380ae001c62a4a85800e015c7704a8180ae001c76d4a7f800e015ca184a7d800e015c7634531800e015c2984a7b80ae3b4a237c057000e11ba52cc00700ae5e4a327c00700ae193a52bc00700ae3132526c00700ae438a504c057000e282201dc057000e00ea258c00700ae12c2523c00700ae49ba522c00700ae4dc251fc00700ae42ba025c057009528b602b80072ec528ae02b800714b1063600380570319287e02b93e49403001c02b8a4693d7015cb8749d3800e407a4e2c05720d926ee003805722d126c600380571cc1266600392ee9313015c0038fac922b001c02b8914930f001c02b8e3a92fb001ca12467980ae19e24b8c00700ae373a4b6c00700ae56024acc0071c09254602b8007237d24de0038057159d24d602b80072ab524c602b800728d90d9e02b800706cd24b602b80071bc924a60038057204d248602b80071c45244e0039290921f001c02b92e89217001c02b8ff687e7015c1f9490980ae001c7c74907800e015c8084905800e015c80d45b5800e16d2477c007253523ae0038057150123a602b8b4291c7001c02b8e2a91bf015c71448db80ae489a43dc007218520ae0039074904b015c83c47f3800e432a3c9c057000e354a3b1c00700ae42ca3b0c057000e42d2382c00700ae44ba36fc057000e40ca367c05714011a860038057219917be0038057203117b600388ea8027001c00945df800e237a2abc00700ae41322a3c00711c5148600388da89f3001c02b8c3889ef001c02b891289db015c003890e89d3001c02b88ee89cf001c02b8908811b001c02b808c895f015c485406980ae01a21dec057120d0ed602b8c528723015c709437b80ae001c4824379800e015c6f1437580ae31a21b5d25511810c060e18b90858b122c2ab42c180ae001c86b86b10cc23f5c4618f9114c247ec47789cf058236748ac896d13ce11c487142c180ae001c38486b10cc21d3c2558e0b0a32473c32287e3134a29dc567427f9852228a128c7d30a8e5242101c78f2511075e1c3882b070506de2d7951082e34d949769366828305042ea415997de30145e885a92c0e276a0a1d3651d410506b028494827b2e440e18b94817f2c7c5d440b39be6336a041c0e52b6e0562021c057000e26341928c4515d6108c89692a9085615b480c808d018602fc4b389a91f020f3416090e080830f141e68191222d00f63629548801703ac0b881b6800f002c582800715b20e5c128800b160a001c0208ad8800f001c57c803d2e4620540218ad12c96020a021c03d008617840038af92e462054041c9e5126e226c56e404380162c141d0800715f2097c3c5967701062ba4595804906f638fc2fc860106d62bc201ec00715f2020c0a1803d15d23b0c568820315aa4f6c9f0840d007f3414a0a403d80162c1457a80b315c21e040038af9007a2b441d481411a2d00f60218af501662b840058b050f0221c452d8d931f7a2bb404181d715e219ec01f803d14c62704273846714ca35ac1d091750279050e57a800715f2050c9ed8ad504062b441d48d168407002c5828af501662b843c0839d10e629946b58a5b1b26298c4e08a5d1a3e020c0038af9007a00fc021836b15e2139c274813d027e119c2c280cf03ce080c57485ed1f7a1a7c576867b25461c0c58488d31886294465642038106180459f85df24e22c220a1c00b160a02cc5708781000e2be4041803d007e010c0a08ad107420dac43d8af114c6296c53289c11b2635ac27384e9027a119c2c280cf0286131c09485f50be62cfc0d7801b168e234a0a1c08300862ba47de892d15d90506041800b160a00f401f804302422ba44388a6314b627046c984e709d2075c2f68fbd08ce1614578869f15da186433d86ff0286177a059c00715f2097c3cb80b3028212f41018ad107523a647f7420395d2002c5828083007a00fc02183a106d62bc443a861514b629946c98d6b1f7a04f457680cf238105060038af90f2e30aa059c00727fe2be2041c00b160a001c57c803d007e2b940a08ad107420dac43a8af114c6296c53289c11b2635ac97b813d0166033c56a820315b2097caf083a327b64f8457a812901062b8425f8c412792254436290252d15080e0058b0502822b441d0887514b6311c020c041007e17ba0c4c38d270105060a08ae500162c140038af9008200fc52d8c471b264bdcb2586a08107002c582803d0086020a0a0cb0100162c140038af90f220504570887510e20e343c08af5073a4e0456a414180162c1443a800715f21e440058b05073a0e5c56a8ad904be4f6cb7a93932a8502ce01e803f23ad02163cb84bf0c22593a041c78121a5002e0428af10016364c0a081d715d1002e495800b15c20504574800715f2010401f808315b2) (ReplayFast.packedGroup 6 0x3f9c09a849d16de0e7497241358f522402053c8992f1901f643780a717d60eb45f3879500fa04d4bc78bef1786132426b967516de2d542688a870c422f4c02a82191e6e2e1a268c3ad17ce135c5b7807d026a5e3cb3a88d10f2a2fbcb568ed3170d0eb603e81352f1e2fbc5e18aa917d61e9c46896751cf62d545b780db075a2f4c543888f0756189a1d6c07d026a5e3c5f78beb11a21e9c73d8b6f2cea1d242f083ad176218846cd888f0faa0eac56f43ad80fa2f0c2d381352f1e2fbc2648be517d659d45aa88d10f4e39ec5b780db0e1219cc55484770efa37f469b90d70fc635341cd896c80fb01f45aa896526a501f609889fb16de0ec4b5e805500fa0eb426b879527c2378417f96c2875b01f41d689fb16de0ec431281350caa13245f28be70e121df42688bd3094e23742df82230bba119c3998a191442323c6c989c31b42138412286d51dea327246ecbe7075a27ec5b781312d7a01541d8862500fa13445e98ec517de129c2648be50efa1b4c5548beb0f4e5da480580951d0e36e446e882314e101f64fd8b6f2d7a04c409a865500fa2a8c5e98ac3a61e38ac7454aa3970e37141d6407d80fa27ee1d686d313f62f4c5518be72f022c745c34aa397d627ec5e984c917ca0eb43698aa903862fbc8058a2b170e34ec1d5840d083618941c1877d094e36e4538c2451546289c6d049fb875a1b4c09a8655155204943028e8b17de033c7a08627948a2e1a1d6cbe31956185c4b28884826b2fac09a8bc3075a1e9c7748d0d110a2e1c5e9861716390eb61d68b6f026a2f0c5f581c30f4e23445f78be307d237bc53b8a79142623e49a98b5503e63fa49f783ab1a3a402c36e462590de2ec46bb8f8c875b04d45e183ad09a3130c5f543ad826a2f0cb5e8bb1076213245f28bd317d6070c3d383ad09ae2fbc84e8be320162f9c5aa81f31b8a1df42538e9d0dba3b545c3808914220f4c51389fb1ea2368209acec517de29c45f1862516aa2fac3d3813517ce135c5b78def14e629dc6a68dab14262b0c5d88627010a1342561cec517de2fac09a8be709ae2dbc6f78a731a9a18945aa84c917ca11dca1585c30c263a044338ac2826b2fac3d38ec517de29c43128b5509922f945548709026a2ec470e877d0fc61f846338b6f2c8a2f4c8058e8898cf11dc6f78a73143a3534646822506cd04d65f58625026a2d52268c4d117a52b0eafa8b8694e318945aa967517d518963128ec517dd18963128b6f14e242245f34a718c4a2dbc5388bb11a9e183c310900b0b723e1c5f183b109922f943848c67141e3aca538c62516de13245f28aa917d63d7426b88d117ce2f8c3848e1d0efa55ec3f18a711422283c5138d1f1ca22c8449b8caf1182208c2764a719c3a1f8c3be87092af607cc23b81eb1d66161c53885cb01b20e4472184ec94e335345398935126e3652312c0db09922f944378625176242947e38ebe92cb1e9c5f5462590de3afc06d8fc71c0617145e9886b2c2e0e341f49280829b436411f89ad0c4a01540a6897e8d53091440a93408993132493b8b6e8c4b08fc3d083b105260a5c17e928f158639dc88144c994e22f0c3d08ec517de1324b3089650c4a2f4c7c38be32f1e402c6f78a6d1a5e298435444c994e22f0c7628bef09922d5443e8be3195723445f54a718f4229c41d589b31a3a185c5e98be3201634ec206978d11322fa47c18f9117cd29c65388cff00aa3b145f78cab16de338c8ae4cab96aa2e1c1ca93ef15520c745158bd30c0a29f68af8a7c94e33b145f78aa927822d546558b6f073629c45c393ef063a29145408cf507b929c66558b6f27822d547628bef07564ed45388bc310fa2f8a655d3c116aa1e847628bef07625af45388eb519562f8cbc7900b07a63b6e0f98ed4899321bc0538e3d09922fbc5f58799110e3b4c1d88b6e9da72d545548a2b148a2f4c68683dc9d8f22645f44ec590de029a75fc0a717dd3a0e27b8cc90499045e0fc811702ad15163c2854495df2bbc9b54e61a1a23d0c65e878f105a48f272fd2731cb1392e40188ba9c93201472c4ad1853a0a6c5684e3fa68e07540e983849c771a7c329900a9c67150c60b4e2baf5247fa659ccb309ed38a62be936a8a1f5f2412c825d2172006c90f8c868557006c216913b0a1e03ac0d882ab07a1143e41d91eb0a1e132a6c2c61711a23612711d7a123fd384e2a891c504d135d66ba85189c0b271c1c84df98d9a5e7a004c7a30d2a20240044de589da421a462c0791189378e11885be9b9f0ebca0d4d9d812a17626c1cb651b8a2db26c0cb5717aa2e240848f68963f2c7c5c54d75939213e26adc4c52071354e0798fb8985312446144d45902a5c8a694c08d206934262fc93cf23d50b7660b80f7910a234407b40ad85ba02b21bec37d0199338e11f93110762327c2e8835e99ab56dc0ab4ccd8f3a32661d19380992717ec634c0ff22593156b31874498a7375481290c1003531363cd90f0987b22545ce4c3997c218045fd4c2b84c630520a5c23f0746052c98e4c298ffe1d1a5a2cab5102e2ae25a1c53d16792d061658b3d833e1b3a59ccdf3166700e44514b31817e24fa596c7df0fba0e42594c7a308912c96adb85f89643006473c8390963f37145f84b1d9b8a2f8a58cc54709ed2c565f38df917612c4e6848bd496234dbc5ec4b0d9f6a2f22584c38f1242))) (q (q (ReplayFast.packedGroup 6 0x2dc45ab8aad074f261c0444217a4ee0cc42dc821702a22fcc03e8ecb17e22ecc3be87091c1616a42dc8c3f155a5ebc6f489db2c4635343f1820b14e639e450f421789ae2fda048cea50a9615ca009c01305ba022402e88cd03862de444880910c16231a048c1c3112601f41318413080d004e16e808900ba02440e184430e3a224c7628bbb00261e84bcc4013a2660e6c55e83d5063e104c5e689cd074e16a406d897312f6488c6638cef296e0f142e3816502ce18ec10b84691192177c00982f30f7e13e4410871a88870b7404483d5063e104c02e80911122070c60082631126303c03e870b074e0074203cbdd07831ac446443a7979a27342d48d2a85bb225402e4293a18a1a7c46441a78f8a1f1c28985150a220a7414f829b052624fc4ec81a7076a198c8ad41a78e0a069a149c32d0782177c0d3c8c90d6e13e207bcc77127e1f143e3832b0a2a144414d8b048123017431087ab2d5d017602e8c170122587402e829317f6305c07b809109ae2df45e8862b00fa5e3c6dd97c08123017460b807101ee2f440d38be102a22fec6dd978f00fa16a40488c0502b203ec69d80ff1b125a720d3c0f702a22fec6dd978f17a201f42d4805d034e3abc149d3c116c5069e02e860f182e1e945be8db52c8a1e7a0acc9e7192e1b942e28471149904de8fd8a6109f101760d39781181a305c02e82dd177e03dc5e88091180a59d45fd978f1b763a24b2c8be080bb03dc5e882dd00fa16a40d380912c0e2efc6028ac516c6015402e8b7d01b6171c4ec89df13c6323c63188f92f02303414985f10e121df419083230446089c19c8335026e09146d0875b0942208c2ef8a5912d607a420e8442826f0eac1c1828d081a04da02ec1a70cda069c1d38bbf01ee2f4416e807d0b520244b038c05181a1c243be805d1bbe279c5078a25250e2f840ac85bf080e4ce40d89579048a096c6d0849d1d1a17fc5fd978f0d3e3fe436e415985ba01f45df80f717a230340d38091180a1df41d396070b521c246ef89e7250e2f8411181592f1e182c376466d8cda305a0d3c1a726ae0b7607b809109e9069e0d3809101ee182c16e8bef09eb225c0b042dd97c25a7495241a785ba069c27a455b8ab607d23d3c8d1040113d616e8b950f4e03dc5e8815100fa16a40488c05181a2efc18e96232f1e59d460b42dd812203dc5e89607172a2d8c16e84f50f4f2df4376cf4b182d13d607b8bd101b60c7414942dd8f2a0b72149c0f717a202446028c0d02a21c2403e85a9239503de1498c1709ea1bb430287a701ed1bb61498c1709ea1e9c99580f68527305c149949517f50a4e1498be10c0a29c2149c09114e2186c27a8055182e1e9c14982450dd90a4e1d585e103ae0a5414982431a9648a2376c887181a02446028a710c362efc3be86a70e1251ac79685af0dd929c63698f409443243c1c84887af02221a4a3c5611bc9221e60b8ac70f1a13d407b86052d11156e273894689eb13d49a942fb83c62c3a048c8871c66305c04882fb081a59fcb4e42fb8122221c468904b16c65eac5be8bd10ab62f8417d889b01120f5462e963517290bee443809120965eac468855b2c6a44a2048c8871c660244a74855b17c20544952807c8123156c44d8091181a3e4460988871442054445f8c17102a1e6417d4a219c66221e443855b289a27ee44d89a0910f156cb4490432d66221a481c1770199221e03e855b17c22fec3b28bab181a3b7c845462b8c562f42376c89717dd156e60b87991a162fecb2c8b630dda1e7c1d58d1d17a2054403e978f1b7616a47598eaf14222df46a6855a8f3f342c07b860502a24d5a376cc170f32342cb2c9277193603dc30294bd11364d5a1ddc79f0dda0eea315c89b2c22022227ac7a7182d0ece3ff929485d7258427c40818102402a15fc0d501ba2c12040c3b3113e235c44d808905d60ad43d384f509ae02ac0588981266602041228815240e506415f94cc89eb0ecc44f88d70f4e0bac15a889b011205449a984f5015602c44c0899b1b021a9c7cd44f58766227c46b87a702a24d4c175889b01125af402a915d112e533415f89e485d70bacbc083ba85d70ecc44f88d71136022420988970f4e4d4c9da8055299a0bac24f944a85d70eac3d38de1108e0baa1d9c3b3156e53321d9d00b2f86022420994490f5e0ecc44383bb02c2328c4818e3d0c56230440a973509ea4112443d00b2f86022420994490f5e0ecc6be88871182127c40a82bf289632ecb9a90372089270e6e3941114e6190c4a045ed8bda4cba1d9c7a7076625963d38bf69203091407f925891bb2eccb738bf28a4748d467e44c18982148a447cf43097e1b2cb2a46958d2a0db22ccc7a90b321432446c3a902320e1a1a2c053075e446c1a2486f895e25ba36ac92709ed12f625e85930a15163e02983a90b1e01ec5918481052a095c08c9220852b0a4c16c82948b1f122c2c7850c8c4f1a8c34f900917862d548338b868c4b0c6c76344d190ea297468f8e791c12223462144c987d63c4c7f043ad90ea296c7bc8a5d1a3e39e42d38d2f1ab238245048c430836223210cc8cf17de08645e1807117da167431183a900a61ea47f396f5186204d40ad850d03f607e45b780cf08ce006c1ce857f097612f41708bd31f0e2f9c03d888328fa165c3bd8c90843301c45f680ff02422f4c7c383a90f52) (ReplayFast.packedGroup 6 0x511c20c812d17224ed400e46ed806a1bb43d087390c7d1bb601a86171366150c336d4f1290901c61f48a731bde229427a8667165900d60a880710cda00d2372c419150919b669a87a10662042c46891792cea3ba46858a3915ea2f0201ac07102162f240a88bc315422f1c5e68709006a2e0c4c486371b8100d6468870906ca00d4310860b175a2f047c38a330efa3de486b84a7241e3cc452182f70c57084474144f5a3f64834276407182162f240a88bc31bde29cc6d58bcd11a201c45d684f5006a37bc53c88f914e6260c0858aa11706245479f963b08320e3cb3a8ead119513d630592871781064620c8b8282c32ddc06d8b5c821705842dc810b09ea182c0c8807d262205420c8c62b0cda1b945398d4d1802064431585a90cc25862372c6610c5619b459988992a8113d63158bdd0cda18ac0c885b90b4e30045dd8f7908ee13d403e8d3528561ac44ec8f591d121ebc48544f58cda16e427a40b7816e0dca336c62b02c206442dc814c8c57058408588d11eb9158e00d86c5035d085e44c8af682bb07e408e815c82c3042c0b094950322158c10b85b9113e13d403e8b5f16f216a433080db2f6a592401c8d4d14e63bb46cb456382c2042c3d3902a82c3227c2dc903f02162344931810b11a20584add860b0ac6225c03e4161913e16e481f810b2cea085c2dc862b0ac6058403e462b8216182c019889f0b7240fa10bc89f0b72042c10b862b0c1645e481f462b842e18ac03e810b2d32158a10bc7a10c5601f408582171a162de40858d0b1de244ca10bc10b0c5601f4330963511a2085a315c10b0b72226c0448151032218ac468902f0cda1a7640a89e48cdb1e1ca0c903d04da01fa315c5b91136225c0a8826315963b32307c0b116f1158e31a856316da2d2457c8b648ac7158c5a98faf1695158e33080db1fe658ec539960d170906460858071021618846a78b790322158c0444573863e261c1cd803124962a922b1cabd0402261c5af4191821618840c880711a9e226c03e8661042f2f745bc82010ac62d7a0c8c10b26f6042c0c8889b00fa19843108b791bde0fa45398977042d086e18e84190d39085eb1b96412ce22e420c8c6211a9d042e10b810b00fa1a8c74e8089032215cc19886a30cd6230c53091fb0c1e283c36e90ad087a13dc7d9891f0435183e33582c08ae70cc433586a314c247eca2783d31f6629dc10d8a13123642b4276421b8b5229cc5368a771a9a268c50985c50c8e3acc8dd80b901bd064610b866b021601f43518e9d0b5216e40c8821b0d463a740448443917e099644c92548217042c2dc8151113602244f28d4509e9086e6f78a6d117e268c53091fb0c8a191c2b384f91aa217c4b1641c59fae2f720c8d781021716e410b810b00fa226c04481510cd6064426b8af72a8e5514209808114e629b453c88c12cb225dc66388f90f5a1e4c7714191821601f444b889b0ae5042e10b86a30b52110c335810b0322170c23381c523060c120e2cecf288d064610b82650886042c35185a90b7219ac3c388bf102a40f43b7849d00fe086c0c887d51d1e2bfa0c8c6a314c222fc46185a90cd63e8cb0f8f2914e629b42b389a30c8e071427c8d5103222bac2e285f18172063c0b44191902a1d2435185a9152a2e045c288390b862e4448580b508d2135c3de85df24622d92085c6a30b5219ac4ec8d4d134629cc45188a7059e191c0c886450a6a230c45f8a61021607143d9856701122264b2f457384c654c2221c265042e227c2dc866b0ae601f40a8889b08860224a818a791a3e34ec47c860f0be22e2c5eb83251dba2d6430990bd071e5edc5b9460f9136540c0448151113e2e045d783251dba2d3c30990bd071e5edc5b445f1842e19ac132857300fa110c53b8a1314da331c5398d4d1136540c0448477215a3b3495c85c30b9621ac2d683db078e0f140c782f302d705ac6a884f88ae719ac351956b0ae63d4c64b8d4d141e29cc36e88a7087a230a2b9ce6d1701110e2dc88a702a2226caa284d72a81101e4cc84f68777036c42b43a791320c12160cd1f11322cca132c26505824f0420342c1842e0b0444d807d0d460994ab7965908850b0610b85b901120b0457b86a3074e01f2160c21704ca3d1c5398d4d0b7202c450789e706621eac335808115d65614aec8fb7170909962dc821704ca054444d80891dca020458184d71b05099603e87ab042e227c1608e7b04ca235a160ce6d16c9099610b807d04ca1eac26b8c3b0c1e27cc73685a9152a2e2c1608b8484cb085c2dc866b04ca15cc1dd807d0d4639b45a58b6503e60ec478e8ed487770eec93b8d828ae7085c2dc8407077601f4221c3311cda594a203c331042e21f4b298dc516a5085e10b8bf6874f3b940a84217842e0e9c307889f1e82085c3d283a7080e2dc41d88eb4880f085c5c48aad066229149e08c6c874f0e9c5f98407218e020474e8d96880f020445f43a7874e01f42dc951b01022f5426b8b7119d6110a1d3c08113f5085e556821716e2101c5ab8c6d0ae6226c1d345738b7258b403e44078262227c2b98613080e3d045c44407842e2dc455684192bea2a149dd8bf3080e04c4bef8573842e2dc42dc8bd50102546c4fd8443955a16e403e962d254a215c45f80d5083a106420d89e71e4a27ac3164407842e2d5c5b885b9080e226c675807c880f)) (q (ReplayFast.packedGroup 6 0x1c74283807d17da2d5474a8a5d1a3e39e41d08aa90ee20b2c11647718e3a01f45f68aa91fc20b34116c4af12a608b2312caa915f9186e38a85468adf01f443a8bec8a931dec5f24523874a1bea283c07d17da141c5398d591d2a21d44388c2316aa0e341ce8b8716de592c37d8be727f61dfc5d845078ce634c43128b9c87fb171c95d80de879721d452d8d2f28ae2bc2106c31d10ea296c62392a914ba35ec68f89a91a8e386c1b9820d16a6515c97288db23b5083643a8a5d063a036c1068df485a32f447048bce80d70f2c28387891ade01ac3fa941708920b421e5c7891ade01ac3f5848f2dd21f443b842d185a203ac54183cb07f9141e03587891ade1f3cb91406b85a2123c64f878926be187430d941708921d0c1118c851ade1f5403593831506033c89d856f0a0e03aca8585491b6238ec4218e150a9e0f4c4658c190a462df2465c8bf185648d47f0454f8a9e0f42421c78926be123c64f8c851ade01ac9c18a8305a2141c0758549282e112430e913b1c7634ca283c789091e01ac3a184b90a0e09bc9fa47718f12123c3a184b90a0e09bc3b8456f8f1235bc2478c8500d64e0c54182d1108601dcb0180eb112615bcb7448438f124d7c30e848f193e35bc642806b27062a0c89d861b282e11243a187d5099e15246d882231c763a7446543fd8d0e5472035c7891ade2034035848f0ffa32ec1688c850a9e2d1c1fe8a87108612e40758a830d0e2272421c789091e1d0c6b7973527ea210c7ef4a87913615bcb7480eb02ee03340ef83d087fb40941fe456facf214a2035c1b100d62a0a2a7d6950565141ea0b848f0f1235bc28396e90ade153a465cba916ce2eac5d28b9b169a2e7c54c88ca94fb0dfc74c4a7184661e2c87b4a4d80ee18048244a43a54a2db24fdc82710bd13ee3bf8ec886ab1c246d084211d050c0668e860522da176c1aa8742827b27ec5a5813d06022e2427d82b5170a2e440e184d7172a2d941f481f3149a3b5227dc301171204f44fd8b4b1722070c26b8b9516ca042c1f481f31706261444d8b8718a24f5a180c13d0026042c5c18ac7172104f609e83011712185c0198b9086030c045218b8509f62e54526c65b00fa34ec44d9502948713ec32a813d13f604945218ac289f704f44fd8301172a13ec3028a7109f629f409e4a43827a18145268b9489f727ec5a581f309f60c045ca86d3027a0ad45c286dd1422283c6d58d1f1e5e5af4b2344fb86022e54369813d13f613ec040860502fa290a53ec4c3172129364fd8a7c89f713ec5268b8494fb5af4538c17d16c9293609e860513f62d2c0f98301172a1b4c76a83e914874d2c5b244fb93f62d2c0f98301172a178427d8ed511364c8a09ecb83021604f24fdc9fb172128e692785d893f7070c5ca810b13fa2e0a4f7c491216d1a966a885f08acf27bc5e74473994216d220ac24b082a0dc2205c40b0cca198455083b488172aa45e18673076906fe22281bf0899083633a86731af6325c2e3834b069238dc106856686732f0c06d807d17da0e7c6bd8c9708e617142e384690cea102c55489fb067221a410683490acf0fbc92883bc86732f0c33a8c97184e35ec68f807d17da0e7c55489a904160ce4191852100962292239c9111af62aa45e1807d17da036c4fd8be5073e219c43585ab0b5a403c7df834b07de2fac2b3879d08e5159e64b86a488e7088c554846708e61d1c1de80690faa1fac2a389cf17d208243e387cb0ace4b22352c07d17da2f0c06d85c710d61a924fdc39f0f0211dc43b8a5d192e171c85286750f020e7c43b8a5d14c635c44e08ae493b718244ed494594ce23e452e8d1f126e0e441da88c115922514ba349f396d64d445e049db897e1e3c74f9787024e17ea1cccb55173a0e64a9f8423064a27360828ad48db3162436c8a7b088d25261cb8419254e370248ac31d2439240611e88cd8c2a4d9487548cb9c1a0e7c52e8a651fc23a1c68f8fa714260fbc40f881d004e2562077c0ef1905231e288865f0c89222e5328a132805221e64b886728e6170c2e2845708e60afc38c8715180d221623b8c708f0f1dec858906f2eed1ce646188bf28be04b440587870cb61ce23c3c8bf025a202c74e88850f0e01f2442c12d288e3704442809302a1221645f880b07d2221440b8edb16b5221645f880b07d2578c76a4787917e0fa40858b450f0e1c6c3dec1f11da91c6e09b891d1bde29dc5098a7312ee0fa438d800d06420d2475980e08f0f30dc40e8c068e3737bc53689a31186107453083e9026e13dc6a885b50c8e17c4940832302d10e9e033831282fb04b444f833102163d043d3817d074e1a7c04085f70bf245b4561845f01fe154432a8f3f092a31443d0871b12910e9e0968787074e02223d3c15119e105f644f812d0f56221446b8f410f4e02043c3808908c222646e0817c8f4f227c09687ab110a235c7a08f39071a261444c8449007228bc0be47a5847a43c2013c66f004d1e7e91683908f0f227c1dc8f4115ed1ce644d807c8e37226c4c2412d806a185c0968033181104b601a8617066200cc096963727822e445af87ad063a106455e8a2b14fa2f72096c0350c2e00cc38d86ed177600745ee84a7025a2e441d5888b0ef2225c03e85af254a1034600933507061c24480412d803a225c0968dc08e371bb401a86170e0b00cc2bdc57b290a) (q (ReplayFast.packedGroup 6 0x2f0c554816b16de2b2c4398a5d14ca299c6b88d6b11f23a742f281c107a60f6c1eb8ccf17de479c5aa813b156e0e4423a8beb1cb222443ea8af317d104ee7bc92d303962f4ca07813a956f27941d3c90f202d0706209878110e632e474e89e514ce23e452e898d1ae2111c22281c105da13b44b483a7072241bc85882bd273a1cc21d3c2ed074d28c63858e688bcb05ac5b78bc31596104c1ec844703de2ada1ccc07d17da0e5c5e186d30bca2fbc44a8b9d02d62dbc64a8399199517965f5841900fa2fb41cb80a717622aa45a0856f14ba298c52d8d591dfe35c468f89c1188e28244608dc116de205458a85e511461f5451887810efe30ac5f2908d17cd28c603e8bed072e2fac5a08a310ade297468f84191dfe35c453189c114b6311c6e08aa91ab228245b788c1102a2c542f288a314961f546878bea8bcb0fac1e98bc326ca029c5d886d300fa2fb455488a1167a2b74297853d00f603d4750836117a6088c615873709c22f9424e84a70bca2f9c6d387851b3d30ae03e8bed0f0208fc5f24b1580fa2fb420c83970da62aa458a8b4394ba299c6158d1f11f242c44524a3180fa2fb420c8397014e2ec43698aa9173a28c40b5832507b62dbc5a1887314ba30ac68f898d22612d0e03e8bed0ef21e045f28abb24812d065a183db16822e725a1cb43057601f45f68419072e1b4c55488751857297477f8d1f2aea1b3a5a0c07d17da029c5a08bb0968701f45f680a7176228c458a8b4187d22dbc5a08be50f02292e44c8a4a968301d44068d0e962b01f45f683971c0d28c603e8bed072e029c5d88bc30da62e740b583db1a622dbc4ba8a6d0f020e646a98be4814f029c5f547a58f461e92053cbc30c2a029c5f2879b21d64d94480880121e1029e3e48bc301da2fbc37d807d17da28c45f386d315521dec384887314ba347c58a8b41114a25d43f187e10d9e029c77f4b418da601f43e48bc301da2fbc5f68a3117ce1dec3848b1507b6210a58ac07d17da1bec4398a5d1a3e35c438e8aa917d22ccc9968e552aae2d02518cbc30f9201f45f6806b14622fac076878f17de1bec52896c11be6310cbeb8b6e94971bec03e8bed17ca1b4c4398a5d1ae2347c00c807d17da2f945548be902be2ccc72a8b4315e528c6518878f17d528c65f58bc30f9203b45f78b8700fa1f247a18bd317da2aa49f78a3114b635646238ae111822dbc40a8e6516aa5aec1b48da710d609147d493ea946301f46118bec8f931a7c8428a3117d62c543e48be71496524c6e08b871c4e5f7470a4c278df601f45f68bd315525dbc73c83ca8f931a7c74e8f910f912c8e6ae8d9c8a931bec03e8bed10e61fd42a44b1596461bec03e8bed14622f4c34f8bb110ea29745318a5b1af631ac6c98dc11ef229846138b6f07d230ac5f38b150efe129c6dc88670ebe30c620b8e8298572c8c03e8bed0df621d452e8d1f184e2dbc621869f17d637045c3908514a25c8c6564c278d3e01f45f68b230df628c45e9887514b637045c38d9314c631aca4993e107032ec403e8bed17ce2c547be877f094e219c07f875f048a0e02591cbef0d3e3a7461e4b1d95962dba377c85d0dde217a518d73729261a7c45f88c327de5e3444c8be9102e2f9c1338a3107152a161f48a85063a4ef2587c5b313510416896810502020dd2581c31d25512bfe0e682f512a12bf62ce879b10b52be617885328f933b1c5ce45338f8e1f2438b85330aca381428b4a7d80fa2fb437d887314ba35c45f28e671a3e2aa45f480391666395453e932c95eb1f841da4a7d9bfe2d02465cf43197a3a84363936887332e74623807d17da0e6419292a88df7232c53e86fb15962f0a56fcd271b392b2e03e8bed07422ade7328b548df7232c1c686fb17ca4e043ce8bea8df701f45f68ab700fa2fb45658131119629f42dc86d3071a01f45f68aa90df62f4c7c38beb026a2ec423b878110e205b495d8a5d14c619cc68f89c100320ed4acb4aa38cd610e253ec07d17da2b2c4658a7d17ca08fc03e8bed1546227cbc7952707a60e845aa954b2da929f6465838d00fa2fb456f87790ef62f9c57a8b8727c229f49ed4af580fa0e5c5f64adf80fa2fb45f18aa31786227cbc7887114ba347c9b68be91a62210a551c07d17da2a8c565c397170d2a8e5f5838d11962b2c5d8807d17da33345f287812f36297499d8be91546210a565c8cb00fa2fb41a28ab787422d52551c8cb00fa2f8c1c68bed155221c452e8a631a3e4cec635919b211e2fa495c8a5117ce2a1e3848e5115250d1630e83452b39232e4658b6e940f0bd47414953ae6e5032465c07d073a2fb2421c89917391fd603e8bed0fea21d403e8bed073a0e5c1d08b6f170e2d5411f80ef2bc11fd603e8e7117d91f4644a8bee8f9f39d419383708ee3082415043398f464d7a0b5c3d5063e0ee403e8bed073a5e344f28e9d197202e4223844525a62b24176891b09ce281c3b88a5d067235ec4c686bd06921e4ca5b81f103e6442a05cc3d5063e26744cd8977131a0d241e294b705e6071c05c818f02d51dc603e8cd117d90ce619c807d17da0e745ce831f07aa29746bd834914ce23e44c6978d0d76111422394b7032a23bc05c911086733a745ce422d80fa2fb43bd8a5117cd028e03e8bed16aa3a5452e8d1f192e16e4111822d06720fa46218bb11aca1f543cd80a2845b) (ReplayFast.packedGroup 6 0x325c4c68c47142623e44f28e9d1a761af42c48b5500862e1c1d2853703e21b6429782bd088a0f5c1d38390857b104c47784411aa20ed415e91248db30e9400a97e32f2d14de223844b0dc60f4c1eb83d915920d741c880cf0a6e172a2c4c815082600ac5f18aa903e6461c22586e307ae0f641888ac90b0a0e445f585890ffa2ec43cd885e8d7b01f45f6802b17c621d474e89e514ce23e436b888b08261b640f9918708960f5c35e46d997ca00ac03e8bed17c621d452d8e9d20161a7c2098d3b13ca311c36b888b14ba05ac5b78b5500862e1c0578245024201f45f693db17ce36dc7b3404399720c94021800d0bdd1a5e36b855f17de01f45f6802b17c605ac5b7841310ea2994533888b142623e44f28e9d1972402c34b8be50db250745aa46d9805601f45f68be31d3a402c34f89e514ce23e45328a1308262aa40f9918708961b8c1eb83d905da2b2427c83910db2559489c469780562f8c0b58b6f155222248bb941f17622d540f9869708961b6417684f88daf104c461807d17da00ac5f1856f07ae104c35686d710ea299c47c89e508961af61768ac925e515be20992a71d39157e209807d17da00ac5f186fb0a930f6c96088c28a132afc76e447d88fa13e21fec8670e4a51f2102c3bd148e247c1fe4083826201f45f6802b17862aa437d8ecb10ea0fac1f68a5d192e347c45187e1077a247c04185c32b42172a041cb6f02621bec03e8bed00562f8c43a8a5d1a3e228c1d783eb15520fb43f0806913ae0ef448f839114ca284c64b8beb113e119c23b84711762157c02987a903ce1524102800d01be480c3088083096e14222a4cd1f11461f84415929d14ae37d2268c3230a8d0f761ee86ab09f10f7652e8d1f06f622fa1d6c4291b290c0e3ef83e11fc10ac6263882e845b0be457c42198df615ba0e0c02b17c634ec5e9413ba11e2a4a053d2a91259028e27b832d0a8d021e0e481cd213100ae0438b8700fa2fb40e086fb027621cc52e8beb014e35ec10c802b17ca1f243ce940d16aa028c60e8c9916dd04ee10c802b17ca070437d8087170e01f45f6822d17ce21d452e8d1f009213749fb813a843308645f4802b17ca2fac0e080a715522f4c3fa8a5d14b6347c45c8f7914fe0fac8c8422d8ef200ac5f28beb03821bec03e8087170e029c3698bed15521dfc5d8822d05622f4c3fa83ad0276052c5b742b180562f940e0807d17d6021c5c380a70f922fb4a068b551d2a297409d80a31af6052c60e8b6e845b07041168bea843300ac5f281c117d6057c5f38219045b29cc6ac854884332fac0438b8700562f940af8be70fd61ebc0e086fb00fa029c2dc87c90da62fb45548e791a1e2dbc1f483ad1bde310c5e986550ce62ba4166822d0efe2ec42ce86090dfa08641ee8cfc845b310c16483e910e629745318a671af631ac47c8d471c8606fc72884d08277299c47c81c1014e39e437d85b9173a5e341ed813a82bf1fac41393410a8a0c0c44c82b1211900ae5f581c10df601f40438b8717da029c554887514ba298c52d8d1f18d639e4015801911723de40af8a7f045a2f9a312c0391b8d057e7bc8a9280572fac0438b8700562f9c0af870b045b29445f4415f80fa2fb40438b8717d62f4c0158be713b62ec43c081c10e3a1b4c5288a7c80572f4c11680a7010e2e1c03e8bed02be2dbc2dc87c90e12189424e802b176218a411185ff07464ce2015c70900fa2fb43bd8bd3045a2d540e080a70a0e1bec43a8a5d1a3e39e45328d6b14c631ac55484cf00322c847288e4300551896384807d17da1dec5e9822d16aa070405385070df621d452e8d1f1cf229946b58a6318d6057c5548f670842189400c8b211ca200ae49b84ed118600aca3f462580fa2fb437d887514ba35c43148dff040e1892116c087170e1f24a06415f83820fa438e8beb0df601f40438b8717da029c55488751c123f8452e86750ce61f8c0af8d711af60e4411692531e2e20ac7ad8323148e51f419e873283832fbc0e088952f1913ae2ce8609035d102e3c8885c873304a42ff41c197d6021c5c388c1102a22445f4881701422f9a043cbeb00fa2fb405386d306ca0e5c43a8a5b188e10640438bef112a22445ce8ecd17d20c947af88151c5a207c215824517ce2b549a093990e162f92043c41900fa2fb41cb80a710ea299c47c8a5b188e297468f85b90da62aa473c88c11b8232e409d83eb010e17847bd9457184e251417b92fe810f01f45f680a70b720e5c43a8a5d1a3e299c47c84191cf204ec1f58cb91b821b4c5548bd30a0e0e441da8a0512d61af404384ea8277111c4528445114e42c420588ee814f2f0c053807d17da0e7458e40a797d62f0c09d8be500fa2fb41cc8b87199a2dbc0b58b9d112a2fbc0538bb10f921b4c55481c116aa419c1d48bd30fea3de45318d5913822484206841b1f062f9c3bf85e5a1ae1586253847589da43bc49841c197d604ec5f28399170e33345b7807d17da05ac5ce889517de0fa40538bb10da62aa443a8e091fc229745318a671686150468f8d7b138223e420d841d0382012c367867709da265c78982cd13fe15845f4834f135e294409c8be704571dfc23f41c187d2018c0f78a971f7e3b44190896b129e08aa09dc13b173a029c5d8807d17da1e040e0871d1495070609d87d1173904ee0538bb100fa2fb43c08399170e))))) (q (q (q (ReplayFast.packedGroup 6 0x45b2022c6050bb24c3c0a28ac2806b087416940238c42226401a80451136008caf58a33117d00d601a80230386017435e8963006b00d438e8045113215ec02c409385d60a8202cc02301262cd409e403585ba024c09e8419021601140498023113252144608835060a51542a180808047008c01a804500b2031c44c81ff0abd031e0228023006a016444c812500ba00e4302809313fa3d2c3d680c70d2d0166092805d0c0a00cc00e84cf025a016201ac0450c420324009860b006a2dac7a58bcc8193188444d802b178a024c736813c8047008c02280931e3651dc02e810b16d600d43d3402399fe181401184890bb62b5c44c809300de2b8c13180c91a4a4daa064c023091201143028ad70bb601bc23083011136225487480251132026c21980c9190e35540ee80ca8193026c04e889b08c22b5c57188950bb622640498b2703a6078406480cb8d32231422182b30e8a0d5c1e840c9a6ca4df443f9316804701140499477004611843028045012633fc8b691ff1c4604aa063c0450126181444c813d145e49544788b708047008c30280451132024c063950b243e13942ed85d9019201d434381b50d1a37e404f82b3086e0f42064c0c72a16069403d873b018e542c44d8605008a04943d0805d1cfe04b46858b78818f18140228c870bf615f423084ca8047181402280230192032c27289d48047053444d8023240207746434045912a189c77285550c0a1e541438899012601540228ac7003a32fc287863f088602b440840458aaa1e5468686050126235c0638cbb1baa226c5a38adb008a1224b8b86d704b208cca0594188daf03ac59d42698c0a06942ed849508be09a235ec0930102370409e4697913600aa313c555012622643138ac704c6226c6e14627913600ac049813d1cda3ebc5ea45558aaa188608582dc8aab226c0158093027a15547368bc48aab024c09e841911362f343c68d0b1466230a26bc4d7179914463058497a54a2f02221c5551479069630293008127226c04982dc829b06940d48e8a8127053428897810886227c049905117ee235c81688990c41024e221889f0a225e040a683651132024c7a284968c4300ac01c93cd141e196c45f94550eae00ac32d8f4914ee284c7c88ca6892f020401c802b117e230c405840d0cb6228c6968a7314ee03fc31044439132227c288844311ae58d2221c5112f0205342218bf517e6125c30280811f21110e01586a30cb61e642889781029a33341d58d1d08860fa476a933f087e1ce2310cdab142618b49a745899f4622941f48b708abf00ac44c8bf70d463d62288c511029a185cb5645118a22053430b89b28a230534096851116e636146004511829a185c38e88992f021c120a6c8950756112cbed805d0216112ca4a8bc511365e3c0a68bc7154200ac1d583b91792285c28385111d72229c93083ed076a14de90681368a2329cc53b8dab1426230c36e840d03e60e145a880ff0c5a27ca283c3e9117e3b5441081f10e3610fc461444b80ba042c5e6414dace60174085814d1136285c283414d936658d402e810b0c422344225814d16d5141e02e810b0f4222fcb598f8488971e844d996350756469431088d10dda0154b614441863e05944a095e687bb00b4017834e874f02245d4416b8a2a14445824083873a4ab203ec31905c900ae015816b17d100ae0418b6f074e2fbc03e8bed00562f8c55483d787d20e7470488751fc219c43378d590fbe24841da8caf08360f720b5c16b10850e0646f8323161d0df629f89c48187030c2f74219849a083c0088e30822b0f9c717938b0229053e09090650bfe13149fb905307163dfc0a7837d02f64242041c02b17c6020c5aa81f300fa2fb41d08aa9195e086420d83a717de21d452e8a6514ce356468f8a1311f235fc26484ed058e0dde79e9141072108660158be3195e020c5aa88c304322302163c9351ca6401210cc02b17c607cc03e8bed074221d453388f90896111c1768ac9058e4bca041c16b173a225404140bb8432246c05b80df03365b1a05bc0bb016d086649184ed22e20bdc1bb41c19bea56c42d685ee810701f45f68219170e0e5c9f7833100562f8c5548bef03820f5c5e1978f184620fcac4850711163bfc04188a707d632e41c043d784324fbc0e0816b173a507c86785512636048a1c0ca7f15d108661d2836502620cc403e8bed00562f8c10c823f17ca0e9c5f786fb10ea29745318a5b1a3e31ac6c980830b720d1431388c3081a4d447c1838117a5020e5f7802b01050e9e0b58c3c84330e940b58b9d074e29cc6ac821917de0fe4a9343a798fe0e9c1ad4083af1e020c45343a782d62e7401583d307f21da45f7416b80fa2fb4015816b16de157c5f783a7071a0e5c1d08b8716aa14dc1eb844114c631ac74e869f2016048405785ff27b60914448849d17ce35845f444418b7e01f45f688710ef25b5403e8bed17ca2fac739979b14be2f9cb8c8bb087af01f45f6816b16de0f5c03b823f17ca1104739979b17d62f9c5d8836d2e3114de03e8bed02d62dbcb938be5088221c473987792fae2f9a220cbe500fa2fb4015816b16de298c6358e9d0d3e402c09080af27f617fc9ed8245176212745f396d91b410f5e00a97e32c250e9e36b807d17da00ac5f1816b16de157c5f7841315521a5c5e1887514ba296c5328a671116) (ReplayFast.packedGroup 6 0xe845a481211a2e532c206849f16ee341c099438996e21da41c685e101560e2436a8b748f434094b9146d58ed20e34ac688c287133df407f8d4b07110a562f080ab0ed2091412f94cb052a2da43bf84a710e2298c52d8c6b2ac50a563b4825f052918463b4839d07422d2408e838d07120e743b4842f21cd0a561d08b490347068c5bc410f8efe3b9c2538a5b1b26467c087882110461b520d1c7690f525bd402994cb071a068c14a861102ba16747f388cf223e15fc2be885b20ae0b8437e87ed1bb118463b481a3112a4fec5b897eb21cd0a563088623015622447c88b7683471da40d18b67052a439c209802b0d3e4a943b28b6d281a2dc20d1c89903450a5644b81a28453097c676829525563e0a0d1c3a116921da40d182290f335034b9b857784b61e320d1c1a300562dc45bb8f93299508a60d192550451068e0d18b7884532db47eb802a83472ddc3ca83a11692532c3b4838d24aa1e645b687a103462da427d8ce11dcd068e11480531fce167431193250a1a1b042bb857f08ce0b8442c86530dfe068c03d848d00725b5c5b947a196da3b7c5b84799824242a49fd8b690efe21c45318c6b1f32334a3cacb7d073a14423c6c12107520e1a236c1f307421b84236844c8027004c87f45678026159a168c01305a11da600995048ebb004ca20475780262cc205fc013017d18ce00986328e73004c576419d80260672392c01322911c6e009884e8e0b004cb8f435380260d4a37dc0132e9d1bb6009971a8d7b004c7ee469980265b2a328c0132af918fe00990968453004c1144631802655b2313c01322a5188600992c28c3f004c328461780265162309c0131a45183e0098b168c17004c87e4605802634622f3c0132061176e00988d28af7004c5fc455f80262b022aac01311b115460098c10876f004c1db454380262e4a28cc01311a914460098c188a1f004c5de44e5802618c226bc01317bd13560098ff08987004c5e7446180262dea225c01316c110de0098c0a8867004c60143b18026306a180c01317f20c043518132875732bc53084ec86af169c33588a71daa29cc53681f303da35346d58d2f0b8a17a48808dc114c227aa180ce9d05bb22641d3416d80622ac455a8aa1154a1dec0b642d396fa196c5b842b390ea39cc1ce8b7285271464325428787da1ef2134c0951b3a450c2ed426397e6303432d958a843b308c5c58e73171908063c084771e090206040941e83ff1c343878a0083871ea4b7841a58f52014c311932482fb058c1c8415180264ebcb888b92829b00e42c4413d802630646088c0322a6554a096c0391fc104ae0098c19182231e4601412580263052085c4670eb9032e0098c1917c251342f38df71ce502c62e185c501b2291a044c01315822ea4608816702c605aa040d0cf0aa2048c63f941d26364de202ec61d26bd01665b38bab1c120e9a022c01311a60242019d18b0fa5008e44490a08027008c00980ca804700cc011962b0111004e0408201016201640228023027a02040098089081e51ea022c10b00b20204009805d0e92049446b804480bb0204604812b025a1814651814d00560544092805c82a3008c0448059027a0e3c04080331d5644ca0a6c081002635a2096c12b0216016409e80810066008c0448201226609a40f980cf133d042e085808100261eac54f410bac8204b202cc10b07565e040408058825b004c0118081016242ea095c08101622de2085c0810066008c044962b17b9032e5ee80818026070c02e810b00460224058803301962dac05e841313365cc48a38e9d1a761a7c04090f30c26086a065c0cb2f02008c0e1805d130a0532065c023038601740588033025627f4065813d1e6a1eb40a68605116e05f477140cb802601747a08605019504ae0198151025502c605883b1025a069402cc05903fd069609680b10026008c04481c3098601740a8810b142e3a72096c12d0162008ca37803300260204804889300b904b60118089016206940a8802b025a00cc009821d03860174bc7810b16a20f6c0f986a31da908760d28891089507fe019815100561a8c011950c834b22440d241b5afda04ca0d2c3b100b201740a6c01301970204065414599b604ce44b802a825b00cc0588837025700ac35180cb80462682058c0b100665e0409e8e6d0193224c01540c78f8e2b443e240b180265eda02cc013024a181479c40338026518402c8013006601740858bc512ca347202cc01300b2518402e405980260eac019802302162f144c2801317ed00ce0098023011200cc02e80811d3900ce0099460803b05941e440138026042c0118089003a104c02c8b6b09ae004c085815100561444009810b00662f3202cc013021600745e6801300460224058899b1302042c00e8aa1292a59d409e963f16a244b452281331c4900764b180c70192004c01180890c2e00744d98f352a0604f467f87ad0196183c85e401d818e032430b802300b25e0426a82870f2a04f4a81838d0196007425f8d6d102a0a4a065c0130046551444f8089154a2db45a988e7016226c40998efa8193185cb5e89ad003a2f72063c617018e26b430f802301125fb401540c78046031c02c97812a06187c06440c78c2e008c4d99503018e0326952802a818f225c13188c080b3004c0968b78808b181468d8d0d25160ec402287a11c26)) (q (ReplayFast.packedGroup 6 0x285e00989e4884b10942748739139e4e1236cc6d90aa1091e3888b071f2e12b4123821881270bc404946d98db210da43ec4890e7d1b667c9857a8b0f1e2c7d0416f82de2804288434da54a135a0b7ca05086605bc2bd85510abe1f5409287df0fba0d3432a88a10cb619c41c886d90b0e11840dd843710fa127a2c3c57b0aa20e6c50b80cf0bba123c2878587068e088c8468437093e104c4f7458783e625ec6bd8a131336161c2d28fe9083613b250bc39b0af60d246bd899b225627be34b83a68db31544219857b0db227bc21b46d988963c0444f851919761e14846873f1dde122416c807b04d603c48b793a0869b15443ee87df024a281421985b902de15ec2af87d50db2112c6a984610c4e37bc53989770f3a27bc21b8cbb211a234439f82230466062c244834d016a45341de49ef893e3e4420c860a8db315443ee87df024a2814219816f0af61f5468786d890fb333431846d983e6157c230862707363b5478592810d5a1aac20d80d715e11a8635186968bd3225428841778826285a0b7c16f089621ac50284330af615442af87d5156604943ef87dd0f3a05dc261887d0cd611840dd823f086e1d1c23385c3192e35345078a73215a113e49b849e82ef281421981250faa343c502843315660494350879d02de112c43585510faa1184313831d06420c8c1cd8543131608cc11e817700f6124439f41778fba1f7c2bd844b03e6157c0c58b2d095e14844b7844f1da203ac0bb899d019a36ac07f812709ae1d742f446a1874e02fc18f8ccd08c106060c080cc82df1a840b784c30db215f676190670afa0bea36cc6a102de130c5028433155222541d3831f08c227bc36c4aa989ae04c42bd86a106ca05bc261860b140a10cc43585510abe14443ef87dd050e0e445548a6d1aa6118418f8def074e2a5e32d86968d4305bc2618a050866150c18e8d5308c105be0b78511152e1a8430288c28d4310349c6863082df2a5c4358a050af615442af87d5113e04943ef87dd0cd62afc1dc8ac106420c8c6f78a7314ee353450995db195e05bc856841b0d412b06219855108c206ec21b801315822b0e31888c0958358c49a84abf8a3210cc38d8815002644dc3c2885b1baa415254bca9715672acc2308a050a2210cc55bcd8d02492ace288831f142d2aa669783aa953f01a4bf04a978eba135c2bd85510abe0a1c59685511d0e20741d54a7d893e10da535c9a32d1906868b5812482df0cc42af849f118232bc65c88c31496297c21b881f03da1a8c1c88d51104a294c06e83e702de06844cd4a5f9182207c6578a57997213e2529c4610abe230465c8a4b102a207c0f683910c3e54ba525ccaf148f243c46040738b7215ec225863301fe01ca51ec29d053e1ce2519d3e127b61e4412f8ea30252245cb5093f3024d14f6364853d003528be2d480c8943f11842a187691f1107b60f881ed15e127564ea8a17912a0e9a30fc4610142187a4fec3c5079a29ec4fe4a058e3a280434c4649903a207c3d9864902ca058c5784a01912a27fe4f980c893fb059427c401d8f6a007448749f3874e27563b2857a93a7269c4e985150c89274e4d389a923da0cac49449b396be07cc5fb49b197c214445578bd0920321d4230481b8e220ba440d48198e22206466c48cd8f3a0c64b6d885d119a08f403e48cd860e0ae2400c901119a200462649ad8b5249b47d949a1863e2aca4cfc78f2d6126163c0972085631e4412f82b092cb1824b9b92cd00350c26057830926a1258e0fd86810dfd1d7e35d8da91ef914e63af84211d0600344f541ff90ce07fa030c0610a7105663588158850f19c4143494f90d238da44ec5a92c911ace0f486b28da339941a246358c6a1b42366c63511391b2e31a86cc8d3718d434d40218c6a0082295c6350a5514a631a85288a4b18d4292452d8c6a14b20c3c635030d00aea47802a83030604015417982f200aa343c687005505d60ba802a82ff05fc01546858d0a00aa364c6cb00551b0e361802a8d831b0401546bf8d7e00aa340c681005519fe33f802a8cfb19f4015467b8cf600aa29ec6c90055147e28f802a83ff21a40ff45398a7a14e20acc5af02b1012e1ee804a928b1064584439387262c0a2b9c3d50ae50246625809092634a645674923813e36ba1cac3951d55223e44790588b1f18742c746b38d66361a473c07714a516961cd8e448ae315c42d248d988be5df246bd701024923563eb95fc91a74eec372416d82da157a391c6150e4523463ce9716918f16a446342bf8ef65dda0a5c02d057d041e3cd814a8007000c0834135874a04d2237c03108dd23160188a46916f00bc50f489b8062274a44bc8710a21224eb9b94a4897b1e3c25e438f871e3e7243fc09b1a91181e301860690b30e8cbb4484f8f525bd20c2c77903091dd64ed87749087374c2af4837ae920492408c69324251fd63638c648fdb30942af47d1ae0e15ea3e4d4cb086d1ef6aee85508f5b4eb42a847ab94d6157a3d3c45f28691b560ea93dc8ca703fc806438980a6188c0ae83888c234094050438984be014c3d340ab873a02aa114c0530f2e08a217dd38d05f61e3214ac89128dd068e329802a81571da41c683a116921b545b680ab052a18441c48b6900a6068c3d3c7971a2e08a4ad297ba87131b545b6829507111b565b8876907422d249c68769071a) (ReplayFast.packedGroup 6 0x29cc22744d38b521c446a68a271282193c2e18211160e134c6b044418cf6058c8338601035d058e7eb84d6803b05bc3ea801d0dd21b9c0b1868b26ca1a6422086498d3e0c52220c78522ce423218ac40b0aa1058e0b7801d0dce1ba434f87d502c65cdc36384410d220c544308815060d11060d085510d321eec205cf91086d058e2a8816f003a1a7c22086490986135c2d386e70dd219542af87d50c6a06e4347869102c60aec21987250fb2102c44a83a708260cb419589d313ce232440a881f103a216c39c878f22f6143a347c551098605f4288464982de007437386e90d3e11042a884370e22130c26b869f0faa18d400997e510b61de452a850f0f360c1c34c45c988262322232d07312f906a603c80750d35007649481a9003a058c28884d7098619540b7855102fa19f42328d3113dd11962a8851102fa169c5368697074e1c6c3d880132b221e14afd846088833a744f7417d8b4e157c358817d07da2cb41e4ca6114d105f63588fd7114e29ac53641638e3a130c26b85a70caa05bc2a8855f113e19fc348889505760e9c35884131b1a11841ea831f02c6102c46387b913f2264c1e2401d9252130c0d484d70b4e19540b785510abe1a6421987250cfe1f643ed86b1081622541d38413063e0cb419588c90f6a207c40e864913ea27e46a6899308820f2400e817c8883169c1ec8a7b077a231427c891f0b921acc06f440b928227d432287b3060f05dc46441a9925206840b787d503521a641d980130d22233c392830703065f9437a94b0860f503421b84c30cfe16a446784330caa006c275850f0efa588c7a7822304160c1c37d8eb6860f10dc219850f0efa1a4418a82e70d1e19fc46783650eb24d0c9ad849d0bee1bd45668861060e0b949e983d307f63a0c23083a7083a11021d9c691119e0ecc00d9025062a102a1d9c1830dea0c6437942d9898a11920d4c929034205bc3ea81a90d220ecc2c3801b02521a44467883d15fa0b6443086f503050b6616c91070e890ece0d0816f119e1a442a887d501360c543dd843700261c441d986f511e50ece04d87bb086e0b9c348867f0caa50344678895074e104c15d84c30b52227c38e855f035e167428788c90d6a1adc2748a410fd214d429f91c90b860cb419589df14b2117439c41a9834224a4261816f0aa21f54288898b0cfa06a400d87bb05ce10dc009871b0ca20ecc090844b04b60e0c2af8991074611824c8d34500e10ece1c5830b05fa17e437b86f510c106a60d08655025206a421b85110aa2004c38d865107160e1412283b3114e29cc5138db71ac10ece1d186268353068409481b9125205bc3ea85110aa2157c1d9818b03ee06a459681e5081a291a1d9c785131619f41d9869a931701e403a869b131604a40c185ff0dee1bd43048aa90f0a13144328dd105b21d1a4c5c7bb155124a60b7868b0d1a1a2446886988f771e14629467d8cfa1a0403d450b8a1615fc99247b7945252a426e45e98b2a160442d45679e62143a0d0c1a10d2e06842b385e88c97193c2874429885213b22b3c03914fa130c2d485430aa2157c3ea8ac300261ec40dd898908c1118e0ba81a2881f118c8a841638b522a7c3318163081e263c4fa83cd0f76192a207c5a9213e250438c87b90f6e24a44c842ef931e2bc20d0c12503421da42308543074e103c2a882ef0d32144438e80bd133612a628885430abe248424f897715090bbe06483a7034211841ea87690a86103c05f8a7d098615442af87d50b520bbc21b87110ace1d5c22089a11282401c512897301ba263c125824900da0f1411182cd0f6a262c3ec872902960e443ac84a909d9262e4c5843285df29f426185a9074e068423083d50ed2150c20780bf0aa2157c3a48b032b2225048038973131e01b41e282cd05de1f645784b03874e068423083d50a86103c05f85510e4a1ee402f83c504465cfc4c741a18a860e9c20780bf14fa130c0b785510abe1f540d0869908661c9409288cf01921f643ed85a9128224fc4c789d915e20f4c45d86550d222be6261831904763c241b086fb1d352bc61e383c502ca058c3da829d0722232435a84ec959f1afc2fc4a7d94fa1f545678d0f024929f62a887d502de150c567812515da144423087690a860c742af87d508322a04111908d14f92bb63458e59112a03241d38adb0baa46bc24881b111a12b8e34688d0959f2b3c0b787d50d321c940928add912a0e9c0648e590d16150c56d8ad10ba92b6e300861909ae06dc2254ad1912a1a2c46785d9019e2b440798ad791ce0052568c3a707a6150c23087691ed6287c4d0849512e616bc22f8c471926135a567c16f0faa18545678699024a233c3458e590b3a17640d895210e452b3e0b7880102492b2e7618fcf20cd2b1e23391c8958309ac42f4abf8faa06ea0b7c16f0249281612f94048f4f23c434b46d98eba230a0b7c6d9140a10cc3ea81bb08c21e2c0b7855f0f4e2afc05085430ede091413586e500be144255fc433037611842618815204a20b4561857b04be2afc1d3865100924ff41c584d70eba112c07f91d4957f104c89a8d3b0896592c26b47a78faa2814219816f0db206ec230878b098615ec3d38815204a3d5c39f8ac304be137422f8047111a0e2c225840d1eea44d41d347a78f16217c39f87a72e692ace3ce8f568db31b64554c697074e))) (q (q (ReplayFast.packedGroup 6 0x50340c193dd0e0105f64678895074e104c400815d0c0200d4a0690e92b8505761e084d682a71b14023402b8faa05bc0d0801d00161a6401581490b2a004c46788bb07a6225406483a708260b0c46485a90b5e1a7c26184d70c021bf20a4c8cf112a3a8c2ca809f07460e0c1c281530aea559c138814882a70e8c2ca827704d617a40a4c5bf0e061bf40a48e3e80571f5400e869902de233c45d81a1001600ac00d883d02a600542cd886110b60a2c13b8cf303be0e0a0a9c433001610dc3ea816f0d32233c00e802b034220f40ae850f0efa004c2a8871108c2054c44a8047074e03243c184d682bb16743d4885a82a7002c0d0816f0d3200ac00d80130faa0074467855108661f6c3ec88bb086e143c3be815302ba22547b5415d85b60f4c1fd807b03a607640fb81b1089609cc13a926882a71f540b7800b0d32007446788bb086610dc287877d08c20684015883d0036004c2a883d30fb61f64388857510c2166c1fd83a703a6076418f844b04f609f44a9815d09ae0674b0d402b801606840b7869900261f5400e88cf117610cc21b8551013600ac0a9825b119e00541d1859b159a0e0a0a9c25b0faa054c28788cf02fa22ec1e987db0fb222540ecc46109861c441d3831f03a6112c3c6966909ad074e23083a7063e104c261855f1bd625dc17780c882a7026c46788bb0b3a2b340e988610616054a0e9c8cf0b3a2b3404d88bb05fa054e0a980c90c6a18241c5870702424f720bec77d0a1e0c5c784402b834205bc34c8433001610dc00e87d50192011c31a802b01da1df42874047919e22ec3008b3f0baa06c401a8dbd0e4616742788f22806b2cfc0d88601119e17ec9d58ad723d500ae0b786990192002c0098551086e1c4426b86350b5e1ac407685668017074c34c86c1047a1b043ea816f0342074c34c87850c22026c01a8047003a0284514802b197601ec0ed81f71d3e002a015c7d502de06840e986990f0a1b04308809d0a22011c04d8035014228a471c801d0aa2076c74f817d0d9a1b0c0d18175090e00aa0bec4c30d2e10bc33083d102fa07740ec85ff09ad076e04e8e390ed6076c21784eb07a1076e36686c3034605d478381db0715002e43e800a8de3027409486c70bfe236438046c183a65a7c34c44eb83b20e2a023c1d30d321f54023908c86a31e14812973521821bc48f7404783a61a640d0801d02de1f543c28a29008e37543dd81290d8e060c2ff835111b1011e514804708be1372023c2df145218441838785008e46dc7e0807b1eae4862023c09d2f2a124c0238351a90232c4328835107090c1e3c28801197621f484682df1f82050c12f93a083a7068400e816f0faa233c45d816303a6130c44a80c903aa0c1c27580150b3615641d1864e8d67006c812913e8c9f0d7c71f8703235218d22acc3512fb513ae0b787d503a6130c06481a1003a233c45d8163112a075426b85af074e104c1e982c310021eda161c461063e15442af84330e4a1f643ed82c2860f05bc3ea81d3098603240d0801d119e22ec0b1889503aa135c2d783a7082615441e9855f18ea03cc078966308c2100c02f831f057610cc39287d90587250417741d58c0239842ea8183003640943dd8c5304ce44fc9f98141238a0c247b541d3945e00743ea816f119e22ec0d0874903a60b7c16d860f1e121e441478291075201520e9c7d5003a05bc46788bb02c606841e9889f03a616742cd807b07f600540c583a70826075423082c31f06245c05042c3863e143c2af82c283ab118418f84130b3601ec0c5859d0a1e227c2af81d5070e0b0e1c683a90896036c6f5922312e625ec2a08cc719de0f142e382c308ee2a7a0eac7490c1d074e3ea801d02de233c0d081d310c2219481287672f9e1c0c0f18b1a83a71f540b788cf003a058c0d083170036074c0f181e11c29074e38181d303aa38520a9c7030dfa4f740a98e6282c71654416879110b500760b787d5003a16540b188cf0d220c1c41694b0860f05bc0b1867f0d16130c2d48691119e154400e85950ab206843ea843700261c4432783070d621adc26b84eb0a1e22541d384130d660f4c1ff82db08c2219418f901d0ef22504512898f0eb252dc1e284a102ce28f2359c7d502de068400e8163086e1544388864f0cfe1954348868b0986004c18386b109ae233c2758895074e16a435988cd08651ace28784c308ee1df47a791c904460c7ca9384608c9f004c0b184418d3e0c1a0b1c16f003a068434c864f0026110436086c502c5193e41697228883144434c801d013e02740d0816f0aa2157c3ea843700261104327867b26ca058c96e8893093a5b6c3bc86cd093e334c425841b144e01c4230464f82de15440d0801d086e004c22086f70d66143c38885110fba1f7c2ac809f0abe130c2278d4d1b56289c55485a912821b9c26b86e90c9e254c22546e9842222d46b046e78d6255a2359c551086e1c4400985110fba1f7c34c816f003a15640d0855f1002130c38d844f0d2e195438d84c30ab216a44a081070a2227942308def06460c8445f88c114ea1adc20d8a3701261ce428a87cc88831c6c220868f89ae3f5c34b4441813a1654220871b09d6143c347869689d702743fc812109d51a3e2ac855f0a221f7c3ee84c3089e19548fd849f081a106c2768b2d1a9a157c26992fb089603749a88460889f) (ReplayFast.packedGroup 6 0x52245758d8f1eb6297435b86b50c86207c4c683cd09ee0a7c2da448baa06341c4058ecc82c7008c6c68554829322440b18c9502920492205c01507f2201c2488c550bb90e1e56f807a8293058c0a488cf112a03241d3841306fe0054473860106990dfe72c836d01ea535a146c4d7074e5fb406441638af6058c1fc83a702ef1d94064416382c605da137d7ed074d058e0a488950c0a535c2a883a306fe0e0c1c3840b09a505264488125156e1c942a18a010d16233c44a80c9074e2b6ca80965b24720db42ce8adc82330a3408c81630d2605242fd838d112a09bc0648187090a10341854485870a4f4c094801b21562b7c04a85d10be61472185c3a11a0e2d5a17fc3a1169d061e03b818684df0a3408c80c903a30e840aacb4d2fda2d4a08cc1630d2605242fd838d1f9a03cc66782310bba121408c80cd03a20554137888c8293325414683a102922d7a0b1c38d002a0d741ad80f5047601ea0a4c68b071a233c0a4801506ba22ec07a836c82931a2ca8088910192233c2fd838d0b36200c473860105fe193c0b1814885ff233c45d855902920a0c41e830b23c50a0e42d828310c10a361c685fb051a577c7b882ff01ea01ec408817782ee135a17fc35d0bba122c00a41d784ae075a146c17709ae03242fd864701e60154aef8f71112a17ec32380f5071a0a341ad88912baa134c118855100f62b7c300857b0d460bfc1bf838308173a8c48b93f328dd0dfe7c8860e85ff4f6c205428d8bf6191c1c680152cc60bfc2ea86010af61a8c146809506fe4f6c21b8f910bcd0dfe094837f07064f4c307801b1f2213042a8437f86fe24cc21a428d84ae0a3485542ff8ba2121456f8ad304ae0a361c3828d03be0bfc21a4647871a0d7c1ae82df07f200542008f71030f17642ee84851bc62b4c0939071030e03320bbc0c902ee4a9230ec3ff1b9d17ee0a8941d192a0e342fd82b5aa06230c3ae8397056917ee1fc925e8b9b004c2e684368bd3073476c4569813a38a21e1c86b0786191a1fdc3fb0a850ece01588cf0a2650dc34f94fc8113130c6f4850e8057022421b87910f5e17a43928569112a0e9c04484370cfe1a2c26185a90d22201432a88cf0016157c015859d0b2a1bec1d9831909ae21743588815120a27642e1402b8ad222541d38089086e1a44402867f119e216c40a882d076600ac26b45e9811210dc34888050b0d15a604484370d2220142c38895017e022421b867f0d16130c2d48691100a195446787af0e4a24fc4ec856908c20ffc57c4569898616a405f87af0e4a24fc4b98941146a0e9c005855f06621e443b490950ad2205481281b9018d15a640288cf06322172044c67f119e205c2b4859d011222541d380bf0b921a7c35884d70c12060c83281ae81131a4440b87110cfe1a2c26185a905761ebc0058941131e28d4b3788950f5e002c3e28515011115a640b87110cfe1a2c26185a90d220aec3d7800b0ad225044c78a350f8a59bc28a889501130e9c20985c9053e1adc04445918efa32222b4c691100a225428788170cfe1a2c26185a90d2219543d7800b074e02fc2e4831f0d3e1ac423084d707fe50346f4843304821d1462583608a27143c219877d102e1ebc00587112c3646e426b846729de1bea14ed4af078e2e6a044c3a70aa2002c3e3829d0f8a157c063851301120f648c78738815b03d40dd878b193e1244244807b012a09640564567a44a17da278c66113ee2272275c7cb0f8e207428b428f851a0a3c3d4805489a74e8c04a4487853e0f32227c66118c11106099801287f742fc1d343c19d7230d4733430f898e1db217ec61d0ba9092e7cb824b0e26151a125cf970eb61d641258a588517183414542db8466096415741db8c1a5cdc0ed8b2485873f2c3389184855740943b6428bae6e5d7213ec8c30d46032213bc8bf19ce1b6a13ac72f0e6e1c3c16588b684e31ff4092420f80a61e8c2c886231fb240047dd41dda7a203c40a141db8c1a5e1a0d0c5af1fae298477e93151e4a32ca0bec67b259d002609281a102fa0024541848f0f461d0c1118c1f019e01ac59491a316f221d452e8d7b06960c7ca2397c32a51068602e87a3091e307c0d0417d80d62ca40be92cf198506860d0812482fb1e8c9af865502fa01ac594805d0c2a04940ed81a110e9076e52e8d1f17ba511ca2686a72f86564a0d0c30f16f105f63d18c2082df135c1cf8b5280bb1e8c02e400b8016049206cc0952cb6380415293d080571ac42e4401d89ba1e2ca54873e801706840b7801d001600ac0be864903b2036426141d9a81a20043008ea1030643a42fb93470996165437f40d98aa2068400e800b086e00ac3ea816f02ba05f4324801301b227944f7408b81161c442b485651ac21f34107824c81b3503422585110fba1f7c2af80d903b2483422741d98b52503422587110abe3534513894103b2060c2fb86e9003612ec32541d98cc2157c30484d30a1d036628887dd0fbe157c17388bf0d6e1ad422784ed1a9a2cb406c92fa83a71afc36297370d8e20043008ea10baa43a46de8acb29ca0984366948d04720aaa0bec00b0026279434783a682bb22541d380130192104c0ae88cf0192154421b871111762254009844102fa130c2d483a707a6503422581d303b21c0c2cd801508c20c7c55541d9919e1be49ee86d52fca04a499a905683a7)) (q (ReplayFast.packedGroup 6 0x2461d4822880431a2c00a80210c32040c04888cf112a03b42ce870703f607e41b68e5905fa100c7a682d505be120463a956710c2039c72e82208123224416c80910207008430c868b0206224444a80c92a0605542a192a509ae45bc82f80f106da3964576872515a1055608180210d1605c48b780f106da396444a80152cc60f4c06786192a06224479a876902aa28e402f877923c20daa0aac015112a1a2c8b780f106da39647b5905f0ed212540aa845f16e62d945b48b670dd61e0407f8873189244b20b8c103112a540c0108015019218643458a430bb2055644a80151e6a233c3b480cf01e20db472c83d31e9a47843bc97a710b9040e092889100421a2c44a9503002a05c482f916f019e040c248861915ee521434f803d0b4259b42fc41039e6a1da438281028233437c52140218d16008430a8119119e05262ce92390e0e06ac2ec4119804205c4448809082072de4ad691e081232254a81956f1e765212010c0911122225408c81030042032208cc8cf0d16005459f860111ce04643fe88bb03623f0491c883b00be165477c41198c021a2c2ea88cf0282117c2d14103aa06005479a876910ea297452d8d7b188e548c4618cb901924a9413086b716da2e145ed8b9b072656ac999906307aa13dc08084170a8d024644880c91e42005459f88952a061804a42956f007a1a7c68440218a86112c1d381b709ad005608c8149004200543498091283e040c0aa887514b6364c1d283f9019209ec20681870d4640a462d418788262e7a0aac02107f2540c00a86930122507c28e8103992a024204fc20b116d024606480910042005404f88110a5e0fe41e98149023221d452e8a5b14ca299c13d89a71b26284c47c8155030e1ebc08141879022087c2ac841301b2205445e878f173e200c236409f8042027c0f180c9112204640488149002a1a4c20588750a5e0fe41e9829f081a0e8c2428186853f29945338d6b11f252cc22284472bc647ec68388c311822d5c5f88bb3159207bc3c0870b2e520e42142ca5d14ca299c4c68d6b11f252cc22284471186230465c92d305da25440f981f1057a2d320f1c091013e008400a86930a5e0fe40a4811909ca2b7c064887503c61ebc52d8d9314ba269c13d81550207087c20981030ad63ef45cd41e394b6364c13d840d043e156420988bd1efe194c5cd4091804210041ff8723013e008400a869307f20f4c0a481190122224446780c91006166c473860110ea296c53388f903c6364c2098b9b0c5a1ac407f93db28dd078e22284470622079c43288610e06160431a97e503c6078472b4103883a106c20984f9173627243168103007509869528b52813f224401083f92a0600541e981490232027c130881110ea296c5338c4711f22c4c69d912116a5098604f802107f20054349840b079a05220b8cf210191027e01083f92a0600541e981490232027c04888cf1006166cb678a6711f211141888f02813f10041ff87228123008400a8693013e2cfc30085d51162024204fc02107f20a12010c891004101f60b88a5b2d9d0086091807d00420a7c7b84021804201f48d880c9112a0d742ec85dd06c213bc28094d7013d087e7eb88bf0d462f5204fc26d0ee6122a03ec02101ea0dfc408807b2baa087c342802104c203d41bf881100f613cc34a8895115e398411d87a9063201f42ba885d1fda180c04a82b9096e027c04d93690d9617f2279c02109e6531447884c089e7180c25f87970acd087e01080f506fe204403d95d5043d0a96011953b17e9087e07a826100420dfc8b9881100f6180c591823501924434295836d0f520c6403e821f054a0a4427f84f310be47a42fb452b9b462fda130c0f500420dfc408807b0c061a2c5918235112a14ac0c182530036098489e452b9cbe008434588cb2a650dfe1bf88950a56008414280c90aaa1566a37952b04f515563c797d68a570dfc44a95030a3b09ec06444d3963e2f5a1bfc68b0042185499b8e4905b32254142c0d90191008644880211ee20a14079861c850b00847b895d500423dc4142829e85530b64294809d0af23af2142c0210d161a14444837f050a3dc42e78895091601542d184c5012a1e4415444c19016363c5c4437fa09e55ba14fc23b06c10a16010868b0d0a2254a81827a804322440104171988e0a7a011c6a328dd00860648023112a00840b882851bba51ba142c6a3173e279440a80a1101505c65fb8765174d008601088950046333c1bf8b3f0c0203d40c185d503fa058e0b195130dfd058e2a585708043032444a8023199e05240b184e50bb203d406c836d199e036427285d901ea1884233817121d2124434180950a561e140108e3b28dd05c6a2e827b29c2543c3c094390446549a0b1c023019222541bf80d997ba1ac4a86402381b2058c06481710046233c790417181b2058ca8088952a0603240a481191e4239641b68803100a03d40b8835d0bba0d8422f826d050a1dcc43a8a5b188e3b3495295ef16210a7e6eb8ba682c705240b188950192048c14f427b9a0e4a945ea40d9a83e130459f86011cbe175406c88950b46117c24a854b2e2a4dac34f94f481b318042ea8b3f01ea397c87493d110125a1c248824106b615c413d971501b22bba260c149283e058c44a83cd81920a7ea819193155a2fc45fa8bb3173e2e243858781064a) (q (ReplayFast.packedGroup 6 0x2d9470f8b7e88bf311c76686a906e10006064800f08be1da479a80010eea2e2c5c18b8f17021c2cbc440018ed221d4766881521a2000222fc0c9001e080c22f8b8b17062e3c5bf8b810b521c2c3c08629040226144618871044618ec0678a5d06c235c44c683d31bfe1d34766445f872e21d4000c3970e92297452d8a67131a311c47c8ecd15ee32e48fd881508be21a46b992f525521de4000892d0e161efc5e38ba1176a45844fe445f872e117c2d489a9064a2e945cb8ba11532207c23b878122c218a427c92bb20de0ed222fc98d17962e6440f832509ee26a42398643090d11667b58e4a88234b645b94229912200541148411082f36343b44411882e005411488952a06003c43a8a5d1af6263441a88c31d9a53ac6c681b70822495220bc015045222543c280c9085a540c20b442d871a4e043b4441790ea296c62392a51d9a2e149b1910888230f543c94229801e005406488952a0608a420888c30d622e147168bda88232e345ec93e7174508a63c88d0504510b661cb8b810f022e2a114c76f048a4a945e090a7170a2e6c2d48397200d036628a8738802b005444a82d901b2224411494c288171afca0642fb81da0484a0687f905f510060298cd4802b224400a80d905b2499419fc6090f120cfa1ffd38d085a254a1fcc873117e297453186b50d6e293c6358321160e390c74143cd94ba230c4f28d7b131a1e4a1e4c39b0f32112a1bfc79901d90db635f85f686d718243bc83b1067f12fcbc2431784de1f9a183c1f51e250ae6108824c81b3224400a88950572036216ac4bf2d925cdc62042b9974e2794a628ba71d3a1a7c62040d9912a530c09282d517ba003c5e68895002a1b4c44f8c0f18022e9ca8487db0fb21c2c1838c0f18021c2c5d38abd0b4e230c7ad86bb0d720cac19689e505720362186c47116310b5644a8015001e2af46078bcd18022f74a3a8ba72a121c2c16a83078ef20c3434e8306861b0e3441b83a107122d7a183cba717ba003c5e69399064a0bf66cc8b9085ab1c2c43888c31eb6297435d86b906560cb46b8872f13ca0ae6238881f16310a7e1c886790d620f22043c4710646078c46284f7010e4ad214ec44b01b60e6c92442959ae2325c4d48d4119190a361cb8f5e84fb0e841cb8b590f322e2a138c6d315a909be2d4908084c31aec08691da84871e645a840159122005204cc869063a0c9caab8b00802b303c44a8099002908a63c5972300920c3450241778cc6535204cd5091182049440a94c501321de46cc876f106e091443a8c492d510266a628815024a21c452d8c472e46531440a88372d520914a0c40158e0a22540078125157a2eec5d38bcd1802026423b870b14ba35c400a8e4d13ca1f6c40f80c90b5229a495d839081b32f3455e812501b251d430b92bb0cf1008623481e2802b235c5e6400f912205dc007801500d6004c44a871a802b22440bb8895074e285c0bb8895074e0054007802104520324121838d16561da2121c57b0d46118413881251976017c3c282231baa167c20983d5063e4ee418892b110bd08a60bb8895074e104c01086d882ef22540bb80c90042224415241e3864213420bbc015004202ac007806b03c61ff465d805f044605dc44a80c918de1e145cf86a3117e20543b7876d206e2b020bbc01500422dc444a817716cd078e010889503ab2e9c209827d17ed05c60b2841080df0c5cafb402385d217b2007c895004227fc00a802100de225400780c902e22bec45f88151c2e224401141b1893a0d520b8c0ab0d3e1a8c7a193a717e22e7c5b8818717e61dec384887314ba26344d48643296d054e94f8b74801f005401080ab112a01bc267887514ba296c6bd8d930192055413d821f198253840c382f9117a269c74e91fb17362a9c2d78f252456003c0a981a082c7241c40e87c4801f003c22c890682a71c241c04149811a2922037c895019201bc01089f28283592c225406f802a008444a80c900de2bec0a08765172d050600a8021112a0324055806f15f621d452e8a651ae2284c3b290e70cb22a645d08781020622445d2410394c222fc1e487f7103a0e440f6865d0db901d657b806f81561a8c55693a717e22e7c5b88187008e0f544398a5d14ce263447c83c7296a111c0b3864311de1fcc80e404797e21e045d9403589be136c57940259b822e22010c0210d16040c4678163167e18040c18047006a00949a387fd0f76054c3804047967e1a2c4ed814904a6011c078836c804b058c0108103004a00d6300868b0baa2cfc44a88cf185e0cfc078845f09960db40ea8e58804b005434581630c021754081802103062cfc4678141268e0154012845f00de1c1c449803500ea3964121884d10a6096c14841638206225400a81710c32058c3fe8e591ed65f2c4684163912a03240d880c9112a00540aa839d02c505c60818895112200840b887fd1cb20c1c06481b7a8de1ac45cd8bd92bde27920a4c8cf0d1618540a441b184de135a0b8c895051a005407681638192005443a8a5b14ba26340818895112200840aa8163117e2054050829482c71ac45cd90a707aa104cac88643053905565b686b121cd040e01082d90206180419f82fb20c9040e16c8b3f004218040c193470d16175444a81032a265a3c2fb410380420b6459f860103064d1c44a868b02c61752076c3a12b51) (ReplayFast.packedGroup 6 0x325c32b8c5f2afd116674e800f27b1040e5308a6913a222fc40e8a65142629746b886e12282162c3c08102818332bc4d4894701821b840f989ea883f2fd47c88bf288072f2c7c88bc887f7251c37043f980023a741fc414f800203240a788950549053e06486a30002003c5fa814f13ca0fe644a8b9e86173a54b258b56829f1a8c5e285a917e21c2c3588bd50d6e1ad434f8815117a207c48784e909ee26f40a78b89072e0fe418e9396829f2fc45e283fb10e2053cb25830a87f7011c12f93c8829f297464b826f14ce23e46b885a90e162ab41bc815d173e0e440a7866322b62d5a1fcc749178a2ab41cb8875072e16a43858a5d14ca299c6b889a92cae23e400384710a2a2434259878122c218a495d815d116d0d467168b8a85f702bc09082452b3217fa16fce4d07f50a7652e8a5b188e44b402180ff026218ca0eac25f133d05763ed906f0e6103dead995da805f00c4016802f264e2a42058d1ed0d4a04da02fc843152100ae69e8aa4802b22540ea8001912202c42a880150056002c00784c30abe00044678895074e017c21b80130192172434f86b109ae53f428780f708661ff40ae40f78b521c443be859108ee37a4397832d0cc603dc50c405f816222541d380150aa200ac00784c30002233c06485a905f60cc422c83f9053a10cc3fe805f14520d4445d82df0de207dc201429d93b6143c1ea831f08ee592c14e43f98162104c00a800109ae1ac495880a085f702c400080152fb211820dbc77b16b102c644880b0835f0c7c1ea91e51c3d06b617694b482ab39343fb909510560e4208ec323118a350439940b1802a233c05887fd0192000408e8895001e05540d681b707f206bc43a839d0f920bec3bf8b68835f1de453388f928de1a7c0d7841313ca205492a95c110b906be5d1877f172e167457e8609281a5f940d743f98b5221c452e8a67192e35ec4c688f9195251bc1fc841313ca4954240839d063e4074a5b92c50c76221a1fcc365174a2e8c5b394eb073a0fe20d6c0151b1a02c20aac015000202c408e8895001e4fb208ec785119e1ff451480c9001e22546c6805f0446031c08e85a908ce184443a8a5d192e170c32a88bb08b20b7c20180a1035a20544f28fd70de22e6a08ecb9916d6104c18f83d527720c4442e8815295502c644a80c9023a003c05893ed083e0554208447397b22d6c0b5c84f12a505561ce85a9288a055452e8c97203a32a45d28ba102d62e8a20fc5a9288a21c47ad8a5d1ae20efc20f847316ee0c7c5d2447390e2297464b8d71102e127ca53847329c1107e60387c9083d02c644a80c9023a000400a88cf001e4fb40db80b12e0a0e8c291859d0c12060c74b85630e0e4f4c4598acc816316a4a22836510e23d6c52e8a671ae2325c47c83bf28de47ec34f86b5281a121c5ff94e3174a301c5ae87ad11ca1e1c195832d1c8602c4331965e890f121c5ad83a1083d121e43891fb14c631ac2d48f5b160e390c315441f90e229746b883bf17fa54dc1bc8ba282d7205c3bd85a910ee29745318d71192e24444d48f1718d61fdc1d9841f06462c1c0b5895f248631ca239d1fb083e11cc4879420890b2f5c3bd8bd888e729a420f446d97ae51547eb441f876609bc1fdc7f707210ece2d486632b35055643a82b30f9104760008015001e22540648155023a276c1fd83b2878b1efc1e243fbac9603b443a8a5d1af60fec5d08b7316b20f546f643fb8b520fec20988c1082f205405043fb96ce2e5c5a680db13090ece5508bcb178e2e645b58bad0e16104c1ce878110e652ac52e881d103e35ec4c6901d1c3e52dc112855686f316a443b91fb14ba325c137829b90ee296c83d8cb91182299c47c8a5d1ae21c2c40f890f1eb613dc27c832d0a8e29ec238844525762bcc164839082ab000408e80c9112a0a6c369825f02aa0de4206841317361ac493c91da82ab0e740aa43798b524a945b690a7295e2e6c1ea901d1bce25044cd898f296a111c4f28cb9296e0bb40c6429b801e05965cc8413092d047600a97d90001031e1c680ed1a2e04743084005814220547eb4001912200042a18631001e130c2af80150016154400287fd112a105c1d380bf019216a40b2843700261c441fd875712821adc4b98a351a1e031c84a846082cb003c26188cf0ffa00ac06485a911760f4c44a83a70abe017c6c6822308c227a44b98cc7134656440b88f81078a1c6438b816705361f0c20f86b511c5001600085510a86003c26180150e4a001421b8013112a0e9c05f816509ae03242d483b282cb02fc1d3802b0a86233c2d384cd07f6144c225869f0b3a5d12002c0010e4a1544318800f0986005444a83a7017e059426b80050191069e40e85ee800b1c942a884c30b52250451a84330016150c2af82030a1e32243bc8dd5168e006c3fa844b02a2069c0028c5882cb02fc2d3886d1296264c4d280c90b4e02fc1d3855f0d620fec463881d103e27f414d87c106f2193433181651441000644880008453311c8fd80a68003005411484170ffa000444a846d08e621d2240c81515fa57b2239ca5d1af61e74766874129d6417492a446d802a3634114c001112a540c1148b8f093e2e32114c3970002511444a800f019221d4a818a5d106a3b342d495c729d5000644a950304520054000841700be36341118f3510ea297452d8d7b08be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe406d8875255e3f84bda8a5d14b60fbc1f88d1f1af624446238b33063658f49d28393095e0e444878967117e1dc4299412f8af205540438769025e00e402f88751fc229741f783f11ae2325c68f8b33260a19cc35f8391188215640b08b4f0f020752097c0010da62b145ca8c132dd62d8c18e80db0a5616a435f8c41177e1e047d88a5d1ae2325c6bd8e4d0fee429426d812e8af305543b4808716d62d9443a8a5d14b635c468f8c4703fe1e44903824511323d7c5b341ff80022df401c81ff260a2da4106c6bf1881055600080870da6276c106815515422f1c5a88bd1175a38343c0856394ba28b405e8a0d17950556528800113b605546028b5900720e7c06d92af09e2158a0aac155007215e45ae8885169d15e601c839f1c1a3f8452e8a6507de0fc46b88c971a3e35ac0b0831b166652cc259c559072105560008ac518262d8c5df839f01b61e047d8815514ba2eac64b889d0d2d083604389db16e62dac5b4878110e229746b88a5103ff00045b98b7d007243546ff40878002021c0ff851108c2130c22584d71e6e150a0ffc0870ed215e40ff8b5117822e0c084887514b6364c316813283ff000425980870ed207fc558820d180907fe25980870af21da42d0805f10ea297452d8d1f188e364c70d922d03fe16d606d85b483ff2d4c5a5945704c207fcb9245b58ed221d452e8c9725f604ca2d0c00117c22e545b181092d3a393cb6744b3810e15e43b48a9116e62dac5b684d516ca21d41308a5b096604ca2bcc0010af216845508b5117a22f045158b828b431da42d080390ed23f8402f887507de0fc452e8d1f166619cc1c885b5041b2d645eb8b8b0b4e042410645b58ab22d745a9972f1695156643a8a5d1af6325c06d836f1056171c4a785588b4300045ca8c052dd62d8c2c1831d0a55021e00086d3010e157c288843308c2130c22584d7130e0e9c2d085a39132002a2d0c0db07360fa4621916514e60c841918d4d12ee380c69b92050b2b19d4462408794a200040768579010e0a7e5e883e90d79021e076887514ba347c2c5800101da21d452e8d1f0b2229946b594b314ce23e452d8d931af6325c5f08c132dd62d8c2c195cb293222e44d480db2456481423c8087053e106c95a4591800230142c5c039188515e600080ed10ea29946b594b314b6297468f8b7d16e62ddc5b58b6d0aeb00647bc88b914fd15ae0008b7d2f6a2daa2b1c697174115662958557aa2a0c8419188c48a6f042431641558e1621dc52e8d711af63c5c0aa901c8a57036c395451d8d56207445f4513a8aa3112280c4f70b6a2542071c5a71f86038a0b0cbff1772058494244ff97422e646ff8b96853b17845758c4508461a7c14e44f39bce2d2a277c797111d137e27b84f90a8e0ed432f90dc86d70dac38244db833e19e20e2cbdd0d622f340e292a5155e476c17c856b0392052226acb6b0b4e2db2268c29514b913362d48fd089672dac5b686b101c5125e3bf8bac8917249427c81111229121e64b83b31952075222cc225068d0ff6830861b135109be434887514ba35ec64b826f010648ac386834b82960d2c38f83fc80db089c1f2806c85270e8caff40078b52325c2e184710b8a32a413789a713520c94003893b139617c414944538cae0fce35185a914ba296c532888b192e269c4858a13001e170c3228a61241a114c6ba43d990ea296c22c956b004a16a448486571116242a064c8272681005607b87090ef621d45318c6b14ba35c47288f17002a13dc3b181e3044e359a058c4ed123621d452e8c971ae21eac3bd87090ec20e4447295652b41007e0f883d9088d0056384877b10ea297461b8f171eb621ec27c400790d64bf40034001912200041f9400f8cd2007a000c895090e032400a80b10ffa0004007848b092e195c25985a914ba325c2e191f9054912ce43888750ef232640554497800222545cf80c90162121c00a82a513ca1e1424ac8151b31122e5e2876517310e0e32b86a31a0e14dc8fd8d510706283c52e86dd087e21d21c1c5a9192e0e0a243c0c9002a02c400088952a06122c6838b89173e0e5c240c32510ea117c52d4459978a39b45c1440392d24d221fccb891c5a2fca058c0b107e7032400089d4828311842bd8413226a0502039c4610c621da446185430c62130c2d384d70b5a21ac219857b0d3e1aac35680730262044c37683f3044a1cd450c8c470bde2b0a1f9c55f10f6297a039c4c300e618cc49580ff188e2382185cd7b192e3ac406d8e0e85bf29946b58a5d1af6325c06d898512e107566b882df0fee325c3858f17105626a419188c50b8e0cf4a1c414f87e612bca0340b1816203240a78001001e07545f88bc708062ffa0eac0b10192053c00a8001001e0fe41858bf5121221d4bcd8c07071a1ef40ea8bb8861702c40078015029e03241fc830b080721d432b85a9117e230c8fd8e9d103a10fc09b86dd1aa228445078d4d0707269c2e285f123d90c2e058800101923a54b958b5708062e2412f830b07520e0c69c8bd488070e5c26a43f988063a54bcd8dc116a22eb45c183a903a902c60648001029e22fc52e89a7192e003c8fd8e9d07f22fc45e38bff0cae16a440e80b10b890fe652d80c9000247ec0a7800f07f22f2c5fa85a90cae242448543f994c222fc52e89a714d220744e88459118e0fe45328a1314ba) (ReplayFast.packedGroup 6 0x35c464b8295138221ac572882b00ca23f44e883670aba067c6f3804e810f5c1404381210e125c144388d2114ba298c6b88c9713820efc0aa922b0b4e2b945d7412197b22ad45db85a708ee21c46908201130a297433980d51a3e0a54489879e810f00042c18bbf2c0e3034384829514ba225a028c04d00c201441ce816f010e065c3bd8ab51be204820cbc061009a01440b78087073a01844398a5d14c6296c6ac8d711a3e3c5c6358c47077e48b470d81210e124b9cabb8e51095e2a4c4ae93a5049a3d9c24e8a1482431784098847315c22e32043c001181a0004384877b158a17841ce813110e629745318a5b1e2e31ac6238e51010e26a42d485ad10f61afc8c68b95274a122a043c0010e123944311831d010e2e5409091fb159d05be0268051073a188c2ce806102de065c3bc8053142a070c286850b200212d424c8db310ea154c37f8a6710be0fa40f388f92df906c652e8f1702a9065e4398a5d14b635646b88d1f1e2e0efc91681970e1205520cbc1ff17b105be00087950002018460687090ef62f842c18051009a54d452e8a6314b63c5c4d48c6b1b2612b477e8087863a06c450a4051899e0134030808702de1da402881970ef62d6c55a8b8d01b629120cbc4cf03aa01460008ac516c630345ca80db0ef61c249e1831d14ba299429590771ae2325c6bd8f17260635ac2d5900f1056089c2a388fd00a2065c1de88eb2aae172a0b7c16f06161dec5ad80db1c1a297464b80bd25f61a5c5d1430b81da07564398a5d1ae20efc0ea416f80022d8c0008c0d073e54d45318c6b0e121dec1b286090bc2133c728816f0b9200041cf953514c631ac3bd8a5d1e2e325c38480db158a14ac2e3832308e2177c4ab89b72f22368421082b882df0004606953514c631ac52e877b11da304c24e848706d9021e043816f0ef62d6c5ec839f10ea169c52e8c971a3e0c2c69b922d0aad05be690887114ba298c52d8d711a3e31ac6c983bf245a07541cf816f16b6169c86b8efd152507564388a5d1a3e48b464b8d211e2e055443388690e12016c94e84b316b505564388a5d1a3e48b46b88d212aa20e444158f5b06462314a9e9330810f00045628b630b0630345f0839f0ef61c24a9a852b14ba298c52d8c9718d6364ca4c84ad1e6611c40f18e4309ed0136000806116fa2a44208804d10e2055452e81d516ea2da420895d710e2298c635935b16e618a4076800116fa2da44388a6318d655dc53388f914ba347c23b96d70fc20b3454889371cf20ed4549896b25a64d22026c00116e601842088b75010e2df4548804d0ed22d9443983ad14ba347c973815502663ecc98282cf1cf213d41c8404d8f32013215fc55910e101360aa85c900022d241b286090b3a2dd420895d716e62df494980ed1eb621c45318c6b1ca255dc5328d6b14ba4b9c6b89515013e119c2868503009a12746d097f11d0651fc88988c2813f4cc49c882cd013d05560008b7316ea2df4208887114c631acabb8a5d25ce347caeb8a910072495459982bf114a230445f89390cea0b2c46d408780022df45488b6d09aa21c486b8a5d14c6296c64b8d1f18d6364c9598efd15261f8c8cc82be80c301842618461010e055408986fb2c96150c18e80010c1a14443c8964f0b42046c3928acf0cc233722e4c5a90265055600080610986135c2d38461086614442af815514a21da42a1831d0c6228fc490898915023534919870d044e016c0a541598266136c330815882ab000403087250986135c2d384610a22157c04381550b6b097c30880a113c24ff20aac9890a850186000806117a22dac1ce816110ea297405e8a0c80c3055404380610b43209c3c892d71e32076a14fc87514b6364c77e83ca83ab04c40ea406180c20a7c1ce8155010e04c45288579026513c60ff826f95c22e120ffd457117225b2030c001053e0e740aa808702622f84602858314a22e5418e81ff177e581c3c08fb11b9629745318d71192e35ec91589a91382171c38680dd01aa01840a5822724760b3c39b41ff8002055414f839d180a021c0ff826f0265136e41381331c82389a14fc00116fa2a440aa80870262136c14f44d19742215c34b4155810e05541ce84d109e2183409887912c96593c08d8acf0af321d402f855990ae2972278c0010c1a3014b7587912c960214b278b95177e046cbc58ace89a313440aa803907d23f82268c00102aa021c5f096eb0b0600043ca8001180a07fcb038bbf0f0213447d841ff80025c945ca83a907110556043829f14ba35c468f81ff16da13540aa429f96e621c443a8781071a2da41c4876882ab00045be8b7716e62a4452e8a5b1a3e364c45c8efd003229fa097c7811759021e000812f0abe144423084c30896036c0438a51148a150a043c001025e112c261800b053e150c23080870a221c9418e84f101b61da40aa44f18f1e12fc304859d06da3f8c2d48661158d0a7e097844b09861184043839b13b6118406d80010a220556278869706a504be00081550ed215e40978aa117a22e0c43a8d5915c10586000829e825f00042bc8155025e05846028b592d06379c1ef853391322e820b0c087025e4a7c2bc81550ed205842da8a8d169e3ec426dca5d03ab215c099416180024a7c5b18bbf01b63ec452e8c97113a04ca097c0010af205543b4812f156230145ff8b591716)) (q (ReplayFast.packedGroup 6 0x35c45628bbf2c0e2fec3c080f71e2e2b944c29015052a21a43868083029500be43a8a5d192e35ec68f922d00b635c4017806880b721a402d406580022df45488b7116d219ac43a883f0f0211dc1008a5d14c6296c532888b00721f8c3f0897510d6325c6358c471426172c856819b15260ed45ba84f9255229445b24003809a02ac000800300c32f440268bc516d6058416880518cb604ca001c001009a01840018c0528762fc400ad11510ea2e841608a5c8007013443a8a5d1af6347c64b80610006005491680512a46016c034877b24ce2fca00ac00110ea29746bd8c97158a30345fd8e43195e0052001c001009a21d452e8d7b1a3e325c0308003188648b401c929f00ca016c9cc954d1bdd019643a8a5d192e4a7c0158d1f1c3648b46ac8a5b10d60c8419188c50b86171c278926700c9000e0008749009a21d45328d6b14ba35ec64b8061099e2b145fd80e3000602144b88b6281c700045fd8ac510ea29945098a5d192e296c267886910d60c7480a8b9501c6315c16f8b6281c700045fd8d93289a2f8407d8a6111720302034c1b110e90146000887514ba347c70d922d192e21a4435832106460144462877b056e170a02dc8670e1e016a001c00117f621d452d8d9314ba51342c18be101f626c4530922b1352038c45c8efd08b6000c258405b8e1a016c1a5406598da315c00081592a9901860008b7d15222dc45b9883f0cd621d444580390fc629745318a651a3e31ac50988a7215a0fb421d8a9302a62db2026c04d0866018421b870909861184032850f0df61df40aa80690ed25fcc2d385a909ae1afca06819680d3000421b877d0e1214442af86d300d216b42d5811102b608942a3819d044e0d9c33983bc833b0fc433a928c82b726e4646411180021b4c2af851100d216a42d384d70d7e16ac2d6877d01b616f4225819d20ca150c70e80db01ba1f8c3f083b50296249478b824913023aec1b881c9022101a63be8709052a588c0b7893f2372472c4df8a250ce628643f180d526b63234112806882ab1df438484c302aa21ac19a833719d10556000877d0e12130c4358295144a4d6c4df85110abe05546fe85c70fc61f846a6896c82ab0004191832110d61df438484c30a22157c36980dd067a0cec7a792e10ce629cc916806880cb018402684370986118421980650ed205540ad85a70b52135c30486bf20ca065e1cd844a82b71da41c684c308c2065c0008709127e29b4288815b23961c9c621415b819e036c225862300a628540b5815b093a135c07f973a832f000428884c30e1224fc4b98a6d143211840cb91cb0c4e47dc452419780021c2428883410e6617046f741558002130c288886b063e0c841918335066e0ccc1d381550fc63a144f74155800210dc38485110b46055453988a90cea23147374155943a353439a85950b8901960008061009a10cc21b870909861184288806502aa1f8c1f78227068e25e44b9897718c624fc53987350b7622a20aac065009a018421984c303aa000421b870909861184288855f02aa065c313824d147e4594209839f85ba002a126c0010b52178428886d301b616f42258def02d629cc2a18631130610ac20a8ad4832f00042308511127e29b44b98627114a1ca41a341558002144421b87090abe135c31f85a721ae24fc4ec805b12d90196000804d00c210dc21984c303aa1de42ce870908c2144403287e307de089c9168a73143a25dc39a834f08ce036c22586231f3d0196000804d08c20c742a18323064221ac0308433098607543bc85110abe0194462862702aa05ac22580db0b8e278c6a6895b14e60d3c39488a482ab00042af85110866130c032843709ae435c1264065864221ac0328e1b0cea03740aa8196849b0004191832110d610cc26185110abe231412685c71a9a29cc4b686731bdd093600084d7063a150c435859d098614442af80cf01b6112c3118053142a070c1d4815b0a1a127425a80ff093217ac2978dab12d9075621b843303aa09321b3c5ad105623141c885cb19ca5542126c00108c2144412680010a221c241cf84610616157c31383670b5a16ac1de85471e2e089451283471ca225dc4b6439f8ce6382a1b3c709135224fc4a08a25143229b44908e512aa224da185c3f10cea0374940415587e219d40aa85c483ab000423084330a220754126c7e303ff0fbc1138e7c83ab000421984370e121444230886b00a2289472883230642157c0ea847108f223140a5896d0cea43920eac00108c20c7c1d388990279065e6d2836682df0fc433a80dd244505564f18d4d12b629cc1a7872d115104766698b07093e0bd446f40519ae2325c68f8f17135248b470d811c809b01840268bc700021b4c5508b6b17a22f243bd805080d301a41c889d70a42163423584a109c101462b18870809f19840b682be809b0004030804d009e30145fe8ab100a204c41ce887514ba02f42684051800230145ac80512df504863308696810f088c60e405194ba02f45d08c9701b64bec34b404f8da6018402680512e0a048402788710e12021cb828a5d14c635c44e083bf02aa347c70d8c971ae23c5c9158769073e2b943cc8b4e809f2ad45db847710e2013c52e88670e1e1c346b88c971a3e261472d922d0295048600097050da62b145df9607181a1c24027c8710c5229745318225044e) (ReplayFast.packedGroup 6 0x423c3bd87091ca24b9c54986df1535066e0008025181a1c243bd8b7d0da6000c4398a6318d637ec0d8877b10e6298c6358a5d026600043d787090ef639446fd898d1af62df48fd808d12ce226405c408380021c243bd8ac5064208941b78083068e322c399819b06f906c60008c0d10e6298c6358a5d158a527c60988ed117e230424e869f039a23a44e481b117c230e42fb41b19ca213dc66489111fae091c1c041af89ea0e440d6c3ed23290536435832d1dfa237c27484f91f7a273c2ef851b08b904b618f8cf6817300045d594e9035d015e62384231a02230a012c0010006009402b80b9182e0fa40968bf7029a1c144ba856f0ff505360008bf7182e0fa43cb84ef17ba3a1c704881512920bf2096c001182e015c1f48025025a1c144398a5d1a3e04cca50412d804a015c3a4820d17ba04b43d786970002305c5d39509017a279465c899b1ef206b40a4412d8002305c02b83e929163f8205cc025029a1a5c096406f8f22097c05c9025056201bc00d412d80ae55140968a51033b540c43a805f1ab228220cccb89083224820bfcb9f198254a41eb8af714a251720b0c13302590566300815882b719ec37f951f034604ccb3c8e390ba90536012805702071a5c03340b982fe04a4364842f2f9e079203ac0012d3a5302033c001158a2eaca74831f07aa279474e8cb9017252d447f844705da2b244b4831300c6019c962910f057901b620c8a84804b000402b8025180a01b45f8865b1c1101b60008c0528ce3004001806d0c020564096406d98022f5c358887514ba347c2c88a512ad5009643a800100da015c0018a5d14ca356468f80bd1426056c3c881030a3216240a687d514a2209c42d8585004a398444c8074804b087c13d88bd136a00920adcba707d22264a5041039a3e000c08186010b1605663c89787104e41fc96b8f1927be5cdc90f85f8820735ec68f8c4300722944081802d071e2a520aac111005e09ba088cae11701040e621803914a2085c358826e81c729945098a5d1a3e3e8c32d87d504ed02d66c985af0d623f5c6978efd14c20522036c057000601b443a8001182e2b1452e8a5b14ca311c6b580e317c202d43c08bbf0226054c94f8f431ff22fec609869f020502d60008791016a2fec7368d0711e22e54206881504be20e478c9358816b00048fd8d7b1ae21e44300803d2f0e055434f86b51ec217e45b180ff1c5e04440ac84f912620c8c2db9765242e02d44d4822307aa0964b7582af1755056600082e70726006c0948b94822335ec6b883e50189038e0008d930b5e1ac47eb92a5102a1034b4e825f23e20e2c24e951680db015c00188750002038c28c8bfb02b21e045df86a3182e1d2452e8d7b00da47ec45f8111102a052c70b8be082b3000435187d5182e1e4443988f114ba299440a8d7b1426216c0368d070b0a0444206969d16163e0c1d48b6281c7000460b80e30f022efc0a98be10b5e1ac46e08b9514a2304c3ed887502223c9a071c0010da6305c3c8874910e629745318a651af627046b591fb00da04440a58be11872054c5df81550d3e17dc7b085f9093a2d8c07f8e2f01c614fc29d84e082ab000445f8dc1102a02845ca41118a8204420a9c7910c2a1674bd88cb502a60b520a5ca5b0b5e1ac4793890a80db00043ed806d182629445ca41118002299c47c8c1701c60f9c0cc84471da25a7420d896914a229a460940659b2616bc03285e92549031615d8227240a4d9491d80cf018a1cd2039d1fb00e5038e00091fb158a27141c88073921e5084534405780ae052c43a800116fa297468f8dc70221015e0718b730006015c3c08b6916ca046479d8dc080af000486f8b6515222df43a4887300e6297452d8d1f188e006408c8dc11182015c300869f12ba17e407f8da706e60bdc108824e82a732f490f9024829700045be80f7826600e2053c4230856029a071c00116e62df45bc80e30f022da452880f710ea297468f862502231a5c5b340f780022df452880f7029a29cc6ac890081ef276c5b685af0d6221d49528a5b081a364c7758e1481c700045bc8b7315222df44398a5d14b635c468f8911003229445bb90d500722ccc9968e552aae067c1c888b7138e00441058209127e13ac31e87ca80e700044398b71195e29945098a5d1a3e2df416986a311e2341c754897514c2052421e90ec80d322645bb4065805e243c7eb405b9f461a5a026c19f0e62555c16586ce805f364c2d792a51fae3bf425182f90291000e001812500062f340018c01000600bc1d88b79073a21cc52e8a631ab235c463583bf00c2347c9168c0925ce1c24728896c805f000c026839d00b600bc3828abd07d201940488b912e1a2b82032cb5f01b63f843948cfc805f0e7401740618002305a02dc0010006305a026cb7900070004001804d0af6144423084c30cd637bc5398d4d1eaa112c1808551001610cc02d84370026265476f8ac30a1e4fec26b405b8002000c026857b0a221184261866b1bde29cc6a68f5508960c0439285510016189c02d86fb0b860054b25807280b700042bd8511098619ac6f78a731a9a3d542258113002b00042bd85110eba0d5c26b4003809a02ac0008061009a02ac000804d00063014a1d8bf1002a2dca001c04d0006019443a8a5d1a3e016c0179267008d016e000887514c6270452e8d7b192e))) (q (q (ReplayFast.packedGroup 6 0x9436984610866157c00185b900161544009813d03fe39f45168c7b025608944cd8a25103610a2037c31f017a104c4cd88c3257e230454088ff15920bb411392f2804b00340928003001a10cc01281ed00de1d746e088bf0a860b0e40a8c2c80df15ec65782cb0566189c23085e109320e9c2d18c4314e629e44bb898311f2105c34f86a30d563d0c03785430c62287c561831d016e3fa42f741ed83da0a863ae8e9d117e0e9c44c801283db15ec6578437186e1df438482b30c4e11842dc85e1093207b46218a73143a0b0c2a880131f26127c63d8c7908362cdc27c873512c2089c11282a0858711842bd85e109320b720f6c5e109320e7a012c2cb001a0acc313857b08c210cc2af80250eba135c0f6843709ae1d742bd82b31d0e34ec74e8815081a18c41d385a31886183c53991f1071636ac77b41ed8e1230dc6578dc114c20b0c1d584f7188639f44b48a7314f2089c1128313144e23e41aa844d0956237c0f681e30b6619bc78a4025801a15ec16580250bc2118421982b3000612641d38899001615443928c4319ae29e447c84170d3e1a8c7a1850f00de0f043188a52882f370445f84170a85126665782b30abe0c7c05e89e508263a744c0899b0ada451451f860b016e17ba012c00d0566189c2308433000616e421b8025077222640058551002604f46218e7d19ae31ec63c8a73044a289c6fd84298a623e42161c7e10fc61f546578c371a2a22fc1d581ed09f220541c88429058629e42c288f9140510a69168eb91f960ed2041c89900261e9a012c46105660e9c01287d7102e020a1bdc90f1fb613b20e9cfc306f622fc46086ab0851000600081d2835300040d4448b800212a2243c0010d9911e6000869a88e700044d842638002098a09ec001027904ae000812a80b3000402c404580020112168c00105a111be0008c3888db00049a6446b800223b222ec00126f1116e0009156887b00047fc442180025a2220ac0012d3910260009606880b00042c143f180024c8a1f7c00118f90f9e0008fa487270004b75438f80025b321c0c0012db90df600096d086eb000434c437380025aaa1b7c0012c050d9e000937686af000427e435380024ec21a5c00128990d060009506867b0004a4f433b800251a219bc0012a710cd6000948a86670004a7b42fd800250fa15bc001056d0bde00094e885cf0004a4040fb800203ea16fc00115890b5600085da85a7000460942cb80021462160c00117290ace0008510855f00045be429580022d8a13bc00117a109be0008c0c849700045fd422d80022efa0f8c00117c1066e0008404831f000420440d78002204a068c0011809032e0008baa81071c2405e83df188a289473e8e51160e37ec95c82251d050096000870908c214442af83a7063e02f41ef8a251ca237ec95c84f7011a13e448f8967004a020c45283531cfa29cc53691df1282331ca7d818f2b45020e1ef831f0fc6018c7e5867114da4a046888cc7031e3c42012c0010a2211841d383df0abe009403188a506a639f453980d1044e287449840638fc62bd2012c3df063e19c406b9280801b00940068083019651544f28ba108da1a5a01dcd1f1bde310c2a080bd134e35ec52d8a671ab2364c47c8a0921ae3de472184f909da27244f689f112861f940318f13059a19dc0fa97650075020e000800d180a519c04186d3004a2ff45b98ab10bc2032ca2a944517fe00e42c88a7514da29e451b88f90f8a390c7c888ff0aca13dc4a885150c82078c49f40cb99f200040068c0501962dca071c873117e38d452e863928a503861ba824b117a0dc2041c001001a30140128bfd16e62ac400185b917e2020c351865b0eca141a041c001001a3014a338bf1004a2ff45b982b31c12020c2b78532819702f429940c38d46038a041c001180a2ff461b8a5d1a3e3f2c4888ab128aa2ffc5998039117e230401389970d5a08b4b2e400d833600940068bf316ea33e40008c0d1a3e02f46f78a97174500360cd802500061dec4398a5d1ae20efc000877b10e6298c6358a5d1a3e35c4384800d16fa2dc40ea8caf20462a1a006c0010ef621cc52d8a6318d637ec3848e511b2629746bd8d71048e2fec65784f9018600345f080cb1dbe16c42d980830bbd030e3bd887314c631ac6fd87091ca232bc276896914ce23e403183e703e23b42006c77b10e6298c6358dfb0e12394465784f9123a299c47c8a5d1af635c42dc800d07ca089c9ca92051fca0c8c8bf8f12801b1dec4398a6318d637ec3848e51195e13e448e8a5d1af635c42dc83b52aae5594061800d01c20dba061c00116c617843bd887314b6298c6358dfb0e12394427c84f7188e299452e826f10d609dc20c88c1018656aa13bc001172a452c1aa426f80020ed46b889a9063a0c8c0f18b95126211bc7618535093a243205cc00129d2127c05c424f8002303472884f7199213a44e78c13293e08467c98219160d032e38489a924560c8c0008ac517c2032c77e88de8337066c01282110ef621cc52e824d9ae20efc123c77b10e6298c6358dfb14ba4b9c3848d711a3e075453388f9042e4b4c20e8eff10de4d2210bc77b0e1239446fd8a87011a0fb44b7925d12e908460cd8cf9004a2dd41f48d1f017a39545d18899180d07563f188a505961cc20e4c77b10e6298c6358a5d03620f8c8ca41b19a3e) (ReplayFast.packedGroup 6 0x32e495493a512a1037630486bf01b9040eaa280270c12008c3cd8a5d017a29bc2fc94eb0faa1cfc5598ecd0906049a07dc0bd13365ecc47f8ad481bb167470691b7169a258c468402980521a5c06cc3a708822792014c6970051016e5ec8b0717b500a60138023100216e4369871d00b621d452e8a671a3e263447c802915220abc5b38b6d2a8a551c4528f790826355c2a08eff01870af4222402980ce00a43d78a5d1af6330405e8ba300762e6a049c2a31566484202dc0270cf6008c3008ea10d7e016c5598083901a06ac428405b8cf6180487486bf1d42542c2fc402994ba298c05e8c6b17462e5c5cd94eb09f62e92013c029004e15ec02d86a3082d01b6b91854280b7009c2bd84610abe0acc014874900461c7402d84c30cd6189c6f78a7314f225dc47c806d0a8600540a089ee802b0054261405b804e15ec230809313dd009e0138b710496016c0418bc5015319847044083804600a402d8027155a092c5b882cb010602a410f8875102a3564b918198815301ac3c28cbb11a2092c1f48dd51132248c294801b1ab61b5c55d8f568107016c013824b16e22e7c0c3911d10e9016e0418027804e016c35180a9055e09dc43a93bf0cae2974532888b01ba03544d38a1323da1d9485681691aa204da054c6a30cb621d47048a5d1c8e2a4442b8b6a80b7008c01480270d46016c73688bf1a8a0b0202dc0230052009c3a480c30d461e1402d80a88187196c43a888b14ba347c9e68def02962db202dc785197623446ea8899168e14a400d8d5b0dae016c78c40a995ee125445f4027804e030c43a8a5d0d2e347caa380a90cd604f2013c0270187040c15740278052009c34b887514ba35ec68f80a9017a05fa013c0231976234434387851baa2d1c29e801b02ea068c0998e392ef61d0c26e8833004d030659683910cca228a041c24b16e221d452e80bd0d2e2e7a02dc81511e1009e43a818b00461e1406181330d2e21d452e8d1f00be016c5b38b6516ee4ae46228303004e288202dca5d017a2dfc02d8ba480a319842d48ea710ad00a602880c1098615ec041857b056619ac21b846100461e741d38613063e0f7c0148a7314ea4a041118a3701aa4ae461b84e30aa2004c3888f93093e427c21240c180a20364060824b178a2dc40908e088183008c02880d90e3a05140b1826f07720e0c34b400f986e325c0f8834b080a03ec6e291592ad222fc00787530181058e43a8a651426297468f8c9700461c74335883f1416222c45390ad059e058c5ba8e791c8629fc2768ae9123614fc72985c30b9607ccad0416394ba347c933414590ea299c47c8a5d1af6347c5b5827715422f241688c431f9630dc1f483d71c8632bc33784ed15d2246c26482cd03e621e206cc0d902c621d452e8d1f01520a940a2813c82c71ebc43a8a5d1a3e02a409e8453028b5c24033413d84ee02f45cc412b992e1984701885681b32dc412580a5173d014602884610af6024c1d380830af5024e2098d3b0931016e52e8d1f1f96265c01381d307210146028887514ba347c02d8b7116da02a41328e8680b7014443a8a5b1b26024c02d824b04de11b40f880d9154e2264033405b8126014443a8a6711f2298c6358a5d1af6347c6ac80bd00b604ac421819911324cfc1eb956082570d9444c80c5152e37ba02dd545173e051402d409380a221d452e80230f3a123c8a7809301b309bc1a58f9105a5024e68f91b31885016ea758e6a80a30b2c011809300a22da45b88b751dce1dfc52e8a631a3e24446358c371c8632bc04684e912ba273c054805b16ea30dc1b2889916ee4954388821081532dc41578b672a8a15bcaa3405180460b2c0498051049609bc116877f1dce29745318d7b131a24446358c371c8632bc04689670172016c137836511320b4c388824e80a3008c165809300a2067402d8aad03321f4478f405b91321a84182405180460b2c049887514ce23e45318c6b14ba35ec68f80a506ca014444c80c501521244244805b0f3a3d5c7778127063201ec0758902818b2fcc405841f0fa22fd45d988c128f2073440c83e9103630c2054c79d10ea297468f873f00b71f5402d405195322e7c1eb8e0900a22e92049c79d091e180c8bb80a9101a1e94878807b0b320a04b10406f893e0b4a012c49111a1008e04980230ef200340128461000601bc2af82b30a8618c418e81631242002c3928941188638444618d1f0bc6135c300821a80df00342af82b308661184313806f074e009400181ed0d2e135c35882c3117d024e0128003001a008c21984370efa143c30a846105660364313813d00161544009812b188631ec5398a79143a25dc47c80c511fe22fc24f856501260c8422c413d88c20b7406cc2b30abe0f7c0374023801a049400682b30c4e009436984610866157c00185b9027a1d2406c85430c620c743728a4512422a0450e89830f22089405b816300161544392872f145a26244cd84550045058e2af82b324121b9206cc00d000600942af82b308661184313806f074e04f40f684d70da616e4528800b0aa21c946218e7d145a29cc53a8a6d044a266c4bb8a37134623fc2da844b27161a5c35885af254a3f5c530881d01b2058a0f6c601007a060c92341c38b3a1ea402981c30b1e4004ae9413d801a10cc23082b30abe189c03783a71132003421b82b30c4e)) (q (ReplayFast.packedGroup 6 0x23e43f5835908890166052805180ce00a401380cb16ce2a6402c816f00a204f443986011ab2060ca8189208173167418f8de7034a0a52033c029004e1b4c01180670566157c2308437074e0c7c05e83df1336066c09b84131d3a47ec4f284c3254a28fc54093f9088a41bc00984d7019e088c0ca831115920e443f5814305ca199414c828880db130c1598e190895019e014806700da0abc137822d0efe032c4398a5d1af62634bd9920d017247ec175406d80ce01b432a814916ea2d9c5b4877f22450526033806d00520524013416f97461dfc5cb4149814a008c02881038d122b8a033c02900ce040c0784127a1ae12ac23e410380ce009c01188010205019e0138609004620043cd806d0052049c157826f019609dc18f85a905ee0f540338447088a379c0f38311052a285402984bb096e165c00d84790366100412a82332df1049e0138023100201b432a8029024e2dd45b38b6b0b525514aa3897513ca29cc3a58d5912823a5479a816b1691049e052805881f713cc5c140598046200402c406d805201b407d814916ea2da40938b6c829305240b4c26f03e208b40a5c77f11f64a1a0a4c0a5027b2e8c5cd8b97024f4a1c6fb8ee681f701b401480230e3a03ec54882af16ea2d9c5b4877f08260436439912314ba299c77f86651a3e23e40938dc681f701b401480fb05be09bc06582f7045a0c7c3bf887314ba26341c08171241a5ecc74e864302ce0ff427b40fb80da00a408695450052009c0118ea1019e000479a950306924a044b9895b198e2bdc31d86371a8621b45d18a9911a62dfa000c6010baa12448748ea103b21b140008dbd0a4a03ea086c0a500a32e8c54c8b99172e35e43bf805114b903ee3f588290fa60ab4a72406d80da009c011880100521b4c07d80f183e20bdc952406d804e008c400859d0052182403682af16ce2dacaa2866108263a7409e8f0a80db009c30480290046200402c80a500d901660658b990cc20162036c31f10021e6c2ce826f05ee09dc1ea85a900ce52d4223831103ce1bfc34f8f9105a61fac41486ee80cf26746ac894110e61d2c4f240298d2e00a403382b308c20e9c078844b004e01b40a48023021a027418f855f0f0a104c4f28a81102a088c455876c82930acc23083a7017a26042af81490c02261c261414983062b3c634854281e3019c01180270052118403681b905660e9c05e899b063e1e14369813102c603c426b84c30b4e05bc20992bf1d3a05244f2410d85660e9c05e899b0f0a1674086867d0e36104c95f881506225ce2086c06b09860834159814b0ae6112a036c06708c20e9c0118029021a01b20a4d3f915924cf2036c029204a019c1598461017a260401187850292112c0b485432182006c1598461017a260401187851baa135ca9f806c8293019c014846100461e14013813102c603c40a4416999be3d7a0a4c4c309ae169c15980bd13ce143c251899b0da604cc2a8800b082627949fc9413103e0632086d02505660e9c05e899b13020f7c3c287490e3a44dc26b93cb0a86108c8968f5f021a3b342458cb905d205220a5c59d056602f44cd862308263a749fc813d8d3e469a033c69700cd021e12e964c80cf00a401386d300461c740338a91055e2d9c0439545082604f42dc88751fc229745338eff1a3e23e4aa390b10a821b3a09ec41316da0abc5488b6b28ae21d47f08a5d14b6299c77f8c971a3e23e409e90b115d104f66c982af06062db45488b6b09aa515c45c92b31dfa0f2c36f9082810f0abc5b380230f0a1b4c2f08163169221d452d8a67188e23e404387bb03725514a538413088a0bb456a408796ce3cd45b2842325522732033c067010e009c01486d30046551409e814b10ea3f8452e8a5b1ab21f5468f8d7b017a364caa38cc117362e5c5a68a09211a3de420d82231f4e0d1c025886b094613b20a5d5450296008a09ec13d01e332ec33d861905461764846921101e208da0a5c06b027b04cc0528a9917322e6c0a58ba4810f019c0138029004606743c281630d7e08343dd8183025218042ff8875027a131452e8d7b017a2d340438c8082c71834bc2811b159d04f609e8cf880531a5c014414ba8ae21d47f08a5d14b635643ef8d1f117224dc50441458b3a069206ec03b14b900a601480270da603742308437098604dc1d34141988a10ac7e28ad4826f0acc05e899b07be0c7c2af830b130e104c4f288ff088e32e4411855a81f721d453388f914ba347c64b95451fc203ec5488b6b16ea2d9c5b684d52566390c209813681f702f407d40dd81ba00a40138103055e09dc06582f710ea0f541e64103aa8a040c5488b6b16ea2d9c5b684d5082621d477f8fe114ce23e4bd98137a1620a7a081c6d3014a03eeaa28ba315322e6c5cc945710ea016486b8fe114ba299c6ac867512da0b341648d7b11f2132460e81bf1c86156a06ec02900461c7407d954501ba040c5488b6b16ea2d9c5b484130efe21d477f912314ce3f8433988f9024f42c424f8ae8820700a407d80dd02660294aa28ba315322e5c5cc94eb174a016443a8fe10efe1c443398d590fbe24e4252896c81f7019c15740dd81ba2d9c099925513c903760999545004e18242ce86bf0bc21b4c011810301ba51bc07d816b06da12ec25b91b711a2149c34081a32a3e1bfa07dc0bd13020c7ca8180fb171a) (q (ReplayFast.packedGroup 6 0x16401b80510f0a019c230806d074d019e43a8a5b188e019c40a8ecd04262302033c76f1b320914a818f3506e22d941f880fa80a3026c3c2811300a100de01b802280b31e146ea806b0c025e1c01b809b0d8e060c14585f900aa0edc538921e80a3508c0ed40378f0a5d4a000c02900a2000415984610c4e2264012c4370abe0acc2a8800b00261c446218a75146e59bc47a87c523f63e4424f82f10a2a18e427b81e319f5000601480270da6008c38e8001004a05a4033805910ea382452e8661006e0432033cb7516d2052c5b6405987d2016455a8bd9176e21d47048fe114b6199c05a8065165901662dc86d30e3a00de1f488751c123f8452e8a6314ca299c6ac80370cca199c6bd89c11ad623e487a920d1c8613d403889ab13a20e4406e858d059a3c4c5d7834f027208aa01bc3e914ba299c68f8d7b11f23a4c6f78c4307ba47ec72184f50cca250c1838390804b0004014802700461c742678801004a0abc5ba8b6b16da19843589457254a220c557841b083a049a012c801004a0b7c13781f104ee1ac495290d708e622fc20d841d09561d4c27b81e327310096400813701522004369871d17822a8443a8fd7102e0372010c79b0b3a188c0a28a1500a60ea42bf859705c201ec0fd820e800300a402c806900022a441578b7516d22dac3bf866122c225d41f58024800301a4014813d00d2016400081b900a200a4013802300ce0b7c11682770efe16a48b0887514ba299c64b8d7b11f20ecc9068e4309ea13dc4a1896907220f9401080eb0529008601b80211bd5019e04d809d00461e740a4887514ba299468f8d6b2966019c0a18129085e310c1c2838b0faa095c1368e8d1b7a1d1a034c00100a2009c300818300de2dd486f849f00d101be01380010c02060c011806f156a09bcaae8b8d12420c745228d591502033c43982230bb21de40c9406f804e0004300818300b21b1c0dc809d0052008c06d806f045a105414a877f285e29745318a5b118631ac62386b51c86038427b406f80461e741f48e091fc219543ea90e90bb22accb99950b0bf9016601480270046200402c813d16e90166013802310021e6c2ce8001005201bc15782770b520b7c30481b900b2060c14a82c11c1a537418e8a5d0cc6379c4d49061192e0f9438a920d1c86137a037c027004620043cd859d000200a40378b6b0b52198454886090e3a01640c18b4916ca3a54a8a8a5d192e347c2e188a7114638b4080c53f07d62ba2037c02700460004037802881ab04a4217838480df1824400879b0b3a01640c1806f01aa19842d494dd151a25145a540d595422e0c37284191a0501be1f4887312ea198406a40598c121b1c0fc811f0dfe06a402985972b0e055a000c051005201bc0008a91055e2dd45b4877f10e6297468f8e4300b22dac7d9916107d606ba02cc87314c631ac5ba8027113249545bb88bf19a61a7c02c40259c8606ba000c06f0052009c0118025156a09bc09e80012aba21d46ac8920804b01bc2f080510052009c011802505be08b43bf887314ba298c52d8a6514ce35ec6358c471ad623e49068e4323f613d427b894312d2249c075829501c20d94000811504ee16a48b08037072211a41f281e31bcd03868fd920d05be105416088e111860c74080906101c103ae369813107fe036c20a82c104ee4d2418e909303e9009636980230e3a0524012887514ba298c5328a671a3e35ec4e08d6b11f24834a59806716a22eb416885a507d2310c721877f0cca13b40d789ab13a21324166858d069e04e423f40258046180400083e9004a2a745c08419022235643728d0310e500963ce877f12ea3f8432a87d521d217642ea8f5701d60092000c10300010526011813107fe036c2bc8143975a04b43bf8f1e81b7040c049406f8052009c011880100de2dac2d48b75055e2a44028889916ee036c5a495151d2a297468f93051c8613d459640db804e05ac7168b6480df009c011880100a200a403780db027b09bc09bc0a91791036e44c8801099e1c7409b8277052a0b4c74a85a901b61c4452e8a6314b6537449f8c9718d6197c1908323063a171c721920d23f6226c74184511ac104de44c8609027a19842d494dd16ba2a341f48ff3102e251453988c112ee289c20d841d026d04f62ce879b1002182406a8874826f48347c884f70d3e33242fb849d0bae358206acaa114ba299c68f88f91d2637bc6218e4309ea195433287d5165a0e445e58f13278a079cb9b86fe80df009c0118029026220043cd859d0bc205ac50a84bb003604dc0378c07156a09bc5e4955d171a19841f48921063a291478588c1130603540de81a680df04f420a806e827b21d452e8d591a3e3fcc09641378fd64f12096caa115c22e0a086cab5179204ac5ec40b980ca265c0604067992e0eec97d4059893a4b72028c02900a20acc2af8461086e0e9c18f80bd07be266c4f284131502208c222906f09ea4bca028c067037200a4028805905be0abc13782f7063e02e4116877f10e629746bd898d20c2387c096838f2f6648341048167163102e602c82af00a20f5418f8067013a009c011880104ee379c05c82950d8e18240fc811f281a014c21881571f56079202cc0510052009c011871d2a8a01645488b75082604dc5b4877f021904de20980230b3a1e6c4008b6b1f66279453c881524aa) (ReplayFast.packedGroup 6 0x1064398a5d1ae2180433d85d508ce04cc020404b8ada0bb44a8404180725114a76872f0a2500ee35f818306da4e1c0d181331c72147c20740258bc2009401d82df04de032c068824b05820ccc3bd8709064a0eb44398a5d14b626346238d07118232e424f92b91ebe44b404684e7008604144b3893d08ae01048ef93308077009400683db00ba00ec025405d80025c141a2805f0ef6017202fcbf1171614245ac405d87b62fcc5ad856f1101012e00083db004a540c2f088732246297432a8d1f283e371c2a08284804b009413780d104961c243bd887314c631ac6fd80cb10e64ae45318c6b14ba24441b2824f0eca04ca024cd71077e347c5d18b9f17422d346fd92e7003230dc65781f3126a13b41bb4025804a5c144398a5d1a3e00346e383db007200ec099402580020d1400683db004a00ec024877b17e62d6ca9b8d1280931d945f8403b90e625d452e8a630cb6199c6358bf3155a06c45f8402587b60582010c0f71b8d00365d18a99048e2e82001c33100030004092800116f200040308003073a0172001c001004a00841ce800d000601ac01d8025073a000c3a48001157a2f745dd88751c12297452d86671a3e02e405a403b873a003400180012e4613740248f7500d1009634b839d01b900860548bcc8007000409280030ed20082001c00100c20004b77803b00da000c01286d30002302455e8bcd17ba0fa486b887528ae38247f08a5d14ce356433a8d7b11f225b47bc8e4309920b342768c1d2679000e43a800107d200ec5e68abd1812000c38e8365004a1b4c52e8a6314ce347c6bd8911017a31ac47c8e791fe637bc6218ba71c8623fc205867316be22b460e804b117e0b344aa84ed01162ba201dc00100c200045bc805f073a003438e85b9004a1b4c00080932dfe21cc52e8d7b07d20f745318c6b18122f7401d8bbb102e13ea02fc0250c020e74006800105aa024cb7f8a4d10e64f4452e80791a3e15c42be927124710096000812501560094010c06d0042017643a805f1ab20004a788920804b00040128bf701ce000474386a721f65312012c05d0002009202ec00100c200045bc80ab00ba0034594887514ce23e45318c6b14ba35ec1b280a500de230445f80e1030e226406240e18156000443a8a651ad652cc53388f91426297468f8c091366390c26482c680df00047fd94c480bb04c41b280ab001a0004070806f00ba0096030800116f2000401291631c11039e0008bdc80df00046049449177601bc5ee40e1815600049fd96ff10e6297468f857d00c22fdc5bc9267179903760008068818f109c54d409d97ba2d7c29b8b9081373e8c45186611789024e30a833880ef1aec835406d80022de2034c0a5174d00960008bf680430184000c0010ed200843a4802508c2187c1cd8815204a183c22593fd085e1c6a012c0010ed2031c010c00100ee11840cb806d00ee135c21b8461056601a4000876906ca189c04d80210a1e129c01284c30b4e435c049855100161c446218a731b56289c31f90691ac20c84503849e8127130c04e850e804b0374012867b012503763ce87eb10fa2acc3a080e7047a4f1a04dc07708c2000403684d7086e157c15980690da61da400184330b72026c287877d01ba15442e68a2d1449037603b806d09ae06d416e40dba54a04ca04ec09d13ce1b9c099409d8abe0acc05e812b13dd01de00080ed00ee01b45b68b7500d21b4c000876906ca04c404e802116d2129c3bf8ee70ebe01bc53186b91382390c23a409d800204c403b806d16da2dd403486d30ed20d940018b730822026c5b48871094e1d7c0378a630d722704635957708e9026e30c81450f52163c34681c280ef0e74000406980da01a41504075869607c4137822d00df1d7c087406d80021da4036806f07921182037c06d00de0002038c3e31b1501be1bf876880db00040348461032e01a40008769071a0c0400988c1081a414a034c0ab0001014668f919b25722a1a01bc65b178900a64068fd500f500763d78ae88003000401b8029003a135c011c63125490076000801d006e00a40338005004619840288e0921be4a92033c1f1082a4a92011c1310af200165e08faf1705000600e8037000200a4011800500a3133426b81f116da2d4c5e0866129b9008e028800100461e146cc84dd07523dd47c14027a54a07c200ec01d004600040358cbb006e1d24014802711a2062c346809300be019c15984610896135c515854280cf017cb678a5d14b6356468f8c47023201d40aa899700b301cc060401d804600dc000802700a20164217809d00d632ec3c288d11b32097c00e868d03ee0e2c0f08a8880b3008c3d0800080a300040148a51090d00de0338023004e000402c803700a201b4034805f0a8618c415984610896130c18e89ba80d3008c01380010052016401b80510f0a1b1c620805500ce01b41db8a7110ea29745328d591a3e35ec6b594b300d21f543f5880d0ffe07dc0388815108a01bc14b873d055101c60b9887514b6311c6ac88390ede487c066824503ca033c206856b24362484160406980aa01b41db8a7100d22054413806f098a025c2ff8b270b0e42347b9822307a2116c1e98fb3025a2daa037d21f02f6033407e81ab1b5a0792036c42f009101a63c288391e3205ec90f80cd01fa01dc2498a2880cf008c01380010052))))) (q (q (q (ReplayFast.packedGroup 6 0x2e645cd85751741043630a859d25be48e438381f70c6903f600e887481db0004006878f01da03f4086887514ba347c13f87d5037621d452e8d1f04fe1f54b128a6711f2540c165800d21b6209c42e83111ff9043607e80ed001a4a7c08697a7226d04366f990da81fb0004076810d10ea296cb128a651ad6311c006806b2a060d1458994b31a7603f2086ce61001903b6000800d01da21d452e8d1f14a20a4c86d40ed801a133c0358e6110ea29745328d1f1ad6284c08280ed29662944a6c8039114a3d8c0cf8dc7173e54a45d080191cd619bc530881d12b104161a2800082075f5c00040fd90ea296c6238a5d1a3e2f545eb8b8526c6423c95c8eb92336108c95483b514ad03ee2aa800081db0034730887514ca35aca598a5b1b26297468f806b169a2d645ab8b5300ee423c75c919b09b63a1c1c8890f16b9037609880dc81d700041d181d681cf4c6400040dd957a0372070cf772a81037615f8bcc818f23dc13b40c3aee6000205ec0010ef25b52055c755000102a6a13800080bb0afc5a840259cca000200eca5d1a3e026a006c01d00c20074065800d00021abc19e89e4803b00946048001004a0074006871d174e0f6c55e80dd1fea01745e64025803a00340549503004a2e8c5c6832507b62ad405c8c0710ea381c7f083031ab219941774025803a0034055802501731abc00040ab81522dfc06194eb1b1d01763308e06804b21d42098a5d14ce02ac68f88f91b8e34c4906849f018e5ecc85885412cbd007600e81332985007600e8025017a2e8c5e48b8d0186301c02e8bd92f46308ca2b8261103a207c05583031b21017605e802501721b4c2f0805d1995030e00086af001902f60129503026602f46658c471d9a127c3a894eb051a2e3a012c0b9003a009455a8ba32a6e2f241ed80e117b221d4a2b8d5714ba299c055898d11f201dc06140e187b62ad4205813316b6301c74a8fe114ce02ac47c8b2d118223fc4874025804a1de400680b199320002012c025003a21cc52e8c97005604cc4398a6318d629744888d1f192e02e4369801d001a1c7407080b128de435c40b8711160e127c35d94ab29360bd4274831b2566273c56c85170f89009605c86d3001a178409980e10efe00940b795ed13c90386006871d10e6298c635946f01621c44583849f1ca22bfa058d4e3174a2ae405840b9803a003443a8a5d1a3e09fc3ea808b9a1e000200ec001017219eca80800d02fa007443a8a5b188e3334357950316223b3424f95ef29d62e3c0458b5c81bb104c05840c5999a000205cc00d017202a4a8180c50ef20374224848f229e127ca2e40dd800202e43bf81852bda2302062c0b9017b02a4a81800d0e3a230409994eb168a02c205ccba32a6e15245f940a980023334006402b80562a82034c8c1188a1b7c1818b8e804b400c000401d8c021afc012867b21d217642fb85690995003600e800d019627940788068801b00345fe887529c22ac45d08a5d14ce02ac68f88f9015234fa058c8732246297453380ab1a3e23e4054cdc7093e42c42a08ae8801b003455a8ba32a6e0f6c43a8d571fc2299c055806311f223bc222400d8ef621cc3848a6318d655dc52e8d711a3e07541df8a6711f2007400681c900a202a403b8a870157104c77f40a997aa0f6c20988ff04e10296652953e814735c44d48d93012741ec3bd870918d612b41968efd11ca5ecc08e830d0299022e43a8c492a7d01be0008615164501b62118325188e050202ecba3171a108c1928c4729be4aa465c842b12a1007602e80d104de1dec384801d04ee032c16f887314ba298c52d8d7118d65ecc72882f713ca0cf4036939108e204cc2d480c720f6028c4d4406d81a209bc3bd887313ca0cf424f97b314ce23e452e8c9704ee42c409984f514760c5a02ec01d00ba2e840368bc680bb007402e8ba3179201b61ed8e071fc2198407b405d80ba1b4c3bd887314ba35c497383bf001a072407b877b10e629746b887091a3e075452d8e35114a4e441f18b3d08e20e4426c846480bb000c00e805d05be09bc06580d1049609dc3bd887114ce23e4bd992b9186e13e417b801f0f0e2094058406982660cf202fc27f173e0cdc49a8a8e80bb007443a8a5d1a3e00ec021877b1a3e010c126803a808750ec69f403b97e65724ac540258c0219ec2ec803b0ba90076012801d04de0344384877b01960b7c36985e110e629745318a5b18d6311cbd98e5100860b041928aeb1ebe10ac4d482490a01010e00080d10ef621cc5318c6b0e12394406597b314ce23e4300965b0082549c1e982f7031e23fc22282bb1a510106000823b04624d941c3401d800201740128601001a0104b2d80432e0a1c8c15d950300be2ff45c5801d14e6260c7af87511d9900765588d311b8e199c332801d0071017e1ed877b171a0c9443a8a5d14b6347c034404390e629746b883bf14b6311c02e8025001a01042f0804300bd01a672a82288087031c0e4920d171653fc19284231ebe010c830810480bf180402b8b8c80bb00040128601001a0104b2d8183074601743bc83b12e0a1c8c2ce82530476181c00d85bf2dee025202ec87314ba35c41df8a6711f2297468f83db1a62371c2098445088e199c33290b1076a23ba020c001004a1804b2d867b0d7e54042ec85d5001a00ec02083b12e0a167437f971503f9) (ReplayFast.packedGroup 6 0xbdc013822d0f0221cc52d8c4713ca20540178277003e0de405380a10581007e006800701960bdc0688027045a1e040178277003e1b4c4398a5b188e1d2401982c1064a029c036870b273100ce006800701960bdc0688027045a1e040178277003e21cc4f28a5d1ae20b7c01981f1080a3de409982d31c9a0a6a019c001102a102c02a8791074647c49f093db010e21640ef93de803f09dc4398e9d14ce23e452e8d7101a20b7c125834b195e007c14e82c114a20b4c1c98a5f1c9a05741da402f800e032c0688027045a1e044398a5b14ce23e452e8d7105ee003401780a501e2180402b82c10066121a052c0010da6001c06580d1045a1e044398a5b0cf6540414a80a502330034066d7d9000100be65c8e9d01a20b7c12586a3195e007c09982d307260574518802e804f001c17b80cb001a04640138277019a4a940f887750fe23102013c119000e0bdc0068e61004d046600380d1019600343a48119027a0834202887514b6311c07d82c1064a46d4053413d800e032c00689e51d3a2054868834a8233001c065800d024e03ec1608e6106962baa088c203004d03362d480d104961a8c32b887507e62974683870b134e0f0c4d440c98b521a8c32b88751e4e0fca052c2c1014a01b2017c3910dbe291a003c001001a001c064802f10ea297468f80cd179a198451140cd805e21d452e8d1f2b9a0324017887514ce23e452e898d1a3e04ccaa08119174e22845e68c4f0826111447f8447157a0af203ec13d114500be0068007005e121c003807d019200340a480cd10ea3f8452d8c4700020f4c3c2812b052606ec64f823f2a062034a218c8100fe0444812882f07e220e4122949d2e2503366f9827e8193001c03e800d0192033400081bb193e354c1b7855300aa01ec05682e3101d03360a4800d000e00043c5823f264203d457340c9819a001c064800c819b37cc0a480cd2b9905260008007157e0032066c001001a001c03e8785025600bc65d807b01ea1a1c2ee848910ea297468f80cd0472073c748908c819b05e40668a1b03465a6c91e81e12d69051655f8000826f169c14f41198fba303a064c487005f1e140958545165e0322003c007007201f4017870510e6297468f95cc805f001c03e802f19f2038601c8d711a3e22947b183db17421c2c27f406980e60fac060402f800e121c003803900fa01a443a8fe114ba3d8c6b88d1f166600bcad395d1000219542dc870b15e6013423386d30c4100be1ed802e80d3001c01c807d00d214140174069800200343c885e10b72001c01c88731c6a29746b88d1f2b4e22947b197d700d22e84070870b0da60132034c007007221cc52e8d1f114a01a471a40e197422e7c7668af7003219bc40f893480d30f84003803910e629746b895a714b6311c0cf800d0e9203840348b8b29fe01b47e1881d103e19bcb2e406987c221cc52e8d71033e1c2c0269557257214741c8890f00d103860538b8e805f2e5c3c08ba0800f01f40038133001a1c144398a5d1a3e0384aa086550cc22f340228a5b0f5e1d245dd802f17b901160008601283e3a8402285d4800f001c09987af001a2944a818ccb001a1d2462392a5026e2e6a087cb97173227745d04007828a003409987af14a21e445a395031baa006c0dc887514ba296c68f8c47021e32e42d486611f664c1408c8d3f07e21c840034145801a01f400088270f2205646ea92071e3220e416595f7012a09cc135835e806700044138601007a596c0c18f650d66131413482ad04a200ca09ccbad005e2f0209bc0a7170904560008f65104e1e445a38dd51e3220e400d80e91675043e00687491732029c5c140378cc200da076c69f10a1029e19280a680fb003403e806b01da04e443a8a5d1a3e550408a800d00fa03b443a814914ba347caa081371d3a1a7c32a87890296043c1be81a2821f00043ea83730e8212342418241047205e403d407d81da052401c813900fa21d452e8d1f2942043c7b1407d800203b40a281390da201f20a4c0ed029204e443a8a5d1a3e0536aa081150265052e43a8a5d1a3e371c09b4139801a051407684bf027221d20a4c13302920514a8180ed2f99052600681452a0603b425f86031e8632f42b381e10ef220c443993c914b6091462396a8828b00340a0c797020504e652d8c47001a2e9c6628b90826f03b45d3412babf6000208cc87514ba325c68f85c3114e0f6c5cc40ed826e0464076800d0f1e05043ea8139028621d47f08a5d14b60f4c7b183f11a3e311c451812b00021954a81833f193e5c4c08a824511864e4c34f880f1c7203e40d14143800216743119773075e014cb70850d0aa6035a0a0c001026e00340dd8139007221d47f08a5d1ec6347ca6c812b825604f6330970a8257003409b80ed041a043a08bc0010b3a1e3c31183af00a62854a1484bd097204ac0728116827304dc00687490f5e4a7c43a8a5d14b6347c09980b5022a56e209bc001001a03b42ce878f0c2a5ec408c8ecd102a04b49b2823b0632217c16b938929060252096c78f1e3201ba095d025129a006a093c0010b3a1e3c30a8e650cf6056cb2d806f0d8601043918259204a088418c82d70ddd0476000859d0f1e1854bd888271e3201bc04a93652c164e244fd411981f6003208ac66102c9044633e86c308c5043e43a8a5d192e00ac52d8d1f1b8e)) (q (ReplayFast.packedGroup 6 0x2a4c49a828680ef01dc5998a731ab20872048c001068a2f1401780911705024e000834515422f1c5e28b83072e091c5e48091810a37145e04077a8761dec15b406d95422f1c5e2802f17822f2443886a7048e297453288c325ce284c21f841d08360fea028c899000d0126000883900a203940c040318d2e001a017cbc90ef62f1a010cf0500620afa00ec01d10e1007e0008fd324ea30ca003c0070042007cb6f4021803e001c41b8001003e0084b25809104be4f849ed8ea3122e1ddca54802f00c2000400f8007071a57fc382887114ba347c0a680e0805f00047e68ccf08ba051a010c001003e00bc010823f2bc25dcc1a980cf2dfe1d1423380490a46015e5e6947528f9012600f887114ba325c5e682fd0b950086000802f003e2e9c1d88bcd0092148c0108bdc8093007c1d88ba710e2104c53188c318d61a7c0369486805f00041b28131003e02046a98e650da21c1403a802f00ad00863f6887114b6364c5318c6b14ba35c42d38021009101b6000801f18120bec60040658c024f42024c26f01a21c2404940219a3e325c95983b11ae20efc68f8077181201b4600401f8002001c1c6801f2bfe001c024801f00ca02840a88097004a027c1d082d90041028600381510f22183457b869f1ec1027e000879126ea045c7b2814280cb001c0249503003e0b2c15a800100ca001c0a8838d2bfe3414038c0010f2220e478c80e500e20b9ca3140718f2201c4431885b0632045406b4071861e167a032c00702a2021415a405d800215342a5862080a3047c08d82aa8093007c003838d2fb50086010887114ba04cc070402b94660002010c01f0e92043c4388a5d14b6325c68f802b00e2215c5e08bad178e04e4032908f0181007e003838d003e540c010804900a202a40038397043a2dfc5c68a95170a2e2cac28b8314ba298c52d8709014501460008e6502a1012615a8006804300040038151071a012430680210f3a08fc92095fb01de0d8c641836703f603b44614021800e01240a88097004a0e841cb821d16fe2a545c18a5d1a3e215c0104049800e025c028804900b9025e1cb82c080bf0e34054405d800e0e5c1f88b8d17160f9c3bd843880a3001c0408150803f000400f8365000e0e34028826f07420a5473281350a4602a413b822d03e211b4068970510e2435c3af92e30e12298c635853880a3001c1c6805100ba025c02f809f0ef602a403e409f800e0e344388a5d14c631ac05480070742325c0158d1f169a2d4c5ac8b51211e028204bc00100ba014400f8007071a04c409a80a92e0a027c0438096813f000c4388a5d192e00ac52d898d1a3e35c45d18bfd176e2f245ec953707b627948478e5b0b4e22e49598f791b2241ec10282f324b5025e4388a5d14b6298c63589c11c86025c5e38bd7176a22e405340978006390c4c68d1f1ae2001c1c6870925ce394404b841307b63a7405280a7178209c473c8477038e027c1e340a78da63de42b040a59a3e006464b802b175a2ebc050d2b31ef22a1a04bc001173251c45cb84771bbd0176003838d01520004003801f0a46017c04b8001000e007c2918051014221c452e8d71077e0e8402e40a18002000c003852300be1784369887114ba298c6b88c971a3e263463580a105fe0e8413e8e43169a090c38484771cb63a7420983db1cf24d6c04f8951038e0f1a050c1330c121eb4a64836c80a3000400f80071cca333402f8051012f1dec03ec3a116b101460008007003e399402f838d007607440008007071a00ec732867b0086014417f405f87422d6a028c87114c6270436980070742390c5a68b5300ee1792021c0011cca1854591965b04ae08c43918319051d00ee0008e650c02060cb2d804106b6063c18c828f04ae096c449401f803e092c17b803b1a7607c201dc001003e001c1d0829504de0e349fd8309015e4d441168245086a1dfc773809714c612746358da10152034200fc007071a007c01d80010142001c666802f2e0a0d14019c3a1036e2d6a017c00110e229745318a651ab235c468f8c6b14260efc019802f27c6333a00fc0a1000e0e3405280a9000e010cb8293fb0742007c5ab4043806e21c452e8a6314ca35c468f8c6b14260efc131807d008656d43f187e1241a37ec028805e814b0284003808107422d343b28b568143001c1c680a1014a00ee05380a9007629cc6d58e6b01962fcc5e4843b17b1032e3bd874f2cf900ee01d877b0085029e000887114ba347c01d8e6b014e205c02186af28b9029e4388a5d1a3e09fc64b802b14ca284c52d8d9314c631ac6b887090fc61f846fd8e5100be01445ea8bc52a36024e0498f5a814b028400380a500920e845ad8b4d16b22d5c5a883db0ef62a8a024c001000e1e740c44033800e0e84024803316ad02960508007071a4fec05481332e0a03846e640a18002001c66680a100ae0e845a6849b16ad015e0008345199e5c141e9887114ba347c02b40a1800e04cc04087ad07422d6ca738b4c81030204000408790e2297452d8c971b2600ac15f8bc917824a1c5d6402f9a3e2fc45cf8071005d01b68478a8680af03dc4524033a572347c8cd8b5b151a2d6461b813a805f06c45f9401f96b62d644848b50801b0a4c0004007800e0184003800d003e032c08c82c106661202013c4bf0d920e6200fc00701960b7c006874901a2) (q (ReplayFast.packedGroup 6 0x14401c800f0e9200040188011003e0154010887114ba296c7e98d711a3e569c59986670cca0fac026c39100e602d45ed40218f221804bc3810f026a010412c8f191bb608bc148973726ca211c42486fc803f000400380fb02a2522471a8a5d0caa347c03788a500ee09641e980a329b6029439140118062014401c88711fa629746b88d1f2b4e2ccc7d1866700d22fd2007c051001e001c4388a5d1ae2347c1df8b33024200045a88bc700422f22007c053001e0144a22801100ea015c00f8c00802351142dc800102a2522471a8a5d14c6296c6b88d1f18d60efc452819f0086555c0ea873101ea081c105893f00221b4c02685af00b5010e0218bfc80230004a448a5d1ae20efc68f81511c6a5114260866f09a638d4452819f0b7200040ea813b0e62013c1de80f509ca26bc00884cf08f5015e028944500a6003c003807501da015c00e8871003e2a2c5314057a88a007c5fe8bff287a3e42029c00f00020144a22803100a6015c0a88e35009e196c30084c080af01d400f4053a88a00045ff945500fa038a027ce3510e6195452e810b0ba9010e1a88bfe80430e84123401da6ca010a007c0510071000600780610002008400e8031001e2f3441b8f0c8043013c3bc80f10002007401880530e92008400780848003013c0298001001e003403683890e09013e0188001004a013a029c05700a600840078abd18122f744388fd314ba298c1e983eb07da31ac0978f79150e300202bc00f01760ec2029c05d0faa0084007811b010e032c3a280cf08ce015a010c053017a008205dc0c32dfd0086003800f0002014c34b802101b9014e018801d0002003c1b5804f801e037200ec0250003013c01880530176000400e809b0ef229cc2168df0800300040a2804f8062014c05d800f009e20dc07e404f801e014c018804f017600043a48085866a1ebc41b81c4809f014c01880bb00020174042804e80bb001c007813c80a702ec000800f000e017408f813d00a502ee000800f0166592c2069486806f04641e780b28003003c01b8001179a2fdc21d8bdc806f003c003811b027a00da000c0bb0002003c09780c307a65bfc1a084388177046c000c0810002003c1d880dc8003020400783b10bc22f345fb866b10e2222c52e8a5b14ca299c64b8c47142623e485680bb00022e4205dc131072e106446080bb0381000600783b110e2298c63585770a7a30240008c00827b226419a40038006053a000c2fb000104ee0018274815b02b40004139901e000209ac269000102ee00180ba825f5c9c00041238312000208fd5ff0001046e6a98000820f041c0004119999e000208bccb700010456990800081d303a40004095812a0002087d65b000103de0dd800081eb000c45b40f3abc20002078d6d5000103b61a1800081bf531c00040cb92fe0002064d4bb000102de9ed800081674f8400040afa63a0002055c003065d029e64f8000814b03d400040a386c20002050c35d0001026600180de812f0fd4000409387ee0002048c2350001021e11f800080ef08c4000407587460002036c3a5000101761d7800080a700041a2812307a60292027c0fd05b2007201bc001068a048cb829244801f02ac00740218002183407990cf03ba124439d400f800204c4018802105be03440078e6504ee16a401b822d08121e0410092bb28fa21c452e8a5b1ae2311c6c991fb009e025c20a82c1254a230465c80b7013217ba027c0011cca09dc2d485230b6a07c4358833a806f001c007802101da00b644c82d2801f00040108031075e04c4125800f1a0e103420a84191f064d4403a400f8042092c0688031001e10546834021806200dc02980011cca04c401080a301ca0b642d4866110ea37d452e802d10ad00860008e6502620174027806d0cc20082036c0010f2239945c184191b824a9434f80af178101760008e650262148c2da808680a700dc018805d00021ea42ce862300a61434233809f026a3994017866122fa325c52e821c80bb0004732809f026a013e098887114ba298c5338d711a3e31ac47c83bf10ae2f1c5c18bc923f600641cb8216806f00dc027803100ba01b416c804701ca032441f406d809e00c401b805d000e2264053405d80020ebc040925f07a6017416c80b3008d017600384390cb6032c1f74037809e0b2c01881310b6a028c02e80370042028202ec0010146001c2da8fcd199e02041e9931b1fa6017443884390faa298c32d828318d6205446e404f8062013c0008345099e01b404885a901261dec03b808501de1a8c028803901fa4f34b0f87bd13ce14540d08ef281df2f54065cfaf1711024e5f886a32ad501de3bd8bf3171a01dc35183970f5e0f62036c001068a00dc0988093004316a4010404f800200c41a28037099e04c41b285b527f601b40b6804f10ae12144f384cd04f6087c3588efd1e4a0be406584b081db000409a809f082a127c137400f8002092c1a282770b6a4fec137834b1ce6230c52e8a5b14ca106c6c98a13001d03960978bc681c31e440b140af8c1a3d82054c59b0dfd029e001803910e23f4c52e8a5b1ae2347c6238b3307da0faca1d862f06ae0e5c20c87cf0e164cb4aab88b6814b3f4c16c8fe0814700041d787792ece5c12050d70510e229746b883bf14c631ac68f8bc7175a2f145868bc900323ae49ad8caf1bf6) (ReplayFast.packedGroup 6 0x23040328da6800f0024002800301a21e0411680fb003e000414a83a1087a1084125929f10ea0b4c53388f9149600fc2014005800a002400187790002001c007808701ee029c2a980c90022005c640931f00a20dba00bc00f0022001c043800901ee029c2a980c9019e000400696cf14b6311c52e8d1f192e1f5424180170d2e4bec04d833f0039005e0038087001203dc05385530192047c001877905b6045a008c007010e002407b80a70aa60324000806b00aa02b2007c0050012000c000870500a200e40088bcd002e05047f08b3910ea003c0cf866b14ca35aca598c0f17ee0fac01f820d026e2f7200bc0012dbd004600280030e0a00c400b8f210012000c3bc8603097e159a002c0050012000c3bc80871906001c07b87ff019206ac029800101f2037c04987d5024602e40958011284601fc2a786970fde1db454480fc8023001c002800901ee1f54000800d2d9e296c62380870ffe032406780030ef2320c05380b900a6120c0748cb5003a5ed401840058012000c0088031000a003c07d80e500521984016400f807200040a896cf16723f8452e86610cce0fac68f8aa100b22f2a002c03100020024008800314a20544002929f001e0392002c00102a2003c002402f9ef2243a00ec00102a200243a48b5117962f040c88b83007e3de41b4891919720234193932e8023004400e8051005200b61d08b388053000c0008b590f022d3a00ec0110012000407d815100a22ce2008c03100121d2400180010cce196c332801100aa011c01080510072005c0a896cf1fc2296c53283eb1ad652cc02640178012000c3bc81028023196c32a800900061de400080071cc203ec00880ef0c2a1674037812d2f6201dc12c882d0a5a536c0868841058a013c03d4011801203ec08e80ee801300440018007001209bc3bf8061045a02e4083833d082a2302004c0110012005c5e68087006216a4330801d005229cc7d983d301ce19b2014c0011a9a356497d96cf019e03ca00ec0030ef2001c7f581231ac6032200bc009002200040188017003a16a4330802902a25b3c6fa8a5d019e347c85181388053000c3bc80b10021007600184971791005e0188011010e00040038107003a054405180cf002e449c0088007020e02e40048056802f00440038087003a028c0838017006202e400480030ef2195433095eb1fae2f0430480291eae21fcb9b80828053004404380030ef200743a18483091a028c07488d0803b000c3bc8007012e024c01440178002002400880b9010e000c3bc96cf14ba325c68f8057002e229c1e980a3011e1d0a00bc00900ae0d5c33583f8801300440018017003a0024b7f401d808a004200bc01100061de400381150126029409c4011805a000c00b8011005e001c43a8a5d1a3e003c01c93050d2d003e000887514ca35aca598a5d1a3e325c00180070f5e1a5c330885722fa3ecc982800f0a7e1c9c1678ae8802f000c068877b04dd00460018001000e014400b848500225b3c52d8d9300861dec5ad8b8d0a6e1a5a008c01700a2000cb8283b1000e01d4076801d00221a5a016c003000200ca00bc05100065c141d88779000e180c00b802d0b3a043c3038723008201e407680c9012a0a9c110887f04a609e400d850d0ba65c52016c003005a297468f80430ef62ad46038bf3060a00fc75c8019126900b600096ce802f180c0018779000e01d406a80ed003a372400d82cb0b2650242c0885b0886035a001c01700c2005c02f805d0582000c0168785082a3704460869f102a00c47368067049601a66208839010e320202ec05d005b005c03482c104de001c716802c80d3005c137805f04ee000414a8e951c86298c6358a5d06ca01441698711160e127c728841d011a257401885a90572293a02fc01700060114030405d801a000a00bc01700025b7c02f8002802f01a40188051000221cc5328d6b000652cc52e8d1f192e1c740d6801700ba2f2a034c03100a2000c02281ad000221cc5328d6b2966297468f8c0f002f01cc0608b2d002d019640a82451c4101763308fb3260a04048be404580a6001a008c001043e0044022880a80b71804087806480af064441a4053810e1e740458c29101a013e05280c8808b196c7b6401196b62d747c98b56801f16a40bb4003808a003c008827700020a5474a805105a600fc0688a5d1ae239341c98a6711f229946b583a105be001c1dc801f1972230c0ae800309da25a41c881ef2691000e16f81e90396560c0014045801e004400082951d2a01441c98a6318d609bc72882d3007e3e4424f81cd011a257423588e9139238b4583833d14ba24441d082b9018e086201fc41b210500460078061001e00c40088791003e4a9468388c103e211bc12588151072054c78c8134803f10340598414802301440188001001e0a541d0833d10e622fc4788a630d3e1ac463581f108de22d4235400f8022003c4388a5d1a3e01445998d5f0061003e0078051007200fc02280310022000400f8870808b00040038075016e02cc075842f26aa025492280a0807f00fc00880010062014401c81511c6a196c32a800f2ade1a7c7a1804517ed00fe007800700ea02dc0598dc901aa103400d84c7007d007e52d8d93013900460288039002221c47e98a5d1ae2347cad38b33033e00c4332866107d62f2c03983908023)))) (q (q (ReplayFast.packedGroup 5 0x52008c0030002001c18084c30af6154416584330012044cb2586fb1586235440a87791e32012403840078002001c00487850256006c02d84d7002e0044011401b800215ec00885431cda005e0008003002218c42a18009000e1e14216801700161a5c1d380bf08be29b46e340178012057c0034011818a001e000801f000e18c41a680170039001e0008009003e001c26b8d390165001e0008021001200740038011007a18040c18651021e409400d81fd04ce44fc86093f3071617d409a88552abe02449b2402181f6002200fc697000d007600080030af60044225800703e6168c34b8fa30cb64c22003c0010006001c1d380110896004c2098543002e135c6df89811a3e036c3124017801200440a980550041001e00180010af60e9c008844b0026150c0a88395000e4dca009c0cd0011004601280010012004401b80810c621b62008c10500020e9c20982cb0af6002469d84d700565e9c038400f8002001a004c001001e005c00484d70d62226418a40098002000c00780090986005c1dc84370022154400580130e2222fc98288c1089e1adc35a8a7314ea103431884190836353451b938d09ce1f1c22582150156034c97d4009802e014c004401780020e9c00e801181720022007c69700510026000800909ae00b4358800e8013000401680310066007c21b801100121804087804100ea060c0768dc9015e07f49b2973701510046000844b08661c242618011002e150c0a886311b821adc35a8d9500060014330803b0b5213dc27c806300724c1201dced70005005e3048075030637244b240118002000c26186610b5210cc384850f0df6005c008877d22fa3d3c3f187e11a9a082c5398e7901e9003e0078899003d00e64cc8a7280670004018801f086e1e64004c63111320022018c001003e15ec01686a31132003a016c697003f000421b8433003e0364001800109860e9c1ed8709135a19842d48fb3065a0cac38d8e9d14e6208441186b71a9a4bf439c401f80020e9c2098029069a0004002800300520e9c00f80250896104c1ed843708661c240168543017e05441d68af713861adc35a84f900c6199c0f78f0a805b01d401d40298002036200fc001074e15ec3b28133003b000450b401780020222008c0010986588c287400f80020c52004c49f0aa1001e0998374800b00042af40038566000600280610002001414a800900061de40038031008a09dc7b7824b001a0b0420a80671b82230434f881500d1001e00280090006034400f8781045a001c0888007000a002400180d10f0208b407d82c1003e000414a8779024e08340f884051d2a042452d8c471b26) (ReplayFast.packedGroup 4 0x29dc50980151baa12fc868967b102a2b0c62b80272136112a002c001001e150c00280111f5e135a008c0030002003c3188007098600143308009002e228c4608a73102a43446a68010802f000c0008009000e130c002866106ea4a7c37d917d1a9a29cc69882dc801f000c000800709860014330800f00421bec4fb917c80231bec8be400f800200245288374800b000400884d7000a112c009854302a2003c4f780032d7e54fa008c001000a005c0a88543002217843698133001627bc00194111ffe3a744f281c70095005e0008009016e02cc015812905621942002c001000e04c400b84d7003e1bec00981330002000c31885430986169c21985510e4a00743398675000a00645398d4d1282171c194801b12360262002c00500360e4200fc011013e002200ec0010006001439285510986169c2198b3311823704539881f103a1aec203401b800200bc5614017802203840044011800600042198007098600242bd83010cd615440058b3314e629dc50e892f14260054008844b03e63acc371869f0c6603fc00b850f006a04fc1c697db02a1005e00180010af6001c18084c30cd62ccc53b8a13002a004422581f31d661aac0f58a7911f21544000800901f6150c3188ac302a20dec40f8402802b000c00084c30af619ac26b875d1d82)) (q (ReplayFast.packedGroup 2 0x3e0008009000a1e14003800f002618c446088152e6a021c03f400f801e080c004400f80020014004800f102a0034561400f8006000400480050f0a0b2c00383010016130c2bd866b114629dc5098015001e375482a93412e6a218c135807e801f000c0008009000a1e1400383010016130c2bd866b1146) (q (ReplayFast.packedGroup 1 0xc3588dc1001a150a001c6970002000c008800b0aa2004c31880070986003c26b85a7074e02fc1ed8dc713ca29cc5368941198e0f12008c0b90009) (ReplayFast.packedGroup 0 0x60004092400380020014004800f09ae))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h63 h64 h84 h96 h122 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z790 u96 96),Z3746,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨Z1526,(R Z4149 u56 56),Z1526,Z1526⟩,Z2250⟩,⟨⟨(R u7 Z287 7),Z3097,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z989 84),Z3897,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1721,Z2359⟩,⟨⟨Z477,Z3353,Z477,Z477⟩,⟨(R u71 Z1146 71),(R Z3971 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2484⟩,⟨⟨Z625,Z3574,Z625,Z625⟩,⟨(R Z1369 u89 89),Z4065,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z2004 71),Z2661⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z2823 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3782,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1546,Z2266⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3178,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3917,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,Z2383⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨(R u57 Z1225 57),Z3993,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2547⟩,⟨⟨Z656,Z3619,Z656,Z656⟩,⟨(R u32 Z1394 32),Z4083,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2060,(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2887,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3817,Z889,Z889⟩,(R u32 Z1601 32),Z2287⟩,⟨⟨(R u1 Z382 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z3933,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,Z2410⟩,⟨⟨(R Z553 u44 44),Z3467,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1283,Z4009,Z1283,Z1283⟩,(R u6 Z1925 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3656,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1439,Z4113,Z1439,Z1439⟩,Z2135,Z2716⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2909,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z935,Z3861,Z935,Z935⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨Z443,Z3320,Z443,Z443⟩,⟨(R u70 Z1102 70),Z3955,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1820 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z4029,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3713,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1490,Z4130,Z1490,Z1490⟩,Z2170,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2797,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z798 1),Z3756,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1531 u96 96),(R Z4154 u56 56),(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2254⟩,⟨⟨(R u7 Z296 7),(R (R Z3101 u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z994 84),Z3901,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1727,Z2366⟩,⟨⟨Z484,Z3376,Z484,Z484⟩,⟨(R u71 Z1153 71),Z3975,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1849,(R u57 Z2490 57)⟩,⟨⟨(R Z631 u69 69),Z3579,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1373 u123 123),Z4069,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2022,Z2676⟩⟩,⟨⟨⟨Z35,Z2835,Z35,Z35⟩,⟨(R Z866 u20 20),Z3789,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u63 Z1552 63),Z2270⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3921,Z1037,Z1037⟩,Z1758,Z2389⟩,⟨⟨Z519,Z3427,Z519,Z519⟩,⟨(R u57 Z1232 57),Z3997,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1902 u69 69),Z2554⟩,⟨⟨(R u70 Z668 70),Z3629,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u84 Z1409 84),Z4087,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u57 Z2070 57),(R u84 Z2692 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3824,Z913,Z913⟩,(R (R u32 Z1611 32) u64 64),(R Z2300 u61 61)⟩,⟨⟨(R u65 Z399 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3939,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1794,Z2419⟩,⟨⟨Z560,Z3473,Z560,Z560⟩,⟨(R Z1292 u58 58),Z4016,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u7 Z703 7),Z3663,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1452 u61 61),Z4117,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2142 u58 58),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2927 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3866,Z950,Z950⟩,Z1695,Z2340⟩,⟨⟨Z453,Z3324,Z453,Z453⟩,⟨(R u7 Z1116 7),Z3959,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1824 u44 44),Z2464⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,Z4051,Z1328,Z1328⟩,(R u7 Z1976 7),Z2630⟩,⟨⟨(R u32 Z745 32),Z3719,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u32 Z1494 32),Z4135,(R u32 Z1494 32),(R u32 Z1494 32)⟩,(R (R Z2193 u44 44) u59 59),(R Z2779 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z806 1),Z3760,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u32 Z1537 32),Z4159,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2258⟩,⟨⟨(R u71 Z302 71),(R u125 (R u121 Z3136 121) 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z1000 84),Z3907,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1736,Z2371⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,⟨Z1163,Z3983,Z1163,Z1163⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3595,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1378,(R Z4073 u56 56),Z1378,Z1378⟩,Z2042,(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2844,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z873 84),Z3801,(R u84 Z873 84),(R u84 Z873 84)⟩,(R (R Z1582 u96 96) u127 127),Z2274⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3188 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3925,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1769,(R u63 Z2394 63)⟩,⟨⟨Z527,Z3436,Z527,Z527⟩,⟨Z1269,Z4001,Z1269,Z1269⟩,(R u6 Z1912 6),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3637,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u84 Z1416 84),Z4104,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u57 Z2078 57),Z2701⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2899,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z922 u20 20),Z3837,(R Z922 u20 20),(R Z922 u20 20)⟩,(R u1 Z1644 1),(R u125 Z2318 125)⟩,⟨⟨Z424,Z3307,Z424,Z424⟩,⟨(R u70 Z1086 70),Z3943,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,(R Z2434 u127 127)⟩,⟨⟨Z570,Z3491,Z570,Z570⟩,⟨Z1306,Z4021,Z1306,Z1306⟩,(R u70 Z1949 70),Z2601⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1475 u89 89),Z4121,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2158,Z2729⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z981 84),Z3875,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1701,Z2345⟩,⟨⟨Z460,Z3331,Z460,Z460⟩,⟨(R u7 Z1124 7),Z3963,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1828,Z2470⟩,⟨⟨Z607,Z3559,Z607,Z607⟩,⟨(R Z1344 u59 59),Z4055,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),(R Z2643 u113 113)⟩,⟨⟨(R u32 Z755 32),Z3733,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1500,Z4140,Z1500,Z1500⟩,Z2203,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z814,Z3775,Z814,Z814⟩,⟨(R u63 (R u32 Z1541 32) 63),Z4165,(R u63 (R u32 Z1541 32) 63),(R u63 (R u32 Z1541 32) 63)⟩,Z2262⟩,⟨⟨(R u71 Z310 71),(R u125 (R u121 Z3149 121) 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3911,Z1004,Z1004⟩,Z1744,Z2379⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,⟨(R u84 Z1202 84),Z3987,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R Z1875 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z648 6),Z3614,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1385,Z4079,Z1385,Z1385⟩,Z2049,Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2856 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3809,Z880,Z880⟩,(R Z1586 u127 127),Z2278⟩,⟨⟨(R u1 Z373 1),Z3200,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3929,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1775,(R u63 Z2399 63)⟩,⟨⟨Z538,Z3443,Z538,Z538⟩,⟨Z1274,Z4005,Z1274,Z1274⟩,(R u6 Z1920 6),Z2579⟩,⟨⟨Z686,Z3645,Z686,Z686⟩,⟨Z1428,Z4108,Z1428,Z1428⟩,Z2117,Z2707⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2904,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z928 84),Z3854,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u1 Z1653 1),Z2331⟩,⟨⟨Z434,(R (R Z3315 u96 96) u127 127),Z434,Z434⟩,⟨(R u70 Z1095 70),Z3949,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1811,Z2444⟩,⟨⟨Z576,Z3501,Z576,Z576⟩,⟨(R Z1316 u89 89),Z4025,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1958,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3707,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1484 32),Z4126,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R Z2166 u105 105) u122 122),Z2759⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z985 84),Z3879,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1710,Z2353⟩,⟨⟨Z469,Z3339,Z469,Z469⟩,⟨(R u7 Z1130 7),Z3967,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1834,Z2479⟩,⟨⟨Z613,Z3568,Z613,Z613⟩,⟨(R Z1348 u59 59),(R Z4059 u56 56),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1999 71),Z2647⟩,⟨⟨Z772,Z3741,Z772,Z772⟩,⟨Z1514,Z4144,Z1514,Z1514⟩,(R (R Z2219 u105 105) u123 123),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z791 u96 96),Z3749,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R Z1528 u96 96),Z4150,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2251⟩,⟨⟨(R u7 Z293 7),Z3098,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u84 Z990 84),Z3898,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1722,Z2360⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,⟨(R u71 Z1148 71),(R Z3972 u56 56),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1846,Z2485⟩,⟨⟨(R Z627 u69 69),Z3575,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4066,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2005,(R (R Z2672 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z2824 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3784,Z845,Z845⟩,(R u63 Z1547 63),Z2267⟩,⟨⟨Z315,(R (R (R Z3179 u58 58) u61 61) u64 64),Z315,Z315⟩,⟨(R Z1027 u5 5),Z3918,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,(R u63 Z2385 63)⟩,⟨⟨Z512,Z3422,Z512,Z512⟩,⟨(R u57 Z1226 57),Z3994,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,Z2548⟩,⟨⟨(R u70 Z661 70),Z3620,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u84 Z1403 84),Z4084,(R u84 Z1403 84),(R u84 Z1403 84)⟩,Z2061,(R u84 Z2689 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2888,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3818,Z896,Z896⟩,(R u32 Z1608 32),Z2289⟩,⟨⟨(R u1 Z383 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z3934,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,Z2412⟩,⟨⟨Z554,Z3469,Z554,Z554⟩,⟨Z1286,Z4010,Z1286,Z1286⟩,(R u70 Z1935 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3658,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1440,Z4114,Z1440,Z1440⟩,(R (R Z2138 u44 44) u58 58),Z2719⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2910,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3862,Z937,Z937⟩,(R u65 Z1679 65),Z2336⟩,⟨⟨Z446,Z3321,Z446,Z446⟩,⟨(R u70 Z1103 70),Z3956,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1821 u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨(R Z1321 u122 122),Z4030,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3715,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1491,Z4132,Z1491,Z1491⟩,Z2183,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z800 1),Z3757,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1533 u96 96),Z4155,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2255⟩,⟨⟨(R u7 Z297 7),(R (R Z3102 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u84 Z995 84),Z3902,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1730,Z2367⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,⟨(R u71 Z1155 71),Z3976,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1850,(R u57 Z2493 57)⟩,⟨⟨Z633,Z3589,Z633,Z633⟩,⟨(R (R Z1374 u89 89) u123 123),Z4070,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2034 u56 56),(R u84 Z2677 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2836,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z868 u20 20),Z3791,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u63 Z1553 63),Z2271⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3922,Z1041,Z1041⟩,Z1760,(R u63 Z2390 63)⟩,⟨⟨Z521,Z3432,Z521,Z521⟩,⟨(R u57 Z1234 57),Z3998,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1903 u69 69),Z2557⟩,⟨⟨(R u70 Z670 70),Z3632,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u84 Z1410 84),Z4088,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u57 Z2072 57),(R u84 Z2693 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3830,Z916,Z916⟩,(R (R u32 Z1612 32) u64 64),(R Z2301 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3301,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3940,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1795,Z2421⟩,⟨⟨Z565,Z3481,Z565,Z565⟩,⟨(R Z1293 u58 58),Z4017,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2595⟩,⟨⟨(R u7 Z704 7),Z3665,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1453 u61 61),Z4118,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2143 u44 44) u58 58),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2928 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z978 84),Z3868,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1696,Z2341⟩,⟨⟨Z454,Z3325,Z454,Z454⟩,⟨(R u7 Z1118 7),Z3960,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1825 u44 44),Z2465⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1334,Z4052,Z1334,Z1334⟩,(R u7 Z1977 7),Z2639⟩,⟨⟨Z746,Z3721,Z746,Z746⟩,⟨(R u32 Z1496 32),(R Z4136 u56 56),(R u32 Z1496 32),(R u32 Z1496 32)⟩,(R (R Z2194 u44 44) u59 59),Z2780⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2804,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z808 1),Z3762,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u63 (R u32 Z1538 32) 63),Z4160,(R u63 (R u32 Z1538 32) 63),(R u63 (R u32 Z1538 32) 63)⟩,Z2259⟩,⟨⟨(R u71 Z303 71),(R u125 (R u121 Z3137 121) 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u84 Z1001 84),Z3908,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1741,Z2372⟩,⟨⟨Z498,Z3385,Z498,Z498⟩,⟨(R (R Z1186 u20 20) u56 56),Z3984,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1866,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3596,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1379,Z4074,Z1379,Z1379⟩,Z2043,Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2845,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z875 84),Z3803,(R u84 Z875 84),(R u84 Z875 84)⟩,(R (R Z1583 u96 96) u127 127),Z2275⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3192 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3926,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1771,Z2395⟩,⟨⟨Z528,Z3437,Z528,Z528⟩,⟨Z1270,Z4002,Z1270,Z1270⟩,(R u6 Z1914 6),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3641,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,(R u57 Z2080 57),Z2703⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2901,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z924,Z3839,Z924,Z924⟩,(R u1 Z1647 1),(R Z2324 u105 105)⟩,⟨⟨Z425,(R (R Z3312 u96 96) u127 127),Z425,Z425⟩,⟨(R u70 Z1089 70),Z3944,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1802,Z2435⟩,⟨⟨Z572,Z3495,Z572,Z572⟩,⟨Z1307,Z4022,Z1307,Z1307⟩,(R u70 Z1950 70),Z2606⟩,⟨⟨(R u71 Z717 71),Z3690,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1481,Z4123,Z1481,Z1481⟩,Z2161,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z982 84),Z3876,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1704,Z2346⟩,⟨⟨Z463,Z3333,Z463,Z463⟩,⟨(R u7 Z1126 7),Z3964,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1829,Z2471⟩,⟨⟨Z609,Z3563,Z609,Z609⟩,⟨(R Z1345 u59 59),Z4056,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1993 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u32 Z758 32),Z3735,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1506,Z4141,Z1506,Z1506⟩,Z2205,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2819,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3776,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 (R u32 Z1543 32) 63),Z2263⟩,⟨⟨(R u71 Z311 71),(R u125 (R u121 Z3150 121) 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,Z1745,Z2380⟩,⟨⟨Z504,Z3412,Z504,Z504⟩,⟨(R Z1213 u96 96),Z3988,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1876 u5 5),Z2511⟩,⟨⟨(R u6 Z650 6),Z3615,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1387 32),Z4080,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2051,Z2685⟩⟩,⟨⟨⟨Z88,(R Z2857 u127 127),Z88,Z88⟩,⟨(R u84 Z882 84),Z3810,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u32 Z1588 32),Z2280⟩,⟨⟨(R u1 Z376 1),(R Z3210 u122 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3930,Z1057,Z1057⟩,Z1777,(R u63 Z2401 63)⟩,⟨⟨(R Z550 u44 44),Z3445,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1275,Z4006,Z1275,Z1275⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨(R u7 Z688 7),Z3647,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1430,(R Z4109 u56 56),Z1430,Z1430⟩,Z2122,Z2710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2906,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z929 84),Z3858,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u1 Z1656 1),Z2332⟩,⟨⟨Z437,Z3317,Z437,Z437⟩,⟨(R u70 Z1097 70),Z3950,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1812,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z577,Z3503,Z577,Z577⟩,⟨(R (R Z1317 u89 89) u122 122),Z4026,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1962 7),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3708,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 Z1485 32),Z4127,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R (R Z2167 u105 105) u122 122),Z2760⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z986 84),Z3881,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1715,Z2356⟩,⟨⟨Z472,Z3341,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3968,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,Z2481⟩,⟨⟨Z618,Z3569,Z618,Z618⟩,⟨Z1354,Z4060,Z1354,Z1354⟩,(R u71 Z2000 71),Z2649⟩,⟨⟨Z778,Z3742,Z778,Z778⟩,⟨Z1516,Z4145,Z1516,Z1516⟩,(R (R Z2220 u105 105) u123 123),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z792,Z3750,Z792,Z792⟩,⟨(R Z1529 u96 96),Z4151,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2252⟩,⟨⟨(R u7 Z294 7),(R (R Z3099 u122 122) u123 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u84 Z992 84),Z3899,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1724,Z2361⟩,⟨⟨Z480,Z3373,Z480,Z480⟩,⟨(R u71 Z1150 71),Z3973,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1847,Z2486⟩,⟨⟨(R Z628 u69 69),Z3577,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4067,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2011,Z2674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2829 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3786,Z854,Z854⟩,(R u63 Z1549 63),Z2268⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z3919,Z1031,Z1031⟩,Z1752,Z2387⟩,⟨⟨Z513,Z3424,Z513,Z513⟩,⟨(R u57 Z1229 57),Z3995,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),Z2551⟩,⟨⟨(R u70 Z664 70),Z3623,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,Z4085,Z1404,Z1404⟩,Z2063,Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2889,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3820,Z898,Z898⟩,(R (R u32 Z1609 32) u64 64),(R Z2297 u61 61)⟩,⟨⟨(R u1 Z386 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3935,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,Z2413⟩,⟨⟨Z556,Z3470,Z556,Z556⟩,⟨Z1290,Z4011,Z1290,Z1290⟩,(R u70 Z1938 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3660,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1450 u61 61),Z4115,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2140 u44 44) u58 58),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2911,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3863,Z939,Z939⟩,(R (R Z1687 u105 105) u113 113),Z2337⟩,⟨⟨Z450,Z3322,Z450,Z450⟩,⟨Z1105,Z3957,Z1105,Z1105⟩,Z1822,Z2462⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨Z1322,Z4048,Z1322,Z1322⟩,(R u7 Z1973 7),Z2626⟩,⟨⟨Z735,Z3716,Z735,Z735⟩,⟨(R u32 Z1492 32),Z4133,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2188,(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z3758,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1534,Z4156,Z1534,Z1534⟩,Z2256⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3103 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z998 84),Z3903,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1731,Z2368⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,⟨(R u71 Z1156 71),Z3979,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1851,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z3591,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4071,Z1375,Z1375⟩,(R Z2035 u56 56),Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2838,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z871 u20 20),Z3792,(R Z871 u20 20),(R Z871 u20 20)⟩,Z1571,Z2272⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u125 Z3186 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,Z3923,Z1043,Z1043⟩,Z1763,(R u63 Z2392 63)⟩,⟨⟨Z522,Z3433,Z522,Z522⟩,⟨(R u57 Z1235 57),Z3999,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1904 u69 69),Z2560⟩,⟨⟨(R u70 Z673 70),Z3633,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1411,Z4102,Z1411,Z1411⟩,(R u57 Z2074 57),Z2694⟩⟩,⟨⟨⟨Z141,Z2897,Z141,Z141⟩,⟨(R Z919 u20 20),Z3833,(R Z919 u20 20),(R Z919 u20 20)⟩,(R (R u32 Z1613 32) u64 64),(R Z2302 u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3302,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z3941,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,(R Z2432 u127 127)⟩,⟨⟨Z568,Z3488,Z568,Z568⟩,⟨(R Z1294 u58 58),Z4018,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2598⟩,⟨⟨(R u7 Z706 7),Z3668,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1454 u61 61),(R Z4119 u56 56),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2154,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z979 84),Z3873,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1698,Z2342⟩,⟨⟨Z457,Z3327,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3961,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1826,Z2467⟩,⟨⟨(R Z605 u5 5),Z3547,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1336,Z4053,Z1336,Z1336⟩,(R u7 Z1978 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u32 Z749 32),Z3722,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R u32 Z1497 32),Z4137,(R u32 Z1497 32),(R u32 Z1497 32)⟩,(R (R Z2195 u44 44) u59 59),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z809 1),Z3763,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u32 Z1539 32),(R Z4162 u56 56),(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2260⟩,⟨⟨(R u71 Z308 71),(R u125 (R u121 Z3138 121) 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u84 Z1002 84),Z3909,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1742,Z2374⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,⟨Z1193,Z3985,Z1193,Z1193⟩,Z1869,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1381 32),Z4075,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2045,(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2853 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3805,Z876,Z876⟩,(R (R Z1584 u96 96) u127 127),Z2276⟩,⟨⟨Z368,(R u125 Z3194 125),Z368,Z368⟩,⟨(R Z1054 u69 69),Z3927,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1773,(R u63 Z2396 63)⟩,⟨⟨Z532,Z3439,Z532,Z532⟩,⟨Z1271,Z4003,Z1271,Z1271⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3642,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u84 Z1421 84),Z4106,(R u84 Z1421 84),(R u84 Z1421 84)⟩,(R u57 Z2081 57),Z2704⟩⟩,⟨⟨⟨Z189,Z2902,Z189,Z189⟩,⟨(R u84 Z925 84),Z3840,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u1 Z1649 1),Z2329⟩,⟨⟨Z431,(R (R Z3313 u96 96) u127 127),Z431,Z431⟩,⟨(R u70 Z1091 70),Z3947,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,Z2437⟩,⟨⟨Z574,Z3498,Z574,Z574⟩,⟨Z1309,Z4023,Z1309,Z1309⟩,(R u70 Z1951 70),Z2607⟩,⟨⟨(R u71 Z720 71),Z3692,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1482 32),Z4124,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R Z2164 u105 105) u122 122),Z2753⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z983 84),Z3877,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1705,Z2348⟩,⟨⟨Z466,Z3335,Z466,Z466⟩,⟨(R u7 Z1127 7),Z3965,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,Z2472⟩,⟨⟨Z610,Z3564,Z610,Z610⟩,⟨(R Z1346 u59 59),Z4057,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1994 71),(R Z2645 u123 123)⟩,⟨⟨Z761,Z3737,Z761,Z761⟩,⟨Z1512,Z4142,Z1512,Z1512⟩,Z2214,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2820 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3778,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 (R u32 Z1544 32) 63),Z2264⟩,⟨⟨(R u71 Z312 71),(R (R u125 Z3155 125) u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3915,Z1019,Z1019⟩,Z1746,Z2381⟩,⟨⟨Z506,Z3413,Z506,Z506⟩,⟨(R u57 Z1220 57),Z3991,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1879,Z2541⟩,⟨⟨(R u6 Z651 6),Z3616,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1388 32),Z4081,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2054,(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2858 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z884 84),Z3811,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u32 Z1590 32),Z2281⟩,⟨⟨(R u1 Z377 1),(R u63 Z3231 63),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),(R Z3931 u56 56),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1778,Z2404⟩,⟨⟨(R Z551 u44 44),Z3446,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1277,(R Z4007 u56 56),Z1277,Z1277⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨(R u7 Z691 7),Z3651,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1431,Z4110,Z1431,Z1431⟩,Z2124,Z2712⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2907,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z931 84),Z3859,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1661,Z2333⟩,⟨⟨Z440,Z3318,Z440,Z440⟩,⟨(R u70 Z1099 70),Z3951,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1815,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z578,Z3505,Z578,Z578⟩,⟨(R (R Z1318 u89 89) u122 122),Z4027,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2617⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1487,(R Z4128 u56 56),Z1487,Z1487⟩,(R (R Z2168 u105 105) u122 122),Z2761⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3095,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z987 84),Z3895,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1716,Z2357⟩,⟨⟨Z473,Z3351,Z473,Z473⟩,⟨(R u71 Z1142 71),Z3969,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,Z2482⟩,⟨⟨Z619,Z3570,Z619,Z619⟩,⟨Z1356,Z4061,Z1356,Z1356⟩,(R u71 Z2002 71),Z2650⟩,⟨⟨(R Z786 u96 96),Z3743,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1517,Z4147,Z1517,Z1517⟩,(R Z2221 u123 123),Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2796,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z795 1),Z3754,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1530 u96 96),Z4153,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2253⟩,⟨⟨(R u7 Z295 7),(R (R Z3100 u122 122) u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z993 84),Z3900,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1725,Z2362⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,⟨(R u71 Z1152 71),Z3974,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1848,Z2487⟩,⟨⟨(R Z630 u69 69),Z3578,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4068,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2016,Z2675⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3787,Z863,Z863⟩,(R u63 Z1550 63),Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3920,Z1035,Z1035⟩,Z1754,(R u63 Z2388 63)⟩,⟨⟨Z516,Z3425,Z516,Z516⟩,⟨(R u57 Z1231 57),Z3996,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2553⟩,⟨⟨(R u70 Z667 70),Z3627,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1405,(R Z4086 u56 56),Z1405,Z1405⟩,(R u57 Z2067 57),(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2894,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3823,Z911,Z911⟩,(R (R u32 Z1610 32) u64 64),(R Z2299 u61 61)⟩,⟨⟨(R u65 Z396 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3936,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,Z2415⟩,⟨⟨Z557,Z3472,Z557,Z557⟩,⟨(R Z1291 u58 58),Z4012,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3661,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1451 u61 61),Z4116,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2141 u44 44) u58 58),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2926 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3864,Z942,Z942⟩,Z1693,Z2339⟩,⟨⟨Z451,Z3323,Z451,Z451⟩,⟨Z1110,Z3958,Z1110,Z1110⟩,(R Z1823 u44 44),Z2463⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨Z1327,Z4049,Z1327,Z1327⟩,(R u7 Z1974 7),Z2627⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,⟨(R u32 Z1493 32),Z4134,(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R (R Z2191 u44 44) u59 59),(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2802,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z3759,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u32 Z1535 32),(R Z4158 u56 56),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2257⟩,⟨⟨(R u71 Z301 71),(R Z3104 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z999 84),Z3904,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1733,Z2369⟩,⟨⟨Z495,Z3382,Z495,Z495⟩,⟨Z1158,Z3980,Z1158,Z1158⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3593,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1376 32),Z4072,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2038,Z2679⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2839,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z872 84),Z3793,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1572,Z2273⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u125 Z3187 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3924,Z1048,Z1048⟩,Z1768,Z2393⟩,⟨⟨Z526,Z3434,Z526,Z526⟩,⟨Z1237,Z4000,Z1237,Z1237⟩,Z1905,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3635,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u84 Z1415 84),Z4103,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u57 Z2076 57),Z2700⟩⟩,⟨⟨⟨(R Z162 u20 20),Z2898,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z921 u20 20),Z3835,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1640,(R u125 Z2305 125)⟩,⟨⟨Z421,Z3304,Z421,Z421⟩,⟨(R u6 Z1077 6),Z3942,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R Z2433 u127 127)⟩,⟨⟨Z569,Z3489,Z569,Z569⟩,⟨(R Z1295 u58 58),Z4020,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2600⟩,⟨⟨Z709,Z3670,Z709,Z709⟩,⟨(R u125 Z1458 125),Z4120,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2156,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3052,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z980 84),Z3874,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1699,Z2343⟩,⟨⟨Z459,Z3328,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3962,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1827,Z2469⟩,⟨⟨(R Z606 u5 5),Z3550,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1339,Z4054,Z1339,Z1339⟩,(R u71 Z1988 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u32 Z751 32),Z3724,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1499,Z4138,Z1499,Z1499⟩,(R Z2196 u59 59),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z2817 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z811 1),Z3774,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u32 Z1540 32),(R Z4163 u56 56),(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2261⟩,⟨⟨(R u71 Z309 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u84 Z1003 84),Z3910,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1743,Z2377⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,⟨(R u84 Z1196 84),Z3986,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R Z1874 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1382 32),Z4078,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2048,(R u84 Z2683 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2854 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3806,Z878,Z878⟩,(R (R Z1585 u96 96) u127 127),Z2277⟩,⟨⟨(R u1 Z370 1),Z3198,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z3928,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1774,(R u63 Z2398 63)⟩,⟨⟨Z533,Z3441,Z533,Z533⟩,⟨Z1272,Z4004,Z1272,Z1272⟩,(R u6 Z1918 6),(R Z2567 u58 58)⟩,⟨⟨Z682,Z3644,Z682,Z682⟩,⟨(R Z1424 u96 96),Z4107,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R u57 Z2083 57),Z2706⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2903,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z926 84),Z3841,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u1 Z1650 1),Z2330⟩,⟨⟨Z433,(R (R Z3314 u96 96) u127 127),Z433,Z433⟩,⟨(R u70 Z1093 70),Z3948,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1805,Z2439⟩,⟨⟨Z575,Z3500,Z575,Z575⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,Z1952,Z2613⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1483 32),Z4125,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R Z2165 u105 105),Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z984 84),Z3878,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1707,Z2351⟩,⟨⟨Z468,Z3337,Z468,Z468⟩,⟨(R u7 Z1129 7),Z3966,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1832,Z2473⟩,⟨⟨Z612,Z3566,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4058,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z769,Z3739,Z769,Z769⟩,⟨Z1513,(R Z4143 u56 56),Z1513,Z1513⟩,(R (R Z2217 u105 105) u123 123),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2821 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3780,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,Z2265⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3916,Z1022,Z1022⟩,Z1748,Z2382⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨(R u57 Z1223 57),Z3992,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2545⟩,⟨⟨(R u6 Z653 6),Z3618,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4082,Z1391,Z1391⟩,Z2059,Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z886 84),Z3816,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u32 Z1593 32),Z2283⟩,⟨⟨(R u1 Z379 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),(R Z3932 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1780,Z2409⟩,⟨⟨(R Z552 u44 44),Z3452,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1281,(R Z4008 u56 56),Z1281,Z1281⟩,(R u6 Z1924 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3653,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1436,Z4111,Z1436,Z1436⟩,Z2126,Z2713⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2908,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z933 84),Z3860,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨Z442,Z3319,Z442,Z442⟩,⟨(R u70 Z1100 70),Z3952,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1818,(R Z2459 u64 64)⟩,⟨⟨Z579,Z3517,Z579,Z579⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4028 u56 56),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3712,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1488,Z4129,Z1488,Z1488⟩,(R Z2169 u122 122),Z2762⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3096,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z988 84),Z3896,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1718,Z2358⟩,⟨⟨Z474,Z3352,Z474,Z474⟩,⟨(R u71 Z1144 71),Z3970,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1838,Z2483⟩,⟨⟨Z622,Z3572,Z622,Z622⟩,⟨Z1365,Z4063,Z1365,Z1365⟩,(R u71 Z2003 71),Z2655⟩,⟨⟨(R Z789 u96 96),Z3745,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,(R (R Z2222 u105 105) u123 123),Z2791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
