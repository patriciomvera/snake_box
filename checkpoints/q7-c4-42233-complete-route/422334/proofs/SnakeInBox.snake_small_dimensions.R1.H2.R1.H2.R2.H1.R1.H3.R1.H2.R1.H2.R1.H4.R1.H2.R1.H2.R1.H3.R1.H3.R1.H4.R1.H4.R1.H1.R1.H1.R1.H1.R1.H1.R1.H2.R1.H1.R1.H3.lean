import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1825122 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 15906218155) (lf 123709085573325) (lf 61030076833839)) (node (node (lf 47830433718291) (lf 1753174) (lf 47830433718291) (lf 47830433718291)) (lf 12752044182) (lf 14967070923) (lf 1720444884563640414)) (node (lf 1302559) (lf 69823216705567) (lf 9371950412022486253726) (lf 3522847)) (node (lf 125906229502117) (lf 1663051) (lf 15638241449) (lf 3424599))) (node (node (node (lf 1679517) (lf 1376296) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 12544308438262711230532) (lf 140203773452463)) (node (node (lf 84628054252200188107210772) (lf 138552693194836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015911211163) (lf 68725987057693) (lf 1974497)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 6778806307) (lf 3277107)) (node (lf 15503515811) (lf 981897982156300482) (lf 130857723322538) (lf 3195235))) (node (node (node (lf 3422740499) (lf 119858847760436) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 12618104422856248573974) (lf 13577312604388730732592)) (node (node (lf 10404368998033204142098) (lf 139652607492186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977629) (lf 9298167940976408625308) (lf 3514795)) (node (lf 123705863938201) (lf 6644359235) (lf 130307766132901) (lf 3375425)) (node (lf 128104447385737) (lf 14027432133) (lf 68726792429645) (lf 3309933))) (node (node (node (lf 46732801155093) (lf 128655343566906) (lf 46732801155093) (lf 46732801155093)) (lf 93089501971846011145191444) (lf 15101272279) (lf 8523800663)) (node (node (lf 6241394717) (lf 131957099724906) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 69825364418591) (lf 3293455)) (node (lf 55528088969251) (lf 125908377247941) (lf 130857454854310) (lf 3195211)) (node (lf 129204361715875) (lf 7449862223) (lf 9298240007368016167084) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1761493) (lf 69826438291503)) (node (node (lf 10268893331) (lf 1884262) (lf 10268893331) (lf 10268893331)) (lf 35737953443865) (lf 1810525) (lf 14093884494345342271550)) (node (lf 6375612447) (lf 12953575583) (lf 53332689952801) (lf 3227943)) (node (lf 1026919682631073957) (lf 50033081278531) (lf 61030211084363) (lf 3359067))) (node (node (node (lf 647199) (lf 123156577386536) (lf 647199) (lf 647199)) (lf 12819243183) (lf 14564368581) (lf 9372026984762097385646)) (node (node (lf 119307280507017) (lf 125358687682646) (lf 119307280507017) (lf 119307280507017)) (lf 104466155389082) (lf 123709890977997) (lf 3162371)) (node (lf 1318945) (lf 11806208974138999439392) (lf 7181459523) (lf 3473717)) (node (lf 26940786663461) (lf 5436448843) (lf 62129722712165) (lf 3457381))) (node (node (node (lf 10403094675) (lf 128654940913716) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681343016) (lf 14967038151) (lf 958515)) (node (node (lf 120409073901723) (lf 131956428636256) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 69825498701915) (lf 3227913)) (node (lf 2617548835) (lf 13624713411) (lf 127558718357668) (lf 3522881)) (node (lf 1044931881915941000) (lf 15906611405) (lf 132507057873101) (lf 3408241))) (node (node (node (lf 99516071190675) (lf 1572928) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025196665124454420) (lf 15101272217) (lf 2072701)) (node (node (lf 85837127663781805736280084) (lf 139654083887216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401697964) (lf 123710025162959) (lf 3195157)) (node (lf 55528894308389) (lf 125358554316997) (lf 62129454243941) (lf 3457359)) (node (lf 1053937981860438178) (lf 13893198023) (lf 1957999) (lf 3441021)))) (node (node (node (node (lf 17717067785) (lf 125354526933016) (lf 17717067785) (lf 17717067785)) (lf 3288719403) (lf 1794263) (lf 132507192058063)) (node (node (lf 14429642899) (lf 2080894) (lf 14429642899) (lf 14429642899)) (lf 33539064487979) (lf 68725718605909) (lf 140203706269886)) (node (lf 4228112407) (lf 17114325179) (lf 12986944728738600517664) (lf 3162411)) (node (lf 56628003266595) (lf 12175328513094859710530) (lf 61030076801067) (lf 3318163))) (node (node (node (lf 1695903) (lf 131952670539816) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14295802005) (lf 62129856946225)) (node (node (lf 972865490711134344) (lf 138552827412566) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738222026781) (lf 139103053766861) (lf 3227907)) (node (lf 53328528777241) (lf 12953575585) (lf 59930162520133) (lf 3391803)) (node (lf 57728185999397) (lf 6241787981) (lf 59930565189709) (lf 3424615))) (node (node (node (lf 1269907) (lf 105565599039546) (lf 1269907) (lf 1269907)) (lf 3557187619) (lf 999917878962077846) (lf 1666396741098553394)) (node (node (lf 981886983818403986) (lf 128658162139236) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187757) (lf 53332690001951) (lf 3244301)) (node (lf 3422904355) (lf 1663171) (lf 61029808365639) (lf 3195205)) (node (lf 58827831894059) (lf 5436465223) (lf 130307900350637) (lf 3506545))) (node (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 12617949332) (lf 52233044189211) (lf 1711436585126035516)) (node (lf 14832345243) (lf 9298023808193998979228) (lf 140202699612367) (lf 3277079)) (node (lf 99517145063587) (lf 1468220762757849154) (lf 132506789404901) (lf 3375445)) (node (lf 3020251173) (lf 16040714439) (lf 62129856929839) (lf 3359103)))) (node (node (node (node (lf 630813) (lf 138548666662936) (lf 630813) (lf 630813)) (lf 3154468903) (lf 1794195) (lf 131407411994799)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 11584825526706189451290) (lf 53332555767885) (lf 2089153)) (node (lf 10805829783) (lf 17114325151) (lf 8302034753247350751392) (lf 3309867)) (node (lf 11745435815) (lf 129207314784459) (lf 131407546245323) (lf 3490145))) (node (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 12618104422856315822150) (lf 13577312605488510992464)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 139103053717709) (lf 3350935)) (node (lf 10625756950164884652056) (lf 4765294659) (lf 107598382910851810972958756) (lf 3277117)) (node (lf 89464347826477860678582280) (lf 7315628109) (lf 62129722662989) (lf 3441003))) (node (node (node (lf 29139004465171) (lf 119859250413626) (lf 29139004465171) (lf 29139004465171)) (lf 11289668610479358230546) (lf 53332287348761) (lf 7852564565)) (node (node (lf 1946378261) (lf 128658296356966) (lf 1946378261) (lf 1946378261)) (lf 139100906021045) (lf 52232909938719) (lf 3162383)) (node (lf 11476983971) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3211591)) (node (lf 102815948431523) (lf 6375989323) (lf 132507057823917) (lf 3506547))) (node (node (node (lf 954848893111279762) (lf 131954281152576) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819161239) (lf 1558297154291458074) (lf 16980353213)) (node (lf 12684861589) (lf 69823350956091) (lf 9371954918371161194702) (lf 3195163)) (node (lf 125906229436579) (lf 127008023109831) (lf 132506789404841) (lf 3490133)) (node (lf 7315365933) (lf 62128917192783) (lf 69826572574799) (lf 3473791))))) (node (node (node (node (node (lf 548883) (lf 102264782405656) (lf 548883) (lf 548883)) (lf 11879686309) (lf 131955422773452) (lf 69826438324303)) (node (node (lf 47830836387863) (lf 1785946) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542185) (lf 14967070875) (lf 1720444884563640382)) (node (lf 2214846491) (lf 11732417495893935505438) (lf 1843297) (lf 3178785)) (node (lf 810742502202319010) (lf 50032947060803) (lf 16175145129) (lf 3473751))) (node (node (node (lf 1679533) (lf 116559507521576) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 12544308438262711230484) (lf 9372026984762366017742)) (node (node (lf 84628054252200188107194376) (lf 139652204838996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104466222637226) (lf 68725718556749) (lf 1974465)) (node (lf 12819095703) (lf 11806208975238779568160) (lf 7181492323) (lf 3375413)) (node (lf 15503581351) (lf 1053955576194228418) (lf 129758144315562) (lf 3375461))) (node (node (node (lf 3422773267) (lf 123157382692916) (lf 3422773267) (lf 3422773267)) (lf 62125695672361) (lf 14967054551) (lf 16175194349)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311925) (lf 1826911) (lf 3547567)) (node (lf 1008911880453079196) (lf 6644392003) (lf 128108474179749) (lf 3408193)) (node (lf 792726454291169416) (lf 15906513101) (lf 68726792429613) (lf 3342701))) (node (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025198314593337380) (lf 14564384921) (lf 7986798679)) (node (node (lf 4093878293) (lf 138554169589866) (lf 4093878293) (lf 4093878293)) (lf 139100905971885) (lf 123710025195727) (lf 3326223)) (node (lf 55528894275619) (lf 116561924366530) (lf 127558852591782) (lf 3244363)) (node (lf 129205167055019) (lf 100949364644900102929465414) (lf 8855504637150434525356) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 1794261) (lf 132507192090855)) (node (node (lf 10671562903) (lf 1917034) (lf 10671562903) (lf 10671562903)) (lf 1531963) (lf 53332555817045) (lf 17114718431)) (node (lf 2080595991) (lf 17114341567) (lf 53332555800657) (lf 3408169)) (node (lf 1368103) (lf 58829979639883) (lf 61030211084331) (lf 3391835))) (node (node (node (lf 647215) (lf 125355600674856) (lf 647215) (lf 647215)) (lf 16040468655) (lf 14564368533) (lf 1974385)) (node (node (lf 119307280490633) (lf 126458199326806) (lf 119307280490633) (lf 119307280490633)) (lf 1548349) (lf 139103322218715) (lf 3187075)) (node (lf 53328528793625) (lf 106115691421857) (lf 7181459491) (lf 3506485)) (node (lf 31338833174565) (lf 5167996997) (lf 68727060930667) (lf 3506533))) (node (node (node (lf 1220755) (lf 131953475846196) (lf 1220755) (lf 1220755)) (lf 1080961229026328744) (lf 14967038103) (lf 974947)) (node (node (lf 120409073868947) (lf 138553498501216) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 53332690034719) (lf 3326217)) (node (lf 2885984291) (lf 1614019) (lf 129757741613220) (lf 3547567)) (node (lf 1400875) (lf 8707854109071898132676) (lf 132507057873069) (lf 3441009))) (node (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025198314593222676) (lf 1008925627905638552) (lf 1711436585663037532)) (node (node (lf 10805813403) (lf 139654889193596) (lf 10805813403) (lf 10805813403)) (lf 9298023808194401697948) (lf 123710025162911) (lf 3227925)) (node (lf 55528894341157) (lf 1630279) (lf 57731273498665) (lf 3178833)) (node (lf 1053944579064430763) (lf 14966972619) (lf 62129856929895) (lf 3473789)))) (node (node (node (node (lf 1245321) (lf 126454038577176) (lf 1245321) (lf 1245321)) (lf 3288719399) (lf 1761475) (lf 132507192058031)) (node (node (lf 14429708439) (lf 117661971955796) (lf 14429708439) (lf 14429708439)) (lf 34638576115739) (lf 51133398294557) (lf 2089213)) (node (lf 6375858207) (lf 140200551866543) (lf 12986944728738600452128) (lf 3195179)) (node (lf 1324114368627269666) (lf 120410416455883) (lf 13355938164705535475786) (lf 3375457))) (node (node (node (lf 1695919) (lf 138549740404776) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 990910679573102740) (lf 62129856913489)) (node (node (lf 972865490711117960) (lf 139652339056726) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723839311931) (lf 139103053766813) (lf 3260675)) (node (lf 53330676293661) (lf 12953559217) (lf 55531981545509) (lf 3440955)) (node (lf 57728186064937) (lf 7315529805) (lf 59930565189677) (lf 3457383))) (node (node (node (lf 1220629) (lf 1523770) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 1777753) (lf 8389566565)) (node (node (lf 981886983952621714) (lf 131956697071716) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 69825498701903) (lf 3260685)) (node (lf 6644129827) (lf 1613893) (lf 108203214782563847118798918) (lf 3227973)) (node (lf 58827831861283) (lf 6376005711) (lf 139104127639757) (lf 3359091))) (node (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (lf 12148048020) (lf 51133398212635) (lf 14020088509751603462204)) (node (lf 10805813397) (lf 1564735) (lf 140202699612319) (lf 3375385)) (node (lf 125905424130211) (lf 1468229558850871362) (lf 15638257893) (lf 3391829)) (node (lf 7315234859) (lf 16040845519) (lf 69826572574823) (lf 3383707)))) (node (node (node (node (lf 630829) (lf 139648178307096) (lf 630829) (lf 630829)) (lf 4228243499) (lf 981902380739608722) (lf 140203773485263)) (node (node (lf 13745439023113) (lf 126458065109076) (lf 13745439023113) (lf 13745439023113)) (lf 11584834533905444192282) (lf 68725987057749) (lf 2072817)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 6913040483) (lf 3457327)) (node (lf 15503532199) (lf 129206509461699) (lf 131407546245291) (lf 3514795))) (node (node (node (lf 1812111379) (lf 1474612) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 12618104422856315822102) (lf 13577312605488510992432)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860077) (lf 139103053717661) (lf 3416479)) (node (lf 88521357631641) (lf 5033730115) (lf 107598678076771388835266596) (lf 3162431)) (node (lf 89464347826477860678565896) (lf 13758980293) (lf 62129722662957) (lf 3457387))) (node (node (node (lf 46731190509587) (lf 123157785346106) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 53332287332377) (lf 7852564533)) (node (node (lf 6241361947) (lf 131956831289446) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 69825364451407) (lf 3211535)) (node (lf 93469629776035) (lf 1459212463857246274) (lf 131407277777063) (lf 3227975)) (node (lf 129204227498147) (lf 7449731147) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 954862087250813074) (lf 138551351017536) (lf 954862087250813074) (lf 954862087250813074)) (lf 1556646) (lf 1558297154224209946) (lf 139104060407996)) (node (lf 14832345237) (lf 69823350956079) (lf 8265145767599913156766) (lf 3244315)) (node (lf 99517413531813) (lf 117661570228418) (lf 15638257833) (lf 3539285)) (node (lf 11879686315) (lf 62128917192781) (lf 69826572574767) (lf 3506559))))) (node (node (node (node (node (lf 141841429446674) (lf 105563317338136) (lf 141841429446674) (lf 141841429446674)) (lf 12685025453) (lf 131956429430990) (lf 69826438324271)) (node (node (lf 47830836371475) (lf 1835104) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542169) (lf 14698504347) (lf 1720444884563509310)) (node (lf 2214846487) (lf 12953575611) (lf 53332690051153) (lf 3277089)) (node (lf 1026915284316102818) (lf 58829040083011) (lf 1080992019110461608) (lf 3490135))) (node (node (node (lf 13691617436) (lf 117659019165736) (lf 13691617436) (lf 13691617436)) (lf 91277957943850287122169894) (lf 12544308436063486509076) (lf 9372026984762366017710)) (node (node (lf 119307280507029) (lf 119861129461846) (lf 119307280507029) (lf 119307280507029)) (lf 104466222637210) (lf 68725718556701) (lf 1843393)) (node (lf 14966579351) (lf 11806208975238779502624) (lf 6913024067) (lf 3391797)) (node (lf 1035923583082487970) (lf 1053962173263995074) (lf 130857655943338) (lf 3391845))) (node (node (node (lf 10109040946669330530323) (lf 125356405981236) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 62126769446957) (lf 14564384967) (lf 974965)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311917) (lf 53332690034775) (lf 3383707)) (node (lf 1008911880453079192) (lf 11880144576919061954627) (lf 129757943210180) (lf 3440961)) (node (lf 1044928033423917192) (lf 14832738501) (lf 110016382146554406048989228) (lf 3285391))) (node (node (node (lf 10182836931263069331474) (lf 138550948364346) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 93091568025198314593337364) (lf 15101272277) (lf 1908953)) (node (node (lf 6241361941) (lf 139653681234026) (lf 6241361941) (lf 6241361941)) (lf 139100905971869) (lf 140202833862875) (lf 3490067)) (node (lf 29140078370853) (lf 125358554259650) (lf 130857387475110) (lf 3260747)) (node (lf 129205167022243) (lf 14027448523) (lf 9298240007368015970476) (lf 3391869)))) (node (node (node (node (lf 13020446866) (lf 119856968712216) (lf 13020446866) (lf 13020446866)) (lf 15906349229) (lf 1745091) (lf 132507192090831)) (node (node (lf 14429659287) (lf 1966192) (lf 14429659287) (lf 14429659287)) (lf 34638710399019) (lf 68725987057755) (lf 17114718399)) (node (lf 4228112411) (lf 12819325103) (lf 53332555735073) (lf 3424553)) (node (lf 56627600613411) (lf 58829979607107) (lf 59930565173291) (lf 3440987))) (node (node (node (lf 148439304618014) (lf 126455112319016) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 14832804037) (lf 62129856946281)) (node (node (lf 720660063086346376) (lf 128657222615126) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026805) (lf 123709890977949) (lf 3195139)) (node (lf 53330676293663) (lf 12953575613) (lf 106993846205060452603936802) (lf 3522869)) (node (lf 31339370061861) (lf 7315497035) (lf 62129722712109) (lf 3359079))) (node (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 1080969475564880044) (lf 14430036119) (lf 974899)) (node (node (lf 837756402579759250) (lf 139653010145376) (lf 837756402579759250) (lf 837756402579759250)) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3178765)) (node (lf 2886000675) (lf 13624729795) (lf 1892455) (lf 3424579)) (node (lf 32438613270563) (lf 1695823) (lf 139104127639781) (lf 3457393))) (node (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 1794139) (lf 1711436585663037500)) (node (lf 10537361557) (lf 9298023808194401632412) (lf 122610245099727) (lf 3277077)) (node (lf 10773132750418941878306) (lf 56630687883331) (lf 62129454243881) (lf 3211601)) (node (lf 1417261) (lf 16040714443) (lf 69826572574827) (lf 3506557)))) (node (node (node (node (lf 1376393) (lf 128653061865496) (lf 1376393) (lf 1376393)) (lf 4228259887) (lf 1761427) (lf 140203773485287)) (node (node (lf 963857191877664914) (lf 119860995244116) (lf 963857191877664914) (lf 963857191877664914)) (lf 11584834534455804051498) (lf 68725718605901) (lf 2089201)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 12986944728738332016672) (lf 3244331)) (node (lf 11342766243) (lf 129206509478091) (lf 13355938164705535475754) (lf 3408225))) (node (node (node (lf 13825851550) (lf 139649252048936) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 1761367) (lf 62129722695761)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (lf 33539064504365) (lf 123709890928845) (lf 3293443)) (node (lf 53330676293657) (lf 12953559201) (lf 107598678076773038304280644) (lf 3506491)) (node (lf 89464347826477860678582308) (lf 6241755205) (lf 68726792478797) (lf 3359083))) (node (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 53332287348821) (lf 8389566549)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 69825498701855) (lf 3293453)) (node (lf 11208532131) (lf 46734412128323) (lf 108203214782563847118798886) (lf 3342661)) (node (lf 10994520702001000833058) (lf 7449747535) (lf 139104127639725) (lf 3391859))) (node (node (node (lf 117110136348821) (lf 126456722931776) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 52232909840411) (lf 14020088509751603462204)) (node (lf 12684894365) (lf 35738356244527) (lf 140202699579599) (lf 3424537)) (node (lf 99517413499043) (lf 127007486173379) (lf 128108608659625) (lf 3424597)) (node (lf 7315267629) (lf 8781650092566125297862) (lf 62129856897103) (lf 3408255)))) (node (node (node (node (lf 147339658756124) (lf 98967321215016) (lf 147339658756124) (lf 147339658756124)) (lf 7449468971) (lf 1744981) (lf 140203773485231)) (node (node (lf 48930482233365) (lf 128657088397396) (lf 48930482233365) (lf 48930482233365)) (lf 105016045559979) (lf 53332555767837) (lf 2072801)) (node (lf 14966595743) (lf 1581121) (lf 7181475939) (lf 3211569)) (node (lf 11745419427) (lf 129207314800843) (lf 130307900137643) (lf 3539297))) (node (node (node (lf 3422724115) (lf 116560312827956) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 12618104419557713690646) (lf 13577312605488510795824)) (node (node (lf 50031738707987) (lf 131956025983066) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860061) (lf 9298167940976811344076) (lf 3449251)) (node (lf 123705863954585) (lf 6644342851) (lf 107598678076773038304034852) (lf 3277119)) (node (lf 128104447402149) (lf 14832738507) (lf 68727060930637) (lf 3506539))) (node (node (node (lf 46732801122323) (lf 125356808634426) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 1549291054346977304) (lf 7852433461)) (node (node (lf 2214830101) (lf 138553901154406) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 69825364451359) (lf 3244303)) (node (lf 1351717) (lf 1459221259950268482) (lf 128108608413863) (lf 3342663)) (node (lf 129205167038635) (lf 6375989319) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 954862087519248530) (lf 139650862661696) (lf 954862087519248530) (lf 954862087519248530)) (lf 1556630) (lf 14832853195) (lf 2089087)) (node (lf 14832607389) (lf 69823350956063) (lf 9371954918371161194654) (lf 3277083)) (node (lf 125905692598437) (lf 126457663250626) (lf 16175145189) (lf 3359063)) (node (lf 11611234469) (lf 1513262256791076940) (lf 69826438324327) (lf 3539327))))) (node (node (node (node (node (lf 1335443) (lf 1245208) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 131956429430988) (lf 69826438291535)) (node (node (lf 1252017190694215698) (lf 1867876) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 31339638497305) (lf 999920078253801626) (lf 1720444884026638398)) (node (lf 4228128799) (lf 12953575599) (lf 53332690018385) (lf 3309861)) (node (lf 1026919682631049378) (lf 58829979623499) (lf 1925227) (lf 3178841))) (node (node (node (lf 385055) (lf 119858042454056) (lf 385055) (lf 385055)) (lf 11879702695) (lf 12544308438262509764628) (lf 9372026984762365821102)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 103366643761306) (lf 105180088500219139439820828) (lf 1144052859925168320)) (node (lf 14966841503) (lf 11806208975238511067168) (lf 6913024035) (lf 3424565)) (node (lf 1384489) (lf 1679437) (lf 1941613) (lf 3424613))) (node (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 14564384919) (lf 958563)) (node (node (lf 120409073885339) (lf 128657893703776) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 53332690034767) (lf 3178761)) (node (lf 1335331) (lf 13356277955) (lf 129757943210148) (lf 3473729)) (node (lf 1044931881915957384) (lf 15906480325) (lf 132507057873125) (lf 3375473))) (node (node (node (lf 10182981046451145187346) (lf 139650460008506) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 93091568007182266614972436) (lf 14564368537) (lf 1900760)) (node (node (lf 6241624093) (lf 138554572243056) (lf 6241624093) (lf 6241624093)) (lf 7084401006900703232156) (lf 123710025195679) (lf 3178773)) (node (lf 55528357437477) (lf 1026937276964839618) (lf 1908841) (lf 3342667)) (node (lf 837765199746654370) (lf 16040730831) (lf 9298240007367613317292) (lf 3416479)))) (node (node (node (node (lf 17716936713) (lf 123155503644696) (lf 17716936713) (lf 17716936713)) (lf 1433647) (lf 1745043) (lf 132507192090799)) (node (node (lf 10671546515) (lf 2064508) (lf 10671546515) (lf 10671546515)) (lf 34638710399003) (lf 53332555816989) (lf 17114587327)) (node (lf 6375596059) (lf 12819325087) (lf 12986944728738600517712) (lf 3457321)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 61030076801099) (lf 3277149))) (node (node (node (lf 1433759) (lf 128654135607336) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 14832803989) (lf 62129856946257)) (node (node (lf 972861642219094152) (lf 131955757547606) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738222026797) (lf 139103053766869) (lf 3219847)) (node (lf 35736342732825) (lf 12953575601) (lf 1876069) (lf 3359035)) (node (lf 57727649128485) (lf 5436448837) (lf 68726792478821) (lf 3408231))) (node (node (node (lf 1237139) (lf 139650057355316) (lf 1237139) (lf 1237139)) (lf 3959857203) (lf 122609976533143) (lf 811059)) (node (node (lf 981871590655615122) (lf 126459138850916) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187765) (lf 69825498701911) (lf 3195149)) (node (lf 3422871587) (lf 1630403) (lf 61029942616135) (lf 3178821)) (node (lf 58827831877675) (lf 5436465227) (lf 130307900350669) (lf 3482023))) (node (node (node (lf 99516339658901) (lf 119859653066816) (lf 99516339658901) (lf 99516339658901)) (lf 12617949348) (lf 52233044189259) (lf 1711436585662906428)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 122610245099679) (lf 3211543)) (node (lf 10773348923201055662114) (lf 56630687948871) (lf 62129454227497) (lf 3342673)) (node (lf 3288703019) (lf 14966972615) (lf 62129856929871) (lf 3539325)))) (node (node (node (node (lf 368669) (lf 131951596797976) (lf 368669) (lf 368669)) (lf 7449485359) (lf 1794243) (lf 131407411994831)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 68725718605853) (lf 2089185)) (node (lf 10805829787) (lf 17114325167) (lf 12986944727638820388896) (lf 3260715)) (node (lf 127004935774371) (lf 129206375243971) (lf 13355938164155175485482) (lf 3440993))) (node (node (node (lf 1204243) (lf 102266661453876) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 48934106488855) (lf 62129722499121)) (node (node (lf 50029725442067) (lf 125358956118106) (lf 50029725442067) (lf 50029725442067)) (lf 33539064504349) (lf 123709890928797) (lf 3326211)) (node (lf 10625612834976808796184) (lf 869299194305052832) (lf 107598678076773038304280612) (lf 3522875)) (node (lf 89464347790445215167578120) (lf 7315497029) (lf 68727060930661) (lf 3391851))) (node (node (node (lf 46730922074131) (lf 117660227125306) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 48934106603545) (lf 8389566517)) (node (node (lf 2214830107) (lf 139653278580836) (lf 2214830107) (lf 2214830107)) (lf 103916399665309) (lf 69825364451415) (lf 3326221)) (node (lf 11476967587) (lf 55531042021443) (lf 108203214755541699262988326) (lf 3162439)) (node (lf 10994736874783114616866) (lf 5302214727) (lf 132507057823949) (lf 3424627))) (node (node (node (lf 810733705035423890) (lf 128655746220096) (lf 810733705035423890) (lf 810733705035423890)) (lf 103366241058964) (lf 1558297154291458122) (lf 16980484285)) (node (lf 14832378013) (lf 35738356244511) (lf 140202699579551) (lf 3162395)) (node (lf 125905692565667) (lf 127008023044291) (lf 16175145191) (lf 3473749)) (node (lf 4094009381) (lf 1712209) (lf 62129856897071) (lf 3441023)))) (node (node (node (node (lf 1417373) (lf 105564391079976) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 51132995510293) (lf 140203773452495)) (node (node (lf 48929945329673) (lf 131955623329876) (lf 48929945329673) (lf 48929945329673)) (lf 105016045559963) (lf 68725987057741) (lf 2072769)) (node (lf 10671579287) (lf 35738356260897) (lf 6778806339) (lf 3227955)) (node (lf 127005338427555) (lf 129207314768067) (lf 130857723322570) (lf 3162467))) (node (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 103367511432038939215052822) (lf 13577312605488242360368)) (node (node (lf 10404224882845128286226) (lf 138553095848026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977645) (lf 9298167940976811344028) (lf 3482023)) (node (lf 106113677893785) (lf 5033746499) (lf 130307766132933) (lf 3350935)) (node (lf 128104447402121) (lf 15906480331) (lf 68727060930605) (lf 3539307))) (node (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 14564384981) (lf 8523800679)) (node (node (lf 4093911069) (lf 139653412798566) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 69825364418639) (lf 3260687)) (node (lf 29139809902627) (lf 125907840311491) (lf 130857454854342) (lf 3162443)) (node (lf 102816082649251) (lf 7449731143) (lf 9298240007368016167116) (lf 3187075))) (node (node (node (lf 1237015) (lf 1736788) (lf 1237015) (lf 1237015)) (lf 1360022) (lf 14832853147) (lf 69826438225983)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 9371954918370892693662) (lf 3490077)) (node (lf 125906229469349) (lf 126458200121538) (lf 132506789388457) (lf 3408215)) (node (lf 12684992683) (lf 1513271052884099148) (lf 61030076833871) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p1825122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1235ac6b500091ace35980048d631ac400249ef8ad227ba4bcc51b12f126a632a89a89203194c4804a558cae295252cc65714b128ae33089aa92cf197c4b349a58ca626924e8c569145526f632b89d0928715ac4de49258cb224920f7c657128507560f781d494db16043334a6b826a0a141914a6980460bc2533c3790ac929963f8868294c70e7430b859e94c30e741fa47bb8f9e1eea393c7dd0e4d1ede3f387b694bf173c2cf83bb0a89172e2e485cb004929760ee82a28db31b640164395872a167a52dc20103d1296625082cb0cdd295e26a868494ab017c165826494a7039413246d5803a1e4436a4a5189ae10e2527c5a70a9529362d5866c9497123444a4a498fca1dfa518ca310c71291e4bf89d68d5b1ab400247538fb61d4a522c1e305451d463f087508f031f743c0843a948716a444e4a4182b20a8a51fc7f10c7528f6246866a947725fc3364a398bfa1a0251bc1e5054528d62d5889c939705540c347ad93961eb2519c63b146319b4517c7e50f91178615482a301de24522ecc5cd0b41175e2ec85d68bbf177c01185e08eaf1f7c3ab4a2d8a6e14e428f835a9457146c32f85f30aa928a60cd827a944f15bc4d94a2591be19844554a2383420a02510c021003e178a50fc7e90f2e128433780df0a21287605081351109286e25d84b900492866196827a942f008401182e6942b049c18d4a1388aa1082508c27304de03e403c4a0f86122836045827c9417218415988768fab1f543284a09863200d2503c4f709ea00d2502c65d0cb62262501c51b0a3a236236cc7df0db125e62a989790a69280601680870dbe1f1437849ff849e098a4f5c66313d527f62d7866a93f7091c32049f98cd627de4b484208eeb1f743ba49f588b226e24f9c6bd0a6d1e9e3ee87a68deb1f7437a49f18afa199a4f7c5b712ce273433549ed809a0a924f5c4390aa627a63d9878293cf26dc34049e585e609ea4f1c5730ac1278616186570cdd1f363fc863f0ef31f3c3e6472b8ef21cac13249df86a610824eec2f90d05276e2d489da8837001c005841a93b7147429b46dd8dba00b24ecc5170f331e6c3cc49d78b5619aa495c92b0b2927562db853493a70aac33749d1857219ba4e7c5f30d0127364a087e28fe31fc44e5c7f30f8d272603980b2938f25fc33749c592fe1a024e1c5110cde27063f28794937f02d423c49bd8cb605a449f41a9835218ea4ddc45b137304d428849b78fee1ec63ee87b0936b19744ce49b3848e18ea4d8c5ed0d0126be20c80cc935b06842b249518342158a3a4c2f912a11b0e36187489357133c34049a98936108c339c9690ce51af635e87a6934f17f42aa49a58b5e19b2492c51d0b620d6429a46ad8fc21ab2357c6af06ae2492488c9110059268e2cb8595075a0e3a4d0c05f04c9267e03084248d9b1b3400e499d80c2108a355c2530d531aac354499b80c209924ccc1cf03a611e423b80b9017a0e341c38908932f0be4343475f8c9a19140308169050e099a1b3c7df0ebd0bae1a483bb06cd0ba6175801f05d126560aa82729327066c0e349918c26067c2b0498f878a0d8a4c6c0930069262e44284611101262644688210ade221a48dc8a90ad222aa259c4b31235261e1058024930b065413f49838b4e15124c0c1a104fd25fe4a587e292fb252421c497b8fba1e023bec7f30ef925e64a087a28e7b00b418186df0f8a1cf24bbc40107950f561e983d48dc70b3c13746b9805a1ae4371497585720a5a4b9c2f304f91dce3b987e70f2925c632f86070d01175e2eb80248e1b1f74386496f92961e8a4b6c66f12d71af439349698d7a1dd24b3c5f30a36154a29ec51b0aad14e629c86470a792596182827c92c70c441524961899e1984342495f92961e4a4aec2330069248e49187f092b71c943a143d587aa1a02392c7e70e491e963f387a48def1f7c37b43e18d0a0f8434146db805a030436d86f98fc21be21efc43907be1a02387c2b30cdd1afe35f870e92b3194439187f30fa5255e2ee80248fcb1f9c3f246bb8d761f94337495592961c8a4a9c45f0ccd254626486848e5b1b0c39646c18d821de24a7c2670ef21cae3cd872a929b1f9c3b9494b8fe61fc2384c48d0cdd09ae3ed870884c30984324826a8e5f0a54362c6c50e5d25263c087dd0fed1d6e3ed875a928f0c6418b8034928b1bf438bc7c50e2d250e12782b904c525063f987ac927f146c29b42df85be00920eac21103a924f619d83ab071e0d7449dc75f0fbe1d3a49cc5490a8e0f1c2ec8024926f15242a383c706c524d61f88928926707942d249318a3a16a42ca492f832e15ec2b1492d8a3a16bc2c9492b8fc61ed63f987b4925308dc01a48ff8cae23fa18ac315062600d23d9c7cf0f6523ee47d8004924f014c21147a98d7e1ea2492c6ad0009248e36287709243152c2a285810305241e002816b120d247e20c891d882e003248dc4b10049246616e8904922f0b7416d8024922b16842d2820d077e0092489c0c71209244636d86cf803a1abc367490f8bd61552486c6ab00ba1aa6354800492170e7c2d14909800a241e00e86a90fbe1b32482c5d50ba60092481c2cf054924062db88ff858619b247ec6630aa523ee01686ad0fc21b6a47cc6db00591af635e87e891ef0d242cf48f5882623ce20a800c91e3066c2b148ef82e209ca476c0ed0049) (q (ReplayFast.packedGroup 6 0x93c15b89a095cf093c5734b41857619b40f98294967f0c0417f88f894fb0be459f42938fd21f8c38d847908ee02f414983db14fa1b9259fc2b3026a0c8a59ec0990a210e0e1c184769497126c525478f8e3e1e3a59dc9bd0e07123444143a989922bfc28788f90d9e0ea423b4137891a13244de897f0d09042e09b86d90e0500fe085803f01812ce60868b248f1f00ec14c873104362cb2397c24f057226f433683b90e5e129c06d80e5052e09943938732894f129c35b878e966f009c0eb4b3584d200ec0334a5594b225ac52a46db89a6135412782b9166a1fa43f187270d8a252c1328297052a1a0c02a86da966b134c26a824f057226f4336849f0e5e1b3c36a88f90f822cd434187f70fea1c9c38f8b25052d2cd612782b90c0a08742fd82950b8a1ccc393879e8e5f093c3974b338fda1e6428846bd8d7a19b2598c0390875164636985910dda000403345b582ca09a21c2c2ff0602093c15c84d30cfe1b7447c86b10d9e2b8c1c285b50a52164a597c45f08ce202a596c58d03ad2cae20888928b231b4c47c86ed15c6019c01d86e50b220a62594c9ff15de057c4844b27807e10ea592c24f15de099435b803b0dfa0302591c1070a212c8612787e90fc61c9c37286c5052e0a540a9859103ae005c0b280c1163f01741344b1d849e0ae458d83e10fee1fd439387e50e3e165c57789bd052e128c58b86f70d992c6e12782b90da61b6437e8b1b137a19b425184a50d9a1cbe57781f30e5e1c8a58dc24f0fd21f8c39386c5162e0a5a58cc06304d12c5e127859704ca01740604b1580ba108a589c00d033a00d21efc4df07bd2c4626f897d12e12bfe2698afe86ab1b641aa88f8961f212c2f98846961b21242f6884a86ab1b341aa86ac9617148428f86ac9613133c21d4b0786a61522582c15903cd2a2e1808a8a860f0c1c01a4ae7855a2b9a581c72b08452c0610b822103690d561aa842095ff0f542874afd95e61a1257dc5f310e92516060894503ad2be64398acd0afa17cc43c4af791a617b44684af590ee17b443c4af385f221a2578c18b0fc12bbe15a816513fd06be31c81af0c792bb631d8639047e29ca38bc6fb0dfa1c5c0eb8aeb8d622ba629486e495cf0184535895b04c92b96156812d0645165e12782b700c609921d6c595075a165a571c6f90e26075c14c803b01812b862b8854695bf16e41fd863895bb04dc2894adb82d214e2555c7fd0d861fd438f87f70e4e093c17c82ad15551b6e10e86da95b32b5414b4ad78c16157a56ac7010ff92b4e24e84990d9d2b4619e835c929f01844a78aca959f0a1c4034acd90e615cc43a4acb88b62672564c5290e612b1e0c7818d11f52b162a485450416060a561c24706412b06046827c957f091c3b44abd817623ea55dc39106ce1b3254ec4550fee1fec3ba897b153a1b9255cc7990a1d2ade442845510fd2ad64a4868095671b0c3fe4ab18afa151a557c24705060c82556c57311112aae132829714d60c8c06b803b0206030403386eb0df52aa629185fd0e622a9e3fa8680954b0fc41bd4aa38ae6157a550c30105fe244254fc0bd12112a763cc84390eae143a54dc35d000a1d523abc34107a2108c210805d075e1d5a54cc24f0e612a5e38d87b51332165253fca7f017d2a5621c843b150e042c39880bf04a21ac437d4a93914619844494a9191ae19844544a8f910219844484a878a3614845434a8d80fe09f23abc35d0e9e1d5c354852706e52a2e17f8a0095131cc43fa4a8787ae0dcc542c0050eb92a0e24c835908412a0628d873094fb147c53e495585f21e244aa868494ff1be447c4a7d8a4223ea53dc73b07211e26156878894f329e453d88b509ae229a53dc4c9099e229253cc8cd116613144604a77903e15bc43c4a7583ca1782539c3fb07f22442538c07505c209c2537c8cd091a23024d4c3610a95269e118823502b5259e0cf85648fe707942e585a08fcf172c2cf47e18a46197c4d347df91ca16bc46b47dd8bd6164a3edc51d0a691f563ea88e10b5e234a3ecc3f30c5213f601784fe89f313f401884f88faf049404a47d58b5616dc46847cf914a123445347618ec21f3c33547d3812209f23e7c66d0572210c24688408f23001c3c847c5857216dc3cf896b0cd91e862cf82010bcd1d960ab87648f3f05a40f7479b8ad220b23c8c06d0f1709cc138820903091d863b0866a8f13093c3c2c28302d2098a100c59f040216923b4c13505120ca23b2c1fd03051d8642d848d10b11d3622a89a88e7f15a44b3401d8e7e0072002c73f00091b2e39f86ca805b1e4401646b58f221ad2369c7c50da51ade3e286b68d671f14359474b8f8a1d9236bc7db0dad1ac63ed86b08dd71f6c37546c98fb61b22296c7e10a591cee3f087608e271f8438946e98fc21ba236fc7df0dbd1cde3ef873a8e231f7c38846e58fba1b921a2c7dd06891cc63f387d48e431f9c3c5471f8fce1cc2370c7f30dc11c6e3f98788822b1d2c08a47018e961cda074c79b01d101163cd80448dff1e6c3c243e38f9e0f8a112c7cf044919463ec86508dcb1f5c32846e18fa61942296c7a10a591b7e3cf852c87c71da41f143458e9a0d1212cc72104b11b5e38f8258844b1c6c11241158e020452074c6ff01d101163728044805b1b8401646d38dbe00b200ec6d700391b46368801c8d6f1b4c00e40058d6e) (ReplayFast.packedGroup 6 0x5a458f8b0a87531b5438c82b9049e2b9a11ec2b90e461cb44a587ef0d0226f433685f9094612944d0421d8b7a18e200bc017110907361f0868302be043c10e813791f217b45a14017904208f415c824f0e06005c09b81cd0d460ea424d89bd0fc61b144a582970d0a0f84341810f00590ea609b886b05062aac4b083a8839b04dc15c81cd0b1e135426986c9093626f43f1894b0d0600b612787e30d8a0a5410e802d0da61c6437e8b208d9307342c784cf026e0ea22c7c2b9049e1a143fb87f50e4e1f9438f89bd14b219b414b82951682127c24d8a4b0b4e072c368889f0dd616ac2db889d1132242c2d183990a0e057459a450786c6152a0e6c137039a1b6c342438592d626f20e6c287049e295415c87f70fea1c9c3f2871f036e07bc57789bd0cda0a5c14a889f02be127c2d586d5164a1c6459b401785f2005c43441b7850e266a00bc6a3002e132426781b7075213242678717049e0ae44de87e90e4e1f8c36287eb0f761de43ba867f09a60bfc1808b3f0dba1be42c786c900ba018c0608299070a16fc12181cd0c7a1ac428386e5067a10821c2c24f137a1f8c36282b90602018c2698b3f0df2132402e80c105321fa43f587bb070a29ee0a986e48e2f2d9445e46c984d206c40d684230a0e18fc446458f849e0ae426481ef04ca2bbc2cb815f00ba0e121d4cb2b112906de24d8b2b149500e64b58264802f0ae41d48b39002e12343f1894b0d02093c3f487ed0f321c6c36282f905fe0c0401c84410dca11dc38b8b630686163c00d8a7b167d00e6340872705f20bfc180824f113e26c42fc8adc802f2ce43f687990fc6252c34086c50fd225ec393870d05f20bfc18082b9049e2b4400b801b02ca0ad459d803900ba2d8c59f86b90dba042c37c876f0d9209ac28980c1001e0ffc14c85f3048618cc0e68193036d00e617f830105e600e259dc2ff06020bcc24d8039913e20242fc85f3167e1ae4374875d158200e44494ad196721fb43cc87e312961a0412782b90fd21c9c59d887f16d20064031826902d22b445b18b3e95a31dd43a886e515a2109a5b4c68105f20bfc180871796c61c5c4464b3b89422cea5b1c5f911192cee24f849b154217e444f4b39937a126c43f43a985fe0c0415c824f050e295459c87e90fc61fb439386c50e36252c3cc879f03de0994577868102be018444f8899136217e42f98b3f1542226c57184950ae60ea422986669673093c1438a5505fe0ae44de866d093e126c246889f0b5616fc55086d50bf21c6434087f70fea1c9c38f8ae783de2ce45734703847a1c0c59d8b578812102c53c46db849e0a1c52a84c90db52cee20e8af3026e1a145ab840b10dd1c0e59d87028003000401d82b503ad2d460d6863e9677133c3e7c40911011d8612185bf0c751cd62b386668e0708f420587030fea1f9459d47038f9e1a042fc868505fe0c044d8823d08161cd418e82b9049e1d843f487e30fda1c9c362871b0f321c0c4418add967e1c4c39d8add162e042a56ec51307f61b9423b834307211d8614589bd14b21d8424f89a18b7e2a823e7c6a311191cd635182b9049e0a1c52a888d0e6a1fdc3fa872712f61f9413289bd00aa127c20487cf165211645a886e48e6b0a1c3e286850d0226c42fc85f313420bfc180824f050e295456e872715de29cc39a848d138326f44e0850e962f005c12780dd01ae09a4573c29902be075a572c5730ccd26862298667155a221a39ac28703de057c57782b9049e099417f830114aa2cfc53989a115c6127c55c873495bb0bfc180824f050e295415c87e9137a19b436c849f0b7e1b324aac28515cd16d605780b101e6050a11ec8210b6a08f44474945811e09f211ec24f0d3e1a6c11e894510d20be41568283048e0c843a287430e821c9c38f894b04ca27fc57782970d0a1a0c1f080d902be043c26485fb0bda2b8c47c4945849e227c45e887916c6132424582f9055a1fd44aa871f0e42234c14a899908ee072c47083810b9a168a11ec46d128a1fdc3fa87fd0e3e1b0c11e8b6710d12b4e046846301611c5e47c86d315a61c1456e423d8e4e093c44f887905f20ab41418ae5064209944ff8297052a2bbc11e803b02be1c5c58b494588da093c5b48afd09aa21a417c82ad0506091c34183210bf617b43a287430e4e1c7c577826513fe0a5c14a803b01b2057c4a24b6990f20be44b08b65882222ba2dac40b0b6a223a564c71b0f25268614389a115de1b3a2dac41d0d3e1a6c2da8b650fee1fd43fe87270d862b245b08b6785f22abe1568aae95931c7c127887905f20ab41418323064209944ff8297052a2bbc099823d0076057c03386e70e221aa456481d696cb2d8417c8685081229e25b1c8bd0e9221e25a5c2f90d0916d634f85b50ffa1b0c5ac88688b6b0a1c34d869f16c6093c342868307c2132426a886f117a0ab45ac8b4b0bf61d1436987270dfa2684132805501810ad612782b50b692d8e17c8b618d3e21a25afc5c70a892d762a58b5b8eca168a220c48f08812d6617c8a6b855a29aa5abc2831555110605c84788073019c001803906e611025aac39108f52b765398adc8a2b14541d8851096a7068c2b24b51868210e25a7c3810b3d2d360ce827a9697093c1568a6b052e1c7c3a14a53849e294a5a4c5cd0cf5294e15b8a52968f0ee43674b4591f22d0e38981d69343))) (q (ReplayFast.packedGroup 6 0x1c8c56181ac835f26f4248863c835b06ac4de84a50f8a128c15c866d0b4e124412781ef02ba2a2c08782970e021ff434186a510e62be42a34029805200ac26d8b1c83570ae41278503035606b409bc7e90fc61c9c362894b03de2bbc14a8297165a1a0c0af810f026d06b656c872e8357136c1f0897f0e5d016626f898a803300044468059057206c43f487270fc6252c36287eb0ef21fb40d782ff0a0606cc2de85bf0b5606b400c84db167e2a843898063162e02e407440198a0606bc0d887e90fd61de43f186c5129606cc2df85bd0e4e19fc0d584df00320ada04fc6a5013d06b633f8503092206b42c741b38eea0a1c33f82ff060206cc1ea858f0db21dac3c3801909ae0ff41d7823d88ba108200cc30105fe1b7412782b90cfe163c59f87750dca08f41d78019084e2ba4295805d0d6108f617f83010db22cda00cc01b003106be33f82ff0572093c28181b10fd21fac3f187270ef21b144a581b70b2e07bc1328aef02be017411e8293035e16f42d58aa109b60ea2149c77505fe0c041ea8b3f0db20d54356878715d2117426b8ae2847b093c15c872704ca017457785970922128c1d48ae9165106c64de8b69092206b626f81ab8d4a0be404fc86f082221b202cc00105f2027c205805909ae2b5202cc6a510dd00fe39987f70b15000615c824f0002114c234846508c2223402c86850fee1fd4393897b0fca1c7c4de866d15ba0a5414b85bd0b56036c35b86fd03560a1c404880b092200fa0d5c2b901b61b5438c81ef02be075c0138b25092221fa02ccacf049e0ae458f80590fd21f8c393894b013e06dc15a880a813f1a94435405990fe26f42488a5280030ae412785030f3e016434287f70fea1c9c3f2871f137a19b456e8295052e16f42db85ab01b61adc36a86cf0d9a1bf438c876d013e12440008a7b03ae009c37280c100061b7c2b683fd0f990006014802b0002030204fcb1f01b61b343d8824f0a06027c253856d0be606340d6409b87fa18fa02cc79f035601643f1894b0d0217e412782b90fd21c9c3d382ff060223e404d81690ade16dc2698536813706ac3f1894b0d0217cc58f809e80b31f8c4a586810bf217cc4d8809b050e0bfc1808b1f0572027c2db87e90f4e15bc0b485370a3e2b6c393824f04d21f8c38d86c511f20164374873b05262cf41da8b5480b31e9c2b781690a6e147c56d8727049e09a447c8751161601642c8801b06b506ae17f8b1f0572093c4de866d15ba16f42db85ab0356125c5b186d50d9a17e438c86810e6a027c3fb87f50f621c7c0c681d7053206b605e86a90a4a1b920d5c2b90cda16dc2d585bd15ba26f404d82ff060206c42528b65047a1adc36a86fd0e3217e434087f90ef21fd438f87f70f622c7c1278735013e06340eb82990182017413481ab035a15641e8863e83632c7c1278503094e039406d8735013e17cc34087f70fea1c9c3d8871f04d2063414c8b45035a06ac0d88b1f0bf21a043fb87f90f621de431f83d10ab2027e33386a51599026e17f83010572093c04d87e90fc61c9c362871b129607bc1328aef0d0226c40af85f911f21c4c0eb829901b200ec3678ae30d5a12541c1409b857219b42d585bd137a2b7458f82ff049e18b455086b70da21b542fc86ed04d61c6434087f70fea1fe4386872712f61c7c0f782650752057c3c784910d62019c1c486e5068214941f181930c6a18dc0dc809f013610f443f8ad588121a944364a53857226f43368add0b5618b42de82ff16ca08f42fc83a915aa1a02316c2ff0602093c52980db0e521c8c35f86c512960a6434085f90c6218b45a2815f029a06d23cfc2b9049e2d4434287f70fea1f9438f89bd0cda2d0414b879f05062c6a3cfc0db07721b543e086d10e4e0ae4127879f03de09942e2815f00762baa5a8c2f916371a9443c4ad989ba136c15c824f137a2b742388495092e0a5c367870111f21ff45964a8b8572093c58e8b2515b22cb231ec2b9049e1b144a58297165a0f840878b1a856f2a8415b81b116a1006637c824f00320ebc213805d15c603040a98298836718e40d9863c8b170a542c58682807f00fc21d42b5847a1a044d885f30bf20ad45b4805d0fd22a2c3c04b69937a2b745b242b5967e0ae412782b504d2057c0b48b65137a1fa43ba86e5084e0cf42964b65894a128c5504b63892a125c5504b438fc61c6c23b4b3d817a02e403341cd839a20824cdc285133507361278017167a1a9434e88e710f60be4156828303992b0e17c8ac28f9b23e459f87cc93b715bc4ed4b3d802e2cec34e88e710f62c7e1418b1e96771a9400b49db82d2276a59cc681136217cc46c4b378ed60ff259ac96f136107360e68ac2965b0bfc2fd868292af176c4ab4b2b8a3a1b82590c5230e612c6600e876e856f093c15b8b18963f0be45618ab30d0907363a287430e821c9c38f894b15de27fc14b81cd05292b0e1568ac295cf15dc3334a7d851229f23e6c5fb047e1f3256ec2bb15a316fc336409992f61dd421d8099084506a64e885b7035224fa555c77512f61e642118b3d0875005e00b883a8f9b1f343414a598ae6151a52ac289026a0c9a4d0c5bb0c750636293818d0aa9005e00b889092171b0c3ce471787f60edc31c47038a36237a36dc15316591b2639382648b1f0c0417f86d90ed6128c2528aa10b7e090c1fe863c89a7) (q (ReplayFast.packedGroup 6 0x2e560c4815a9727122c288410988aa04225c8c6530b5e14744d28537171f0aac0ae826e971b16ec36647818f021fda532c5ed14ca289a4e5c1c91396071a1bec34d06f92e2e342811108750b1e32a82c7094a19ba5c4c353084d2c0e1208b02970f16fc122863a970b014c0564b8380c209821efc77d12960f7a5c0c6550fee1fd43ba87e508422dfe335898386a6260a5bec2b30cd92dee0ae893e96f3079c2d248f18aea23c25bbc24706512dd61398047142104ae09585108c6318c41924b738b4e18c433d82ab06412dc62d7853696332c641ff4b6d8b6e2db429a49f98b5619544fc4b6f8936275a5b6c7a90fd619aa544ca8913d10966359825896d70c1413880ed120515e62ba857896d30b641514b658b52164a487c27f121e09f25b1c65f0d052d56004807896a307942d14b2d84e609bc07c8b2c968b09bc59ec2d505ae009259bc27304de151c2a480f9078e2cb61068024936b115c4da4a7f8ca628ca3e2c3c901fa009239bc6530f891b4e390865908ee11e434283db021a00ec06c82230da61b7447c86fd0d622c2c05f82550e610f8623d8477021a036c53f430385720b2418187370d99085e34183e1020e085c47c45798af2179a3b9c4550cba018c58e877308451d2e1c8874b0df92ca62078b25881a0032591c04f0fad2c7e1fd849915b12c76099849d0a212c6e13d827f0246025203dc04b00f52c5e2f58848961309cc0258a10960709144884339867210e2577c74f06b92bae26b868095d30eec1d04205840a0932571c5b7127d0f4e0fe81e681e303c4067413787a604da56ec4e105fa1a2256cc4cf0a1d2b56161867483530d641ab81a882cf10f41ee843a82c3059c0b0890895a3058c1288266870b0e140f74acf8c32165a566c11f01292b0e08f80ce9517135c4d842f7857e05ac130411581760bdc08a497181260a0202fc2cb00be098226fc4df12e11cae0d282350e5529ee26b843a814304d40504a5b89362b2a529c07f12e527be17e891093d3135c342499d898a10ea4bcc49b084104263308b08813f15ec04f4107820e0424342422984520932487c2330349241e32b8247058628ca47ec3210cda1f363f28742843f087c3e648fb829e052413147cd84260c823d6c2d904e91e7e32a84910cdd1e3e24884228f0f0afc0b282628e73126c4de473383c60aa2397c7430fca2782395c22d0b411c8e0f1831305511c7616183208e0307a415346e98af6199a36fc657007219b233fc2c915a118f6264868508f20bcc05a82a48c6f128c335463589a22c8a166c6b70e720b320d7c061035d037e19380df064118b62f486888b2f078c2d045318fca14c43354591883e099a298c94d0e6214c4210458f8a3e1484354458b848e06d22acc5f31465155e33285188753148c1d4452d82d215bc12381f70e8a0c82269c0b3015e046608c8142894f115409a899d08bb1dcc28843e386b20d5c48443d58dc21f8a08ec11d02850ea62f588fc871317442e78024870701cc138435b8cc610f44f4855686ab0db41b788fa86830b8c17280248603115c4cf42ff88ae01843958424856f0a940ff82a8856b0a94153822f14b50a4e0bf85468493194c161828302d207da11fc56f0a3a17b429a823d944e08563d287c8825f0b1c097832883ef1e9c39385370c9e098a0e6c27f04f6011c1878094836f0eac1ad41b38ba2173c137827301f200920d8c52104a21b920d4c163120d054e29082510e61044e2db86530a3615a432f85f303521a0c34081130362054c2a9897913de1ebc3d883b50f4a1f943e5893f0cda18e407381f70d9a0f5436c41538be6197c0d4868303621a042b4851b0b6e194c0d987cb0f921e9c3f2893f0a6a19ac33683b501ce07dc0a941b38be6197c0d4868107ba1a0c0d881130ad2146c2db86530c721b6435c876b0eba06cc29a87a90fd619ac1d8850507f906ce1ee8339075e0dc426783fc835317cc2b4851b0b6e194c3fb87f50ff21e9c3d887e50ef224fc29a89d1035219ac336863b03ee05241da821301ce1b3c36a871d0e0e092447f816c82a71b3c0a941b18be615a42db821f042a27443d6863a835f197415c8491160506b627a861f0d21054e1ee8137822623e204fc19b0389026e02a825304c90166291890e805b182c2b040298002208200cc14b03e2075a000c1cd002e140c000888d003200a4234846508c22b3c12782b910fe016404d87e90fc61c9c362894b036e0a5c341880b021e135c016409b8572093c4de81af0922128c2528723036e202c2708a8a805300a414181370572093c04d81690ade16dc33687e90fc61e9c39386c5129614dc14b8b2d07c2043c26988f8813700a41418287026e0ae4127850301361fa43f187750d8a252c14a8297165a1a0c1f0810f0bda17cc01688f90db2135c23887870dca054c296833d0479026e0148283026e0ae41278503137a19b456e8ad9094612942d586b7003a1b3c36686fd0ede027c27084df11f217ec11f8b2d0fee1fd43fc86e50e3e1de414a829714f6030400186df0ada026a09bc2b9049e140c0d687f5165a1a0c1f0813702d215bc2db866d0fd21f8c3d387270d8a14dc1348295052e054c28f810f007623ea0d6c2b9049e1f9438f89bd0cda2b7456c82970b7a06ae06d84a6826f1a9457c8666805306ac15c824f005204dc0d581af0e82) (ReplayFast.packedGroup 6 0x298c0d0836302b6008c0f5432b85de0cac0588bb898cf31442a1811d0062002c0038c67019a00842834c5398a62262633c4f1090d0476205811c98b3316451288b298cb23442fe88ce823b0474005857d06c90476205811c98c723ac45884cf1195315662a88a898bf231426788aa989323a445784cf11910476188800b000e0bcc2b38c510a8615cc2c083631892005401083bb098613b42718b5118ba1a7c5d1867b023a01f414e86650166056c0c5888d18c6224451285f30d121fdc3d88c5e98c7237c43a88c5115620b446c881316c62acc60a4c6180fe09fa62fc7e11115289632f8a249407280c4688523119d317618286a698b723344518455116531663318a2498af2d4425f83f4989310442a1831100160d8c62483bb16a2121c25f82a10ab6056a4b7c96f0a69315626788c298a7126c4614c5180160d92627c6530caa2262626cc4d189e202422c8896989f115422b880e989b229c449845b1015312e4538893115e22b424d89f89893150c005836307760f0424383f505420dfc2ae815a988f23fc335886b093621c22e5c5a10b92172c5eccb3d17b13116091811f0551310e46e849111710bbe010802305dd31060598a6d002930fe012821717f130f630a8690987705cc49b438f871e0c9a61cc5750ac12a7e05c8a9e968f192c32281690a6d08f631185a90479113e0d18281168e113c4b34c3389162a1a5a3c97117ca2d1c619800c92e30c644b84c3786f230d6186830f006930ce1bb856498630c14152430987e6049c494430786120c1a617c6190c2e00d2616c0930632288c47a421184220a8a615c5ab1853091c51941c7838e0714101824c984f284403c8c25803e0612611c17904e52f2e0d1831704f52d1e30f8bca86470604596854a85c30c44348424b844e092a16fc19b04fd085e17082de83eb0b0c3a287e90fee1c7419188ff13c207d410b80e1168d30862d282011609307e20c800c983b0c844ad826294bb0b6c52e4c1b963606540064c19862e2f824f3c5fd13ce1f8260bc5cf0ae62a8c2b08be902b2169260ac24714a930460b8826e92b31b6c32d851b12b126a62b08aa50ac50a463fb87f50f6e1b94148859483c3078401a442f885e0b8c17289a8885f09d4608842f12ae19ea609c2a70242033a608c07504e90b4616982d1004910b62a58361085a245c33d4c0f870e24424d4c02512ae26a2606c30504f5302e067802502420b6c0ec82a29813194c32b8844859b07e41664c07854e0a8c078c12101e1301615182a503ba031c0124c0381ea0e0a5b8c51d16e11e1632686450f09026e142809a9803195c02a826497ff1ab436782510f0d0f1e0bf82930a920f1c5964bfd8cae00a25fdc0fd05d92fe6037827097ef126c4fe4bf5825a13445994bf3920a16825f8c2dd05b60a7c01284b30732121a5cdc65517352b2e13f85631596158225ac4b5096e00925f7c689136e2e5a5cfc65f0be62e7c4e84bed8b46167c11881e6934309144d04beb845e079a07dc0fb04e12fa61f4834d07412f9e2bd856097cb024414049a782e6269a5f1c00901292f8631086909787047c5e14bdf8b5621225eec5710ac12f6e248866a97b3031c1534bd78bfa21225eac2c5048a0c8258cc34d06f51c4e24d84cf08aa197c3fb87f50ff61dd44bd87e50f32108421184390cd619bc56c835901c60dbc2e18b18871f04b45394211839616520f8c9dd12fe2df2074c9c513f9016e24d89fd0fd61eec498892d0fc61c6c3bc87e90f4e1fb42d7851d16ca249429b86390c760d5c0a581f107f2084453988f90e261cec35681d5071e02f402d8441057a14240744bd38d4a210a5e8cb7d179f25fc5a54bcd834609ea5e5c62100692f2622a84c50a1d2f1e1ea866a8983007c2604bc590c616dc42e4bc3809a03325e0c56911192ece28d8bb2962f212c58b88469767154c2b585691061292e5258897092222d222ec45b026a11745434199833209ea050c061050a02825b6c5a70b3e1f52565c12312692aa611a8034952b292c33542cb85860b2a296c65b0a5900060d38000847f16a411f40298cfa00a252dc65f1551276e32e8a5a8c4b15a456546238cb6276a25fc6230066189225ec4bd004212fa3abcb2715290c0e323875685970b2c18145318cb214c2296c2830a59000633e800094ff16dc53f4b658ca62db2253c65d094d026622b80988053096c014494f8cba253a1efc66107bd06be12781ae83ef196c0fb42ff8cba0bfa4aac65d12a92d8e3308bb295c714745b2467f8cae19fa56ac65715a92b2e3298ae28f0f0a0c3c341b18cb606c20a9c65b02a52a1e32e8aca86870d0c54349fd8ca627f258ac5fd16c527a633089e88f1f19543c74a7b8cc229ea568c65b15a11e2632e8b148db7196c3c441b7867606da0f9c1f30db52c161168b0486fb0fa41be43d382ae0f4a5dfc61f00692b360268acc977b2284475810911612eee155805304e12ee6003817914212ede264848d0a1d2ed61a883a09767133c4d84bb1862209ea5d7c94912c12eb6046827e80ef001c03b4b7594222dd4003890e95571fa455587ec97570ae436f4ba980e609ca5d3c657057219b25d2c15703092e8e16c867a9743065413d41498a42052429b4b9f936e1a225cec9c70d052e6e24d866a9733119c5734a498cc2133c24d8439149219aa5cbc51b0aa9)))) (q (q (ReplayFast.packedGroup 6 0x307c68c84bf0822102c651819d156e22444478ccd11160bbc49580c9054a0aa415581cb1a2d24ae62582ab0816104455b888f112233341778d030906223415481cb1255312e1528a410906315c0ef419d9896332c0ce4d198816328c20883530d2e2adc34c82f105460a940e584830d2217a4447888b107615f41778d111a2f2234495c5ab12562932688c2c310d10bbe177852311b6344446e4d158ae60d92689cd07113d343e1618a4c9a07121c62b80c903392dde470887716ee20ba4c7c1e5055109d6205898f04ea0d92648c885093622720cec035033a077a625c0c909ce121a13ac0cd023a09d42b385430afa15cc28383c119222e8c1a984111a0632dc55b8c4b04f609cc0c580531a1d312e62588dd0cc622c2625cc4b0cc6236c44d88d91a2333944fc4d0f911e2adc43f84250ee225044468ceb093627e44454d0388320eea648c419077610441bf8697097e332c20c8c9109ce2c4a648c69708220dfc25f8ccb0832121c0648b1298db23ac46f88e9106a21f4635c8e5192a31462f58c2883bf077c01a43bb96a20032175c59f13aa18a213ac3bb05d62cf42a182a3054a09d406588ed03b23242066c40b01992f0e329888689fb049404a42e7806613f208bc113111903361b2840b022e15cc2be85431a0604741a985670a0e263c64d802100461a7c066867b0d3a0b9c2088273156e014c62c827d04f601fc5e1818b090e130c4488ccd18da1a043fb877512f61ec4212843b0c8e15544554b3997fa20ea507ccb1002d045e20585730afa150c681811d0a0e263c06683c10042326c4c7854318a2045c2b9857d0a8609cc208841900f231641a9827d141e01fc63586a5098622444478ab7111a312c3c08b3898a3008463f826f022f15f42b984bf08221064628837f1996199408b8b129a071a4c6814d0d919e20b443a86db108d340e2058d0306c934161238a7e9a071a641a986970a86141c2088d031a0a343455bcab7110134366518d0d084221fa686c7750fd233f44474d0b99ca226a684cce911613416682887e9a0f239c24d88c899cb339446e4d058d2e221424d888e9a0709bc34c8c7e979f2f3c3874437886e1082680c70f12fe277267fc5f313b933f63378caf106e27844284cfb995e33bc41b4a0b8cde19ac50585ab10c61c3c43c4cf99566277267bcb4b15f61a02579caf310a5333e3428ccf0bfa3302026c04d00192f7e5ef884a99eb219442d849b10a9330642f82f910e904960928cc099af219c475887d192a2df2660c11f090d32ae66b89dd1982216a57dcafb10f1033664d83631956167c2d189d50042001c06680310c5133ce01a8ced00190a664048823157e21aa10dc87516ee20b20ebc299052e086c0eb4cf190ae33a44de4cef85862142676c19d050133ae4638059118933a6453849b1125339e31d8c7b98f620aa4b3c03512ce003208bc4e7022d339624d88c4819b03340f083f3090d337644c8cdd114127562cf82310b451c0e46b870313a9338e017862899c316dc5d34117890e146408b80cc82f705ec1374cdf822621e266ec89f0226226a66dc1e10b4133660ed85a299af21f443689ab10e1335645688c7199e2582589cb1304f5334e42e82f910e5334643282f910f5333e43082f910ed333666685f30bda2362666c8db0bfa238208ec4170239332e27183f48e030c343804cc983ba168a4eac8d711d227544754a6189e2186c5304cc798ea07742d085a3073a18a2662c5ab198717ac4834c97992e22ca660ca2b10ad32fe43f8853002e197441d4cbd919a228c427887d08ba206a65dc4ad004932e642a88a3005220f265bc87f0caa223a65ac84b13ae2122659c88f1963195c41d411d8816263c08e4caf85720acc41c4cad90ba1c3c439429d96920b6c16e829d004a0eec2d14275967a09d2655cc9b06c632a60118bec994f26dc58a4ca58cde126c44e8a4d113d328e65188a10cba2132651c6570caa20f2650c40707e9327664e8864993f21944758c9d80522132586cb0d109d326e1dd834906c531be42f85f310c531ae63583bb04e631bc243411d823a247a64cc83b155e208264bc85717fa20fa64ac8e50b5623a2649c8eb0cbe2372648c3490019323e00b8c8d981232325ebcbd7108d323646a865b109931e663c8b4a99170d1c1bd4c8991c617f446e452d858614b2643c661110131be0248c6e990b013404a8c6f0165320e3ea866c9903197c4444c7f8042008c1764c7d90e60b0c4224c7b848e21ca63ccab314f931c63ea8c7111a92dc63298b70823b102c08e41df83be056a638c8e30b52239a08ec11d18e131de3428683189217cc62f4c75846e08bc2d04c4f989e235432c88a098e3002c1b283630a860eec6388c73824e04842434c71806a2574117815a98df03b40664c5198b21604447883b0cae0caa08ec40b023925d61278974823b002c6288543023a0e4c2834c69815e02c4079807c98cf148c2aa44ed918a217c43a884714d6204a177c89d0a46226a08ecc510a86047401980310016001c1a98c67063631a428380210046033424384c309da138c1f9859f03d6056c0c582790d3e160400a8567111e0bbc1378c59112231b432a832b802e214a177c88f05e60bbc1958c2308a6014c62c88910d0a1fdc3ba8c6d0caa1092636c89d13ce226a635c21704dd31a62a180330016) (q (ReplayFast.packedGroup 6 0x36366c685f31076146c553c8531a8e2a9a6d5c62b0b09298653085831119363632d865910792dee444808f0d36159c34f84111b1a2dec34e8d9798523164445889110d2016403f8853156e27743fb897b1a8e34de21d888096f736345308411082e0d94443808f0ace2244429851b1ae21a7462c869f0d3617cc43489dd0fee1e9c3d8887f0aaa19640c5827f04f6048c18d8033080a34cc2d385d316f62cb2699cd331a6d36360478d6d8d362232576cc73135d2996105826e94c3023c51ac69b0b091bfe44e88ad0212231a148c5a914c9023e444840b1b561a5c047428d946a3632047c88f10a61bfc6cb85811b561a642b3829110421bfc1468d971b561044651869910760ae44468d2d0ace36b453085e90c3a1a3430d827d006a04040478417163600340aa854b0b4e0e246b68907146603543f5887104861de45764dad94c21874346861b1ad129863488a61128d36ae208888f0dfe0a346cb883b0b0231644298bfd112136a612788529b4f328c6d2cc590655365e208888f110e36946cb828d191a220434c88531b3f198c6cf4da58dfe22326d1c663110136864438c8d1102198c44688531b3f16dc28d8d5d1ac21f8a6cecbfd1089366e47385f311d5366646985f311ad338e0188ce29b2f1bfc6cac88f1b0b045c4484c29999a17ac472428d88160a32578c06d00190a36447828d1b0a160437f85670d323644148c88d111617ac2d5887f10a62084434865518510a36208888f1b2a1bfc2b3889118b23334446887f10a6220444586550a4616ac148868309be0bcc146827b0f5e2bc2653c891199a223444585ab110a21fc4408a2b12fe2e6a02cc27f04fa062c1798ca700b10506234806f028231026cacd911b09364e0bc891e9b2334b40d98d6f8832105c6b7854a9b0b104444788871b0a1a5c37f888d1b1f044c4484d8d904630a44354c7598ea0c6a6c2cd85111d362e4a3827d04f62c4c0aa808b16e9361644386ff1b0a362434c8881189e21fc4468d63110936266278d8b11ad358e24d84551b12358a6c5c8e91146233462d85b7093619ac6c4c7e90f4e1dd4312842302ba361e02982729b0b1bfc08bc117110d360646988d11186314c4548a47948e2d8a37fc8890d2a2244447840b0d423602328c6ff0ca1360e0aa800c9b031a8c208857d189e197c4298cd590d2315c6a38bce995733542fe8caa962b1e943d787f50fc22c540c589e49aff12243354cd9911617f44484c6598ca235a5e3c89d0bfa228a23ec4b308fa175466c405d8846018c02e4a7f89362f1a120c2410bee29fa6bec8231052207440f80a10ffd35ee1f683a29af3231c09a88149aef05fc1394d759192227c43c884b0142205a6b9c8450a36211a6b8c4b30cf205ea6a5c5231a9535b62d383890b3219ac0628489090d2986019839d1ada16942cf81e70b9e002c2038a6108220dfa6b7c17900191f7629187dc9adb0e741004d6b873a1e826b4ca0d0069359e48a81ff05d9359608d8123016132b66568d638cd619bc5e285b7056621e21e4c021079226ba5fbc893114e2fdc4584c919922238a6b0cd4b10750c4e1898d5f94ea00326aeccaf0cd9350e4478d291a85084e28882129ab722c4684886d0e1e215a5cbcd43111d084e438870f10b506a63d987790bee2e5c109863a80bb01740d44a85950a0dc26acc775150d14d628d893f035214d2365c6cb0ea92a9e54c8aa6838706540e14d578cf609c403789049aab044c4644c1b882e106460d4d5383ca056a67fc8e710f633fc43240f381e603d41384d519006201438788189a9f227c08988a09a8322bc08988b09a7f17246a04185830a055c69f4d4d845e0a926a5c24f0dc126be4d784869a93215c127883e9a8f22042678884980b0b446024d45898200d43078cda9a87214c38788689a830e645a84d3f97b20e642d14bd997b20092664c47d199134f658e850f0d9e0f441ffc76d07fd34ee5a88a3707320b42289c2fb13dd0ffe47c83ff025a144a69cc3d10aa534de1a0867a9a6b170c162866c9a670e641e54ba583fa2e924f7c2c713dd2e461ac85c10a691e963d287e5172134960b48b7085231fd41488d2491c3236c3f088e09a63008c1914d2f8f761fe2146c7e50f6e0a345264c29856630a21d6c089001906ce2a081b284ef01bc13b42bd8a4a154a15dc2b9049e0a52146c2bb057a0a341d68aa09a5b14fc03e4c3185a230c2695c8ff107534a64478c5798ae21fa693cba3030212ca692c7e51499165e3078596948b31d45224cbb895232ea260c39d0c1a167a1e2c02309810da638082a480fb102c03e83c506d2150c205807d078a105c2834d239092278443b4d2198ce222a68fc8e70ca6234a68dcd1b10753476335888e940b281441e86591089346e32e887e9a3320cc432884d151e000268bc2490fd1340e1598868999f069413d4c5789362212625cc5904e9307e4408a3f88ae201a03ec41700f924ae66786808783212444e8877118e028440a42ef8b5e222a13acccd0d01077e06482a8833b26c42f68a3e824b0fbc1f98564823b077c0cf8034819b07640ad407d88160d942058419019a326c1dd840b0a86141c01084111936106413a811d033a1a7c332869d00fa0bbc092827c85df050c620809504f9067620585430a0e0f040118021082234541bf8c9b0afa033413a811d06a6) (ReplayFast.packedGroup 6 0x21ec6de88ea9a6b214c12786570cd21b843f18d4299db00d44a38cec927f19a468488b3179e21b224ec3d51109018e32e8063093a108a0b5c5bb02d624fa284c6630a111c4e329871298ef19f463b429d8b9a0a72068c00701a1292632a8a489623198c5884d21882228425b5c0071b61113e18b844e92f311544bc43018cba0c02574c62b15d10b5e16b8b6a8eaf196c3ab4a9d8cba2a72553c65d154d016e32a805a868b19741a246c98cae1b2229ac65b0a69016632f805894ff195453f4c7798b231da0bec65f02f933fe32489269897197c67f4c0b8cfa312a068cc0b01a1311e32b8c46951319845444b1186de2c42120c569048106a62b481a8990b198c6904c29823e3212227c621089d279e32f89e68ee712743b94b1f88aa2c7a000c25b0001130632f84c0880b1984202499b8cba266a600c6531a692e463298b909507196454149798caa25e2050c45b01412f6e32a8bda9793122c5e44bab84a63002591c24f17552b763308adc9473197c51c43138c3a0c4a574c54d1851289633e8a248897112c591434986922ba23e2c20d0f892cfe36786cd11f22cfc35443d5849e197424d83d513791c5e38b835c9ac717342a34d339742065418b81c68a1304b42848db69a03134460dc12d0a212cfe2fb819183221552362c5f511f1130617d86090d1110162678a38811f171c260401b80361a74208808e87331ff43618365910a21a441d8b59100d023e60d801b0d8a2cfc6b8808f1b2e369c6b18d01082e355c1b2867706820b946998399135e00c42024da798b222344448d8d9b1a221a6cbc5cd0a8a36842a34d71967e2242362cd711b6a35c400d869d0d3e306c59f808f1b4e1b146cb88888d8b267c362817f121e022448e4d97911a221c2b48d969b4f006c047869d18362cfc4488c591b4e214c4c18dae9b4f20ec6668c59140628145534d718822006c34e8d63811e358623586669a0319e42598d710cce09bc1388175014a243a66bc659084532760c0854698371a6c00d4b3f8d26006a59bc8eb19263272199c17f04de0ccc0e44851911a15b441044df950e201a22bc061100d006e208801b0d4a223c440808f1ac6006c22b84df10fe21445088323160e2212191c5e9199a297c20b8c3f06c60c8a583c66708a6126c5c08a2a93ef0cb44f7c17f04dd267e0bc8b3690a3006c33fc6991121137e351801a88af006c6b186a50d32369c047898283eb093c62c89bd17021fa463b84df0eea1b9459f87890a4a149c356417d8bfa2c843fa86828037006c447410f82fa27da00dc01b011e043c6a58a10821f006c6b1808f1946370c6e28c591a963584087880310be21544288867106e218c14282c3068a1fa43fb81f513c219fc26f82fb094627ba1a2c06108ae1dd4393899f160e0982087c869195e328c6e28c59011e358c00d8d4b1ac2370c66b8419021e211c425883d109e20042f9845713ba07c468087f70b4e16f42df84a50eea15142a386cd082e0d4c0068425028e055c02b86a90b460db429283810689043e6a5810f18362ff2087c24f1146043c40d4d4b88d2199a66bccaf18b2328c6e48dc7049e352c66b8ccd13ba199c3fb87f508d21c9c590899b1029371e425884f162e371c4244d4b91be236446d8ccd1b8d335e66b88e51a961f8a6e4c89b1146227c44e8bc71b8f16ac0f84dc58d2e006a6e1c6a100353586449885710da20fc45986c9101527de2e385450a8e326c5ad46c985f21b224c1c419082e30ec006401b8036223a362c417126d006e00d888885ff171c2a28547193606040bc8bec83af01a4138417d8b8e15142a38c9b02fa05cc5f6401b9ac6023c6e1885300362212087c061050a0bfc4c18baa8037358c43f8655093633f43f487750fc632bc55b808f08da371400d886d107e106420b89f7001a24dc14181731049006e2c386550a5e198c4bc83530a8a0e2406a86c50936195441d8d61049e1e2429285270d66001435a86fd0eaa1c641ae801b075e075c4e0810f0181371632a849b19fa1fa4440883b0cc6093c37285231115370e20c8417001a36fe0bc89369b43326c6cac9d507a6168a655c7e90fc6252c65588e50a461b926c2cb59156625824fbc38513ee2c1e0ae8b0693ef19544fb8cfc9ac7223c4448d951ac61a5c6c246c98566093c3644d958d42358a0d5cb4103560a5a6b1cd950d32358a39bc899107a227c39b88229ac7223c44388851b42023c3338dbf1b86118c43f8889189e22046b1888c9b8710445088da1882236826e0cda3111136864448da11b7f1a546ca492d913224b444e4d559196230c4628d55119936566ca88889b1f23a46c788d69b6b023c6dc4d959b6a36526c4c1171b11353e6a788988d930a1403086c903e936f65a58b1b95321fd2508c419082e2c6c6c18a109b77012407680789b73118c3334db5882236d2493c92704e136de1aa84389b6b1a8c4298c59189e223c66a88909b6728ac448408f8816023a65fc8a9107e21b4412823d11592986422881d144e20e2047ca610d26023a530c08f0d3a023c5308411197d36c6048890e997f160462c8dad197d36be68d80169b5b34b420c8417001a05e45dc8c230a9601bc4ab4a61811e1a742088a6092ab21cc42e884511ae2264461881105f225525bdc88510a620ec579880712aa21a2530c88714c22dec4448c591122))) (q (q (ReplayFast.packedGroup 6 0x11b443f8509115221cc4618c5311a6115416180cb0faa234456a89f90fd200ac3a640cb89ca032a015c8d311a2343c3f587ed0f761e64680802a81970c5449f80350626032c391402b92f6233c3318a030a6a1b9401584cd04a22182284c1df10fe222444685b70a121fa46234509910a220424d87750f4e115403187890a1124fe0648419131e2472189c61d03c60c4c1cf85a489cb0e7430d84e4927b263c00648618cc610e459883548e07146c22a856913d60dbc3cb87cb0fee2c7c2608add0db2268436643ff9112044c1ff8d4080bb355446f88a318b621f446b88e909360b0c2db85690cea1fa43d387750e060174312453591a623443ea893d0fb914262db85690a69077e34d81de87ff115424d83ff0e26258431a811110c21e5a272c933123d0ffe22a850916221c4c4b08a2b04461cf20efc6950c5607d40ef8847107e20f44218845109a213c389896114560bcc2f486af17ad077e447888103be1a544488a05110e316431581f509ca231443a8d0b08aa27843f487e30eea06c44a583df0f12258417d83fe89cb18ac272888490af1a1434082f30bd229d2272c51b099e1394389896114560bcc2f486af883229d448e4509899e115424d89e10fd21f8c3f6877512f606c44a587990f12130428785090a21077e34a889103ea224c44d8897113224fc20b86af0fea1f9462385a7083200346a281e5061e077a357c96114560bcc2f484191abd139627282c30d5e231c42b8a388d5f126c4f087e30d5e252c260493f912e21ac5e3889d058628ac42bc97f1349139627288708d5f126c22a84cf1622215c128825307fe1396272887687ff133c22a849b13c21fa43f687750f322a0c4bc86af07fd215e3708a5b0fc6348a272c71308090c8e1cf81e500190bae4bf89e08467353c451401b90a620ec119869d0646006c2728c5909c6130c3508cf70fea1f9443f888d111e21a432a82b316fa29342d3888b1ade326c1754323803613944484233846621d4191869d11b90c8e44d88cf0cb2006c27288df18b2130c5e885b70d42236a119c69d0036139411988b311521a846a0423390fe313c00d84e518b2138c27384c30d420c8c4478cf70fea1f943fb897b04661f6666f8872846700d41598bd11906169c2518417046608dc13f8cdb00fe003421d8089147d0c8e00d84e51b1e23aa17fc49b129a1f945bf897883eb043c00d84c303ea1f64325864f0d3e20ec17f88c5113622ac67288dd08aa1a6446f8323129a1f9429889791736233c1a985a71add0c8e3bf87f50212294c34242ff83ea1a7c447810f03ea20ec34c8323021e07d43ec883b0a46146c443857d05fe222a3ecc88910761a7c34c86a318b2006c2618323119623ac4738d9b0d021fdc4bd87b1177a01fc13e827f05e6062c5cf855511aa15b44fb88328647006c3ec869f18b20b9c261887f0caa0c8c45988a7115e34242f986810fea1f945cd866f13ae169c15588ad19aa09ba191c87f0d3e24fc448888510ae28441918b06927f1a7c6c448579b22329c44741f59112214c43f88810036215c1738a1503ea316449f8daf04f609f40d28007132a1f5c05286670d4e36b451a493f83ea215c00d82e7142a24fc62c84c304f609f40c5807f1382233443882f916962e7c3fb88c312f629b4229843a938301fc62c84c308aa10ec4bd87f719ee224249fc879119223a413e82f912c201fc3fb886192f6042242ec0690019215e00d84f389e613c401a84a5862e128e5a6891e893b25343f2873113a633fa107c135166507d600d86950d360b9c50a84c304fa01fc0fa88b1119623ac6688baf177907d613e807f18b2195449f8ab708761dfc3f28d42821f006c0fa849d10a61a9434e810e8357235c2e688e4821f193c32384e518b2138c2738503098611b40d5810f006a237c43a88dd041e33045e78bd10d0a128c25287f50fca1c7c5a082bb0daa1c640f9410f8986139462c864709c6096c28d8523021e224401488870b02223c62c8cf70fea1f9412d8d5d0b4e151464d82eb1115043e443857d021e222a24ec85303ea1a7400d81f509ca130c352825b1946093c62c87310fea21a45a588908357096c651824f10d6228c45082ad179e0be45e88b4b07721fd43f2871f035507d600d849d1112193c32584c304b6146c2918da313821a7c0fa885710aa216c433885d10c233d454e86810be632ac43141f58c96368c4e086a3098607d445988af116217cc4e28cf083eb192c6d189c10c8e146c351825b002e21fc4438581111e221455b81f49b1b17cc44641f59122126c0fa49c19382214a655c57d021d27066d182e70a46146c32586470986096c65587d9002e270449f88a9115a22c42c085cd1ac633561e985a09383368c12d86470c9632ac00b85230a36270466a85811b2e222a66ac8d71b1a234a4e0c87f09862702655cda30a46146c327864b0c8e1a6c12d887f002e160c66a810f1956238c39c88c699ab235466a88d69b471a64349887f0986214c44089c1911e146c442864b0c8e096c22a849b19fa27043f4877512f60c0c21c449d893a222269ac7f51695127669a885310fe1a6462c869f093a223a6b8c9b5103534d66d18853003635c443f84c31a6a19744488b1b19ed34d669a8db58d26223a6d8c5eb1139369e4ad86da9ae3214c00d887f1a6a130c34a869b0cba) (ReplayFast.packedGroup 6 0x105c20c827b001a290469d82d30711003e440800f00fa044402d869b01d2010444d88971132227445088230d2a15ac45184050f4a1fd2020c05b0d2a003c02d869b02223164074807d189e18ac50181f50516010446288df11ba342c22a8166808331640dc846d0082233446388cb105215ac58a404198b206e4501825b08aa0c4c020849b14fe19ac3f4877512f2108c1ab8053007a1e2c0a382588373230c22a81b881d301f4007805b0d36313c0888a030d2a316419e889b112e21ac44c88a3178e227445084cf145616bc07487f70fea127c25087a70fca1edc3368c01125a0aac368826f0ea605740db853a867b016c2c1800f0d3601f40888a030cce1a542298c59067a231446f88dd1a16059e0b3877f0fea04245298960867b221423681f50516003c03e811100b618ac34d8c4f0d2a160c3338453062631640dc8a0304b6010424d81670cd61fd43f487a70eea108c029827302ba14dc4488a490a9e28aa020cc5911d6318c4718c8914b610143fb87f512f61edc08484390b2a01041b6815104b10c4e62c81b90626231c2d788ca862731640dc8a0304b60c4c3ef85af0b82170c24d84cf10ee059c389877f0f2a130469e84388627316443d88eb18c6238c6448b110d02296c2d985b10fee1fd43fd897b0f6e1e640848439163a01041b686d10d9a1b5c1b38151134506e650188c311ae2354632849b037228aa0f1c8cf10e620ac46a88d10ada314202dc87f110a003c088807d03c61a4c4438d29111a22242b48455111e21a444587a50bd61e54680805a83c701f415e891f001e07d416c8c11022212fc62c807d04de09c4690817502ae05542598bd916d20a9c13f8ba3077e0bcc61a848300fe02941e183230cce0fd4189856706d610f43c1897b0f661fdc0f188df11d20ea447241e3999a078c62a8bb318bd0c8e4358899113e228c44e829110450c5666686828627115462d8871118623244638301852220a20f1cccd0d1104460fa800f0222247c0f281e30b96183401a80c9054e34fc59e42ff861e25120f1c60f03c6172a088c111019607d215ec88f0467224408bc11711110616119889a822307d4007807d123e1a9c0f282d916d2304415380c7120a09bc663818480fb044434a800f03ea04441888bb10316032c03e80a30832247c20b8d831b16267c6118a4109e2159c696805305560b842a585e90b4e0af417f887e857b231415e887085ff0bfc15e886885ff1d3446e42bd990a1ec43e5888d026726cc4104111801e04cc08841bb803e060449c41b98fea059e32a849c826715f4096c99f123d04460fa800f00fa1a9a051c581078d023e59e8b4504e20604037802480fb01f416c8dad133e09bc6938957018e0ad203ec5cd1a4e00de2a5807d0a8d003e440800f111100ae3c48a9d067214d2007c88503ea00ac00780a3194621fc088887b107200dc34a80cb10f217ac43b403788aa17a4331852f10fa133c30485fd15f62be443b85c7011e0c542cb859f0b420bfc01a83530efe04041918979087200dc3b8855106aa0944370411183ea00ac00780a310fe059c44781df0bd607d42f4811103722122088c49b08aa04cc3ba89db0f12198c099897b0bea17dc2f481110876130c1704111858628040968d0102221e543ce87e50d8618c456a41338bea17dc3cb87e91a022b5431785bf0b7a145c099891083730c44357416790fe07d4015800f02ce22442f486070c1206ac5eb8b0f0b8e167c2d08419064506ae267849b08aa278425387e90fda1dd44bd87990f1204246808a0082cf07d4015800f014617a46cd88eb0afa322452f83150b8e23dc1b140a38bd21a6c349816711d233342e680a282cf1a4c2f4852f0bd617cc57481ab0147167c2d08c9b03ba0794490400f90d2003c44240a1856e07a2008c2c3157d003e41d887f001e1fa43fb865d0022198c4d5889080231a4c4478d29058619ba007c86910760c4c007856d1042003c2b389830055003e442887f062600ac365852f0022198c22a87750cba018c3d881650e1a20840508283048e063424c80a3001e243421241658cc60db415e400f8d8e1b3400781650375028e3d887270cc614bc19e835d0a121d541298787003902863d8866310420634123828312f611543ba865d0e1a14bc2108789067a1c0c35486b3025a1b1c378800f010e06e40b38ac68023198c22a87750f621bd40308285026a26d4050830101461264040833d09ca0042365c3ff0055004600886cb06b91c0e354874f15361c5c1fd89d90fa114d61288a9a8a1314bc54d818d104113960c68a9a867b198c1b6833d0aa50ffe2c08982862b15f45af43139076077c43f88851ada223c24d89e10fc6252c6d941df8d2a223202ec5bd07f6127c31c8a2f15a900ae0ef802b00ba211c41f883d108620e4422884b109e115458784cf06261e5c58e870280bb221c02e8868826304c4288405d9102222402e888486271ec44e8818b12f63184084405d90fe017401583131122133c2f987730e050c4e4bd87b1112204244e8807f031609fa02ec1df111900ae34981df140a07d40158847107e20f44218839108a21344258113109e032c423884b0ad2126c22a8849196a2c5c5fa805a8057077c50281f5051600ac4478d5518b2017466e83ff0936233c45488731b3227844bf8a2a8057223c0ef8a0503ea)) (q (ReplayFast.packedGroup 6 0x1f9447f8868819b32ec23f81d9054e0824066460f923e120c2a7847c8c1b1fa43ba88810c1326d440346078c9614dc54845cb914635c445943018602247a23ec483023a15dc48f800b08220dec4a8411d8822247c005848306f611f42e5811d005e189c4d645cb8822247c005848306f611f40aa85650b8613922cbc6830a2e2dc4445451795ee235a23ec483123e30d423e44f18b6e19b2258c37b0abd11f649f84f0853f120c14f8577123e153c2e54323804229a214fc517060a0a7a180c39d08f90a7e14f891f0b96145c17984830342155c1f8857b0ae6313c208847d18e22244191888f1b02165c6848d071922126c330830110e111f630b8932853f1a7c28b891f090611f420885cb05e606841f885670af615cc2ab84b105420a7c23f815b0cf605742d3827f00fe1344303432395260c8a256c4ad1115181e4488c870646221c32c86830fee1e9c4bd85370a3a1bfa258c487096212cc48b85fd83b20a9a2f2c4a712ba24d42b045cb986a145a2e1c2370c4d17062c98d2f0d0511f65f8847d03ca19ec48982a68b670aa40ac837b0ac516c61a6800c8b2f19ac3f1894b110222144468b631115155e1f683e91359154620b8419094315cc2504517882e145a066c1a10199153e0d083f08a2f1064241850989ca0032283c5630abe08d431344f194ea186401a44e5834209ea268c88b09832244256c5ed111912a62d4888a894f158c554855e89430dec250893689470fb41f4855e87e315841f885628943360c2b141e398e2280c33a89f303c5115e22b84228907003c34b8482893f059c01a449d99b2222224ccacd04f9120e208801a887b09bc0ba800c884b148c2ca44058ada26ca200c8eb11aa239c43d88330522238a1ddccdf10e9006e00786a100350d6e51d868486ab2b34154410f858620ea063c00b1589006e00780c7021e1a9400d433d9116279c444413390d2222c2d5813286272ee448f40c7801e031c27384e3006a0c3425140c7801e031c34e82bc818f031c182833c818f003c34e835b189e223c1aa8c59077612fc6388891199a105c20c800d018e0bcc21e86830fea34843f28d4b0906320a063c313090a11fc063431386260aa2063c41706fe10646668487018e2c4c66583f7080200940ec82a30556082464180cd0fd21fac0c581950f621de4084863911c10eee007869d06b6313c4478c59082e106400681e5080a0bcc61a839d077616942d385e911221a0c21287f50fca34843368d4b09070aac6088584884b1a0c3fa87e5107623fc3ec8874880b1064006800f131e28dc06384850776032c13d81951a4216146a5435b801e0d6c65d84a9082e11fc48f81d902ee0a9c3e2850686b7101419e800f0d3a0bcc65b891f082e0dfc25f8c59186a10940638485053e332c2008363004a05dc1ad826f0a0e159c2c085a7087a21f463688eb0586213a21ecccd0d061fd43f288691a56223a212c69d090e326c1f28393084a007c0ec8177054e141c5a280ca884b00942f285450a96155c0ab80f5054d0cf620284bf06aa105c1bf8419001e0cf40638485123a2c4c6658401004a0d8c0ec8177054608342a54405801e10142568cbb07123322202c419082e1014063848507120eea202c4170832121c1ce8c3512790d6e2a4820b0a890d56064830f067b0aa420c8417001a0c4e0ac827a83c731c40f188d285e3008400f85e6859b08d42d242138936354409a82128597353415342c985561aea12fc87f08b6201a12cc2fd14e50846471884d10f6239c11e8832812302440064147828e23620fac87513ce21da0dcc8cf13ce23420ccc5a70cee08420c2c5850ccd059e1868198828f236c41685a9144d04264288888820f082c0c440cb841a0bc2020c08d1309003e208800f110100e601c866e801f0104351800e8083003c34c80cb001e07d4167827100a6010434f8107030a355422a8c4f119e236c46e8d0b0b6e108c4b48b9a820f010400780cb0d3e06146aa845503ea0b3c1388053189e1b8c0ae825b063a0a2c083849b08461dc43bb877512961ea43f481090c4a19ac2e08c490fd2126c337866b08aa287c166410991ae36645154107801e03a634f888e8197003c34c80410196280c5028c59020e31c40748d55030a223c53f8167093619ac3f487e30f4e252c0a3884f11ae23a412f85690a6d041e34f800e819707d40658041001e1a7c0c2888f18b228140fa869f1aaa126c22a831d05160c144b2827b082e301403f818b074e041c42788df11ae23a428d85690b6e0d6c1b6836f021220d44a187a30f561ea44a0877d0d821fac21d80630f1219d426882c9167d04264b283051742003404489ed10360aac33989b4820f126c22a84cf02121dfc4bd87e50f2e1fdc50f8b9b0cde14445158961059a041c11182ca8083003c0fa80411b261b8a0b3c65508aa126c21187710eea252c3f4866b192a051e26782748223195424d84cf0d0a248c2114041801e1a8c00786990081016e1b68a9a80830104007869f194603a402d887e81d3231446d88df11b223746858a4680b7003c34f804118b2328c02d88c9001e1a7c46588c703ea0c1413d818b0832105c0068195148220a4155856d149a2734675407d8f0228e202dc89108aa328c2978ccd099e1a043fb87f50eea1f94447849b194a32d4211825d1539010600781f5060a) (ReplayFast.packedGroup 6 0xecc1078d5b1b72084c434420f8aee1a8c07986a107e62b9c34d84a3014a223c62787750fd219bc0fc82ab08a61dc438d894b060209c41078db905fe0d8c1648477071627f42c488730a261a1a17fc577088a2b5a164cd7910ed083e3ba87e9129a1e5445482ff17ee01bc03485b11159044605288810aee1a8c07986a107e62b9c34d84a3111e114c6dc8c4f02220c044348807110604d43c7851100a61e5416482708223313c4348807041e350a052c69b111e1a5444880f30d422b9c2588885014a1f8c4a5896105e609f451485de814b1a8c07983f309461a6c6278b970aee0fcc079869b0946313c33782ab0d422b9c22984b1110a09c4029806f00d202942d881110bad16c656b860b0fe616c43f341118cc225cc08844b1886a128c57386a108d5128e37186a1110a2b9c22f88810d4621a435180f30d420fcc57386951732117c2058a7908a6224425186af0a21128e33087970f261bd44bd894b0d0a0bcc13d827d034201fc3c58a7b00a61c4a21fc34d094612c21f9c3f3081603cc1f986e30f2215dc333845f17321a6c34a86a10d4629e437886ff087e2b2c0d08b24887f1984333845304f609f40d0807f0f16014c38186f312961df4340843f0bd20dac2af47038e261c5c246881910661c0c43d471790e220a4381880e8e27203443788270e070a2450e46ff94de23aa378c8a71162123445246e38aee11f21f9c69b0aee199c35086b907e6118c318c417123e06844d443f38d421a6c69086b8808f1e2c02383f2832f105c20c800d032e26a2308c6a11109175e44c89fd113915c6267897d12c10d8e45b88bf0b5e22ea0ddc78f111d03ce0798577133d03ce2bb81bb0d420d8c333847d01e62a8c5ee8377068e0dd40d1846b002a151401a86ff0bad03ce35081bb0c8603ca1b1c40d03750bfe40588a7137221b2149c87b092221aa0ddc8f30aee003405181bb0d461a6c350840f0096013c149866708d609c430982ff05d90a4e2bb800d081e008414985710c860d8c2a242938d42003420788f3009e012c05186a305261844309c2a10c6118462358ae4852723cc018837a81e715dc2a286130c220a4c0dd835f006a0054012866701e61bc420986e28de3022c37846ff811604ec378c06f01591b8e206846a8dbf160c3334119964633bc36f40f788ce02cc057843301ee04622dcc5b917191b5e0468c6886632b4c1988ac08d97060401246c782d215bc2db81f68263123c09846c1913222dc24588c28d73292c45f88cb091622822c7c25f110914a62c785290b8914ae0a982510b8a14ac3984551870601cc2338ba90cce06f40e0827b1432154405946378af611f216fc6e903360b7c2bd80a9038d177e052827b132a1e2a2a8cd6505410e8e25183a2859b2c1416644ff8d721d7421d84391402000c1b944fb89f6047427f45438846292c24588be81fb01d4333827304e2150c07e84328a1301d42338c03016513ce1388b4500ea261a252c2c3048e1cbc19043c98a3a16a44b789b0823b1a5c08e41eb83d6227a1c7c61d0bbd05862d5892502c21f6a0c4c5bd0c6d060e6578836823b102c27984a5090606240c1811d071d060e279840b0906062434a8693060212940c143c58e6e21520c1cc3d071e0c641ce8a630792060a0c4c41103120f1408ec40b090615cc08e83f1126e10646c143c58816120c2a881898816120c0c4868d051b105c20c850883d70a344504189831213cc18c8690831310442058301094a1b0434c868d0d26120c2798417083200d400681a10aae0fc45f38665002a09fc36383c503d62fec0ad818904e2014c2448ab7189e21fc21187750fd2350a363c48715da03ac61446c18816120c25284f3177e1a422b8c5710abd133644b886b107a29ac404438f941230f206fc0df071d0dbe1b784cc8d7709142d6863a8d67066c61c42438b5a090c31d44cd899a10e2357c135100d1a2615786ce82c30d5c2b7816116e119d646988c3102220ac63d876910e50ebe1da83af0a1d19ce424884b149a2132318c015015905de0bb85468c4b239c41989b310f50d361a6855e8c1f066c0e34607991a21ec41988d510ca21341238169055a093c60e45df862e1a422d9c2830ffd165e2338a6c8a5b1e9c31245178ade2d92277c6531b3d11fe686885e8073195c01c41838c2e35aa011c937158a060c011836288fb066c5658a288803128c1a684a687e7309c3c543938c321692180c0c90906247c0d08bb0854303cc0a1429998f60c82093c8970532227a08ec61f06ea157a066c9c70d0103260668483023a15dc092891f0016264401a84ef0192049c2d9412587de0fcc2af411d824a047214fc66f0b6e31f2050c0a1055108ae11582270ac1076611682310ac104960668483024a068448f40cd853e1a8414f86a5123e002c241829f08fa0c0434e860f0ae634542ef80cd03b20a8459e8557090e09bc138817511d90a861c9897683b3120c14f847d123e033430785730af6159c20883010d3a06842ab848709ca0bcc150815b02ba076445888eb0cc210020eccc4f08fe145c5868c7103b223a443e852d10690766627847f161a31c40ec8af511fe1fa43d386070b2d11fe23f86310423084446a463198e218c4474887d109e241c41a46318cc21a0c3fb87f50f4e1f946418c7d03b22dc4424447f997e22ba0eccc710fea))))) (q (q (q (ReplayFast.packedGroup 6 0xb0632c82f704ce2b44130825305820f8a344cb430cd517d62b485f51a7218e2278c683173a1fd424887e5117a13c445b4679891a221232ec5a107da168a308c61714cd179e2d085a5077e0e8229ac26f04e22e9415384091b750b7e1618b8284a30c3439941b5848e15bc0da420f806200cc18d41538a360d5c1ac87b10cbe27442f9873f0dca1a040a787f50e421edc23c847700860f5c35887150ec60e442d4819d126226640ea40f18f2e1e543ba87e503762eec3cf407d911a223c4438113111101e618084bd00da20ec4428301097a01b4308887f094621fc03c8301097a1a4c34d848908c629b4374820f06022244441843500fa222432f80f104ea0bcc42b85e680fb223464087f50e4211dc3fb87b10cba221c444851b0e7e054c37283d7067e094c5424079860212f433c86930d361844036848914f201f46268cbd05be01e44358897112a2a4c404813504a101e653c8689110a01e4436845d101501e632e828b0cc21bec3fb87f50ff61dd44bd87210f3226d43c48063142610e423c8477102e201419c83af00f21d5c378853514b51bee3308aeb13d20bcc37d8a2915f51bee22e8817145217cc40942df989a20044218841107220fc09a866104a314443ca87930e42252c31e407d860212f4036883b0df60c0425e86930d361844244816705be2adc43f8c5914f222044468885111219744418891151601f452d87f70ff601fc12982510eea25ec3cc827f04fa284c58f818b05e60ce45cf8a9a8df70c0425e86930d361844244816710fe0b7c37f86fb10d11bfe1808d6d09791bee53c828b18b222244408883110a224437886f38be62baa378c4550ee619743fb87f50ff61dd44bd87210f32284c3c4833908f211dc58f86ed9a02143c05f83cf0e951b4e22e88688d13210443788b508ba2032316c885110613144404619986620ea308c3010d3e12f22f3c7d3082600322cec02106462b0c15245438eea2adc442854310fd111e4cf817f093e243c33384470129166e5ed84a792d21e3a24fc90f005e048c66743d183ca0a9a11cc48d168628f20cfc035033e078430c8238824b049425343bd8066185c5bc420b8416179a1cbc4c9112d0446088888486e735944ae417182e22ca2008c8b10de2202c41f882513c21f340084369917a22bc42588171192239c22c84c5026a123459989e0856b2c142d2425d8d6609740cd88f1126a048c13f41fd8d02088c34240fb9b62227a078c65f0d0901b616c806d009609c203ccb1d09162f24680847908ee0f4405f833f0df61d6c1b9406d8d361a4c34e80f105b203ec5d1806d060207f4137827100f236ec0108a21054e0a942cd81e50b3a2e94006830f093e104c1a784f9194107f60fe80fb174617742e682d900da03c46dd8bb906d107f616c827080db03ec5d182d900da176c279406d81f62e8c205806d056903ee34980f105b20e5c60380fb143607f413740fb81f60ef22ebc34b0a890ef603c8270872f12bc06441e98dd22b945d241c18d262242078c69311220b64138806f04de0e0c180806902f607f40128157001a1a74349869f038229e42eb83bd174a059c0f489051aae0e5c2cf85e901e20a94179868681e303c450680ce82f70b640bd43bd85b209c4034806f07060c04137808f13de05e40c08957001a2e8c1af83bd0a8a15cc512890f0116033c152870105e618b42cf45d785b20e0c180869d0d3e09bc138806903821a4c53c806f0fee25ec2eb808f13de05e44ab8ab7001a0d7c2a28573144a243c03f8d368baf1a7444287f70eea0b641c183010d3a1a7c137827103821a4c53c80530c22175c44a88b7114a115466b461185b20e0c180888305b20e0c2ffc48b10fd177e51289cf115507066dc82ff038200522ebc7f50e421fdc3ba82d904e2014c137869d08f202d41538ba50bae21fc66b88868baf2adc6dc81bd17590ad616c826f04e21e445d2807502f7304c5b4406d85b230440bd827109e601b403a85d3056a033c017812103d22da22a0c9a9069e158a13bc9570a8209da2d8c6530b6e28f20dfcdb905fe2eb40df80148b1312a4443457594862262298c5cd16b9081e103824c8a57241433d4529849e2562289c66114f6135c55a41dd803e07745f944b18cce160c35344a390d220ec20e8503100e0fcc08e86931106223c6948c3312d227821f9c891107621a420e8503100e2dec06488830916132422e43b784f609f41d9c1a1008d0d8e369868085ff2b4c560811b054109764788377033615d41f886b317ca003451189a71319038e1c585ff0b2500f63f2894d0f3e19ac21081f901c60edc36686b7003a1bb43aa87c3007a019412e82ff0a521cc201ec003007a14c41ae42ff929a10841db87890a561aa2158cab90ff5084e15580cc814b1a54448869b014a223a079c2b10d11029635188690426214c2bb80a51b72201c079869b0946313c2bb83f30e1e1fbc36182b305f21a844428db9002604d453e83250476264c41040a58d2a1a840528d4711210b2621a898a84270294251869506021844107c8830223132444840a581e61a6c251857715ce114c1f986a10d460294088889710d622844498db9101204d428887950fca0bfc2eb4111814a2b9c4c58695112215dc35180f30d420fcc573869b094602944478c4f08a604444a687750f2a1fa4288850f0cd6) (q (ReplayFast.packedGroup 6 0x15ec2b985e3041a1a74532869f035b102c08e80c912aa22445bd8290824b04941a683a283070ddc2af412587da189c6bd802f0801046e08e88908127024c47a811b0082005208dc4630812105436b41198506240416186c70fd1024e0498885035a2244204887f0822220c47a8413081206b408c883b0126046c24584c9030601a4403882118660a1c3b8894b024a193432f894f155a057449b4125911a005c4d88124830701a426f87710eee1dec4a587a90e5a2234443880710421d7c3118017024b222c42b88528237122c26f87711296046c264888919023634340411b91ea24bc22286e88233024c0d6840908221a6c35c86a310760fcc438880f112e22d446589e100c2163c25340f3893a1a02049c6a5035a102420884150826024c224844b09d613a408d86a10d3a049408c8409082623d461d80f28237046c2bd85810b061a74079411b812613a4275844b035a1054209811b0aee15f44488cf3186a0d7a08dc09309d213ac0d681830b0a186408d4183812613a4275844b0892105420988f512ce0c24511411b835a112c2048411082a104c08cc3c1186a33ca079c1ad0579024e0d68409082223d41be81a10c6e04642bb857302360bcc0498c3506f218444d685e90d3a2244638882101e6060c10840f3909220e4425884101e621120c1c56700d221a41618c83120e1fa412488d28237139447a409391ea0684107827f089a024c49489ac82330df431b85b311ea068423081ad0812104420986a10d3a25441f88561089a17a451182f30bca30dc11b85c3023621a41568119102e202440688010ffe124425241198b660bcc43482ad00d20ac444883c51312060c161806109e2193401c8119133612445e28725117a209c16fc74316cd060e4258183103a341442242b185e60ab4034893707c605742d385cf056212246bf87e90e4e20ec16f838510a90ab603488e7109a327c419860710ca19341238937055a057460e437d88c206b4350869d06fa29b415e437d882206b4204806902120f042288805102e2004409881b10321ffc16185f3048e28cc2d385ab06fa2052228c411081206b41e085b308a2223a1bec411082a104c1be88f488a3042420888f508121054209883b08a2227c43588a31136208c2f989070b4e16ac1be889c88a321a4208840911ea20ec0848069082a104c27a8491188622f446088270be6241c2d385ab11760df60f28b510b4219741be83a10c5208dc2ce845089eb018408489e10fd21dd4393842705be0d4c0ae8889111a224441085f300fa293c48344578b7e0b142ac43c180d22cdc22b886909ee0f0467e87e90fc61c9c4a586af108e213c41b8b0f09e91abe1618da9133516ce35788050b662002357c6af050e0a1440f46af90720a2440e44f79002204c40d88030cbe2ff227ac65f13b90d7e1af888888af01a4451889b0cbe32e21e0c4911886210446088590cbe1b220d6c40908221a640d680690d261a5c346868f0d720f043f4888f05c233f21e0c6970d261ae417980690eea0c4441d83c119fa1fbc3618457099a215222bc0690b1e115a1e0c81911962a1c45041ad882a104c0d684f709ea112c67941ad84f61a542048699035a104434b86930d721a4447a81950d5e186c13e807f111e0424444883b0b1e21a44f087e90dea0f046ba8cc51af91abe554809304f906b647a8659035a1abc5f08035034225c2357c4150826112427b868b12cd196647a868d128e0de44d6461991ea10245dc869d08121a7c44283f387e621fa309cbb911e917762e685451ac6365c64d806d16b5128e204887f0d3a221434f85811b72028c25145d78d3a22122d4c38b181d14a643e866110d908be1178b5316320e4a1afc65f06bd11d613e827b0fae001c0d2446f900e18644414397872e22521ecc8ab13ce22b21afc8871076214c41088690a52222216cc65b10750a4641e886b112e208c42a88090db6256c5ac423f96f621fa0bdc45d102503ce2d4856f13660a4432287c90f6e2b8c11f83ab0c9a1f1c4a5868707b224c438f87e508da137423784c908ea27f40bd81d1052e03cc47c417b8b5215bc4d987cb0f4e147414886450a6e05743e487b71262072c1af888f02f61a7442d417b85b21eb4153804901da05ea1afc23d107507ee19b824b03f60a8a125c24b04f50ac650a831b0a3200c4201406990fe1964034888685430ac45a5406980d2346a13bc66708c21a9a034c069196d09b623185810ae602345d68ac10366243c0ac8d650cba2572034c06904ee160413680150d3e1a7417f427780d223d40058dbe84db2ee447a806883031444357886880d301a45dc81810ae6160424f890f009e02520c0c0690d3a3582034c69d0d3e06044cf826d00de01a44ab800d0bba15141af802484db267c6bb8271002a19dc044827d015a046c30940898112175c00641818d3a1a7c2b985810302308c24f82a10cca31020c0c06d0d3a070455b869f0ae61604241818105ca255c1a0826d00d2152c1af841b0019060633e8a790c8a09bc0eb8277030205e4006890f00fe1bc449587f712f634da2d6c6470b5a073c2ca45dd8bba327237fc46915c91b2e365826e8df7171c55846f180160d445f645c18c8a191c2e04563801626a21f1c5450a8e36543b2834986920fb42d042f7946e03bc4c740c787e2158c4d48c8b018d) (ReplayFast.packedGroup 6 0x135c4208bfd10b103d667d8c5901d61fd43f28cb10cd903ae3408cf718dd030e23284b7081a1024207800d01d6030c28c840307ca0f9c49940c383ca03d407780c30546140418482b081eb263c1a683eb186903ae07a80eb07a1040606985c70b9a004435340d38b8e17342e78389002200c403585d10d4a034c204888f19623692018c06901ee1734007801100d617441c485cf0b8e169c01888e71926237445f88331b362cdc2b680d30c4a1f1c4a58aeb0d0622c417982f711e9034e1828c3105a203ac1258336806303dc007806b0b8e169c018884b1082211c587881d107a2f6c32f87eb0fc61de44a584050d0220e42648bd2806321fc2d385c70b9a0e24007801101ee005406981090d4a22344448821006221a2069c0690d7219ac3f4877501a6025c030858f0f1e220a069c0690d7219ac40388830fd21dd435c80d501a61a9c09f8ad301662adc029878e81a722343f687990fc6252c229846318b231dc53c88850d02088c2ef80d315fe06ac31a810a81ef004444840d38fda1e642888884806317cc483402380460d2c562401180d6024c00880310d2e01ac00785cd0b4e106c44286b9111e220c2298069147a1fa43ba887f08420d4c3328ac48023173400786970062169c0388ab70022223c4408667110a034c3318aac81a700544418069147a1fa44bd8543133a014c03f80ae80231a5c01880710b8e173434c800f0d7201ac2d38011111e21a441d8ad505861fa43f787750d861824093407180d6024a018c4090d2e01ac00783890b9a171c2d3807108ce103c2068429001a034c332800d0d2e01ac00783890b9e17342d386990a9216cc0ae81570062223a069c699024a034c447407180e214fc33340718d32005434b8389020201c407b41018d32173c2e38697080e01ac00783890b9a169c206837f081e0034008888f024a034c080809519da09f418882f30d1e0fd41c0888519f620ec32b866d0fde1b0c09d84c5104e203460a886e827708e44414101805e0c6423a869081a7042406a85e90c3a186c4a38035020204ec0698cfb021220ec32b8a3114660fec1fc8b0310d104ee061898e825b26cc434412586d221e2069c8c9108620a44838870806316941d0803107d6051417082e901a6049424480ff00a604b424688431646216a096c84116462162092c88f10760e144294011915e229c008886c81fb05e40ad406b80d6028c2e885cf03662cb44cf849f121e013c223800d011e0d4407e8317059a09ea07ec1e7006a186c2d2406b871201ac538806b071217342e380fd08ca1a9a035c5cd001e17441c485cf0b8e169c0d98b2d024a085c61f827100d6111a092c88f01461a9c084866708d209dc229899f00d2111c487806b00fe09c4155866d0fd225ec4418821112229ec45588af0ab229ec123886c818b310c44d400f818a0494205800e824b04942b9812c824b102c034811d0b9a171c1af8197024a10441bb41258b4e17341af80c5024a078409d8069033e33d442a8837100619ac6ac87e8833f169c1af85cd018a04940f0813b03b2067c3f441d9974e2e6c41e419f824a201c2d3811d06be03140928197033e01a400b866103b2104441f41d98eea03142e681e10b4e0d7c092813b13b621fa0cfc8671146206c41a884f050e01845914197818a078409286e9082211aa09dc85b1086232c407889700c22c8c1438ae5105209742354125832e07842e685c7018a0d7c2e883890b4e15cc092813b0bca00d40ec822b0726067c1cf802282770e7430b82b507e1049600a8069023a04ec20883770656219c42782b901162e14092432b910201a4330832a86ef3464475419783c217342e785d10af210440cb41e18816120a062c419123a0ddc1af8389018a102c2418573090a078430b8c2107e10dde2e88cbb08161044241857306ee121c2cc843e86ef139c271848103c300d40f0839286bf102c180434d931e0c24499432f85e60aac1ad42e7811a00545b582ff18d10b96172827085630fac499426392da098a156c08d130223d2148c48d04930b0c4f0896b0f0907563a787550e221b6400e81d50996110211fc07309a5084622f86de82eb03240ba807d023505d60c380c9023a15ec0d686e908ca004c0ba80a503ae1a9a106c5390ca61af20ebc993065e28a20bac187035a1ba4009845f0af605d20d6c4670dd1061e31b848282eb066c04f89930ac6080c0c3412591462334459874d11d5032609284b301920b8c0eb40c982361a7c09284ab02ea047420580c9047d05d634f8125096606b4171817483af105c20c843c82eb09bc0eb8175123906b609284ab0d36102c241811d019210440d685730c6106b643f888b112201a464381ad10f2218c4698c4910962d2c28e8b1a835b221c2f6851d154e20ea092c40b024a104434d8483023a032420b8419001a068413f827b011606b434f820e835b0dec2e18966824b106434f840b090604942b9891f0a9e10442058483024a247c00584a0824b1a6c2058483024a0474064869d035a288433d80ef090e112c208841705ce003450a8a22835b047420580c90d3a120c092841109fa06b420b800d144631cc18d41ad823a00bc17389ae824b1a6c08e840b090606b4092820d0cf6032434f8d21142d06b620584830ae615ec34e869f1a4206b2106c69b0816120c08e83bf024a))) (q (ReplayFast.packedGroup 6 0x23e439d834d07560d5c1c8434d8a2e109c01d8b0a869325fc5ed43459ac617343b285450692168a015c7fb0f321fdc4bd87751426115458f802a861316c429687e8859f15cc2ee42c58f3e2eec3c74203881a2ca40f282290cba080a025c2cd009504860908006845316842d183ed0741080e191816083770c2431f4161986a0a8a0abc34500e3134434981bb02ae0b3c1a68203027e134408e888d110a01c4434413f8dd2066c04f846b015209fa038c6b9156e01a4445887f11022084441888f0be217bc4fc84c50b5604fc34487e90fc61fb41c683870f4e1dd438d8799084611e45e48b1d00e200ec31986d902c22bba101c4d1023a0d341678157111a06ec1498013013e1a4c442888b10d2201c44088211106223c2f88459026a091c14484c50b56123428887950f3a1f9439086c30ce211e423b8a55025e0b1408685a8813f027c0cd899304f6080c114435f8a9205545624345895a0d121a6c4ad0cfd0b3e0ab81bb0bd2157c222866685931dd43f48d1c8133133c3308ad90a2218bc04c87e9173506ee25681ba847f2e4c43f41bb91221a4c0dd4115810604520ddc1bb095a046a0ddc88b03761a6426041bb911a06ec44585ed068906ee44581570ae631c42bd8567111a06ec143888e8377055c2b9857b0ace22144108c71111e21a412381bb100e220c44385b10fd21fbc3d386c316e22e3c3b441bb802a085c0cb87e90f4e1dd443f8883110e2dc40ae823f1b0e06ea11fc2ad156d085e2338509047d055e0ab888c83f303744884157911217ac445412b823a120c12e8411000500162b985448007220c164832508be118423184530cd212f4034888d02222244410887f100e000c00287970f2a1dd43f28c330f1e19bc5dd883a800721fc44689f900050016288813510d2143c1fc83fb07ee0d4c095877518661e3c41d805300ae09c413982ab059e085c0ae879f10a61f8c4a5871b08ee0e041e585a7000a17b44d8864b152d001619d812b0f4e0d341c8856f0a6e1d9c290800482571e343f489d70b620d32001c069111a0444448887f100e10843b8894d0eea252c38d87950fd2287c23c84770a1e04ac337866b02ae0f3c31781f90d9a1a1c37b836715420e4400180be869b132423b8bb7075e0cec1e7835d12760e42192c45f08c2315a136c60b0b4105060c489b713a1040656285490a8a055432189e2811b102404984610d4a1a5c1a68a6d02820054080808d04fa2eb4107837282031bfc241846114da36e42b3869d111a1a5c046827d061e2eb4569826d121e0bcc003815902520a9c155810111d6237402c88e2820301a41928ccd0202197c416887518562362192c87d106a31ac46f410180d2333418a8b9d0ffa042c08086c3048e0c921a6c69711220ab434e807c81db03b402643458d2e22420cfc5ab033d0ce62fb86c480971e2c584804b184a2d5219bc4910e1d06be441883b10fe06bc4034335991a2234429867d06ee0cac41d85b700522e9c33087e9104a1e9c2b78b46865719f45488d9c86332b3c5948b5103ca155c61a8035188a288a18bc9b306131fc40934287910e2084434828710750bde26c8083087500f6248803c85df0bf452b42e9889e281a173c4e11715047e1778886809b013408f8006809b013408f800885a3137417e868484130b0c3cf41438a661642057c1ad08ce01cc5d48383002a02bc10485091392022c012833502861a7463f42cd83420ad613d827f02460252115c4630455054e264848b0ad206243fb877502a61082158c4c509222aac2d8429388ce199a143cd1711fd098e217824b82f22ca2095c4d5025500f64a6803d0f1d08e60d08b2883c719a40f141618ca60582115c2ad05cd07ae034854280472ca401141e78cae098a0ecc4550ae106ce28d85f4835701a4652419f8ada330a0cbc0691529062632f86f281c7148c07141738cc229420b5c4110c61056e22a836e82af19540c4413f8caa2dba09dc56902d5049e3308aea8037047400d40cf88163482028c6571a1d0036028800c8097012c006404980920032027c04f0019002600480ce800f001c0674095800e025207dc0691136215407d81ea824b2084144858a8217209c248882282030a4c43740f58812105447a841301ea09fc13e81951b060c2c0498b09002a1a5c17f40f780c2197207ac8f5081202345dc80928187205c40287ff155e200a038c48b183500be019802f09f60e3a030c00f071203542e685c70b4e161c0358011006201c406180f5111e16046a5858114da1a94229887f100e03dc62c806902021244030866b109e1fa43ba85ca8203210443782c311fe0a141a287e880c3124426b859b17020184587868081ef2294405859b00c220fa07ac5a70b8e17341c480d5001e01ac018858700e21a5c061c87f0c5a030a069c885098a220a061c6b900d234746e0888f01861ae444280690fd21dd455b842308421fb43cc87e30e3625ec297850f075e21a4440883b110610e45988339060604ec23c83d50dd9030e34c888f111a29e462c88851106030c3f1894b1112273c44840c3996228f2018c0110b02103c206800d02e615242148a6c8023040406985c70b9a173c1c48011006203dc00785a70212030c07a88dd1b36312c3f8862481eb171c2e78389001e004401881010186034c07b806b0b4e102462c8c9701ea) (q (ReplayFast.packedGroup 6 0x22340968a6d10410286349889100361a6c1b2832b07020d1c034869d14f2064460587fd0d861fe43bc87f70f621a7c132867b091212e450d81ed03b605dc448832b14f2302c3fa87210fee1ec425f84f905360e04203888d1102220c444888b075211e41b580b501720fd442982cb0141076e2c0883b110a2234195886902ae0a6c323864511121554410818b0506091c0c7863f04f60bcc06f419180d217345a485a31436076c594401b86ca1a4c1c083470d3a1a6c00d86650d3e02042e68190810301a4233845314f22244195829b0c8e19140ab888d18161fdc3fc87fb12f61ec43bc879910d2221444188891102222c1c6838b070e29ec35d880705ee020200dc2ab06ca1a4c1c0834700d21a7453c889104ca19243228677069a16041b785310b3e168c1b085e90d02245c59487f510a61c7c00d436f869a0d9434983470d3a29e4132832b05361a6c41d81570b020aac44886470c8a1a7c60587f70ffa1ec43618869111a22242aa882103160a0c12389e506410d3633b83650d260e041a380690d3a29e444882650d360cac34f8191181620ec3fe8a6d05261b0c43488850186245c1b08544832327542d18d63069a0f4a05cc387071a0a6c323864501762a7c05c85a90c020642195c36f065615cc117437780e6308c594436f865615cc1af832b0af601a400a869f0d3a085c1368365881201a21afcbc3111d0cde419865710390cae15c806885772a7c23c429b85760a6c132835f10a601a414d869d05760cac34f833711222d842cb84090c8a0d1c53c836387322d2a1afc0690536159c15d832b0d3e165c009869b02ce071c0ca8b28869b01a42e68b5116510d1e2058068866f1a4c14d432b80d20a6c2b3869b057604244a98667018e10a41af40c390a60be45ac80c285770aec14d42d985b215bc3cd42d9906215ac46d42bb8ace1a7c034869b110e1cd42338bc11312004c04f88888537223c14d8bc285732ca420481a10a810a7e0518cb28537223c32b8567107601a4142c99f165109b61668b2884d315fc1e34085870e16b44cc84730c921b34550829b03a2074c36c80850d5109961318068814300d418780a084bb047c33542138cbe09fc13e818b0425058e3ae87590276058c00e80b70d5908de2338812845f0b644434027804e22aa109c2f317dd07ce469869b11a907be28d8a8882a711540a941ab8bd2084a0bec35706c505be24885b70d1219ac3f1894b0e3626c41a6847882970cec3a8873b06ba16bc1c8411b841e0c6c11b822e82170a7c33540db8b62221a062c0150d3e085a019c26f04f605540d28033045a0582060cc2f0ac9019e47a834f06f60fa410083bc807f0d4c21940278a3622a2000c001112200fc3f286690d2e009a01fc11d0002224201bc0010236220c00088910d2e19e43f289bc8037072c0ac89e50529000601f88850572195c3f2870900020066205888280031f9415c86570516006c2418001007e0064033873911861a8c4648a4d174e231c2d38005800a368401b4067807e00043f28ce10d4619a468989bc803300fc000801b0fca225c0338ce10031019e3f282b9174e169c241828b113200142b985470d4636840d5403f8d4a00060008868803700043f2801b10de1a9433480278d7226f200dc87f0fca0ae43cf40198d46227a000c71f0fca195c12788ff05f2169c15d81cb00020064297811f003609b4013803f1135009e20587e511fe169c38f82f90576072c00080190a5e047c136831d004e14bc3928657049e096c145847f007f197c54040278002084435080010b061f9447f85a70e3e0be415d81cb003214bc08f826d063a19f412d8a2514f22d2c3fe86c305260d9200dc7e50572107439c879f003609b4241401b8d4222d200cc0010c561f944f0871f05f225d406d88ff0772169c32b824f16821c94334801903de1b540ae87c10b8a161c08f8ae100361074241817d0189006e3f288ff000218ac32b824f0e3e0be45a089e1077225d406d872500321b543e085c50b0e047c2d381ef02ba2b8415d858d0cfa006c32f8c590812226a00dc6571531006600087e511fe169c4f0831d04b60a0c00c801b104616cc415846713e1006e3f289e111fe169c0008019050a18ac38f82f912ea036c1dc82bb0cae093c5a082b90cd2160c01f86a11b720a4c44c86b9004e006a01fc6d51012204453687c1165e1714330803f0b1a1b9200cc7e50cd2107439c80190d421ae4461848304ba009e47886b3000a0d1c552401985061a8441440018fca278438f82f912ea036c47f83b90576195c1278b410cfa1c9415c826500761b5436886cd0e0e1c6437586f700022234480801913fe0a0c1428067066e030401381f30e6219840a5810b082220920a5c14b19d22a44405846914d9052e1928a6d082222da00cc14b02de278406d82f9111a014455780190e82009c2fd894b018211c44cb40018fca23fc4f083b90e3e0be44ba80db0cae093c5a082b90e4a0aec13286d10dd61b54383803b0b4e19f412d841d0812019c14281ef02ba052c13481a70db600041958a5918b109a60b785b71119099632b826504d20a0c0a5888d0daa24041b7437387f2131c28740818262020459f437186e20f5c1ee847686df1c1c0b74369979a35a2114c00b04510d362db866b0fc6252c3f487750d021a140fe85f9021a) (ReplayFast.packedGroup 6 0x1f8c3f687750e361e64211847913762c7401d8064813320ec442849b1122195443480c7110613245e7809910a5031e0018655083a120c18080a510a6061c00b404792961c6c34280470d010266264849b0caa19a44f082c30fd21f8c066877512961c6c34281fd05a211dc23c863d05e60f6c05a83230db223e415b874f0df21cec01282f701aa109c05f833b0756094c1ae8b2b0721011e0fe847708f204341ed873c80072214448849b0caa000c069804701322894119852f018e036e053888c818f000c069809902562242053c881005620ea04cc0470006195433480f10132029c2b980c704f21a9c4b28853151e005a053c0991122000c02380f10cd2317419a4099883a2244001804701e219a40538573066a2adc18088830132259403f80db02ae042e289888081b7029c3348003083a2214448804701e215cc19a8099181a15742ad81a112ca0c0427c88830caa013c1a88b6d0f42167c51e83c30fd20fd43ba836908dd026644288910ae6000c069841d0cd2126c02380f1066a0c0444180db156e153432a888d151e042c440868103fa1fa43f187ed07be25ec3cc82e7013213fa053c6690d4e107444288910006011c24d80d301e209ec0d086670caa11ac547801710a625941b483ad014e0dd40fd81ab0abd03c6334819b0d4e09ec2bd819b07e20c1a023c17f0c6e000c442841d0936195455b80470fee1fd43ba87e50cde0aac4934047800610743348ab702fe034c4428891008e2a3c342868105e617a4256827d04f60da40d0891f075a220c27c839b06ea0fd41fb80f1176d011e166846b15ca011c13e82f312c222020bfc00301a622440bf812b825622320bfc41d09062214334849b0caa1fdc3fa81eb0fca0862095ca2502ee1a02001c8910cd21074049812b000601f40bf80aa8007120c3348003002a199c2c286a70662184a095c093110a2244334841d093618dc156858f06561044441812b01b603c4353850f076e0bcc196868704e2223431780530b350cae442889109920c562088882825719a409586a6800b120c180800485ef00ec06c80be81b71fd43f280db111900f6288813500790b2e0ac85e6801f1cac13d4005801e0012095c69915ca04ac00142af8a2601fc109429f8d3a223a0e7c7b50dc2164c2ca8255071a0e1c0e7890882fb19843bf897b129a1fdc210817d08450a6e2f4855e852f1fd439087f70eea124c21180d908f1082e16881fd11f1075e2bd81d681f30474105826f04e60a5c07c8311176209f40d2804d131d082e5d2829b04f61a342d285a1077e082a14dc15503490a5e08e826f04e603e463f8d6705da2cb430d81ff176a168a100c5730c2a30f45518a5f17d2167c10085a5182e0b845f540ef81de0132076c0ed04e10a5615582b304e2214c076c31112c603b413e42658af61a5460c86e90c1e004c233813e83ab006c2e0412d899e1314448811d1105034e44280d31122133c44040d39102047406940d1825a2082024c4b9143612bc48b80d10bf900260048048836f17ac3ee842515be18ec0ea81b6844f194c2db824711f908960368319165217540d081e5172908665dd866e842b27ec10a8ada82ff16046dc8013066502ae0bf8a6d038a004c05582728393118c5368409045500460088202838b05fc2c081c50392089c102826e82a304d44e1414f829e054411241ed98ce321445641db88822b2409841d183a2073c2d441d3911a05de2f98888808b05dc40c401b8036223c5e1804506560e0403481d30812076c03085a302b20ad20edc06903a61024022801b06560a6c447829f03b632c40bc8c2304de01d4218854b1a62169c59683c3043207b434c8a1911222d5c0c5833c83db0bb43538bb1062205640f6421980d201d40ab800b06560dfc022801b05360e0432286970d4a224425f82ed104207340c5815903da0bcc61a831507ea1fe42618779111a26cc0fa41ed86aa09f20edc57d03a6006c4cf8cb283a72ca4034419195e2127c5f141778ca620420a6c1e5165102e641c8317107d02864a3868d0d1e0fd2022c32b00360114034837719650116646806900e602046468069008a347c35086a3010b005410b404580d236ac149401b8036011411780690d3a01cc062808191de2ca2022c69b111a0cac00d869d008a08bc17980690d3e191403686931122330466985f304f6062c4e887b30ff22d5c34040458d3a2214322869311220cac34f88890be60a6c32386830fee1ec42aa818b06ca0d1c022886f10da201422c80a0808b0cac00d804501021a4c4488645111217cc34187f70536191c3d8855306ca0cfc1eb87f90ef21fd4390806d10a61a742c38a7901722034408808508822b7c1578aba81731a4c19588910c8a22242f986830fee0a6c32387b106ca15540c5888108b2220c050cc610a25021614d86490c8e19143fb87f50f621c7c2aa8553052a0a5c1eb833f0432053405e8abc8103006c11740458d261a741b2869f0192224434d815700360cac44388690cb6223441d806d10a612a414d8a7918161fdc44388850ff21de456f87f50f6e1c8438f897b0ff6192432386451106222c31d8639071a0e2c22086bb0b2a1b3458189991102074c35480bb0a160214598804480371a6c195829b07020d1c349889106ca1a7453c801b0d3e06440ab808118161fe43bc80a10b4e)))) (q (q (ReplayFast.packedGroup 6 0xc4c441898b00061a5c448866115ca114c2b980030d2e2244248809709ae2e043bf868514a629ea04cc087111a21a420e8483110600045dc8099012e23d460f40998002107404380ab02122ee4001869711221c2c3d787f51112197c2f9868313ba0bcc429827b0316069411a822d01321f842f088148133000420e8b7502ba021c0848124812f00044a687e50589024609e808b0161000600080878d42000a000c001010e2624001888d110e16dc3528286810f00040018697112219a431b807c80cb1ba403e406393ae348a000c83b00061a5c03180930afa00044418891111a1a9443482090fc6252c44081891559018e03180030d421a94334869704ed018e00186a51a960004441883b10d2124430682088003000c20e800100c60c04429869711221a8459c400180061a94350841d090615cc33480050602000c34b889100c622344298cfb00021d0c13b86610a5220fc5b3882480c710741ff40018caa107433487e5000219ca021c83f1152209408c886c807705e4611854b00a62e22019ca3703ca00be09082a6804f1de40684003800600cc34780030d321a54013802f055a107401d80418af604fa01dc027005e0ab420e8ab700061a54019868b01a60474442849b0caa00541b483ef07d62a8c2af8b6d0cca065c3f487ed0eea1e64211851100a604a40594033804e00bc00180330c3e251c1b44033800600cc18582e1004e00bc15680d3023a220c442849b0caa1a54132803b0fd21f8c3f687750e361e6423b8381005e000c4428027055a034c24d8947023a195420e8ab7002a108c288850f00a604a41fb80ad0142106c1ba804e80671a44001402f804e000c01782e90d3210740018027005e00f431b811d110a0104170885304be00ca020c61f0c4230b401a403d8cb218dc13e827b01ea0eca01dc11d14160804656402f804e000c08e8883110a126c32a8699005e1e7c33582ab0b4e1a5401d8bcb04de03b41e98a0b0c2a168201dc8850936000c34c802f023a00ec441402f80061a64442849b0fda1e6420e8c4d01a60602013c41d007a009c017846a807719543cf8cfd05560c4424c8962805f000c0178065023a0a54087402f807a009c4408889012e00bc22980d30006047444188850936195420e866900761e7c4e187e90fd61f8c3ba897b03d61c6c210843b02b62cc423b83ab067604140438a010dde1d440a581a906b900ee0ef8002805f00f46e04027807a00bc6e08026805f00f415580030d32034c08e8883110a126c01787710e3611e405a89631a06214a017c2ab110a126c32a8d1111021154211805304e220ea013c669000600f434c80d3023a220c442849b0caa10743cf87e90fda1e640138ab703d621a44e18053137604a46208806804f221424d803d01a6024400186990cd20474441879f111a1fa44bd87750caa018c01d8d731406009c333802f08aa10ec21180f900fe014c13981bd04fd00ee001811d110600f406988850936024434c879f0fc61c6c23c86550dc2010c031841d01322adc24d879f0fc61c6c23c804308ee1fb43cc87e90eea1fac32a89c3084610841b983af01ae040c029833b04e60574020803b16061b9c37b83670db21aa417b83910be20bd40a740998f3e1fb43cc87e912f6126c32a883f10722114423845508760ac4680824102b62802031c003023a220c01e80d3110a126c048879f0fc61c6c23c84770fda1e643f4897b0eea223404c83d510a60c440314099804e115421c8bc9164e0d0c181406389361e7c3f1871b08f211dc3f487b10f4e195413e827b00fe062c0318455004e22ac454891b0a7a2e44184833f02c60dc2031c49b0caa1e7c4e187e90fc61fb43d3877512f61ec438d879908421e24031899d08ee11e41b983af0676009c45588a91236040c09d8b3e81231a54001403d80061a5401e404190f221cc1848874807b000c04c86990082047444188850936107412f8869007a024441d84df12d20822048c6670006047444188850936195414a879f0fd21dd4211805304e623bc0de827f0826024201ec099007a061204cc041007a000c08e88850936195420e86690d2a1a64063898901322dd40ae8869052a078c07c8443071d026641d88850936137c04c888d0ef616dc3618c7d0ce9031e00186950d32010400986651a6623d2019c5b300650266442849b0caa19a416484de8083000c34c841d0456010447a40658d3221a201ec0f5000500ce20e81ae8007221424d841d1122000c019865f0d4600f403280990906289443a88b9108e20b4264845d0492204c0e488ce8133026401e80928133000c2bb8065007a221424d889100661a8c3308655083a14a441f882513c209243f48a910eea040455b89de80cb00f4442849b1122000c01986a30b0618dc32f841d0906289443a88b9108e36e4264817a807b2244019865f00060294444403380061a8c001862b0cd21074448888510d2031c4418099006600f4229845b0962201c1158ab6807b096c264849b0caa00f4342868103fa0b442f480650f2a144457f831f0dba1e7c375803a80cb132424d86550fca1c84335825d08ee169c5a7403d893619543fa87fb0f3200f2019c0a5093615f433384531702096c24d865509922f3c429868503fa0b44179803305561e7c3f6803b0f321b9c57f86d8806727bc019403b8fd2) (q (ReplayFast.packedGroup 6 0xa7c442869b0d3e01a444188910992035c44c886b113e227444d85750ad228e432f89e7033a0f243fb87f50ff206a412287a70e421edc3bc814900a9035e448806d0126035a011c41d0002223c011869f00da0a7c44180d70c6e0ab441d880702220004447869b1106223414f815710d2107406c86c10916222c11e882881b3000414f86d31109035e000888f0d36055c036828b053e1074034888314f22adc44085130cc2049c3fb87f5052e1dd44bd8721110a22340b9848b014e10dc23c847706ae1d5c41d402380da15cc23e80930836008a017c02f054503460688693112219a414f846d00da01dc2048a791ada31640bb86810fee1ec4442848f110e08bc41d8881111216e428d81650dca06c435540d18d262244334829f091211b40048077081235b462c8a79110205dc34087f90ef218e4442850b110e0abc44440778c6e0892004c69b111a11b434d869f0cd20a7c036800900ee102406a40778cf60b7448b82db0d36055c4488669053e1a7c03687f50ff2009c3db87790812059c445863914f208141fb8077035a280c62c88871076164c32d83c907020d4c1e540779122004c31b89cb18b201dc443883b0cca196c01f83c880131a6c0ab8669053e1a7c236806d081203543fa80270f6e222c00486371406066417980d0801319a414f840914f219dc34d8a2102ae224403681ad08ce280c62c8887107616540cc865b0792072c1878353054e10cc090800881ab11b40ab8891024e055c4488a79181618dc65f40d18ff21de40ab863b04761fdc3d388910026222c0ea80270c6e280c443853702ba070c5944027804e1fe203bc0771651031e2ff8884817f2c0c31d40b386822fe436540b187f60872024c4bb009102b659e83610496152a055c161014303bc154404d860a09f416b804d12050276118823504a20a8c07782808137168c2d08ce307da2aa204cc825103a19845fe4097982a0a3c55f408793c225ac043409185862f44066860300c5021e16181e7070a0984326847908ee033406c83db00c5015607181b6803b07245124003803a1a6c46e831d00062314246888319ca102c44d401d919e015446d81a705b20a0c244831d00062314282850d010e237c00e85a70b6e18bc46e867b0556086c3a287410e4e252c3c28680803b14341d8824702d20a0c0d3831d0122039c15f801d0eaa025c3a287cb064e289c1118258812f05a4141865b0f4e1c9c5168adb083e0b02048c21b03ee1d12043c31d0006231408e88b9091a1a4c46e405591b6091c46781a705b205a41418489063a021c02a87290ef21afc31f89fb1602169c2db83b90b76237433d8b730d260aac46f821b0bf20bf4070891080ab021c46d8247119e069c16c81690506196c24480910c8208543e58353076a1e9c0fb853701ce0afc32785210a3e050c36882670d62226c0298055046e10ca048c1690506069c32d8489063a169c2db83b90b76237404887cb0e1a06d433d82ab043e025a048c24702d20a0c0d384890c7e27ec1dc85bb0121025e10d826111f603740c9826b0da102462d3831d0cf62dcc34982ab0446237c10d82610bf20bf40fc408791b6091c46781a705b205a41418489063a1d143a387410e1a1c9c3bc894b036a18fc4fd82210b4e16dc1dc85bb00062374462867b0d260aac46f878504c217e407282ef1221000e001829e80c727843f1871b0d0a0bf4161820b0df211e417b803904a602fa028c86900071a84001404b806e34d2014c94902e5000e34b8891022e003c2328a6d001e1a8416186971122140c32b825b0cd2012c32f802910a6102c4418011095a023c028882f0506091c2b680030ab216f404387f50ff21ff43f287210ef21b0c031863f16ee1c7424b82fd05f61adc48886fd0e0a136c1e781390fee1c9c23d809b017d021e093808680a301440cf87e31296049c046408f8d422232046c4091049021e20488ac8097003c35086971122096c33488db105a015c429840b0022012a02bc03705bd012e25688d90b560424483400f800221fa001c24508ad000600186a500960c54043800300960234230800f00021fa43f587ef0eea1de4361888710d2021c00186971122045c37489890a06201c44688210b6e091c1448a2713f604bc2fd85f900ae0d641fe876b0eda1b6436782fd17a9015e14482470caa1244210842716ca015c04e864b16160c9c09b816e8003124400080870006012c046800f0caa1e7c65682ab0a6a304447a404b9102021c446800f00061a5c448841d00960bcc13e807f011e220c1808af2811f000c34b88910cc2021c32a866909ae023c229888700fa05bc3748820811f000c34b889114f6025c3bf404b801e221c00186971122198420e85b70122220c1808187001e021c4c4841d0906000400188530096023a048c34913d1012e00a8697006a012c2348090811f000404380030d2e224432a84ad0d0607c43fa87a510ed00d608d828c801f000420e80870156005400186971122195404c84690dfe22340468d4b0122120c0848c591106124443480a109ae2f3c429808f074e00d43fa89e904ea215c1798061001d00d624880030d2e224428186550fca2f6c3cf89d7058e169c2df82ab003a2084556888b148a1dbc12385f3006a06ec1e683fc8143000c04c8087011a220204cc001083a000c281809915ca) (ReplayFast.packedGroup 6 0x3dc00f85d88017223c34d829f02ae002c41d40118b2e0ad2005c69b1122302c3fb87b110d21ff436187f90ef204244468885002222244108283048e063c13d888b0c7e0bcc12180de80130034003888f0d3e01b434d829f1106002403b84090c6e223434d89890d361624013400980060034003888f00921a6c14f88831122102462c8a7904f60ad40058c35052622343fa85670e4200240f280d1137e0182004c88f001a1624004400b90ae09d2001c007111e1a7c036869b053e220c448800d031606840ac819516ae102462c800b004600a442b809b0fea1fe42d389190e421de451b83d104f202d423c847b070216942f480030426339c0f9400390ea211c001882c8053008c447869b1122055c60581f5037222341ec87f902821de40a34023911e1a6c16c81f3119e15b4415401198b204240f688888017001c14f800d111e102427c815902aa0684005869b004610b425f837f0cee176c0b08407074a0fd2003c01112ca3034182800d1652056452082a9188a0b4c0034023801a00c459481e50135004600886690d4e00a40088023001a00b4204802e80671f943908032805f047c44180d3005e1fd43f28721110a00ce2468a3d003611da017c0d318b203cc448402d8cd200340168203005200b4604800d0022008c44185a7009a1f8c4a58409001a224462c80d310ae2ca2016c00d005a172459e84f2805b00340a6865d186a02ac13e4029804619a400680290062080c594803f02f21bea014c66900221a9c0088885001a00a422f89f0805300342be82850046316444888830992123441d886905d603ca011c023001a00962b982b88047003401182391819008e006802f0aee008c11c802c8047220c448801100520094604804d0fda1e643f1871b12961fa439387a7001a00bc2bb82930c6e16cc145803301a6013c0118843118620a4438880f114e231c1618169175619844f486030a3a1814043853b00be082c1f0849506762ffa011c71b129616cc24680230a52011a011c48d1812008c40089f5107d008e246808700a20154415802311a101562468169105e1ffc412809108b204c2028c66115220924412404f824e1a04453886d115220fc1488824809b28f43368843058621c2019c57712a60032017c66900221a9a013c071004e0352012c0110cd2029402686a6802319a44488883001a1194352802500221ba4350803310e600a441588d30e6a102445483170bd2055c18c814d16520bc448a802e806700342328ae48023003435284650cd222444418051006629b43508109009e2c3c425881d00222f7c20480b8809f00342328a6d0d421a94084888311220ddc01f8157165205e4611826f015a10242d381cd009e20840c584d7111a0c5c0fa404f915e00341bb8b2908120ad445588ad02b201646228094807f0034018814d1652026c07e40338cd200ca00fc01f0c5100ce35082bc805300342d38319023d00960478891001a119408980250dd22222012c8910c5600a4012852f001a11940c285b70a5e003435284650066199c136856707062ea403982ab05aa057410684b5007d00ce315866911060034021804f02ae0c641788b29019600ca027c1270fea1fe43f2877911fe2982014c4090019009600686a508ca224444186a110f20eec3748a770812003423286e90b6e194c352889110da14a426b8b290342009441c826d04f60cbc1c140258342207c297800d04b6009443b8319020e354a012cb351a49003600680d68047278416182830fc603344a5871b0c06018c23c8477010e082c05b838d02be1ab2006c669053e221443f80d9001a35b434d8669053e01c40368301110601a424580230d26224453c8c590d0222244408153014d008e00683010d26008c448400d81b2015400680250d3619a414f83010d2622440e9888311022adc289807f0502062c443888d02822222012c669053e1a6c180888300d20c444488881111a221c442887f0043054c444401f861a0272006c05501b2003434988910cd20a7c55b8301110619f453c8881018e01a443f8883110e05f45468a7a801b0c0406c800d0cd20a7c44182f3061e0c442f288910c2e2adc2af836b110200a44f4400d81b201e400f80150602106c334829f0d3e01b434d88830d2619944488a7909f2013c13f827d0ab61574179830f12ba07742da888100f605144f487f50e42003448283950049003601082dd080e0fd41c0835108ee003424480fe809f2adc027834f06a2022404580c1185e09e42cf83690ba63282044c07f11022b345f18513024617a415289190b3d01e634d8055003e1612030c65d12320a9a02ac0d900da007c180841b068a17342b9872b04fe013c1a8834b0a61007e180816701ae19a434d806d0d3e0a7c03c86370d260154070866500c2128c6dc8013011214ac33d801f040e272a044c2db040a272a030c0d70cd20a7c03c86370d260c0453c805501c21994448869f00da1a6c0b3846b011209f406d8061053a1512044c0a9038e065413c8a5d049a272c030808881c3035c334829f0c6e1a4c18088910d3629b406c8a79156e036c03f869b1106222444680dd8be6042a06dc27f04fa062c1798887111a2e7c44440d980da024a06bc00f111d015603488910cd21a6c036829f00aa14bc2518a7918b2302c2eb887f1106122c06d40558cd2))) (q (q (ReplayFast.packedGroup 6 0x16403f80dc802b160400480d70d2601540034009800e002c00a4007800e102443f801b006a001c004801d800236d2004c4090011006e003801d006a002c00188530d361a5436f8211111e224419280690906000444d886b072e197c5e74007803a001401a800310a6006c4488c59003e001c34d888f04d2047c1af8bd110d1001e0028035003631640018891003a007c49587f90ef21fdc3d8804502ae21a40148883005a2224403888d110e220403e8589178206cc22c8006805b007400981c48053028c0ba401f8016034a00dc01d000a0114005811d11061a544348693111e034c24680a318e200cc3ca8807026a144422c8880800f280c0d3825b0006214c096866313d635b41b688071116221c09a81db000e006c57187bd0f7e1edc3cc81150f92145405f4007800e095412b86b5039e1c1c3d187c70a6e1aec0b64007800e1b9404187b900a1007600f8695006a001400e801f004a22440058c590006034c01e892a803f007400586a7023a220c446801d111e011401a8109000a055c00f8881005e1d1c3bc8132803f00744478045086a013c00f401d806a222402280050192220c3498891099200d434d800310a6197c4348cf70ffa2234361802d1041001600e8011006a007400280310013120c44180450016000c42988910052132412f848b0012226c40482f90cbe04d411f895f0d0900a6022848311062244264825f0006222432f80eb00761fea00ec409006a222400e8029000a1a4c00188910016028c5ab8d6d15e6221c5cf818b056a2ca2014c01d000a00d434d82630b0a0124333842b132a0ad200fc045091a002c069888d100e21a44108181121600a200ec00b003a1a9c01288690006214c44782b3003a224401a8c590016034c353801f04d2011c3fa87e5008a0d7c3848018808f000c57e8852803f00d462c88910006214c002804503c2220c00f803d911e0114448800310a61ff43618821100e29f4434401d8d2a00d400e804708be00f2023c667049605c42c2403d8d2a0474441800508a6092c447800b01a60114246800306be32b43f6803b8f32060200ec27304de01d408e800318fe0bb42068b2d03fe08a457840058016001400ac21700e6020400a4005806200d4022800b0006214c448803d06ee0074002806911061324023803d06ee21fc0018045006a2244005803d06ee01ac002869b003a220c26480eb0fea1c843fb877500d2122c01d8477070232a4059403d80aa00f2010c021110501560228891006a078444184c90016000c42981bf0aa2316403480210d36011e44786b90002015a010c069008a2244446888110fe0084443403d912200d40058003007a31640f08a79008e031402a841b120a1cac24f8c7504f5011e005800310a6223c02386b9000201a402bcbcf10d500f601a8db9004a161201ac035055a00f202ac06f05c900f601e8693007a00d402a80570bd21a6c0ab84090cca1044441804504be01a444884c910fe122c0c087970f2a1dd4390842308ee014c1c0827303d2169202bc5e90d36055c001829b030615841bc84110596019a02ac035055a00d401e8057008a097c00188530822220c3498891099221fc245818100aa1e4a02bc409006901564a5899710d101462ca81d10b2500d601a8880807b00d4440800b00a215ec00a82ff00ae102401e40519b7202940058953007a1a9a01ac05101ae1a6c446843500a2002c02a8c4d0006214c01a8883008a04b423586e910fe122c0c087950f3a1c843618479100e208404b886880ab1a4c4488051001610d455b869b000600d4441841b0c6e005402a8157024e144c3fb807f12f609fc13e81730346083c18d836b1aca199428340558c6e000c167878b00de217448283510de23654171826e806b10d4001811d014a033c02a80c90c6e05ac01a80150cca35945064057814a015600586a680a3000c057804c809f1164403404d886a09b2024c78b0322243a011c65f00462d9a023c00b010901160058884807f002c4428881023a220c262800310a61a4c44782b3091a201c659845902a100c634980d6805f009444688691042005400582ff005b201c014c2470006214c60a876905f20acc6da8890804f13b401b8742804b1a6c4478001081221fa00fc74910d1002e00586a1053e19a434b889108ca007c5368064803f0a7c34b88910006214c012866117fa20ec0128869003e208444683770d2e22440018853053e0acc17c82470816220c4f487fd0d860c841448806804b0094446808d0006214c14f88690d2e224402b883a804b000c429829f10d20acc34b889105f2007c23283770812199c41288af101615cc123828918b222ac19080238be633e200fc869111a007c204800310a60a7c334869711220be4159840b110600941af8022804b209411388a880470acc17c866109ae27a45e887fd0b6e1b0c14c401f911a21a423286670b0a102414f86971122000c429801f013202bc136401f8006214c14f82b30d2e224417c84650cce1614204866905120cd40578811008a202c2db866106b6135c00c40118d36035a006c7950301002e007829e801321ac2458870800f194421d4003801a102c0068b2900060c4413e800306222ec40ac80a11481000e0018b290019000e003888f0d3e01b434d829f001a000c0048b5708120094008800b03ca) (ReplayFast.packedGroup 5 0x224441d85f3006e1fd45154007800a01f433f4005800e00140494007801221fc0058dc1001622244408001111e0024005848311060114003888d0006214c00f8069025a07042458cf702a600aa005c00910fe00240058069000e00740208891000a002c0018853190e005a004c0051076001c446800310a6093c008800f000a00242cb800d1122102c441888115e608bc0f78886801b003c00485970022001400188530d26223c44384ef1101002600488910006214c022880710d222045798d8480130114004800b0006214c08e88830d26223c069848d006e0032008c00f0022004c44480070af6027a008c1ad1111003e007801108ce0a4c4348015023a220c3498889008a223c246800b01a600140018cfb10a6001c446801b0e1e1fbc36180211a9220fc4128043048e0a0c19480390252014c6204021808a123400188530e1e1f8c38d87eb0ef21fa42b38663088211e405d80bd003e093c37285250a4e1ac4356833900ba2e1c368401f800a20ea00dc88f000a32c200ac00f10d2001c44680050016000c429889105f231dc3fe86c319310046434800510760114008812d000a003c01f8007008a000c429889118b233dc55980c28023003c00380050006214c455883f10da20944578023007e2242007c00f002215cc1498881112221a43308045025a0014005800306c6214a008c00310a6003c448800b000e001444680110cc208bc00b4011907e21b441288a91b4e2d9a007c007000a0ae42b9888d0d26223c4438869107604644104009809e2202003c6950d36223c0018853000a002c0048a0f00162244003869b111e0004002800310a6003c41e886b152600dc17c82ad0e861332007c8910012001c2bb869b111e0014022800310a60a4c20486610a5220fc412880b006e1d0c53e40098dc6001e34d80110d2a001c004800b1122001444784b108be034c41d800310a6012c434400991221024512400780161a5444880110d36223c002800310a6001c004865f1982211c14980268013001c005869500221a6c44780050006214c00b8657066e002401280d28013001441c8891008a000c4298c7905262002003c00b0d2a224434d80050006214c2be8c8f004a2892002c0050d36223c004800e800b00d402280090906220c2ff80350012120c4418069000a055c003888d008a002c0018853002a36e443f8ab70002223c3498891004229e462c868110d2222417c82a101ba14bc3fb87f511160fec44087751642076421b825504ae016a00ac009000a00d40018567002a006c447800101f5006e01a80150ace00242418883000a001c446800b1112222c1158ab70382)) (q (ReplayFast.packedGroup 2 0x2c3308002801700140d6801303ad002634c80048007001c02680050006214c34c80af19662cea003c0050d32223c00286a3111a001c0848821086a370444488910be628ac3fb87f50ff21ec4390877902ca06340588761003204b40018853091a0aea003c889111e001400188530d46223400386990146) (ReplayFast.packedGroup 1 0xa000c43f800101d1000e3e7800500061a944424003800a1a7c00380091122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825122 : (runProg 6 (evenMask 217) (s1825122,get4 s1825122 0) p1825122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h60 h61 h64 h89 h91 h92 h100 h105 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825122 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1093 70),Z2039,Z2819⟩,⟨⟨Z478,(R (R Z4103 u36 36) u100 100),Z478,Z478⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u105 Z2313 105),(R (R Z3232 u61 61) u64 64)⟩,⟨Z686,Z1550,Z2434,Z3467⟩,⟨Z889,Z1852,(R u124 Z2688 124),Z3719⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4036 u36 36) u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R Z2138 u41 41),Z2850⟩,⟨⟨Z550,Z4121,Z550,Z550⟩,Z1468,Z2345,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R u71 Z726 71),(R Z1609 u64 64),(R u57 Z2497 57),Z3559⟩,⟨(R u91 Z939 91),(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125),Z3767⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4054,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1172,(R Z2196 u41 41),(R Z2885 u64 64)⟩,⟨⟨(R Z602 u5 5),Z4139,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1493,Z2381,Z3337⟩,⟨Z778,(R u1 Z1656 1),Z2580,Z3614⟩,⟨Z993,(R u70 Z1944 70),Z2770,Z3816⟩⟩,⟨⟨⟨Z437,Z4085,Z437,Z437⟩,Z1290,(R u124 Z2255 124),(R u57 Z3011 57)⟩,⟨⟨(R u6 Z648 6),Z4158,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,Z2401,Z3388⟩,⟨Z849,Z1736,(R (R Z2642 u113 113) u123 123),Z3663⟩,⟨Z1043,(R u7 Z1978 7),Z2801,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R u121 (R u105 Z2093 105) 121),Z2824⟩,⟨⟨(R u91 Z503 91),(R (R Z4107 u36 36) u100 100),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1392,Z2329,(R Z3236 u64 64)⟩,⟨(R u7 Z695 7),(R u91 Z1566 91),Z2444,Z3501⟩,⟨(R Z897 u66 66),Z1863,Z2703,Z3733⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4040,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R u105 Z2145 105),Z2857⟩,⟨⟨Z562,Z4125,Z562,Z562⟩,(R (R Z1480 u89 89) u125 125),Z2357,Z3317⟩,⟨Z739,(R Z1613 u64 64),(R u57 Z2505 57),Z3568⟩,⟨Z952,(R u6 Z1909 6),Z2754,Z3780⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4058,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1184 u8 8),(R u105 Z2207 105),(R u57 Z2918 57)⟩,⟨⟨Z622,Z4143,Z622,Z622⟩,Z1499,Z2385,Z3353⟩,⟨(R u1 Z795 1),(R u65 Z1673 65),(R (R Z2591 u113 113) u122 122),Z3619⟩,⟨(R Z1003 u92 92),(R u70 Z1951 70),Z2782,Z3827⟩⟩,⟨⟨⟨Z450,(R (R Z4090 u36 36) u100 100),Z450,Z450⟩,Z1294,(R u124 Z2268 124),Z3158⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,Z1529,Z2413,Z3413⟩,⟨Z860,(R (R Z1745 u66 66) u100 100),Z2648,Z3684⟩,⟨(R Z1053 u69 69),(R u71 Z1997 71),Z2806,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4025,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1113 7),(R u121 (R u105 Z2102 105) 121),Z2838⟩,⟨⟨(R u91 Z516 91),(R (R Z4112 u36 36) u100 100),(R u91 Z516 91),(R u91 Z516 91)⟩,Z1433,Z2335,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z703 7),(R u91 Z1573 91),(R Z2458 u64 64),Z3517⟩,⟨Z911,(R Z1875 u5 5),Z2713,Z3756⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4044,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u105 Z2152 105),Z2863⟩,⟨⟨(R Z578 u92 92),Z4130,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1484,Z2363,Z3321⟩,⟨Z752,(R u128 Z1623 128),Z2547,Z3591⟩,⟨Z966,(R u6 Z1920 6),Z2759,Z3787⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4077,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u57 Z1225 57),(R Z2221 u123 123),(R (R u57 (R Z2929 u41 41) 57) u61 61)⟩,⟨⟨(R Z631 u69 69),Z4148,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1509,Z2389,Z3375⟩,⟨(R u1 Z809 1),(R u105 (R u65 Z1684 65) 105),Z2606,Z3633⟩,⟨Z1019,(R u7 Z1965 7),Z2786,Z3831⟩⟩,⟨⟨⟨Z460,Z4094,Z460,Z460⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2280,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z668 70),Z1533,Z2422,Z3427⟩,⟨Z873,(R (R Z1768 u3 3) u36 36),Z2674,Z3707⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),Z2810,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4030,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1122 7),(R u121 (R u105 Z2109 105) 121),Z2845⟩,⟨⟨Z528,Z4116,Z528,Z528⟩,(R Z1453 u61 61),Z2340,(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u71 Z717 71),(R u91 Z1579 91),Z2483,Z3524⟩,⟨(R u91 Z929 91),Z1886,Z2729,Z3762⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4050,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R Z2191 u41 41),(R Z2880 u64 64)⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,Z1488,Z2372,Z3328⟩,⟨(R Z761 u8 8),(R u1 Z1644 1),Z2564,Z3602⟩,⟨Z976,(R u6 Z1925 6),Z2765,Z3805⟩⟩,⟨⟨⟨Z427,Z4081,Z427,Z427⟩,(R Z1237 u27 27),Z2230,(R u57 Z2954 57)⟩,⟨⟨(R u6 Z638 6),Z4153,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1514,Z2395,Z3382⟩,⟨(R u65 Z830 65),Z1710,Z2619,Z3644⟩,⟨Z1035,(R u7 Z1973 7),Z2792,Z3840⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4098,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u91 Z1365 91),(R (R Z2299 u41 41) u61 61),(R u128 Z3200 128)⟩,⟨(R u70 Z676 70),Z1538,Z2429,Z3443⟩,⟨Z880,Z1789,Z2680,Z3713⟩,⟨(R u6 Z1077 6),Z2019,Z2814,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4018,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1095 70),(R (R Z2060 u72 72) u100 100),Z2820⟩,⟨⟨Z481,(R (R Z4104 u36 36) u100 100),Z481,Z481⟩,Z1386,(R u105 Z2315 105),(R (R Z3233 u61 61) u64 64)⟩,⟨(R u7 Z688 7),(R Z1555 u27 27),Z2435,Z3469⟩,⟨(R Z892 u66 66),Z1857,(R u124 Z2691 124),Z3721⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4037,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R Z2140 u41 41),Z2853⟩,⟨⟨Z553,Z4122,Z553,Z553⟩,(R (R Z1476 u89 89) u125 125),Z2346,(R u128 (R u124 Z3308 124) 128)⟩,⟨(R u71 Z729 71),(R Z1610 u64 64),(R u57 Z2499 57),Z3563⟩,⟨(R u91 Z942 91),(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125),Z3775⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4055,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1176,(R u105 Z2197 105),(R u128 Z2887 128)⟩,⟨⟨Z609,Z4140,Z609,Z609⟩,Z1494,Z2382,Z3339⟩,⟨(R Z789 u72 72),(R u1 Z1659 1),Z2583,Z3615⟩,⟨(R Z998 u92 92),(R u70 Z1947 70),Z2771,Z3817⟩⟩,⟨⟨⟨Z440,Z4086,Z440,Z440⟩,Z1291,(R u124 Z2259 124),(R u57 Z3013 57)⟩,⟨⟨(R u6 Z650 6),Z4160,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1525,Z2410,Z3390⟩,⟨Z854,(R (R Z1741 u66 66) u100 100),(R (R Z2644 u113 113) u123 123),Z3665⟩,⟨Z1045,Z1979,Z2802,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R u121 (R u105 Z2096 105) 121),Z2833⟩,⟨⟨(R u91 Z506 91),(R (R Z4108 u36 36) u100 100),(R u91 Z506 91),(R u91 Z506 91)⟩,Z1428,Z2330,(R u128 Z3245 128)⟩,⟨(R u7 Z697 7),(R u91 Z1567 91),Z2446,Z3509⟩,⟨Z898,Z1866,Z2704,Z3735⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4041,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),(R u105 Z2147 105),Z2859⟩,⟨⟨Z568,Z4126,Z568,Z568⟩,Z1481,Z2358,Z3318⟩,⟨Z746,Z1616,(R u57 Z2506 57),Z3569⟩,⟨Z953,(R u6 Z1912 6),Z2755,Z3782⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4059,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1212 u72 72),(R u105 Z2209 105),(R u57 Z2920 57)⟩,⟨⟨Z625,Z4145,Z625,Z625⟩,Z1500,Z2386,Z3359⟩,⟨(R u1 Z798 1),(R u105 (R u65 Z1675 65) 105),(R (R Z2592 u113 113) u122 122),Z3620⟩,⟨Z1004,Z1952,Z2783,Z3828⟩⟩,⟨⟨⟨Z453,Z4091,Z453,Z453⟩,Z1295,(R Z2271 u100 100),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4167,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1530,Z2415,Z3415⟩,⟨Z863,Z1746,Z2651,Z3689⟩,⟨(R Z1054 u69 69),(R u71 Z1999 71),Z2807,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4026,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1116 7),(R u121 (R u105 Z2104 105) 121),Z2839⟩,⟨⟨(R u91 Z519 91),Z4113,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1440,Z2336,(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u7 Z706 7),Z1575,(R Z2459 u64 64),Z3519⟩,⟨(R (R Z924 u3 3) u27 27),Z1880,(R Z2721 u61 61),Z3758⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4046,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R Z2169 u122 122),Z2865⟩,⟨⟨(R Z579 u92 92),Z4131,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1485,Z2365,Z3323⟩,⟨Z755,(R u128 Z1628 128),Z2551,Z3593⟩,⟨Z969,(R u6 Z1921 6),Z2760,Z3789⟩⟩,⟨⟨⟨Z421,(R (R Z4078 u36 36) u100 100),Z421,Z421⟩,(R u57 Z1226 57),Z2223,(R u57 Z2951 57)⟩,⟨⟨(R Z632 u69 69),Z4149,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1510,Z2390,Z3376⟩,⟨(R u1 Z811 1),Z1693,Z2615,Z3635⟩,⟨Z1022,(R u7 Z1967 7),Z2787,Z3833⟩⟩,⟨⟨⟨Z463,Z4095,Z463,Z463⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2285,(R Z3183 u61 61)⟩,⟨(R u70 Z670 70),Z1534,Z2424,Z3432⟩,⟨Z875,(R (R Z1769 u3 3) u36 36),(R u124 Z2675 124),Z3708⟩,⟨(R u6 Z1067 6),(R u71 Z2004 71),Z2811,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4031,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),(R u105 Z2112 105),Z2846⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,(R Z1454 u61 61),Z2341,(R u128 (R u124 Z3301 124) 128)⟩,⟨(R u71 Z720 71),Z1584,(R u57 Z2490 57),Z3540⟩,⟨(R u91 Z933 91),Z1890,Z2730,Z3763⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4051 u36 36) u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R Z2193 u41 41),(R Z2881 u64 64)⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,Z1490,Z2374,Z3331⟩,⟨Z766,(R u1 Z1647 1),Z2566,Z3606⟩,⟨Z977,(R u70 Z1938 70),Z2766,Z3806⟩⟩,⟨⟨⟨Z428,Z4082,Z428,Z428⟩,Z1269,Z2236,(R u57 Z2955 57)⟩,⟨⟨(R u6 Z642 6),Z4154,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,Z2396,Z3384⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1715 u2 2) u36 36),Z2627,Z3645⟩,⟨Z1037,(R u7 Z1974 7),Z2796,Z3854⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4100,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123),(R (R Z2302 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z677 70),Z1543,Z2430,Z3445⟩,⟨Z882,(R (R Z1794 u67 67) u100 100),(R u124 Z2682 124),Z3715⟩,⟨(R u70 Z1086 70),Z2025,Z2815,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4019,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1097 70),(R (R Z2062 u72 72) u100 100),Z2821⟩,⟨⟨Z487,(R (R Z4105 u36 36) u100 100),Z487,Z487⟩,Z1387,(R u105 Z2320 105),(R (R Z3234 u61 61) u64 64)⟩,⟨(R u7 Z691 7),(R u91 Z1561 91),Z2437,Z3472⟩,⟨(R Z894 u66 66),Z1858,(R Z2696 u100 100),Z3722⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4038,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1132,(R Z2141 u41 41),Z2854⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,(R (R Z1477 u89 89) u125 125),Z2348,(R u128 (R u124 Z3309 124) 128)⟩,⟨(R u71 Z730 71),(R Z1611 u64 64),(R u57 Z2502 57),Z3564⟩,⟨(R Z947 u67 67),(R Z1903 u69 69),(R (R Z2752 u113 113) u125 125),Z3776⟩⟩,⟨⟨⟨(R Z391 u41 41),Z4056,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1178,(R u105 Z2198 105),(R u57 Z2914 57)⟩,⟨⟨Z610,Z4141,Z610,Z610⟩,Z1496,Z2383,Z3341⟩,⟨(R Z790 u72 72),(R Z1661 u41 41),(R (R Z2588 u113 113) u122 122),Z3616⟩,⟨(R Z1001 u92 92),(R u70 Z1949 70),Z2776,Z3823⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4088,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1292,(R u124 Z2261 124),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u6 Z651 6),Z4161,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1526,Z2411,Z3408⟩,⟨Z856,(R (R Z1743 u66 66) u100 100),(R (R Z2646 u113 113) u123 123),Z3666⟩,⟨Z1048,(R u71 Z1988 71),Z2803,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4023,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1103 70),(R u121 (R u105 Z2098 105) 121),Z2835⟩,⟨⟨(R u91 Z510 91),(R (R Z4109 u36 36) u100 100),(R u91 Z510 91),(R u91 Z510 91)⟩,Z1430,Z2332,(R u128 Z3246 128)⟩,⟨(R u7 Z700 7),(R u91 Z1571 91),Z2450,Z3510⟩,⟨Z902,Z1869,Z2707,Z3737⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4042,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),(R u105 Z2148 105),Z2860⟩,⟨⟨(R Z574 u92 92),Z4127,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1482,Z2359,Z3319⟩,⟨Z749,(R u128 Z1617 128),Z2511,Z3570⟩,⟨Z962,(R u6 Z1915 6),Z2757,Z3784⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4061,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1213 u72 72),(R u105 Z2211 105),(R u57 Z2922 57)⟩,⟨⟨(R Z627 u69 69),Z4146,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1502,Z2387,Z3372⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),Z2594,Z3625⟩,⟨Z1009,Z1958,Z2784,Z3829⟩⟩,⟨⟨⟨Z457,Z4092,Z457,Z457⟩,Z1312,Z2276,(R (R Z3180 u61 61) u64 64)⟩,⟨(R u70 Z664 70),Z1531,Z2419,Z3417⟩,⟨(R Z866 u2 2),Z1760,Z2654,Z3690⟩,⟨Z1057,(R u71 Z2000 71),Z2808,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4027,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1118 7),(R u121 (R u105 Z2106 105) 121),Z2843⟩,⟨⟨(R Z522 u67 67),Z4114,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1450 u61 61),Z2337,(R u128 (R u124 Z3295 124) 128)⟩,⟨Z709,Z1576,(R Z2460 u64 64),Z3521⟩,⟨(R u91 Z926 91),Z1881,(R Z2722 u61 61),Z3759⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4047,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),Z2170,Z2871⟩,⟨⟨Z580,Z4132,Z580,Z580⟩,Z1486,Z2366,Z3325⟩,⟨Z758,(R u128 Z1629 128),Z2562,Z3595⟩,⟨Z973,(R u6 Z1923 6),Z2761,Z3801⟩⟩,⟨⟨⟨Z424,Z4079,Z424,Z424⟩,(R u57 Z1234 57),Z2224,(R u57 Z2952 57)⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,Z1512,Z2392,Z3378⟩,⟨(R u65 Z821 65),Z1698,Z2616,Z3641⟩,⟨(R Z1025 u5 5),(R u7 Z1968 7),Z2788,Z3835⟩⟩,⟨⟨⟨Z466,Z4096,Z466,Z466⟩,(R (R Z1320 u89 89) u122 122),Z2291,(R Z3184 u64 64)⟩,⟨(R u70 Z673 70),Z1536,Z2425,Z3434⟩,⟨Z876,Z1784,Z2677,Z3710⟩,⟨(R u6 Z1073 6),Z2005,Z2812,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4032,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1126 7),Z2117,Z2847⟩,⟨⟨Z540,Z4118,Z540,Z540⟩,Z1456,Z2342,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R u71 Z721 71),Z1587,(R u57 Z2493 57),Z3546⟩,⟨(R u91 Z935 91),Z1892,Z2736,Z3764⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4052,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1168,(R Z2194 u41 41),(R Z2883 u64 64)⟩,⟨⟨Z599,Z4136,Z599,Z599⟩,Z1491,Z2376,Z3333⟩,⟨Z772,(R u1 Z1650 1),Z2567,Z3610⟩,⟨Z981,(R u70 Z1940 70),Z2767,Z3808⟩⟩,⟨⟨⟨Z431,Z4083,Z431,Z431⟩,Z1275,(R (R Z2248 u36 36) u60 60),(R u57 Z2956 57)⟩,⟨⟨(R u6 Z644 6),Z4156,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2398,Z3385⟩,⟨Z845,(R (R Z1716 u2 2) u36 36),Z2630,Z3651⟩,⟨Z1039,(R u7 Z1976 7),Z2797,Z3861⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4101,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123),(R u105 Z2307 105),Z3211⟩,⟨(R u70 Z679 70),Z1544,Z2431,Z3446⟩,⟨Z884,(R (R Z1795 u67 67) u100 100),(R u124 Z2684 124),Z3716⟩,⟨(R u70 Z1089 70),(R (R Z2033 u8 8) u36 36),Z2817,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),(R (R Z2063 u72 72) u100 100),Z2823⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z4106 u36 36) u100 100),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1389,(R Z2326 u125 125),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u7 Z694 7),(R u91 Z1565 91),Z2440,Z3495⟩,⟨(R Z896 u66 66),Z1860,Z2700,Z3725⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4039,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),(R Z2142 u41 41),Z2856⟩,⟨⟨Z560,Z4124,Z560,Z560⟩,(R (R Z1479 u89 89) u125 125),Z2351,(R u128 Z3314 128)⟩,⟨(R u71 Z732 71),(R Z1612 u64 64),(R u57 Z2503 57),Z3566⟩,⟨Z951,Z1905,Z2753,Z3778⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4057,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R u105 Z2200 105),(R u57 Z2916 57)⟩,⟨⟨Z616,Z4142,Z616,Z616⟩,Z1497,Z2384,Z3351⟩,⟨Z792,(R u65 Z1670 65),(R (R Z2589 u113 113) u122 122),Z3617⟩,⟨(R Z1002 u92 92),(R u70 Z1950 70),Z2780,Z3826⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4089,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1293,(R u124 Z2265 124),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u6 Z653 6),Z4163,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1528,Z2412,Z3412⟩,⟨Z858,(R Z1744 u66 66),Z2647,Z3670⟩,⟨(R Z1051 u69 69),(R u71 Z1994 71),Z2805,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4024,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1110,(R u121 (R u105 Z2100 105) 121),Z2836⟩,⟨⟨(R u91 Z512 91),(R (R Z4111 u36 36) u100 100),(R u91 Z512 91),(R u91 Z512 91)⟩,Z1431,Z2333,(R u128 Z3247 128)⟩,⟨(R u7 Z701 7),(R u91 Z1572 91),(R Z2456 u64 64),Z3512⟩,⟨Z905,(R Z1874 u5 5),Z2712,Z3746⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4043,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u105 Z2150 105),Z2862⟩,⟨⟨(R Z577 u92 92),Z4128,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1483,Z2361,Z3320⟩,⟨Z751,(R u128 Z1622 128),Z2541,Z3589⟩,⟨Z964,(R u6 Z1918 6),Z2758,Z3786⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4062,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u57 Z1223 57),Z2214,(R u57 Z2927 57)⟩,⟨⟨(R Z628 u69 69),Z4147,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1508,Z2388,Z3373⟩,⟨(R u1 Z806 1),(R u105 (R u65 Z1681 65) 105),Z2600,Z3632⟩,⟨Z1013,(R u7 Z1962 7),Z2785,Z3830⟩⟩,⟨⟨⟨Z459,Z4093,Z459,Z459⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2278,(R (R Z3181 u61 61) u64 64)⟩,⟨(R u70 Z667 70),Z1532,Z2421,Z3424⟩,⟨(R Z868 u2 2),Z1763,Z2660,Z3696⟩,⟨(R u6 Z1060 6),(R u71 Z2002 71),Z2809,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4028,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R u121 (R u105 Z2107 105) 121),Z2844⟩,⟨⟨Z527,Z4115,Z527,Z527⟩,(R Z1451 u61 61),Z2339,(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u71 Z714 71),(R u91 Z1578 91),(R Z2461 u64 64),Z3522⟩,⟨Z928,Z1884,(R Z2726 u61 61),Z3760⟩⟩,⟨⟨⟨Z368,Z4049,Z368,Z368⟩,(R u71 Z1156 71),Z2179,Z2875⟩,⟨⟨Z587,Z4133,Z587,Z587⟩,Z1487,Z2368,Z3327⟩,⟨(R Z760 u8 8),(R Z1634 u92 92),Z2563,Z3596⟩,⟨Z974,(R u6 Z1924 6),Z2764,Z3803⟩⟩,⟨⟨⟨Z425,Z4080,Z425,Z425⟩,(R u57 Z1235 57),Z2227,(R u57 Z2953 57)⟩,⟨⟨(R u6 Z635 6),Z4152,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1513,Z2394,Z3380⟩,⟨(R u65 Z824 65),Z1701,Z2618,Z3642⟩,⟨(R Z1027 u5 5),(R u7 Z1971 7),Z2791,Z3837⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4097,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2297 u41 41) u61 61),(R u128 Z3199 128)⟩,⟨(R u70 Z674 70),Z1537,Z2427,Z3441⟩,⟨Z878,Z1786,(R u124 Z2678 124),Z3712⟩,⟨(R u6 Z1074 6),Z2011,Z2813,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4035,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),Z2135,Z2849⟩,⟨⟨Z542,Z4119,Z542,Z542⟩,Z1457,Z2343,(R u128 (R u124 Z3303 124) 128)⟩,⟨(R u71 Z723 71),Z1590,(R u57 Z2496 57),Z3557⟩,⟨Z937,Z1895,(R (R Z2747 u113 113) u125 125),Z3765⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4053,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1170,Z2195,(R Z2884 u64 64)⟩,⟨⟨(R Z601 u5 5),Z4138,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1492,Z2378,Z3335⟩,⟨Z777,(R u1 Z1653 1),Z2579,Z3613⟩,⟨Z987,(R u70 Z1941 70),Z2768,Z3809⟩⟩,⟨⟨⟨Z433,Z4084,Z433,Z433⟩,Z1277,(R u124 Z2252 124),(R u57 Z3010 57)⟩,⟨⟨(R u6 Z647 6),Z4157,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1518,Z2399,Z3386⟩,⟨Z847,Z1725,(R (R Z2641 u113 113) u123 123),Z3661⟩,⟨Z1041,(R u7 Z1977 7),Z2800,Z3866⟩⟩,⟨⟨⟨Z474,(R (R Z4102 u36 36) u100 100),Z474,Z474⟩,(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123),(R u105 Z2309 105),Z3231⟩,⟨Z682,Z1549,Z2433,Z3456⟩,⟨Z886,(R (R Z1796 u67 67) u100 100),Z2686,Z3718⟩,⟨(R u70 Z1091 70),(R (R Z2034 u8 8) u36 36),Z2818,Z4015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825122 ok1825122)
