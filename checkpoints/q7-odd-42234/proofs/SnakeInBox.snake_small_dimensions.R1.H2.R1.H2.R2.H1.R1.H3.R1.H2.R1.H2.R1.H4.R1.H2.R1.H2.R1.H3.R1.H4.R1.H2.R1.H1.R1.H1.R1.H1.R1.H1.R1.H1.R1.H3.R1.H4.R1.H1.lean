import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2476674 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8523735143) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3342661) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356244527) (lf 125359358771296) (lf 35738356244527) (lf 35738356244527)) (lf 51133398212635)) (node (node (lf 1433745) (lf 138555109966004) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 3408241) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 105784551419033653416149022)) (node (node (lf 963857191810515078) (lf 141304224686273) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737416605737) (lf 1105937) (lf 35737416605737) (lf 35737416605737)) (lf 113263389532354) (lf 55531981545509)) (node (node (lf 14832378013) (lf 3490077) (lf 14832378013) (lf 14832378013)) (node (lf 864792845361676440) (lf 123155503644696) (lf 864792845361676440) (lf 864792845361676440)) (lf 680003) (lf 16175145189))) (node (node (node (lf 172037) (lf 1080995317645164718) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 3391829) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405487) (lf 138554572243056) (lf 106115691405487) (lf 106115691405487)) (lf 120960977551514)) (node (node (lf 1450129) (lf 1153058409375531192) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 3391869) (lf 3020251173) (lf 3020251173)) (lf 1026932878448541828) (lf 140202699579599)) (node (node (lf 119307280507017) (lf 3227907) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607917) (lf 15033171975) (lf 132504104607917) (lf 132504104607917)) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 3309863) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 136350717116456) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456747098180) (lf 7449894987))) (node (node (node (lf 1122313) (lf 13577312604388730732592) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 3342685) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779502624) (lf 8389369933)) (node (node (lf 29138736029715) (lf 1153060608667254972) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 1187845) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 12986944728738332016672)) (node (node (lf 50031738740763) (lf 3195149) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 11274616849) (lf 33538661834789) (lf 33538661834789)) (lf 6375989323) (lf 131407277777063)) (node (node (lf 53330676293661) (lf 3375413) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (lf 12617996332616565440534) (lf 7315693645))) (node (node (node (lf 1417349) (lf 9445818464107210014928) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331929608) (lf 3408231) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 141300197728433) (lf 53332690034775)) (node (node (lf 1677910035) (lf 1153061708313116862) (lf 1677910035) (lf 1677910035)) (node (lf 11879702699) (lf 14630821978) (lf 11879702699) (lf 11879702699)) (lf 15638143185) (lf 9445746397716005126304)) (node (node (lf 1946378261) (lf 3195157) (lf 1946378261) (lf 1946378261)) (node (lf 1396149972701069334) (lf 15435874321) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1712209) (lf 66527500738601)) (node (node (lf 8265006124671624741008) (lf 3506491) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665325) (lf 139650862661696) (lf 103916399665325) (lf 103916399665325)) (lf 6510288921) (lf 139104396091565)))) (node (node (node (node (lf 1204357) (lf 8523735087) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3342663) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 138553498501216) (lf 4362592287) (lf 4362592287)) (lf 12765570287955625001034)) (node (node (lf 1695879) (lf 991320) (lf 1695879) (lf 1695879)) (node (lf 32438747488291) (lf 3539313) (lf 32438747488291) (lf 32438747488291)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 48929945346069) (lf 141303956119745) (lf 48929945346069) (lf 48929945346069)) (node (lf 91880723694654925561987088) (lf 11274616839) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5436448843) (lf 59930162274341)) (node (node (lf 1302559) (lf 3277089) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 136349643374616) (lf 1531963) (lf 1531963)) (lf 5839151123) (lf 15638241449))) (node (node (node (lf 1220741) (lf 62129856946281) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3539285) (lf 1368103) (lf 1368103)) (node (lf 140200686117023) (lf 139654889193596) (lf 140200686117023) (lf 140200686117023)) (lf 53332555817037)) (node (node (lf 1812111379) (lf 208915598639164) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 3506557) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 15435874311) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832771277) (lf 61029942616135)) (node (node (lf 12819095707) (lf 3457321) (lf 12819095707) (lf 12819095707)) (node (lf 104466222637226) (lf 105565196386356) (lf 104466222637226) (lf 104466222637226)) (lf 1531274456746983444) (lf 1630363545496207434))) (node (node (node (lf 6198790635083801870468) (lf 141303419363561) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 3375457) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1441187618913386528) (lf 139103322218715)) (node (node (lf 29139004497941) (lf 210015244632126) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 10201636888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637995717) (lf 141302345490653)) (node (node (lf 10404369013426501156891) (lf 3326221) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1387141674136125460) (lf 12482723857) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 87046201075363972919820304) (lf 3506485) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738221977629) (lf 131953878499386) (lf 35738221977629) (lf 35738221977629)) (lf 122060287959190) (lf 68727060930661))) (node (node (node (lf 1679533) (lf 9445818464106941382832) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 3539303) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 53332690001999)) (node (node (lf 5838675991) (lf 141304359002337) (lf 5838675991) (lf 5838675991)) (node (lf 11745452199) (lf 15301910628) (lf 11745452199) (lf 11745452199)) (lf 1044953874094915720) (lf 827491)) (node (node (lf 4093911069) (lf 3375385) (lf 4093911069) (lf 4093911069)) (node (lf 170428463366166) (lf 16643981329) (lf 170428463366166) (lf 170428463366166)) (lf 12396716465226540220432) (lf 13282196226605860028456)) (node (node (lf 3422855203) (lf 3162431) (lf 3422855203) (lf 3422855203)) (node (lf 139100906021021) (lf 126458199326806) (lf 139100906021021) (lf 139100906021021)) (lf 136904298930391) (lf 1135039063399170220)))) (node (node (node (node (lf 1335431) (lf 132507192058063) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 3293515) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 136354743648356) (lf 4228341807) (lf 4228341807)) (lf 12765561280206010400794)) (node (node (lf 927837191354318982) (lf 17249018073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 3473779) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505150531) (lf 123710025162911)) (node (node (lf 10330573015638421454868) (lf 9482770506747171569856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 97318524526761) (lf 12482723847) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 13134568224772871192612)) (node (node (lf 6375612447) (lf 3178789) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115755) (lf 102265856147496) (lf 34638576115755) (lf 34638576115755)) (lf 5973368853) (lf 16712016041))) (node (node (node (lf 73735) (lf 62129722695761) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 3473751) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689390) (lf 8389369947)) (node (node (lf 3422773267) (lf 17249050861) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 3408255) (lf 7315365933) (lf 7315365933)) (lf 14430036163) (lf 53332690051153)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187619) (lf 16643981319) (lf 3557187619) (lf 3557187619)) (lf 15906611405) (lf 56631493189671)) (node (node (lf 14966841503) (lf 3195179) (lf 14966841503) (lf 14966841503)) (node (lf 104466155389082) (lf 125356405981236) (lf 104466155389082) (lf 104466155389082)) (lf 52232641470535) (lf 1630362445313294378))) (node (node (node (lf 368669) (lf 132507191877809) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 3514795) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389105) (lf 139103322218701)) (node (node (lf 83417800140907063963435012) (lf 141304358887647) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 12080685108) (lf 4228259887) (lf 4228259887)) (lf 14027382921) (lf 123709890961617)) (node (node (lf 120407194820755) (lf 3260687) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 14362001425) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 62129454243941)) (node (node (lf 123708011454623) (lf 3424567) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810925) (lf 117660629778496) (lf 68723570810925) (lf 68723570810925)) (lf 1777753) (lf 68727060930605))) (node (node (node (lf 647185) (lf 679987) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 3391851) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933327044768) (lf 69825498701855)) (node (node (lf 5838725143) (lf 141304358969537) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 16107217008) (lf 16040452263) (lf 16040452263)) (lf 50032947060803) (lf 6913024067)) (node (node (lf 6241624093) (lf 3490073) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184565) (lf 17046683665) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353743) (lf 128108608659625)) (node (node (lf 3422904355) (lf 3408193) (lf 3422904355) (lf 3422904355)) (node (lf 139101174472877) (lf 139652339056726) (lf 139101174472877) (lf 139101174472877)) (lf 136903762043033) (lf 8523751535)))) (node (node (node (node (lf 1597603) (lf 140203773452495) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 3211601) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 136354877866086) (lf 69823216705567) (lf 69823216705567)) (lf 122060556427466)) (node (node (lf 401425) (lf 16711884985) (lf 401425) (lf 401425)) (node (lf 95669055742114) (lf 3449251) (lf 95669055742114) (lf 95669055742114)) (lf 13758931139) (lf 140202699612375)) (node (node (lf 119307280507029) (lf 3162371) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 14362001415) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 15638241445)) (node (node (lf 4228112407) (lf 3326245) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051482) (lf 123156577386536) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6241853509) (lf 7449976875))) (node (node (node (lf 1122439) (lf 13577312605488510992464) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 3391835) (lf 6912532515) (lf 6912532515)) (lf 1581121) (lf 8389402717)) (node (node (lf 10403094675) (lf 16980484317) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 3539327) (lf 12684992683) (lf 12684992683)) (lf 15503909063) (lf 12986944728738600517712)) (node (node (lf 50029859676187) (lf 3211529) (lf 50029859676187) (lf 50029859676187)) (node (lf 417811) (lf 17046683655) (lf 417811) (lf 417811)) (lf 5436465223) (lf 13208337187768711561254)) (node (node (lf 53328528793625) (lf 3178801) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026781) (lf 138550545711156) (lf 35738222026781) (lf 35738222026781)) (lf 103366625961301253300994070) (lf 8389533805))) (node (node (node (lf 1286289) (lf 141303419314385) (lf 1286289) (lf 1286289)) (node (lf 57727112224777) (lf 3457381) (lf 57727112224777) (lf 57727112224777)) (lf 141300197744817) (lf 1135030266232520860)) (node (node (lf 702645114753925252) (lf 140754603065566) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468971) (lf 12885991488) (lf 7449468971) (lf 7449468971)) (lf 14564335813) (lf 141302345375905)) (node (node (lf 981871590655615122) (lf 3424531) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228276263) (lf 15033171985) (lf 4228276263) (lf 4228276263)) (lf 14966972615) (lf 62129454243881)) (node (node (lf 123708011454617) (lf 3359035) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 126456722931776) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769431) (lf 139104396091621))) (node (node (node (lf 647199) (lf 2039989) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 3539307) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 141304224751857) (lf 118208171548823) (lf 118208171548823)) (node (lf 26941189365801) (lf 16912523388) (lf 26941189365801) (lf 26941189365801)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 12684861595) (lf 3244315) (lf 12684861595) (lf 12684861595)) (node (lf 106115288604825) (lf 102264782405656) (lf 106115288604825) (lf 106115288604825)) (lf 16175079633) (lf 16712016103)) (node (node (lf 11476967587) (lf 3424579) (lf 11476967587) (lf 11476967587)) (node (lf 9298010295745849426076) (lf 131956025983066) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16711884953) (lf 62129856897103))))) (node (node (node (node (node (lf 548883) (lf 7449927759) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3162439) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356244511) (lf 126458870415456) (lf 35738356244511) (lf 35738356244511)) (lf 52232909905995)) (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 3441009) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 105785658228184424395685918)) (node (node (lf 1253401) (lf 141304224555201) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 1187975) (lf 62125695672361) (lf 62125695672361)) (lf 119860593524939) (lf 59930430971973)) (node (node (lf 12684861589) (lf 3178785) (lf 12684861589) (lf 12684861589)) (node (lf 1116998273120764072) (lf 125354526933016) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 679955) (lf 132506789388457))) (node (node (node (lf 303109) (lf 1144046262788145326) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 3424597) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691405471) (lf 139654083887216) (lf 106115691405471) (lf 106115691405471)) (lf 122060489179290)) (node (node (lf 1712273) (lf 2072701) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 3416479) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 140202699579551)) (node (node (lf 119309428007063) (lf 3260675) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607913) (lf 15033491552) (lf 132504104607913) (lf 132504104607913)) (lf 14832738507) (lf 1892455)) (node (node (lf 12819112095) (lf 3375401) (lf 12819112095) (lf 12819112095)) (node (lf 103916399583387) (lf 138549740404776) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456747098132) (lf 7449894955))) (node (node (node (lf 9739988966106397196292) (lf 132507192107241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 3277151) (lf 127005338443943) (lf 127005338443943)) (lf 1441187619047702576) (lf 8389369885)) (node (node (lf 1677893651) (lf 2089087) (lf 1677893651) (lf 1677893651)) (node (lf 12684992677) (lf 1089553) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 12986944727638820388896)) (node (node (lf 50031738707987) (lf 3244301) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 11275477032) (lf 33538661834773) (lf 33538661834773)) (lf 7449731147) (lf 131407143297191)) (node (node (lf 53330676293657) (lf 3391797) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881991) (lf 7315693613))) (node (node (node (lf 1679493) (lf 9445818464107210014896) (lf 1679493) (lf 1679493)) (node (lf 10920940892388331913224) (lf 3424615) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 47830433718291) (lf 140203706269886) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 15033171973) (lf 11879702695) (lf 11879702695)) (lf 1044953874766020804) (lf 9445746397715736690848)) (node (node (lf 4093878299) (lf 3277077) (lf 4093878299) (lf 4093878299)) (node (lf 170428463464486) (lf 15436226662) (lf 170428463464486) (lf 170428463464486)) (lf 62128917192783) (lf 66528037642281)) (node (node (lf 1335331) (lf 3522875) (lf 1335331) (lf 1335331)) (node (lf 103916399665309) (lf 119861129461846) (lf 103916399665309) (lf 103916399665309)) (lf 8120901657) (lf 1135039063399366860)))) (node (node (node (node (lf 1335429) (lf 69826438291535) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3162443) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (lf 104575551798932480008470554)) (node (node (lf 1433759) (lf 8121024600) (lf 1433759) (lf 1433759)) (node (lf 3154468899) (lf 3359091) (lf 3154468899) (lf 3154468899)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 48930482233367) (lf 141303419248833) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494582086001678942224) (lf 11275395112) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5167996997) (lf 13134568226422340206660)) (node (node (lf 2214846491) (lf 3293473) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399027) (lf 138548666662936) (lf 34638710399027) (lf 34638710399027)) (lf 6107586627) (lf 16712081641))) (node (node (node (lf 1351813) (lf 62129856946225) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 3359063) (lf 2751782947) (lf 2751782947)) (lf 140200551866543) (lf 68725987057755)) (node (node (lf 3422724115) (lf 1711436585126035516) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 3539325) (lf 7315267629) (lf 7315267629)) (lf 12027664488512300269574) (lf 9371950412022486253726)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 15436144742) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906513101) (lf 61029942616103)) (node (node (lf 14966579355) (lf 3506473) (lf 14966579355) (lf 14966579355)) (node (lf 104466222637210) (lf 117659824472116) (lf 104466222637210) (lf 104466222637210)) (lf 1761367) (lf 1630363545496207402))) (node (node (node (lf 237585) (lf 132507192074417) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 3408225) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421881) (lf 123709890977949)) (node (node (lf 1946361877) (lf 210015244501054) (lf 1946361877) (lf 1946361877)) (node (lf 1433647) (lf 11274616837) (lf 1433647) (lf 1433647)) (lf 13356277897) (lf 123710025212065)) (node (node (lf 120407194837147) (lf 3162383) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387137825643986964) (lf 12483436602) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14027448523) (lf 127558852591782)) (node (node (lf 88521357631641) (lf 3522869) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311925) (lf 136351925076026) (lf 68723839311925) (lf 68723839311925)) (lf 118761685827734) (lf 62129722662989))) (node (node (node (lf 918828892453732484) (lf 9445818463007429755056) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 3178857) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545776) (lf 69825498701911)) (node (node (lf 2080563219) (lf 141304359002305) (lf 2080563219) (lf 2080563219)) (node (lf 12819226795) (lf 15435874309) (lf 12819226795) (lf 12819226795)) (lf 1044953874766020744) (lf 6778806339)) (node (node (lf 6241394717) (lf 3408153) (lf 6241394717) (lf 6241394717)) (node (lf 1396149972701069334) (lf 16644186232) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027448525) (lf 132506789404901)) (node (node (lf 6644080675) (lf 3277119) (lf 6644080675) (lf 6644080675)) (node (lf 106115557138605) (lf 131955757547606) (lf 106115557138605) (lf 106115557138605)) (lf 123709622509721) (lf 1135037413527748780)))) (node (node (node (node (lf 1597575) (lf 132507192058031) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3342667) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 138553766936676) (lf 4228341791) (lf 4228341791)) (lf 12765570287405265141786)) (node (node (lf 1187857) (lf 17249018041) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 3506547) (lf 102816082665643) (lf 102816082665643)) (lf 6778560579) (lf 140202833862863)) (node (node (lf 10330573011789929414664) (lf 9482770506746634698944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106114751783085) (lf 12483354682) (lf 106114751783085) (lf 106114751783085)) (lf 6241787981) (lf 13134568226422339960868)) (node (node (lf 2080595991) (lf 3195173) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 105564391079976) (lf 34638576115739) (lf 34638576115739)) (lf 6241804357) (lf 9150666052579048063144))) (node (node (node (lf 188423) (lf 62129722695729) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 3490135) (lf 6912548903) (lf 6912548903)) (lf 1144019871287689374) (lf 6241869853)) (node (node (lf 5570256915) (lf 17249050845) (lf 5570256915) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 3441023) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503777987) (lf 53332690051105)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 16644104312) (lf 3557187603) (lf 3557187603)) (lf 8707854109071898132676) (lf 13208364209916567371846)) (node (node (lf 8191210140627843104918) (lf 3244331) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 126455917625396) (lf 1548349) (lf 1548349)) (lf 47834326425623) (lf 1630363544824922154))) (node (node (node (lf 630813) (lf 141303419347177) (lf 630813) (lf 630813)) (node (lf 57727112241189) (lf 3375461) (lf 57727112241189) (lf 57727112241189)) (lf 106115691389089) (lf 139103322218653)) (node (node (lf 86321931657363) (lf 141304358887615) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 12482723845) (lf 7449485359) (lf 7449485359)) (lf 15638143175) (lf 141302345474265)) (node (node (lf 120409073901723) (lf 3293455) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058213) (lf 14362484822) (lf 12685058213) (lf 12685058213)) (lf 13893198023) (lf 66527500755045)) (node (node (lf 106113677893785) (lf 3473719) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810909) (lf 119859653066816) (lf 68723570810909) (lf 68723570810909)) (lf 6510288983) (lf 68726792429645))) (node (node (node (lf 253959) (lf 203416228479026) (lf 253959) (lf 253959)) (node (lf 101716705222793) (lf 3441003) (lf 101716705222793) (lf 101716705222793)) (lf 9445602263833815416992) (lf 52232909938767)) (node (node (lf 84023517438318590189256710) (lf 141304358904033) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 16643981317) (lf 16040583343) (lf 16040583343)) (lf 6107537483) (lf 6913024035)) (node (node (lf 85837127663781805736280084) (lf 3522841) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973658265) (lf 17046839422) (lf 101716973658265) (lf 101716973658265)) (lf 15101206733) (lf 136905372803303)) (node (node (lf 6644129827) (lf 3440961) (lf 6644129827) (lf 6644129827)) (node (lf 139101174472861) (lf 123159932829786) (lf 139101174472861) (lf 139101174472861)) (lf 16711950553) (lf 7584211023)))) (node (node (node (node (lf 873787397950718084) (lf 140203773452463) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 3244369) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 138553901154406) (lf 8523341871) (lf 8523341871)) (lf 999920078253801626)) (node (node (lf 663569) (lf 141303956185305) (lf 663569) (lf 663569)) (node (lf 102266259734699) (lf 3187075) (lf 102266259734699) (lf 102266259734699)) (lf 15369543875) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3187075) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607919) (lf 14362402902) (lf 132504104607919) (lf 132504104607919)) (lf 7315628109) (lf 128108474179749)) (node (node (lf 6375596055) (lf 3162407) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455803985946) (lf 125355600674856) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6241853461) (lf 7315677259))) (node (node (node (lf 1237127) (lf 13577312605488510992432) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 3440987) (lf 6912598055) (lf 6912598055)) (lf 35738356260913) (lf 6510321693)) (node (node (lf 10403111059) (lf 16980484285) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 1105925) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 106389051217826615441096736)) (node (node (lf 32437539397651) (lf 3227913) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840803) (lf 17046757502) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 13208364209916567142438)) (node (node (lf 53330676293663) (lf 3211569) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311931) (lf 139650057355316) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656897046) (lf 7584194637))) (node (node (node (lf 1417361) (lf 141303419314353) (lf 1417361) (lf 1417361)) (node (lf 10920688686960707141640) (lf 3506533) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744801) (lf 1135028616763637916)) (node (node (lf 810733704834072708) (lf 140754603065534) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243495) (lf 14362001413) (lf 4228243495) (lf 4228243495)) (lf 15638077637) (lf 9445746397716005191888)) (node (node (lf 981886983952629915) (lf 3490067) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228276247) (lf 15033573472) (lf 4228276247) (lf 4228276247)) (lf 16040714439) (lf 66527500754985)) (node (node (lf 7084274890716363292816) (lf 3391803) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (lf 53332287348761) (lf 132507057823949))) (node (node (node (lf 647215) (lf 2072805) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 118208171532435) (lf 141304224751841) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 17046683653) (lf 35737416622121) (lf 35737416622121)) (lf 120410416455883) (lf 57731139264549)) (node (node (lf 14832345243) (lf 3277083) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184553) (lf 105563317338136) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 136904835915945)) (node (node (lf 11476983971) (lf 3457347) (lf 11476983971) (lf 11476983971)) (node (lf 9298023808193998979228) (lf 136354072559706) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1794139) (lf 62129856897071))))) (node (node (node (node (node (lf 548899) (lf 7449927727) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 3211591) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823350956091) (lf 131956428636256) (lf 69823350956091) (lf 69823350956091)) (lf 52232909840411)) (node (node (lf 1302663) (lf 8121024600) (lf 1302663) (lf 1302663)) (node (lf 3020251171) (lf 3457393) (lf 3020251171) (lf 3020251171)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 141303956250849) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 10200743943) (lf 62126769446957) (lf 62126769446957)) (lf 119860593516738) (lf 59930430971941)) (node (node (lf 14832345237) (lf 3211553) (lf 14832345237) (lf 14832345237)) (node (lf 1116998273120764056) (lf 126454038577176) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 6107619411) (lf 16712016101))) (node (node (node (lf 565253) (lf 1144045712428351662) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 3473749) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117051) (lf 138555109113976) (lf 140200686117051) (lf 140200686117051)) (lf 1810525)) (node (node (lf 1204243) (lf 208915598770268) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 3441021) (lf 7315234859) (lf 7315234859)) (lf 56630151012419) (lf 8265145767599913156766)) (node (node (lf 119307817394325) (lf 3293443) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084346957107568115856) (lf 15301640199) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480331) (lf 61029942616163)) (node (node (lf 14966595743) (lf 3408169) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 139649252048936) (lf 105015911211163) (lf 105015911211163)) (lf 1531272257321074708) (lf 7449698347))) (node (node (node (lf 9740061023700435124228) (lf 132507192107217) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338427555) (lf 3318163) (lf 127005338427555) (lf 127005338427555)) (lf 1441187619047702560) (lf 105181121531399715726917660)) (node (node (lf 1946329107) (lf 69826438225983) (lf 1946329107) (lf 1946329107)) (node (lf 15906218149) (lf 1187973) (lf 15906218149) (lf 15906218149)) (lf 14027382981) (lf 123710025212121)) (node (node (lf 10404224882845128286226) (lf 3260685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 12080021521) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 130857454854342)) (node (node (lf 87045020344130017658339344) (lf 3424565) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723570860061) (lf 125356808634426) (lf 68723570860061) (lf 68723570860061)) (lf 122609976533143) (lf 8389501005))) (node (node (node (lf 1417373) (lf 8892402629997261095088) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 3457383) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 69825498701915)) (node (node (lf 2080579607) (lf 141304359002361) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 15033475168) (lf 12819243183) (lf 12819243183)) (lf 972891882010476680) (lf 9445746396616225063072)) (node (node (lf 6241361947) (lf 3211543) (lf 6241361947) (lf 6241361947)) (node (lf 170428463464470) (lf 16107044881) (lf 170428463464470) (lf 170428463464470)) (lf 62128917192781) (lf 13282196226605860044900)) (node (node (lf 2617548835) (lf 3178813) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021045) (lf 123159664394326) (lf 139100906021045) (lf 139100906021045)) (lf 66526963769369) (lf 1135039063399366828)))) (node (node (node (node (lf 1597573) (lf 69826438291503) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3195211) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956079) (lf 126459138850916) (lf 69823350956079) (lf 69823350956079)) (lf 12765570287955625000986)) (node (node (lf 1695903) (lf 8121024600) (lf 1695903) (lf 1695903)) (node (lf 3959808043) (lf 3391859) (lf 3959808043) (lf 3959808043)) (lf 1613893) (lf 123710025162959)) (node (node (lf 48930482233365) (lf 9482770506747171700960) (lf 48930482233365) (lf 48930482233365)) (node (lf 91882494649641645491191824) (lf 12080021511) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241755211) (lf 13134568226422340206628)) (node (node (lf 2214846487) (lf 3457315) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399019) (lf 139648178307096) (lf 34638710399019) (lf 34638710399019)) (lf 6107586579) (lf 136905372803241))) (node (node (node (lf 1613957) (lf 62129856913457) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3408215) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 53332555816989)) (node (node (lf 1812127763) (lf 1711436585126035516) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 3359103) (lf 4094009381) (lf 4094009381)) (lf 12027736546106338197510) (lf 1843297)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 434227) (lf 16107044871) (lf 434227) (lf 434227)) (lf 14832738501) (lf 57731273252903)) (node (node (lf 12819095703) (lf 3522857) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 119858847760436) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232775721031) (lf 13355938164704931299370))) (node (node (node (lf 368657) (lf 141303419363537) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 3440993) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 139103053766861)) (node (node (lf 3556974613) (lf 1720444884026638398) (lf 3556974613) (lf 3556974613)) (node (lf 3288719403) (lf 11275378728) (lf 3288719403) (lf 3288719403)) (lf 14564335815) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3211535) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 12885426193) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 130857387475110)) (node (node (lf 106113677910169) (lf 3359031) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311917) (lf 138550948364346) (lf 68723839311917) (lf 68723839311917)) (lf 999917878962077846) (lf 62129722662957))) (node (node (node (lf 253969) (lf 811091) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 3228009) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545760) (lf 53332690001951)) (node (node (lf 47830836371475) (lf 141304358969585) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 15436128358) (lf 16040452267) (lf 16040452267)) (lf 1044953874766004360) (lf 6778806307)) (node (node (lf 4093878293) (lf 3424537) (lf 4093878293) (lf 4093878293)) (node (lf 106115288703145) (lf 16912449553) (lf 106115288703145) (lf 106115288703145)) (lf 15101206735) (lf 136904835916005)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (node (lf 106115557138589) (lf 136353804124246) (lf 106115557138589) (lf 106115557138589)) (lf 16711885015) (lf 1957999)))) (node (node (node (node (lf 1335443) (lf 140203907735759) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3440973) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 139653278580836) (lf 8523341883) (lf 8523341883)) (lf 122610379350171)) (node (node (lf 139273) (lf 16712016089) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 3539315) (lf 102815948431523) (lf 102815948431523)) (lf 6778626117) (lf 140202833862815)) (node (node (lf 10330573015638421438472) (lf 9482770504547611443392) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 132503030849709) (lf 12885426183) (lf 132503030849709) (lf 132503030849709)) (lf 7315529805) (lf 15906709733)) (node (node (lf 4228112411) (lf 3227941) (lf 4228112411) (lf 4228112411)) (node (lf 32439015923739) (lf 117659019165736) (lf 32439015923739) (lf 32439015923739)) (lf 6241804309) (lf 7449976931))) (node (node (node (lf 319495) (lf 62129722499121) (lf 319495) (lf 319495)) (node (lf 3154436131) (lf 3539287) (lf 3154436131) (lf 3154436131)) (lf 1144019871287591070) (lf 68725718605853)) (node (node (lf 82814444134824463330082835) (lf 141304224653533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 3473791) (lf 11879686315) (lf 11879686315)) (lf 14430101703) (lf 53332690018337)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 16912449543) (lf 483379) (lf 483379)) (lf 1695823) (lf 13208364209916567371814)) (node (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 131953475846196) (lf 35738222026805) (lf 35738222026805)) (lf 52232641372183) (lf 1941613))) (node (node (node (lf 630829) (lf 141303419347121) (lf 630829) (lf 630829)) (node (lf 57727649128487) (lf 3391845) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744825) (lf 1135030266232520908)) (node (node (lf 99516071190675) (lf 141304358756543) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 12483338298) (lf 3154468903) (lf 3154468903)) (lf 14564253833) (lf 123709890961569)) (node (node (lf 120409073868947) (lf 3326223) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148056213) (lf 14630469649) (lf 12148056213) (lf 12148056213)) (lf 14966972619) (lf 57731273498665)) (node (node (lf 123705863938201) (lf 3506487) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 123158187999296) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8120901719) (lf 68726792429613))) (node (node (node (lf 385031) (lf 2072825) (lf 385031) (lf 385031)) (node (lf 128105521225897) (lf 3457387) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 69825364451415)) (node (node (lf 87421443301523) (lf 141304358904001) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 16644087928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6107553867) (lf 811075)) (node (node (lf 10805813403) (lf 3162395) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280873) (lf 92369177608216) (lf 136901614280873) (lf 136901614280873)) (lf 16174948557) (lf 16175145191)) (node (node (lf 87650737709102135901454371) (lf 3522881) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100905971885) (lf 125358956118106) (lf 139100905971885) (lf 139100905971885)) (lf 15101272217) (lf 7584210991)))) (node (node (node (node (lf 1089541) (lf 1144046262788341966) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 3342673) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 139653412798566) (lf 8523341855) (lf 8523341855)) (lf 122060556427418)) (node (node (lf 1187977) (lf 141303956054201) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 119307817394327) (lf 3195139) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751766697) (lf 14630469639) (lf 106114751766697) (lf 106114751766697)) (lf 100344827939109294114947140) (lf 15906676933)) (node (node (lf 6375858207) (lf 3211559) (lf 6375858207) (lf 6375858207)) (node (lf 11584825526706189451290) (lf 126455112319016) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5973254165) (lf 7315677227))) (node (node (node (lf 1368199) (lf 13577312605488510795824) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 3490139) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356260897) (lf 68725987057741)) (node (node (lf 84672462880915) (lf 16980353213) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 1089543) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 12986944728738600517664)) (node (node (lf 50031738724379) (lf 3326217) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 10200743953) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 35736342732825) (lf 3244337) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504365) (lf 105565599039546) (lf 33539064504365) (lf 33539064504365)) (lf 12617969311018801217558) (lf 7584194605))) (node (node (node (lf 1679505) (lf 132506789224625) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331929636) (lf 3539301) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115557171377) (lf 1135030266232406172)) (node (node (lf 810733705035423876) (lf 140754602934462) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449468967) (lf 14362386518) (lf 7449468967) (lf 7449468967)) (lf 15638143173) (lf 8302034753247350751392)) (node (node (lf 1286173) (lf 3522835) (lf 1286173) (lf 1286173)) (node (lf 3422871575) (lf 15301640209) (lf 3422871575) (lf 3422871575)) (lf 16040845519) (lf 66528037642341)) (node (node (lf 8264866511433774596240) (lf 3440955) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (lf 66526426882073) (lf 132507057823917))) (node (node (node (lf 9961593105864873607174) (lf 2072757) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570617411) (lf 69825364418639)) (node (node (lf 711652314142883974) (lf 141304224751809) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695688745) (lf 17046741118) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 10805813397) (lf 3326235) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184537) (lf 117657945423896) (lf 136902151184537) (lf 136902151184537)) (lf 712787) (lf 15638257833)) (node (node (lf 93469629776035) (lf 3178821) (lf 93469629776035) (lf 93469629776035)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (lf 52233044189259) (lf 69826572574799))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523735119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3227975) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592303) (lf 136354475212896) (lf 4362592303) (lf 4362592303)) (lf 50033349713947)) (node (node (lf 1433735) (lf 991336) (lf 1433735) (lf 1433735)) (node (lf 3959791659) (lf 3482023) (lf 3959791659) (lf 3959791659)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 13745439023113) (lf 141303956250817) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 10201653272) (lf 62126769446953) (lf 62126769446953)) (lf 1679437) (lf 57731139018789)) (node (node (lf 14832607389) (lf 3244321) (lf 14832607389) (lf 14832607389)) (node (lf 1116994424494424216) (lf 131951596797976) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 5839151171) (lf 136904835899561))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 3490133) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200686117039) (lf 139654620758136) (lf 140200686117039) (lf 140200686117039)) (lf 6510321755)) (node (node (lf 1543675923) (lf 208915598770236) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 3473789) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 101715631349897) (lf 3326211) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855234388183685070992) (lf 15301927012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 57731273482279)) (node (node (lf 10671579287) (lf 3424553) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 102266661453876) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456344330260) (lf 6644391979))) (node (node (node (lf 11342651529) (lf 132507192107185) (lf 11342651529) (lf 11342651529)) (node (lf 783718705347707014) (lf 3342687) (lf 783718705347707014) (lf 783718705347707014)) (lf 1441187619047604256) (lf 123709890977997)) (node (node (lf 3556941843) (lf 210015244632158) (lf 3556941843) (lf 3556941843)) (node (lf 15906349229) (lf 10200743941) (lf 15906349229) (lf 15906349229)) (lf 14564253893) (lf 123710025212113)) (node (node (lf 10404368998033204142098) (lf 3293453) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674136125476) (lf 12080783412) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449731143) (lf 130857454854310)) (node (node (lf 87046200935750735069642768) (lf 3473717) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738221977645) (lf 126456320278586) (lf 35738221977645) (lf 35738221977645)) (lf 122060287959238) (lf 8389500973))) (node (node (node (lf 1679517) (lf 9445818464107209818288) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 3506535) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 141304359002353) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 15301640197) (lf 16040468655) (lf 16040468655)) (lf 1044949476048404616) (lf 6913040483)) (node (node (lf 2214830101) (lf 3227927) (lf 2214830101) (lf 2214830101)) (node (lf 170427658059798) (lf 16107315312) (lf 170427658059798) (lf 170427658059798)) (lf 12396644407632502292496) (lf 13282196222757368004648)) (node (node (lf 2885984291) (lf 3277117) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021037) (lf 125358687682646) (lf 139100906021037) (lf 139100906021037)) (lf 15101272279) (lf 1080994217999302828)))) (node (node (node (node (lf 1204359) (lf 140203907735783) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3244363) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823350956063) (lf 131956697071716) (lf 69823350956063) (lf 69823350956063)) (lf 12765570287955624935450)) (node (node (lf 1695919) (lf 17249018089) (lf 1695919) (lf 1695919)) (node (lf 3959775267) (lf 3424627) (lf 3959775267) (lf 3959775267)) (lf 5167947843) (lf 140202833862871)) (node (node (lf 10330320810210796666888) (lf 9482770506747171700928) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 91882494649641645356941328) (lf 12080701492) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7315497035) (lf 13134550210374361710628)) (node (node (lf 4228128799) (lf 3522851) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487979) (lf 98967321215016) (lf 33539064487979) (lf 33539064487979)) (lf 5973368901) (lf 16175145129))) (node (node (node (lf 1105927) (lf 62129856716849) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 3424599) (lf 3154452519) (lf 3154452519)) (lf 864796144299262110) (lf 6241869901)) (node (node (lf 3422740499) (lf 1711436585126035516) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 3383707) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 53332690051161)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 16107233392) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 61029808365607)) (node (node (lf 14966579351) (lf 3162411) (lf 14966579351) (lf 14966579351)) (node (lf 103366643761306) (lf 123157382692916) (lf 103366643761306) (lf 103366643761306)) (lf 52232775720983) (lf 1630363545496010794))) (node (node (node (lf 630801) (lf 141303419363505) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 3490145) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 139103053766813)) (node (node (lf 3557007381) (lf 1720444884026638398) (lf 3557007381) (lf 3557007381)) (node (lf 3288719399) (lf 12080021509) (lf 3288719399) (lf 3288719399)) (lf 15638077639) (lf 123710025113761)) (node (node (lf 102815008776339) (lf 3244303) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387141674136010772) (lf 12886089792) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14966989007) (lf 1908841)) (node (node (lf 123705863954585) (lf 3408183) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311901) (lf 139650460008506) (lf 68723839311901) (lf 68723839311901)) (lf 122060220711062) (lf 68727060930637))) (node (node (node (lf 385041) (lf 811059) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 3359083) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595480224) (lf 69825498701903)) (node (node (lf 5838659603) (lf 141304358969569) (lf 5838659603) (lf 5838659603)) (node (lf 12819226791) (lf 16107044869) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 843875)) (node (node (lf 6241361941) (lf 3473689) (lf 6241361941) (lf 6241361941)) (node (lf 106115288703129) (lf 16912621692) (lf 106115288703129) (lf 106115288703129)) (lf 16174948559) (lf 15638257893)) (node (node (lf 3422871587) (lf 3375425) (lf 3422871587) (lf 3422871587)) (node (lf 139101174472885) (lf 138552827412566) (lf 139101174472885) (lf 139101174472885)) (lf 14564384921) (lf 7584211047)))) (node (node (node (node (lf 1597587) (lf 140203907735727) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3178833) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216705583) (lf 131956831289446) (lf 69823216705583) (lf 69823216705583)) (lf 122610245001371)) (node (node (lf 270353) (lf 16712016057) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 3252619) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512599404548) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 9482761497348356702400) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 12886007872) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 15638241477)) (node (node (lf 6375596059) (lf 3309861) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051498) (lf 119858042454056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5570600981) (lf 7449976907))) (node (node (node (lf 581639) (lf 62129454063665) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 3359067) (lf 56628003266595) (lf 56628003266595)) (lf 1144019321196232862) (lf 6510321741)) (node (node (lf 10134659219) (lf 141304224522429) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 3506559) (lf 11611234469) (lf 11611234469)) (lf 15503843527) (lf 53332689952801)) (node (node (lf 32437673631771) (lf 3178761) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 16912539772) (lf 417827) (lf 417827)) (lf 5436465227) (lf 108202919607636519910162470)) (node (node (lf 35736342749209) (lf 3522861) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026797) (lf 136351522422836) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656897094) (lf 7584194661))) (node (node (node (lf 9887797121271134814212) (lf 132507057660081) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 3424613) (lf 57727649128485) (lf 57727649128485)) (lf 106115691323553) (lf 1008927827197264028)) (node (node (lf 99516339658901) (lf 140203773386943) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 12885426181) (lf 4228243499) (lf 4228243499)) (lf 15637995657) (lf 123709890896033)) (node (node (lf 837756402579759250) (lf 3391763) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 14630920282) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 66528037642343)) (node (node (lf 123708011454621) (lf 3522871) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 125357211287616) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 5973401625) (lf 110016824881924623227781164))) (node (node (node (lf 385055) (lf 2040037) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 3506539) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 141304358772929) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 16912449541) (lf 1450033) (lf 1450033)) (lf 6107521091) (lf 811043)) (node (node (lf 10537361557) (lf 3195163) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280857) (lf 98966247473176) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353741) (lf 132506789404841)) (node (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 126458467762266) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136904298930329) (lf 69826572574823)))) (node (node (node (node (lf 73733) (lf 1144046262788341934) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 3375445) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96114251527134608856825886) (lf 136355548954736) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 999920078253801626)) (node (node (lf 1319057) (lf 136904835801273) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 3375485) (lf 3288703019) (lf 3288703019)) (lf 15369609413) (lf 140202699612319)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 14630838362) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3227943) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 131952670539816) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6241689621) (lf 7315480619))) (node (node (node (lf 1630343) (lf 13577312605488242360368) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 3195229) (lf 96218610196643) (lf 96218610196643)) (lf 35738221944865) (lf 68725987057693)) (node (node (lf 1220629) (lf 139104127525053) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 1106053) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 32437673615379) (lf 3178765) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 10201735192) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 131407277777095)) (node (node (lf 53328528777241) (lf 3309873) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504349) (lf 117660227125306) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656798742) (lf 8389501029))) (node (node (node (lf 1286277) (lf 141303419117745) (lf 1286277) (lf 1286277)) (node (lf 10920940888539839889416) (lf 3359079) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115557105825) (lf 1826911)) (node (node (lf 1237015) (lf 1153061708313116862) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 14630469637) (lf 7449600047) (lf 7449600047)) (lf 15637979273) (lf 9445746397716005191840)) (node (node (lf 2214830107) (lf 3178773) (lf 2214830107) (lf 2214830107)) (node (lf 4228177943) (lf 15302008932) (lf 4228177943) (lf 4228177943)) (lf 8781650092566125297862) (lf 62129454227497)) (node (node (lf 8265006124671624773776) (lf 3473723) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (lf 8120967257) (lf 139104396091597))) (node (node (node (lf 1302673) (lf 1876149) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 3375473) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644359235) (lf 69825364418591)) (node (node (lf 963857191877664902) (lf 141304224686305) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62126769446959) (lf 1187847) (lf 62126769446959) (lf 62126769446959)) (lf 120410416439491) (lf 59930162520101)) (node (node (lf 12684894365) (lf 3375389) (lf 12684894365) (lf 12684894365)) (node (lf 136901614182553) (lf 119856968712216) (lf 136901614182553) (lf 136901614182553)) (lf 745555) (lf 136905372803301)) (node (node (lf 1351717) (lf 3227973) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 139652607492186) (lf 4362592315) (lf 4362592315)) (lf 51133398278219) (lf 69826572574767))))))
set_option maxRecDepth 524288 in
private def p2476674 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c67d8ade9a47037c0858adb0816347668e8afb1a1a2b8c0128021003e070c08a896b125628846984d1d8046008468e8ae310f221d46ac8acf15ee289c1e5893113920d3a68fc10b004a008468f8ad7121223f44838ae315ee348c5774d1f82160094010801f1a3e2bec47788e515c62bdc0e1811512d624ac5108d2e9a3f102c0858d1f15ae242447e890715c62bdc57780250042348e31c85a9144624b455288a50f9235f268fcadb0bda042c010801f1a462bec47788e515c62bdc0e1811512da24b44f98d1e9a472b6c08580df1a3a2b8c6ac8d23143d3476010801f038604546aa8968821703a40854cf782aa0ec2085c10b1acd1f6e3ed806a935b24cc4d64cbd8ea6221a085cadb01be042c56b8d7110f22b3c1968cbd06be33da65ecd71197a34726a9c80b118d269e54c89a699573384529410b95b6042c65583fd08162bec46e868f1ad532ae06f8d5f0ba2037c43c88750b922b3c6558af68217042c6a9840b1ada2bea6d3c34f1b4b36744544d53804600846d28afb1aa62bdc43c8acf079611146bc834e9b4b21e456785e115c623ec4828af710562bba691c935155a348a6d1c66f1199336e012802319b536863ef886a9b3f1f6c4354d758fbe35d26cecc3f1389366e61f8a229b331fdc6cbc6e70e65365637387389b271bbc39a4d918dce1fdc3a887349b1f2534404807c9b1b19ac4654d8b94aa26926c4c6a11b0f206446c4d8589721d126c1c8c71b0333845244d7f85de02426bec87715cd35ee33c8807119d35e66bb89f08a7b14f44634cf78046008443c8acf1af233dc4d249e593ca0f5a6bcc5d11a7f008c00f8d3f114221dc1bd85cb15ce2b2c25c825f0eaa2baa69fc023003e1d3c3c88d3e9aef2a8c4e14d5999862b7c6abc6850b913366011802110f2336265ecd670ba208a46ac8cbd11422bac1bd8d5694ab2a8c52a4d758fc201aa4b8ca5112e135c62f185e11ae135ce66788c89ae32b8c4848af29adf0bb41d84d6d91de35ae2f08ae29abf357c57d4d698d1e23726b3c5e315e5348e69188cb15d6197c6904d6590021cf26b1c9cd1ac32abc4f74cab8cbe0f2c65588ca9abf17442f08d0d15c535661148cbd1ab1347e22283cb1a3d3576464872b110d356e4dc8975953625d26accaeb0f22355e1198aca9aab24d45568d131195354e47488e515c617945794d518972172a6a7c8071191353603e8147129a25de54e89769a971f243a88cae9a9319ac6a3c801118d35162db8547118d350e19184709a830f941d54d3f84be2b2a415c02300420f2c1a789c1138620ac4e24d3d804a008469d482b926a24ac4968aad13e22a9446484431056229a69dc57d0b4934e61dd88a8935324bc4d44d3790e627045578a8a9a6b12c42e54d339262289c01280211a6321d457b8d2f8c7216a2696c79119fd34ae40788da9a53154c2804d2795462a82692cce11381330e01280211985348e48288c90fee2bba690c4b90b99347668e8d1f90f22b3a68ec02300420cb41a583631a3731644e04d198d66232a68bc42518a534564958a609a27197c2e44d118bce343e2bc86e29a1b1a3c2e44d0b8bce1722684c69b0b9d341e19184729a0b24d4681caad119134061da8396939724cc4e54cff8bda228267ec37b064609fa67dc69911b932b65598cad125a2a3a67cc3f100d533de55189c3069533d64988a2699e71694678ca59150e2892677c34b19db289c675ca51139133a65518a2099cf1c3c672cc7b138d338e49a8aad199133865578aac99bf1a642e74cdd8c5622a266dc6e70e1d267e54b899e99b30d2c5674cd7872e276649a89d899ab008c010834a99a712a42db85490e6533465178ccf95322aca666c4b90e95281e54b8a06999724d454586ef10e5332640088c8998f161433984a90b6d33162518732998715fc2d24cc1901e21a265fc8f70bce1a3c3714cbd897232ee3bc874a997312a437788030e6532de19783c1068d32d6196823306961ce4659c9c119632abc52f4caf8dce1c32656c57f10e532ae1968aad156624d449689c113de27441a48445020a0d92654c2cd0521329e23c850b09f2125c5058a9b13f932662ad8c98994b206c2ad809099471ba43db87aa994309043bd874a993f1ba43df87a8993b2a7c64dcaaf14dd32661798090992f23b446c4c958dd21eca649c525057601aa648c7ef1805323e12e8a5f155e268a646c2930759322e40a8c8991ce2362643c0f101de3202642c3630e6a320e4e98a65950e2992640c23904763116622800698ff10b435188e298fb055430e4c7b925e296263cc20d173131de074836498eb08cc1b14c738b76168c636cc6d145531c62e885c7185531be49589c30691247e48f80c7123a001a636c935143d316e003820f18b531ae326806a98d32534633c05718cb247c4a04c638fde1cd2630c91b018e317e48c800698bb001c62dc05712322a6c49f4c59955e273262bc07d0ace31564a58a9b142d314e1ec83aa98a310544644c4f8f9231361e588a6989712e42e34c49895e311e27f848a988b01f448e8a9d1299310e4a6807c9883229461fc92d154930f63ab888698771d744434c39808e09f261bcc2b111130d63ab888498672ecc3ab8bb4986330bc6088c190ea2307a617cc2f181a1d5c6074c2f8ea61d7460b4c2b985630b62ef85d517c930ae5f685d3180d) (ReplayFast.packedGroup 6 0x3fc498cdc916d503fe312865f01fe2d1c06f8b530afa24c459f85d7019a31ca498cb4701be2d4c2be80a3013e027403f8b0300ba2b14080832d002a005c05b80bb02660df45a78e8d13aa24c451985c1094613ac3c284a109c93a36040805b06ca0ff41ff8e87169503fe04f809d00fe2c0c7468e8f16d603fc1bb81329d1f037c5a9857d014602742ea85bb145624d450f85a1091a222c3a784ec9d1b01fc58180b702013a2e7398a3301d20ffc19a893113aa0d92744c5d70afa39ca743c29907613a160668e711d07287c0748935145616ea73cce7906913a06183883a9cff1fb472f4e7d8fda219273dc57d0b4139e66b689c09a3f1ba43db87f11a3e1c3273bccab0e1939d63f688d89ce703a42dd4e718afa168a720c74f0eba1d4c7204e6f9bf6328a736c935155a36a2735c5010c4539a655c89f5888a24ce49989f49ccf14043104e65904a21a2731c8010e6539863f88e5f8cd6231a72ec57d0c72168c72dcd9b1159396661f8e3e9caf093c41d4c3f987e295a72ac74f1109394e40087349ca31d844424e4f849e110a726c5871235392e0748e4987fe0d92723c639114939162c0858318b9340e2058d029c871ba43e084950e1527364e68aaf12d139065b18cc116cd38fe3df88a69c7b0cd44394e3b86c638e66b989d09c6f1ba43db875d0e15247654e891c9c6b12e42734c6998d201f2719c87106cd330605180a100ba016c4078cc10fd62192718c2ad054e1122717c0e906cd38b620480f11c570cb41b24e298f661eac28784f89c4f06ec20484469c4b1ed4711c78f10d5388606483489a77033469d4e1f876a111270ec7531115386e3f68e1984661cd270bc32f076a0d1a70ac935155a384e4008da69983028c05088e71981382e1d48b4a927f24fc02b4e03814602843a7875d1c0524b6705892c9c23197c3704e0b8ba2382a706c7f116cd382e43a8d3f91122daa496c92d10ee3832496ce0b16b62dbc31c8b5f0f7e34fc5b58879168e2294552892d144617442f685f916a62cfc707c57d1c0303342d14d3f96de2d7c3df805d00b61fac7058b5b0c72028c050809f013a220c44088a5153e24d45568e090e9e38043b087530eba2d0c5b18b6710ca1fb44078b73122223241b683fd05020d4c69f4e0d98be2daa705cc5f0be62daa679ccf30e15317e2e888889237246c62f4e098ba22212703caa11c0b1efc4524e0390d62d9a700c74f01422d7c6f1875d16cd37fe1e588a89bfb03341a44dfb850e0a3c3068609027a050c27b84f318b9282e54d8a0a9bf3121c29084a09bef22a454f8935155a31426cfc5771b3d33e61f98cf89beb204c12287469be7075c32986de9be3236446e8429193136ee2608dba9bdf14c403586530fd537b600c84bf0e8a1d2c40982469bd717b42f98be49bd314b42504de7902621a26f2cbe70ea22fa26f1c05b00ba028c3f5886a9bc319945fd4ddf834206b42374c6b8c9e31aa537c5570a9621a2301c8ad153e24d45378a8b0f52180c4394ddd884e238640b88e09bb720542b788689bb30de40ec81309baf17d43714dd5896e1d126e9c7750e8d3746191846a9b9f090c13f82e70e8d37362ef88889b9721ac17388609b9317544444dc79256292c35e4dc58bbe22126e1c74f110d370610a8dbf847e09f26dec4b71b7720443a24db9808e04c26dbc2290e9936d6251874c9b6708a41b14db1882a36326d7c7bf15cd36ae023812e9b4f102c4644d3394a61fdc49a8aad119d3436377873c94b32294497cce1153d20ae579882b10f22b3c4978a5915b51dfe43a8af710ee2b9c3a7802500461dfa52cc32d004600841a589c1126a2a2c43b8ae70afa1ba4439492f90f22b3c0858ac7004a008c01085f11a1a228443b88750e9e0cb45738af70696271c4978a590eff1dfc38987c915dd34360858ac70be221e456780df004600841be8ad7065a0d2c4e08935155a1724699865f15c634346d48afa9a6721d46d38af690572bcc43c8acf1b5634cc571890911f624144778ad715ee2bbc57d840b105534ce2e98879159e008c010832d069634cc4e44dad8cd636a26d3c3cb0c72369a6d5caf315b6042c56385f110f22b3c06f887710ea17242e58ae715ee197c6d58ae312121a1456b8adf079618c46d34dab804a008c31c84b915d61b9c6d383cb15ae23c44838afb15de1fdc3e488c719561c426d3c0230042369a6d4c40b119535f666885b6945f2a645174d71843a09f2636cc6d0b6d35b65578a2a9ad732c4529477f8e9e1dcc3bf8aeb19b62b9a4f5c95114fa27aa6b3c3bb13871ee4453453d8a7614f2085c10b138622245794d5f86da350a6acc4b909d5341e1b68d069aab12e42e74d2f804a00846974d3f86da0c8c2344d3186be111a4aaca47125301f44948954938703a44e14d2387820e6268fccab118d34762c286610c19346649a8aad19f71fc44634cd994422a8c52549c395b617b44e14cc3938a0e6449689dc9387347c56d810b01be008c0108cfb15ae21e4567832d19862bec66c835f0696270c49589a51a7d330e43c8acf065a008c010834b139224c45138cc315be1a642e44cd990f22b3c19680250042007c66c89c11386272449a892b12622ab44b58a27022a35642d48d1915c533ee68f8adb0216037c0128021003e34741fe8d2315f6343457181c3022a25ac4958a210b52)) (q (ReplayFast.packedGroup 6 0x1d127c2c0470bf204c27c1c62b11493e066688e729eff2a644e283469efb1ee467d8f7b925e229a7bcc2390de61cd24f5c7f90ff601f44f5841e98ab15a462a807c9eef15e44354f75876611aa7b9c69911c53db62518f6c9ee3067c0ba81dc9edf12347b6c56109c93dae3e488a69dab1f247b14a5f9daa297a7b4c79111413d9e4858f658af221a27b1c83b1ec3229c7afcd2715013d7655988c68fcb01f44a589368fb71f743ed47e38fc601a43f24a039536280a7adc75f1d013d6619a84150731358603380650fcd10ce25b874a886310cc04584309457070c73984451ac228aa7abcaa5149a18fc45481690d793d5620e8d738cfe232a531cd7314c53d4e5cc8c0518162f0c183840508853d4617682989e9f1944329806a9e9b19a436085390b6d0fde033806907ed3d2e2e98e7a9e930cd47a3c3ff06c52a365468872990b1bbc6424f3184663cc43994d7f807a35fa7a2c8170856236a7a1c319102e21a27a0c20d1e821b1271ecb330121371e71e8dc71ce5252e54d894a9e8333941a34f3f890e140279ec7331ad61c2a79dc8731b8e16da79cc8e311b2109448b4f37865e0d1a79ac5a119e21c3a799cf0f0b6d3cc664183629e5f04147384f2d91ca2362795c32d18ed3ca6183884098831c2c52bcc4114ad3c9e3a8870a9d7f2294681cd9b0b41288e54c8a2293a324b402c805d10ea274468189050cb9274607f80a3013e016402e89d09a0721d45b78b670f72017402c86250cba22944778909153e2dcc5a78aaf0fe2340a73ecc3f0e19383654c8a56969728cc5288ab7118d25b654c896c8caf195c5b588751695380e244862296972d2c32b8b6b16a6016402e85e90cb935762228d6306c92d2e07f865716d62dbc051809f00b20174312865d0dc62414477890916ce2dcc5a7840b1c1a2c0e49a88c891730cb445c8dfe955b1b9c3aa8ebe92631f246cc8edb1149195e5a9865701fe028c04f805900ba24c444485d113a31b8c32e493181fe016402e89310cba1b4c625493192622dcc7018b6700b201744e8840b155a2d3a4ebc6ef100238624e8c9d101be03fc02c805d0b921b4c32e49d196c624c45b98b6f1c062d9c44180ff010201fc3128d5d169e10d448886d30b9227447938b4b0146028445288a91bfe1ed41d98b4716063ca41b489d713ee2ae444388c90e9e39f2794cb6301420274114823316860dcc3c7827e9abb380c5b3805900ba2ab6485865c93a32a9454f8a99155e27445568d5d06d13c9e69c833511732a9475283648caf22e432b4f259b9a2d6a6dbc7ed1b6d3c7e4fb89d69263380c5b386571e3e192447389311e4737145ad4f1f9e3e380c5b380ff0146027c4798f218bce1b8a78fc05900ba197278dc5d11895380e32b8f1b117319245ad88b310f622e45af8e031b893c7610e82769e373ae402c805d0bce197278cc017097e03f42e74f0386f211a275cceb9110d2c0e03f8b0301fa02ec1d54efb802e02ec735465781fe028c04f805900ba24b47818b5f0cae196c37188ff1df62d9c78bcc3b16d53c564738f13901e2362788c5b70e663c3e5328a309e1b20045b14f0b8dce1fdc667c873118e333c5474f099d42231a703caa31c0d3c1e5578aad1e0b1fc44644f0380b20174780c87b0cb53ae6051809d0e9e1d5c75c84ea9dff128c2db4efd956a20fc542ca8715093bee47d86e29df323fc3714ceb96860dcc5a34a27944e33ac1a44ef7891a168277ac40511913bce3db8eec9de303a4739840b1d2a0d92777c78110d53bb6374870c9dd70d946438362929f253c03e4931814602843a78930949f29445274ee9993a1eaa773c4b309153b9606f83649dc7005c0aa8e6a9dc31ee441d4aa1878222a2495c92b154237fa76fcd6d14913b763c588689db732c454f4ed99152083455589cb068d3b5e5568ed5955e29fa68cc8a51a322a7a769c92f11513b464528ecf925e231a766c763110d3b2e67d8935955a24d454f8ec98f722292763c6bd11523b166938a4a9d871fbc37787329d830cb41a34ebd8fda236a21ec43d0d793a662f288888d8b083465740ff80ba016407f86c50d1e1a6432b46c59d321b1475e8b5a9d7f08343874ebd9b9a3aba75dc7b50e153ae625c8b629d6f37345b54eb58146027425c87790bda13aa759c5df186931ce2f08c729d6303341a546c59d321b14757c87516d53ab61968d15846621cc39a8d1515193aae2058da91d530d8c753cab31d4b2a644e84ea1956639b654c8a628d8b2dcc07f86c51cda2d3c74e8b3f1d42221a751c34b0b3a1c3a750c0a3013a1d3c27584b90b8a2d8c6ec875b16853a7e2f188849cdb03fc3428b570afe1b1432f86251cda3a6c50f80a3013e0274443874f09d613b42e2848d025602fc2d34e9d8bc6222274dc8890bc62cfa74cc0ff00ba016432e86850cb503fe49680fe9d2f0ed41cc4e95946629444ea4e939c7a0d8c5468aa3139d2a2e49a8a8b10e5371e5168aa3151928866e38a20926321a4435880f0fb22d8c3a98b5e81ff2d4c49880ff16a6197c312809f013a016456288791d262cfc09580db002e3a54051809d00ba2b1443b84a109d93a56051809d01062c0c02e8ac50f0a12843bc84c309c931b66368e709d2721e45a3857d1d0b175c7424e9181d2070c2dd8e8f945624d452486bc9d1b174c2be8e8498e7070c35e40ff96a6) (ReplayFast.packedGroup 6 0x12542d050178dde27e280ac921141d404e5d68661175540463b08dc4a01f260c0e2500d93821ba4545500b92ee310a804c5850b752b861da8ae0a00f401c8048bf30cea2f92804c6650cd62f8a803cc0b17e219845ff5005866a0d8a801cc070c562fea800c54f0ab213aa7ffc3ff0776110a7fecb930ebe2f6a7fdc5650ac631a226cc4d909ba21927fcc1ab02b13fde0d281dc9feb0bb417881fc9fe709143a64ff18eea1d127f7c03f0076172a7f6cb3716f13fae2ac84c29ca71bbc7294f41966e3d027f1cfe31fd31efc60a4fe78fde1ea27f2c1ab02ad3f8e6cc8c149fb71ba43df870a9f2330545f083bb1c7d3d066d48bbc9cbb28fc6ccc6e90e152cee3dc87bf181d2cde20a88ca9667022c3544b2f811202143544b2b835e0402593c75f0ec63042591c1f513a52c7e60085e517052c6e54685d915252c5e51b862b15192c4e55088a50f922ec2587c3c10f922be4585cd9d114d2c1e0338156960300fc01e874c8b6716cc1b3421f83f2087a57cc20d196d2b86197820d068d2afe1ff8442843f0adc10f4abb866a0ffc1198363155f358c2214aa3841632ba54ec32d1fb52a6e3aa8f409533174c72e4a978ea2366200dcaf100352a4e56e8a9295232b645484a8f95f22a3a546cae515192a1e57a8a8694fb2bf453e4a6d95a229b2528cac914a129165768a44947f2ba451f4a3d959a28f251ccad5147128de5708a3681232b140484a33958628ca01cc027007100be55e802e93db00744f64a9580563e42024c0270091010e04a8042808b025402240438062010a022c0310089024655f80908027004c048401180220242007c00f0121006e597801a95272c6c00d4a91962e006a547cb3700352a36591801a950f2ccc00d4a7d9676006a536cb0f00352946583801a948b2cac00d4a3f964e006a51ecb0b003528e6589801a946f2c7c00d4a339602006a043c08700350216042801a807f00fc00d403d807a006a01cc039003500be017801a93db2aec00d40898112006a01dc03b0035015e4f68056800f27b4003499993da266249ec9ed127925f64f6897c80fb291403e4925948a2492508ca451421262e522898a928b29f44a2492794fa249a491ca7d1245248654b8920942b2a5c5364995952e26524b3ca9712cd24ee54b893a941b2a7451f49fb953a28324d8ca9d1361264e54e899292c32a744b049e9953627a24d7ca9b135d266e54d899a92ff2a644bf495b9532256a4a9ca9912a527e65518a8c816b2a8c05a49f7954628e24edcaa313b5278e5578a36856727dc159495993ee25624a8c9f712a126de4fb89e292e727dc4b9495794a2255a4a4ca511291263e5288a3c931b29445194483950e120a0faca8703e921ce54a887293032a4c439497f951e21ca4aeca9110e5147650a851c890727ec241495b93f2120a159c9b7056507d64c681f492b3263c0fa417392fe05ca4abc98102e502d64ab80b492a7256405a495192ba02d24a4c95b016901f64a9807c928b254403e40579292015a4a1c94300ad249e4a28056800f249c0034925924a001a491c923000d2486490800692631d4449849eb8fee27aa79ec6e71e7937b60098dec990f00cc6434c81806a32027f0cc37180d3c660098f189be300fc6f84919804624626f1c0a11bc535963778d649f2b0dfc7ca4f8586fe3e12362c7550d89377647a8ddc9be7240c6f94fdf8bb22222652c03f194903ce01980f2861b0264186430b81320c2a187c099061d071604b81c48393025c0e441c7812e071a184c0990611084601182108427008c109423d806a08f2255c037095512b601b84ac892f009424b4ca7804a329a2b3c09b0acd010e00f80428ad3026c2b44045803e0112068c02101a13e4615b8f909bd300b46f444c3807e130a2bdc0a30af5036601480d881b700a406d432781420c9a192c0a106490cae050832a83b7027c0ed41e1813e0782024c039009132a614f8ca883bb027c0ee4c99807e326207ec03b01f9092601e8248848f00f412341018076040206ec02901b90ca60508328844f00ac11341df813e077a125c03d0495128601684a0844b00ac112422180560882111c02b0445087e015821e9ee3027c7b84f9380523e4a79fc5211e7d37e60168df89fbb177444449198dce1bc437980070426246454d89909fb721bc19b82110e193f660e184449faf061c32e8fd580d20fea76bced711913f4e2f988a09fa3074c2394fcf8aba153c4344fcd90c615444354fcb8e9608a471d4fc9808e13aa53aca8714e93f1e25c85e709c53f162f385c69f8709042194fc185da0ea27dfc41b11913ed60238132938b2a644e24a71954629c24a6c17508d925067db880700fa253454e89411f6a1f1c3e280569f7b06ac1d54fbb8aee1b824a5c94b00f93ee615d82989f6f18fc1e988a89f6b229c45283d307a218f402b4fb385be0b741b14fb1883a3ebe33888ca819303241e983489f5b05bc1a4494780ae29144a34fab8cea3ea62c285b69f4f21b43854fa5830a1b727d1c8630a5621a27d0c1a508e13e7e6938a2c86bf0d7c0884f619ec220e27cec1d708dd247648e800698cb0c2402b8c65137527fe54b89fe9f37090c3a54f9987660ea27cbc8711ce53e563c885f911413e4e05c817701b53e460fc82249f1f011c0944f8d856e0a627c5c1fb07513e263f68f878946))) (q (q (ReplayFast.packedGroup 6 0x33844ec85e116da2cd420a8399072e363446588c9032e0b645f7865f0cde310c4bb90f90222037c87dc5ed0b9143e60cb81bf0d66051c2c18ceea1d343a4066832f0696272467a89c119c231641de83bf0bc22bdc5b68b35082a232c46486710cde0d941b18fb301c208ac854c94b1886253c490893f214a123a850cba3065e373461290a917be101487b8ae1214143de4e08d7719c236345f790f58be2344a854cba31b9a309485490e9841a4282854d0e921523cda874cdcd184a0cbc4e08d7719c243a46d88beea1d317c420a8d12a1532e8c6e68c2506fa2bdc5b68b35065e21dc60990a9082a43a45f785f11142344c4fc86e70ef2306a689c9cf15620d9446580df1a2543a62e98d8d203a2ac2854c5fb17463734612887718260efc1be8af716da2cd4197886d0afa16042c18bef0be222843a784152152294c4e09096a15331644ec8ce106c6232c4648fb1045619bc87441f585f207d485450c9876a4322878c57d17e14036806834aa1df289c73850eb9516294c3864d518bde3542872c801183142463f88c1e83eb21d486d8dcd03e9363e04a809904c507d620a90ed21de0cbc2fd81f50ba230ac2e985e11b1e232c464865f0ce219bc2e384a30972306487187550dce0efc1de8cb516d22cc457985c721ea12e44e78c1914aa1d548484d8f8ba22acc55889c51d4a0d2c2c889f90dce306425c8ee50b9507d687790eb119623246c6865f0cde19c45b58af5065e363c87889c113b207d414e83bd18d60e6416ec1350c3907d687889c7139233d44e089d918b243b45b48b3115e60cbc2fd90f50b4621b42c0858303ea0efc1cb82d9129e0a3c49041f5a1ca0b6416e81f521d143d65b48b31018e033481750f197da1fb45b48b31065e0d2c06380cd21e2273c81750f385a60b7412e50f1a1da2da45988af314aa407443685970e1e1d3c3aa8d851831363e5b48b3115e60cbc312863b0c6e187409a8d8f138227641cc839f077a0b646344d8f96d22cc4579907f1b1d43ae8768b6916622dac57a8af3065e2acc5588e0d138a40741a5886d0afa165c0668bed0e1e2e243a7875f0eaa307c8758c18a1df08346e690ec9b1f42946c750e9924624844bd894f028e43a2876c87b182143ae2f784b91fe21d2c2e38dbb10261a6c00890b8a1d30b641cf50e78b52426424a893ea1cb252c621893f214a12542d4448f8b02123c2d050e3865e2cc45b490e3138231644ec8365205e02b41cc50e3865e42fc1a480c716622da481790e3139d40be1b28fb3205e03ca871c9db073235341cb50e18bde172286fc53d0d71437655989c5217e0cbc66a8ab912662ac44ed8405076a430c2218399072e3cdc1a4825703ce031c6e28147166243444bc50db9b9a2e8286cc5d31ce1435e3fb8bd8a1ab159435f50d383260d92868d0cb1241433e2f684eca19b20ec41c82fd1ff5423e221908f1e6d432e2c086f512fd43260668fd91af20d22863c55309121402862c57d0b75430e1da81bb088943062be897ea17f0cbc1df90bd819e0d22805cab912662ac44ed8ab3138a0cbc20283b507320e5c1a484430152051c166900aa177069423750b98026003c01e50b78f96159441c5091841a1b9c362880d212142d610687129a9b0b646a64d1f8ebe347a815c5551e7d0be617c8baf177221d46e68bb685f30be4604902b2167301c5cc90af10f63002858c6f10de63112857c761110d40ae17c902aa15b1fc462850ab936e2ae217cc2f9185242a643a90a79b9a309a80ec20d20390be66e682f8a14b18ec31b8c66a0ff0cbc83f50a390da165c38742f985f22ff46128665166e15fc1978ab312fe1ba4850c87718250be617c8b370cca427e43a8bfaa13b08041048e44a137346c5704cef819a33bc70042f9865e2acc43d887518222fec2bf90388567050c0a08481156227dc55c8dfb0dee13cc27a879b123a246c49f8c43077a082417c82b2a13316042c1891aa12f1c3c2cb834a9c0317847005095819a2dd2849c58d124142463878c430a32319a847c24f2009423606f9064a1172d845948c68a1131d6c44350878b1627e2842c231045a3112841c5610d7142065d09069183d41fe1de907d84120d1a83dc58d0b1605046225079941624fa83bc8c719f641d64008c16a093174c2be8ab3156e288c517904912fd41ce67d8c04a0e3277451d8dfb072d41be20a9004a0db2cdc20a82331d4e4012835c233200941a61838442a0cf105463a5065882a0d92831c2331ac93e067c08b36999f1bbc4008ccea0c32ac4463505f8f7a319a82ec419082e31a282dc92312c5416682a8b36a0af39cc5c6505595660cd44bf505382863172828c09b012e1b02827c889179541366008be70cc22fd25abcb570026003c0088a36a09722246085049949e16dc81886b8a08f22245fd4abb860e2aea822c6ef1819410e24b8007140140c623f85390b46168406385112061410643a8bfca07f0cd44fc503d90ea2e8a81dc32f13f140e6374897ea06f278c64d8dfb0f5540d64908978a0671b9c3769022a063125c4fe8a0312361bcc256502f92ce253a816c87517dd40ae43a8c08a05327e455850218dda1bac37380371ce2031c8105027838a40964938988a04700dc29f9021895a407e0038a08a03b0cbc6748d7713f20d2c79b86eb0dda033c06383bd123624fc80dc6372033) (ReplayFast.packedGroup 6 0x261450284ad156e293c5598a2f00f24492812c6bd0d7206340e28565204941b68368c18a2eb10147ecc3b51fb145ce37a89f8a2e304f4306516f9002306a8b6c1ab0c4145ae0e29169928a26228b3c6c10a261af28b2c23318313eb61978faca2c31fc45fc46af8d5e42ce8598c08a2bf1dbc6c24d4d865e0d241cc8397018e065c6a646af8d5e2cdc871c6651e3737345fd46af820a3c6c3578b369f5b0efc7d646af8d5e45845d046af8d5e438a661c51b18cd1abe35791650cde19c432f8625065e3a646128af31662187409a915f119243245ee8901183e1ffc62190a5077a330c83f50e38d5e17ec871916591122da2871c66b0cde19c48b08c2515e62cc420a8c5121c60ed41de8bdd214a240462187ff183d458635788889e37041459b8f1b1d32309420a916118a13c6e78d8dcd16d13c6e335866f0ce2197c2fd832f1b9a30945798b3117da105462890e3076a0efc1de8bdd1202307c3fb87ff1832252c7fd8983038a3c6c3618a4d14463a94888902ea2c700cc01a836a9c430cbc1df8e20a2c343245ee89012121432619790c8a2bf2314628515d97162dec4808b86a2b70f0c45382a5072d45664058f78a203106420b8c4283eb105419a8c76820b44040fa81051775455e3ea8aa2a0cb0cd483251539196105c20c88a9114a1ae486f83c30a2a31a21cdc39707360cf40a34105975e45445db8415020a2a7c6938ce11b1a2eac19a85ed1a25448e1dd8fd8820b2ebc5c79151176e105431c8b45161a2b3c45488a507860f148a985e12246232c5598ab714463a9452786bd0d72145449f833506ca4014082822b2132168a8aacb47001e004c0088a6ca2472ebc5c79151176e454c2f0863911520f141e188a5082a2d145868acf0ce219bc19a912311922acc5118ea506ca4014070822b045e43e2891cbaf0cde19c45a28b0d159e448a8a9c6391a722ea45bb837d22aa17448a9515596ee18e445483c5078634e44528415168a2b3c8aa8bab0cd615f46c68ab3156e288c5178a4f1e9616ec35e8519124e26240c681c4a2ab34e45d4837d0be2454e43b88a116261e2c5da51519b9a2eba891c8092245453e3df8bb0a247310c3e28c66a20307d48809122a24317645f85101a20207d48908b99172e10548a65121a20207d48a7841522a22fcc3188aa122422a928a8cbf3180e18c45508a9f19c23f8444388c90e9e1d6c3f68d851805453e880914f03e9403e4a58167201d453e19783c1082a453456f8b1d16aa18e45508a9f13b233841cb88c91196353c16c86712231453631586651542452e49788ca9bc318e45508a9f19c237346f088caa2931e844bf40ad832602b40a35147833a19a462151458dce1d5438751438f3a27e28a0c9c513b944fe0088a3ca27b0044543513b8ad21b0289ccaa9149e1af289bcc3f114d44d6190886aa267201c4a5410b8042007c0858112a26327244b88112a25f3cdc83f912d84023172895c589015a16ea894c32f20fe0d2449380a912f6051a880c1f52202448e60591231749449e0c786bca24b07147a651238c722a8455289c51b9a2be4613911390ee3052880c1f5082a44045cc91092226448c46591211565448e19783c1032e0e644ee9121938a2be488ec8771801444e5cc85fb223a2d64571832f0782202488988c8a23b2e645ac8ae3164217ec88e511f865e2a9454f897f13b21e8c1cb511d865e0f0488c8d4f22272acc55889c51a4e276c85f907f15420e643209113223725d449f5119865e0f044a2894b12f6446455088a70c82190c49f907f054a335e66b89c0a2330cbc5528a9f138a27648898398a22f0e5c3cc88c8a213301c5cc8b5b15ca221c4448fe10e9e1d6c3b185e3180630145c08d511b76361407c80f71bda204c008803aa2030cbc1e0863915422a7c4ec8ce107320e5c46488cb05b2436c8808aa50782271419783490b221e8c4bf51018c722a8454f8ce1119619bc33888c907820cbc4ec839705b20e645548a4f154a27145118d270bf634bc888910116822c244a28c4312f6051c067834d0b46079c87e5107819e0d32880ca232222232c33888c905b236344e2832f1e6e42fc83f83490402033488390f52211436e337867121b618e45508aa5138a17ec1e091010bbe2cc45b49115988625dc889c32f217e0d240638146a223160c06385a2a20318e45508aa5144634bc5548a4f153e33844e2832f0782373479b90bf20fe0d245988b690402031c880510f94ca2572886c7791141351633e8d44a217151c2db4d7d8cfa35f46a9510996322d448805107967a2c14880d0f921bf19bc86f50f9929643e462141f583ea40465dc901110ea2eda808cbb9175e4044880510584662eca881c7751b0940468088b8ea20321ec5d850f9927e123c48e50e98dda1bac48e50a18cd643120fac1f521423022523c3b5080a0cbc4e089c91aee27646708cf513e20e641cb88c911961114221819705b215240af83011296310c4948983127e25dc52381c7028e1a0406685d70b1239c428b85a4a1432e6443a887b180242bc60342f98fe230120fac2f903ea2e8c61490a117163a6461280cd15ee2db459a832f21d20d244e089c913b2338467a90f90402082459b86710cde43fc6218417072e0b6446450ffa14a380487ec5810b06247287cc0cd065e17ec74c8c2521d20d244e489711382)) (q (ReplayFast.packedGroup 6 0x71c4c5899698af3e445d1810512062e7c5d08b0916820cbc3568389239e197c8ea8b950bce37cc5cb86790cf621ec5cd875d0afe1fc437487b713f22a2c5408ab114a620e48bb8e4318ad47565d1887b1736474e3ae91d18baa22128e7cb9f065e21ec5cd875d19f61ba45598ab113f2383471b858f1109473671b91cb995633ea8e4c5610dc5471e106832f20fe42fc1a58c67018e42d487491c398f625728d5c20d04bd468604d8099107d45de20b90118ffe2322806cd8f041a2d7207fd1c3013e028c07f86e49f2340348088f90a01b46841978105071245dc32f91ab1d9a30948068bed0bce21ec6088b27041a37cc5fd857f0dd21edc8754df39be619248e291c70c39403632f867517f61924876820d0afa47242fa900ca393083436f81d9201b2e24066900ca38f07440ab80bb1aad25262bf832f018e050c4a451c3813e028c3714ef3841a3bca8ddc037006616f28bbd1a123563e44197810522ee3b345c481d90bea33ec5598ab11c1a27148e18bed238a2fec2bf897f2376333c60c915f09721dbc3a582f110461a342b686e2a38b192434286dea3873b34197857d14aa35dc4fc91bb0df243b28e0c567237f015c50e51bd8c2618240a1813d0c5e31728ddcb6916622bcc6088b27041a1bac37690b518c1441e19783bf220d3186197907f217e0d2c630893ea16b12543e590b4a2ef3b3419787f122ee231a8dcc6e9236f1edc38551ab983e46ac61051b38c5e16828d0c1052342243c808d1b3082a1fc44648ab912663b3480851b595c22fd28d9cc1f235742bc43d8c0ea343240c7c8517f819a1692840c5e7189540465ee83b521013e466128ecd184104160828f9117762ebc80891a122fe46cc32f866b1756241c5d48405235617b446485c70972465a8d9c907175210145d788cb2357241c5d48ab11a4e18e469c517fa3423e445dd8baf171e2ed48d5865f0cd645fc5d5519d8ffe0bf48ce51b18c7e46be1e288a8a2ff17b42e384a309722ecc3ac87f7082a45fa8d5d0111f222ed48d08bbb23562eba1e1c3c3235b1f4445351ab882a232c5588d2723553cbe5178a231e5e431272bcd910f92395c65751ab8c7221dc58951a9891a3d2a8d3c6b9234b3b1445251a19f2246828d1c887176d46868a88bb6a33f0f0c45350119f2240428cecefd119145fe4648ab31cda45fa8cdc7cb10814666379822d0e690c0e18187bd8f7a20ea8cbc801176546063328bac9f23041403c8f912301465676286be9f232e948c78c27232a30545878af91846272c4838aab1f2146568c78877184d464e89c8aa0a323293c35f518f9b9a302a8c0c079185221d48c04abf860e2afa8c6c93b1285460603c90a7a14e302a894c57f0b41446637a89209e0f029c0794d1f8dce3072523c413188501e6197810500f2347c5908ae316b22e647838c09078246044838bd5080a44a44658d4f1192202488c8a47154a2a7c55589c513b224cc85f8399088a065c8b4d169038d291e5718b5916422a843188a4715c24472894c3c1065e2acc5588ab9138a349c4ed8933217e2a841cc84450c6219040c59128a303347c08280791e0e30246029163882a458a88cc3c1065e37f44e089cb13b22aac1cc8aa1032e18c488c5115938a0d2287ac0bf025d3df63e788389ea70f047be4f07871223f447c8bd5180a10141da8f071ea5347e1978d1f078243d45a08b090c722a845528a9f138a27646708415229a0e641cb88cb1a9e23240cb82d922293bfe2be8efea2c73c141e08ab1223f349c4e150f59a3e01e420a914d07820cbc8c6918f0ce219bc335863915422a9454f8d271d4a33844649163223e2cf487a8b50a23f0cbc54f89d9072e0b641cc8aa5138a46044a28c4312f6447c2c190fd028e0804883518f91962ac46939184a31b0f041978639231737f46cecd9d154146264e28dfca30f36741a451858c722a828c1c5870b6d46060108023069945e65508ec50d7143de1e089c2a11f026c7fd500b825e04c40be81de9a3f01e481e8079065e041443a8b3516da347c5ef8405076a43245c5908f0cca19c4337866b17de43dc2f890bf2016314468989db1a99423e20283b511962acc55c89c51d4a24cc8474d1f920e30848bc8ab31cda347c32f866b17de241c61085ed0b8e128c25c8c1b0eb21fdc8bfc2330e75347e43b8c13041a347a8bec0df218945ee2be85b6a2f3241c8568c20a2db1de46c2516589720d2c60d89c714ca2a5a884c405076a0c1c2218f079e0e27ba871ca050955437623f84aca1b717b462550b3880a4322834c3b520d1423620288caa0db15342bd4de18f76319a694c0671a511abe8b6861880f301e48368c0707820cbc20a8de10c722a8454f89d919c20e641cb88c90d5e232a836cdcd22111abe16c90da80f301e485942b38afe333a03cc6af1b9a2da45988af317422ac44fb8ab3138a0cbc85f807921c62fec2bf862713f21824159860c80f31abc5598dcd17423094752832f00f219ac5f691771712423420a916506c501e65d0807920d940762be8cce80f32e845598ea5065e45dc5c48079211a30aa03ccba117121c8c2fd90dd1566271485f907f16d22cc45798ea515620cbc8468bed0afa40745598a2f156215f42db904913f2429423f8078a2ef2acc4e280cd06960834876508da11a35428b8c62d22e144963748c1080f3) (q (ReplayFast.packedGroup 6 0x4acc46e92a7084a055a959c8f111ba109456a833525631d44013802b254a2b341bd879104f94abe048800d0016002440a801b18762ba2956c00d0016002419a832d14722b44955c3d907514aa65228c3d00354a9e006800b0012188c2bf8a36a54b1fbc3778d14a5470b9c19350c38806430a950c4191f5d4a7e33586bca53b17547384169888e05a4221529b91d22362289c5110a2639ea94cd299088a05ac0b38e70a53305c40b68e70a52f2a4c34c8a36a52b0bfc7d9883aa5270c5c17a529185ee1584420528f8d122372946c0c706914a2e10783c7068d49e620d8fb3119123165618abd003a231416f8f5724f21af2944c80f22054a1e2058362a50b33846d3527f9a4e49fc452528390da2b0c55e801d0c82190c2c9870b0e1e1f541018e44a5031714371527f99d227e437e85a0a4fb0d2c38485a8a4f71d3c3a98aed220612e442284e6a4f3063c634526f804e00ac93752778af213b293ac4b915d949ce0d583aca4e300a401381cf035a04a291dd2392476077a6aec029004e04cc09781b501be3572937c323050149b640b8815012149ae84c8991042149a63a2874b1026091a933c05f0052009c099812f01f2077a932c6eb0dda246a931c7f71ec5498646d86a30d42109c0485257a4ae006a92fc75519694976342861d23e6355a585cb0b0691496692c8a0ca4b71de457652598f0e1dec57492578d62291273cc57d0bae033473c8e72a4ab175c7785253841a1d7c183920913e6110a928c6751b5141b6016802700c613a483684eca49f174c0e18a211c1d49360468820a49723c45485249884a23c446e52478f92006a922c0cf248712542498c5ca4832a2c54f523f8bf204aa91ec1a9085d48ee0d188dca47306940ef4eed841e3bb291bc06700ca1faa91ac5bd1e1e1ce2919c78b09d948c625384a9188948be1ff922306c948b62bf86271c0145fe2be85d722fd48ae55288a6a45315f42eb80cd144e1692913c57909d5489624284c2a44727e44e7522194c21cd290fc5d71c1d48761b28c6f98de273a90dcbe107fe2f3a90cc3ab05720ec24f5c32d0ea21b9c3628a9b0466294c1e58cb118b21cd41b38363033227aa90bcbe1174a48561dd8abaa4270b540f68290a4230eac1d782eb1f71483e1e5820d241148363af86e90fe21c2c8e1cf5b14aa2a02779c6e923863bca905c36523da10244a551c1914e22941e783cd0a264702904ce0d138a1c34903c86f068d48160d281daa407470c385520196b600440078a8ca3ff187431181870a4601aa72bc6ed066225fa62dc20718b5265e1e887d5114d24c6376833113f11ac63e486e70ea21fdc4cb88c71cae1ccc79e893114c239b4012851714aa349c5418caf114e468441c8171055a015c29e86b1143a159a72bc7f7132e232446387510dce1f2401b85451cae2a0c7068e6d195e1c2c66d8d9108ee480450284ab0b6247fa900c1e5123a160c8ffc35912fd47f601b91fe9caf1fdc4cb88c70a8a00dc46491fd033a1d4437387c9234220e44a58929142e282472b870b18f62a9c45285130d62159a72bc54508ee1444255866b0acd265e3fb87510dce1f245598ab1156a38347368d27150a32bc3858cdb1b22395c45288a7234220ec15681e50a2e0b3c0b88c67128e26ec4cb8309189a08428ffcc6723e147f63fb87510f920b6c1688d9114be20ea8fdcc5915160d941b186f101c2039464051f9878218c48fbc34919da168a8fac8f71ad147ce0d380fca3e315148f7c19d188547b61b282db06cd03060608333069147ae3c491e9808e13a2631c6ef18c5479e0088013007547960ec8132a3c719e46a951e18eea21828efc679118d477633a8be6a3b715e437251d98af221828ebc57f0c19458e1908866941b28347a99163173d47561a4859b1111473e2ea90c4a3931d745cd51c783d6084a7a9ca0d22c63d4a682cd05153d459651785bca1a304f44ab4f539ea610545b28aef165a0f041979165154a2a7c4e289d919c232dc1a48397073223246a78201018e065c16c90d1129d45961e08aa1114e1904321832f222e27148658349018e44ba88bc9dd1566445a898c021003e20ac66a9131158d3d4e7a99164a33b1bc44bf516587820cbc5968aef16ca10544658ab31562349c4ed8aa1114e456c1cc81650a36250c4e283c1065e32dc1a482010152434248fd0cb0dee247a884c7c91071425e2fa8b88a07b2a7c4f186089f2326dc5554a0d821a283481e4c5799ea2602506c10d020a315c5068875184244245ef4df39a0a27ba506c65f065e21d461085f310ee304c1068a0d17de171c2518df3171603348b24df3921207641be86e3099e2282506c5f30cbe19fc33e86750afa242443b8c130ebe2bdc5b68b35065e1ab47c889c71382272463d8ce1151633d44b890b522ee1b9c37686eb1886306c48e8a0d1be62e2c1be910c9be7031c2eb8e0f01c637cc0884f918ebe083457b8b6d166a0cbc1a591c7019a310c8808b8b03b247248ce4df382d619124aac75f1de51a064aa868098af043443a898b10ee304c3af832f19f62acc5588e0d138a42d462b820d18c3425c4fc4c57841a2bdc5b68b350dd61bb4630498b90ea3082086c1050d5a3e445d08b9f18ae2e4c2028f05076a0cbc5598ab1157227144ed89331c2e0d2461d8889072e0e6422281e7054205840c5810d0426) (ReplayFast.packedGroup 6 0x41b61be800d001600242fc816506be006c83686b124b50d7e483878b114104260058009001a018c57a887914da1cb457e843902122bb48738a3d0f7e0cb4066820d0696270462c8dd1138a2a944e4897119c22b0c55e801d2506265c58588a5045e0f4c31c8641124e319c4c48c4303920d7c6a750e7819a0cb45618abd004e0034005801d001200ac1bd877b04fa49bc114801b0f922c2c1e983d125060d2c10392d1114a2a9451190e70b454b4631c8ae5259f24247e95283801a002c00489c1138a31645528367114a037c07486390c622a4c5728a370bd2355a084c6b115e20424566837b118b1e3493741098d622bc437380cd065a00b4013820d04661d543628cb506961f543e984a3138e27044e489c50f16299462c8a8b149e13a439a8363250615f46f5880b1189018e0848029001a002c004802b00c62b441ec835710fe0db457490af14794b363f88ca295ab0ba43a3410d848e1d32031c02d004e003400580090056043451e90af15d22b54443874f0ec61d6c3908af115da018c4228c5f09d9018e084872d00be0034005806300121d143a3915f096e091c1718501011610841748f670d520ec432e861902b12b56006800b001228f48578ad4a57710741b2819b119549ee0548144a35b0f448d64dd1883a03941b247e9805a009c2bc85e709d90436086802d004e002c01587e906463744572878f0af209ec7b384e705e21d0c1254dd18fd222242f28ac90f1e4b3a3f4c00d0016002400d8c3b15d2228c030802d00c600ac3c487e90e4104361968109001a002c0048a8f07be04345288dd115e22404966927b0c924aea93dc0cd0bc600340058009118221ec57486e9259215f4549888b005a009c93d52cd819a178c006800b001228dc2bf887b15d21ba4964c98110e633d44e585a506961c1c44552818cca232c30683fd026a0eaa6e8c009001600346e88a8e93cf011408a43d787ae249c4f3410d801a002c0048379021a006c6e8cc3b15ab21ec574410d82120f7c013800b00560c8c937810d04ee1ddc210824a821b24046e841098e5a2b5408492c9259a2b2457e800d001600245438a8f10fa29b46e68ae503b2240c01480271b922a4c2f5813302560de4086802d004e15e494084e4a59f0de493752cd801a002c00492cb9d3a2a1a964c00900160034084914d90ea2a3a71ac6e71e7505961be914c82132b543968e3502122b440b292bd90f22bd20b2c72d02122b440b28888a3cb19044524165910e1744014802710fe2ba42f1876115922b340ec83790265042657e8415066a2b0c55e800d0016007400483c123ca2a1c4448109069227044e28ce118b2276455288c9166e353c1b28fb30732456c55088a70336252c28d8165127d04261e08415066a2b0c55e859b154237dc5528a9f1d4a33844ec8365166e353c1cc80a70212064c2d7902ea3cb0f0457e8415066a0034005800923ca17a42fb8add14a2496607480cd24394796484833f15fa1054006800b001247941bd8a3d1ea60034005800906f628f41be8a51066a1e2c43b8ae915f2270462c836506c6037c074822904662a4c57685c91b761d1c348881301214796450878b067e2bf4006800b0012496400d514d8052009c8f24e358e5a2bf456a800d001600245728e3514da0024006800b082a2b948a68a370782228c8c28415066a017c0318a9f19c2276459b83990cbe04d432e861c9c6b0034005800910f24ab2396c00d0016002495e872d151e38d41fe8425084e10a404886a10d3a1a4c51b8b1715ba1614004800b001a2a3c56a83350cbe2b0c55e801d25662bd443c887714da2ba41e086e9258f25fc83852b39b9a2b9271ac0090016003471a92b311b54b162a1929788f213e2930cf1f06cd1cb671a92bd24c22b74475865f15862af4006800b003a002443e887b10ea236c5368ae9150e0ff4212842708520cb494b85d515aa024429a869d0d2628dc57286270dd225fc4fc89811e7628ec83889cf19ea45c430483bd06c6222c73d84f70a16250c39692c3940e12b2930c8eb24c14af671a92bca3f315fc8fc52c188a61b7a893c66d224d4afe07885baa57b002c004800d11b24ace47b88f115ca4ab66e68a86a54f1d7444243d5924e279c1ea4e35801a002c00492a725662a1c214808d00c64ab454991f50d46237447a801b0af6221c01680270e9e1d5c71a8aeca55b4ab495352b18c723b22956c5ab001a002c00492b3150e10a495888dd0d2a4ab2958c5ab001a002c00492b0a5773a6457252b388520034005800911e2237432f86950d3e1a8c0d781a515ca2b749598a5110ea21e45478a6d162e3a32779c75f1de54ace014802706fa04a28fcc0cd23f14ac647b92ad96362222926c08b24994a9e953881710364ac495652a58eb24a92958c00d0012002c522801b10ee30f454352ada54e205c176842710360bc495992ad15d20034004800b148a006c61e92b115e94ace574800d0012002c00d92b3252f003400580090afe15f494b52b3801a002c00488dd11e230ec54352a7812220542ad8551254e018403192b310f61fa295cc425256f0f7c1d452b3805a00ac39092b3256b21dc57a52ad801a002c0048335255a109451c52b38e9e00b40138e0909c94abe21288dca54f02440058819049600340048a45102a006c2ab855d00be2ba49578af511e2))))) (q (q (q (ReplayFast.packedGroup 6 0x18c19f801d0012003400582fb1472497402f802b20da2b2401480271257040491f406180c2002c04581ab1d0d017e030805f03be068c0cf892b2475231600e906d15920cb4031805f0052009c1b280df118a04aa92ec02b15ba0074572800d001600247ef8a86a0fb0f1c83e51d588560ea27fcc3c7068e3d46153844295eb1fbc00d4ac3818e2542462c1b503be068c0cf8ac285f7018c56c83ff00562b7400e8ae520da2b241968029004e003400580090ba6393c968888915ea0dfc51e82fb151e18e445c88c501be4b5c70f4e4f803a2b940158add20da2b247ef85f915e900ae8368ac90bde00aa6aec06100163a1a561c06315b200340058009088a387c1d992d28057018c8368ac9003a00ac07c805f004e00a409592390b912af606f88b8946f18e46ff402ba0da28dc0318ad900562bf4205801d00be077c8368ac9065a00a4013812b01be0d947528ab31196232432f8afd0b8e200493a4a379592003400580090ba217c44448a86805741b45648063003a00ac004800d00161a6451b8ae5065a2b643138abd15ea17c443a887724ce2a3c574837f07963b6451e4abd803a4aca495c3ab11ca0fea3f4c32d245d00ae01582fb803a2b94006800b001221d4956402b80c6007402f81df20da2b2419f8061001a002c0048a8f07f624ac2f78063003a2b948368ac90052009c006800b0012499c09580df255a018c56c83cb003a2b948368ac9001a002c004837f147a18e46ff832d154a2aac4e28ea512660d1c7278360803b018402f833f00c600ac1fd801d15fa0024006800b05f62a4c34787e91257018c56c8061001a002c00483fd07fe28e47a883a88fd30cb40318ad90012002c006802b151e0f2c8368ac905f62a4c2f58d5d003a2bf434787e901be046c1b288b9139e18946bb86df11de475454347e9879617ac0148027001a002c004812b1aae06d451b84450c62024649589f0803b018c56c8009001600340158a8f079641b456482fb152617ac1968ac3157a00a4013840b003a0d9406f812b036a11144f989ef138a33841a488c91a9e4aec053902e803b0f2c5618abd003a273c7528d271aee27cc5598c4d1bfe0d1c8968445119623246a782af0a3605ac169819118d100ae0488afd0012003400582fb15261fa432f806315b2102c8368ac90bd60cb401480271b522acc55c8ea512660d941b180df025606d4223802b110e21d457a47e9a0da2b24004800d00160bec54985eb0b8e12e45228875150e221c61e874f0fd22bc24cfc99f04792b161798434812341b45648009001a002c17d8a930bd61a3c47488d911ba0bcc43a8a8701222b1408d80f924ba1b8a562c5eb158a00a4013812b0b9a073c64c409185e641b45648009001a002c938809124da206495442fba4ee21d493b82fb15fa23bc19f806300c2017c006800b00122a3c1fd92d500c62b6402f800d001600241fe83ff147223741d586891ff14b560318ad9079649dc17d8afd11de0034005800920da2b242d585f725a20dfc51e832d0052009c4628445036a04ac06f8b2b1172453631286de918b0f2c4f989c5068e083446242fb85f60034005800920da2b2493b85ab0bee4b441bf8a3d0afa0cb40318ad9067e018402f840b229a2a3c1fd92db11924b7496a8362a5bb273c69389f90f2a313296ac00d001600248368ac90b564b441bf8a3d04562b0c55e806315b2102c96d8d4f1eaa310c1e5832d0052009c00e836525aa03bc095891d036a111486589f2a5b70f2c205832d15662ae44e28ea512660d1c1b192d9849e44b28a5c6310cea452c6ff514d90ea49da17dc00d001600248368ac924ee16ac2fb92d106fe28f4196806315b2101c17d822f06c63a944f9912d22993aae33a8eaaa25b0f2c22150bd841244b212ac3c9217900ae17b8229004e00ac3a7825504f62b3296bc1b50255387e1ff8e1ea5ab16ac196806315b20034005800901be04040d38365035a0ffc969c3ab14713d467a888e2a4ef003400580091b922a1a016c02d004e1e3c93b52d18052009c004812f0266068408052cb954a22a2836c00d0016002483692caa56b124c49052839196353c34051f1923a47c2937c3fb075549762a88090a4b70cb4741506d865a018c56c800d001600248368ae510ea2a3c741c3cb019a18e47414e0f836a1b7a513c0cd0bae289c707506da0da2b74074832d00c62b64006800b001221d454783cb019a175c2f98e790692197c4e089c918b233d44b883651c1e04442058625036a2bf447786dea0db040c006800b001217a4836862510ea2a3c318925d146d495e2058d12a0db018c56c80090016003443a8a8f07960cb40668e8386922714396caa51bfd04263e488ae80c70034005800900c62bd4084914c82cb15fc2eb8e0f0cea3a0a084c06315ea1cb457e81090ba241b456e85d30bae0592836c00d0012002c2e8802d004e21dc574906d14a21784572925b09d21fa425c9256a4b7003400580090f1648863bc925682cb2b940b28ac8a1cf044c4e6836695db08cc91048c590ee2ba2084c10915d2018c95a410980160024006806315ea21e4536872d15fa0cb40848a5d18f6272c55388c5147a08341a580cd24dd2316006800b00120dec462801b0f921ac44528aed0c72439c572925b159104260318af50e5a2bf4084926fa0da2b2292dc5f702c9) (ReplayFast.packedGroup 6 0x3fe07f8e9b0146027c040807f010615f42bf8b530cae2d5c2f586850db903fe74d85f501fd27464658829833216ea07fceb913a22d3c69f8b731d364d5c5b780a3013e0274040807f010603fc484890b16d62d9c6e486570dba4d6c32f8b570c6220a42d180bf02660de44438763168520a650f8a2319c22a9446388851052229275cc9d1169e174407f890912162dac5b38dc91d722d4a4e8ce9b0bea27426acc3cf19d7190c45449d19a7e2dcc4e88b6b0146027c6e486570dba197c6d4935716de3a6c69f8b7313a22dac04f80a31b92195c36e807f0102020c9ad8b570c6215fc9ac8ab11a4e35644438dff16c61d6c67553598cbe37245a980a3013e02740998131017e17146d48ab309ca288c24685a693a3027c74d85f726ae2dbc69f8b7313a2028c36e865f10f2020403f808322aa01641bf8b4325b636a202cc09f013a01640998131016e036a6acd3591d36028c04e85eb110e1d3c6ac535f95fe024c56091ff85fe47fa9aec7d1060a20ea69fd35d26be23bc69f535fa6ba23bc5b585d10baa028c04f8b530cae1a3c36e4e9b967e3a6c2eb935f1a7d4dae93f8496a6bf4d7c74d8b3f26ae2dbc9b58b6b11de24245b98b4f18de2d1e43c8b4698df03341e5832d18de4d829b6c9a704c54dae74d8fdd167d4d063ff8fbe81cf039c33f85baa21715248854d459ada33846a24e9ba6ae2dbc051809f010201fc0418b530cae3a6c5b585e926821b7447789050cbe1a145b98b6716ae18c475a8b630fee24d446353698776229a9b3c3cd08854d9629d854910714d5e9ae88fb16d623fc9ab536383fe32ba9b0c40b18ed4d7e2f980fea6bb24b407f535b8146027c9ad86dca6af2d9c74e9357167d4d6e3429358a6af4d5c9accdc916a54d5e2f58eb8a6ab310c0f2891ca6a708348aa535183721af29a7c155075d4d363df870ca37f46fc2b4534b943215a2620c7c918814d2631c8ebf8f723afa9a3c63111494d164958444a687055431053418bd203fa99fc9f9139e31da99ec0a1013a08a41198b4306f61e3413f533b8b0a40a457e53399f16091a99bc09f013a01fc99853358f6a2192999c4eb09da12142505331826204cc05b8100a65f13ac91284eca65b0c8c431532b8f6e1ea22d9c8710b654ca64eb8bcea64f0f841f1806aa0230b44808532586ea0ddc024532386663172990c04909cd39be374897f147629cc737531f8a62061c03550938b16424a2a1c9f70c12475c4658543032a02a40b082df128a253c621897b124243a40a2833b13f1481e70689c5240e1c3a98ec7772637090c3a35149953e278c552860d0c120e4c8a4531989661d2a98bc6a3262b10a446e531391d64c4640d930f884e236a986c8c91a9e2b641698c42a6172f7c7a38bcca61315e448586e4a60f00940118712a60b12cc01f53038dfe481a6dbc41518a236dc1b153018ba6033c97d8cd91ce1294659f80110026003c5284e35865a38d297fc32d06c54bf62b2863725c94bee0e0863b0d794be65c78bb3176a2ea455d8ba6a0d72fa48358bbea3ff0c14634518388ee460a004c00923fd479e00491e6a173002485c40878012021a597c009165d021600480848077002401d40898012022201ec00900793fbe0048fee807f002401f4b0180122c023edc0090fb53d3e0048f4e9bdf00246f74d75801235d267cc00919f131ae0048c6a99270024649406b801201aa97bcaff01262b0497ac0cd03864b5493b811521fe4bce49c8044a5e3349c72352ef8cea231a976c17902ad4bae377897e96371f24657488d96362232974c52909cd4b9e0c081dc9e3b0db478e51ef8a7647ba778c57d1de14b9633586b8a5c30f2c4574c5b892a124c62d51f185b647c296bc6e725ba4b5c87992e0a5c716f42a285baa5af32bc55192d6a5c34214621825d0556319a879c23121e61cd20c8c0e70b760644088489d8b76227408852df836a1b8296ec20b25af080c62e52d5840e0cc41a552d38be60d7a968c78d114136766ce8cb6a57b239c46d52b38faa0f3445352ad8cea33ea954c75f241d49de1e3820f069d49d60738677218949c61da926d865e2a6a933c67d1aa54976358801aa47f11b4234885b121948ee2c286750b7541b62b888609d0f070c0884e4f8c723a0c4388e009c231af47628dfe9abb103c6344afd8cea232a578c8e711b92ba62c286610b752b9631c8e7a95bb15f42de4ad9831e06444654ad18aae1402566c2e506512126471884911b92b2618383cb1ec524ae69389f080c30b6c03048c583de07941a34061859e110a00ec3390b0627e2006c6c30a7615a2005c0a718b90026006800b001201845438c5f003922760da8e1085f72414687406389261682016c5d71ce5007600e8ad1257a0074568887f1112221c57485df0eba1d845728af1005a2b32030c01d10f22b42015c6311151009e2bf86310b4500760318ad9004e2bf42058e4f00c2007455c8933118900760158add00c62b640138afd003a36b4572406180562b7400e8ae5004e2bf40318ad91d4a017e5598dac805333846d64027805600748368ac9067e018c0148027001a002c00482fb1472497402f8061085a24aa030ce8700c60cfc00e8009001a002c17d8a3924ba017c8368ac90052009c44e812b00c204a244ece8701160024006800b05f628e40d38d5c80c3227403088dc9d0f)) (q (ReplayFast.packedGroup 6 0x21dc6098429035a068c2168bdf179a0cb41da938724b22e2a9c3c57d0dce3e145d193859a6e2b823f4c87526e22fbc2be88ef10ee304c373887917721a4c0d8937f084e10ac5ef8bcd065a1fa443980e913962e2c57093839f2a2e8a9c0c87526e22fbc2be88ef183621dc60986e716da2bdc43c8bb911b623743f6865f0d261a54196937f102e30843a887b7240625744fc849318f6299451687330d8a3c345d184a9190e3e542dd85d717154dfe02c80110026003c547537d89864dee27484eb0a4e12829b8c8ef26e235a29bcd0c917154dde25a85c6a6eb17c45c2537385ca09fa9b8c0590bd21a3c2e488d90b8e4dbe0d68c98a6bf1a8446e88e31122156c2e3535b891a13a29accbe717a22fac5ca83cb0f922a6a9abc04705014d4e023827ea67b0bc479753339d062df2797c0591e5d48363628b96a06304d41d84db7866a36da7a9c86d206127ae3e489ea9ddb09347a94e798f6e4832506c8c3141901e619f8078903f0cb473c481d8f863bb232cc81d011e207a32ac65500ce19628dec57f2379409682890249ea7230c7a94a2b8bb628aa96ec02325b9316e0118c5aa46300dc9184a0d867e283284ec023213901e64618078a10b00d484251f9865e47e28b5c09722d5422e575908aa6571ba499552758bae49d285ac75f21692a8e3aa8aa2a04711ec8115033890240ca731c6ef1cc5455e3aa9156a63b204c98e51ef813647ba8f9c0bb23e54bde24684e2a5530164008800f00262912930c5590ef21d1285cc0590022003c0098a909bab37547d3500f80b220646528d7f0e953e9e02c800f002600445804d7f80b235fa797c01121713c8e614805f17dd3ade4b98a289c8318e46774de39aee3cda5b9c6690b6d2dbe19a836696cf1bbc39c4b5f8c723d2a5adc80111992d3e407915e96870f2c7604b3f802e055a07fc5ef09d9016607f8b5b00b22d7c43b8eb696372a947644abf87822c2a2d9c3bb157d0b463378d5281430f04453408388164bfa040c76f0e8d01fe2d98e7280bb0cb49308a6880b30b4443c805880b731ec5538e0480b3016c5b982d1163623945b780ff16b618e44768b671bc623c45a780a100ba2cfc040807f0106455402c92e106fe2a949548b4296370b447918b1b1e462dbc5b382d11bc6020c040807f1c824554050805d167e03fc5ad80590c720df41bf8b4f16860f2c970820d0ebe48245524f2390ea0b42720c87905a1028616887bf0141381e1dd936912562afa6f1c05d167e17e41684cc583f208825b5ccc509c90b465b582d116d6016c5b986f91c8133061e5920f24552d8e6748a55198124b600a80da85a303fc791405d9c0e2dbc3df80ff16b6017463d8aa71c8d028e222844905a20c2a04ec42511b5017607f8b5b0bc2027402e8b6310ea028a04ec09d16ce016c5b9892d11da2c6e3c586f91bc524b607f8b5b0bc201745b180a39c3a2daa04ec92d01fe2d6c7038b6f00ba2d8c3a887c90dce1c2c2f0848d1636028c04e84ed1e5e4a9c5b54f2f810201fc041879110f24d4c5a14eaf8f2213b2703ceaf01fe2d6c02e8b630bca3872660cfa70b41017602d8b730df203fc5ad805d16d63cbc5a1877d1982381c5b3405d8df2028c04e805d0ef224b49994f2f81fe2d6c2f08e509e4b0cb41b34eb58dda07943864e078bca4a9a6e9c9f9145932ce4078dd296a720046284aff9c0e2ac202dc05b16d603fc792409f93820d1a049cea11199016e02d80ff16b62bfc049809f16c621d45b787bf0c7222945528a9f1552288c6708a4f1d6a2d4c33585d31b1a397c73886bd21be449c16f8f2f201d027e04f80a190ea2dba04fd2f700b62d3c07f8b5b010201fc04186b10c722d9c483809f06e20dec1be915516862cfc196820d267a1d547588cb31e19027e050809f08e211cc1fe83b3266f3b4c46452f780b62d3c05180a10fda1fdc5b389071db94896335857d0c7216dc7cf88a4a14348cc91284ea9ff70f346334f1785520c2a786c6e70e6922c611381fc80bf174c850405b80be2d0c02d88b09daf1f3449f4eb988161b9c3aa823314c61cd2705cab3145e431202dc87500b522c68578b6a80b72dbc3df805b16de017c5a1840b0102230c03f8439086a1ba42ec8b67116223245588d2714e2229c3d583b307760a0c70548b1918603fc05180a10fda2004432886716c61dcc48845d98fe23b5c7ad405b8df2016c02e87ea80bf1be405180a100b6017402f8b670bb21fb44588b6b0f1a21a443288f90fd52d1e3158a59158122c602f8b670bb21fb444188b11e192b063328da8916310e446180ff014602843bb886910ca22c448845d981fe2d6c051809d15822dac44388890e9e1d4c2e885d916c613ac25c8b529583102c464805f16ce1e342058ab3168e3a944e280a1013a0cb497f822904f609fc0ff837f1d622cfa02fcf1700be2b0459f837f0be221e402c4ac1881603fc5ad8aff01262b042f081c31d7219bc33892f713e62934222844705520bfc62190a50d863fec1e48b46a5ef27144b68a2301fe2d6c2f0824d25ee2d1a75cc0ff16b6070c2f0824d0816024c5608da915662adc55c8e0d1d4a293c49992fb0d82111422385650ac60aa441a935f106e250c6e889951539017e07f8b5b16a619ac2be85d31d722cfc7398a2f00bd3ae61bf85f9266d3a6e2fe87a89a7f0f2c32bc32d0691) (ReplayFast.packedGroup 6 0x7f411380690a014ea602c85c70b922b34449888f10ee21d443c80fd009247cc00a82790c3a089429193a780ca19729d2cbb517522ebc5d88ba707761f2431c92f91156011c555893326bd4e8643a85c70b922b3428289a30912154c478887911a64e840458820a7472f243e48bc4a743332c176850100ce01a429183fb0c3a0ea49b7c0bb02ad2b3602c88dd26de2362282c7e90b8e21dc2828b3b159914162e38553091214129afcba916ee2e9c906c3ff22452b3643b88750fc62b32665c059001e479a566c8790fd2268c73788a5153e21dc5668c0d17622fd42bf832d19952b3656687e9134639bc4528aa5111e128c43b84b5096215ec25084ed10f21fa44788e6f1c1a2714736935f008e229454f920d17662f645ce83cb041a3b02906c6e7241a4e5a9afce6d14461fa4478887926be4e649cdc7511d852b364d188750caa1724251938709962b3404581ad1042238a9cbc6e7272d2b3602c806710f221d447880690fd239bc32a85c9112621dc0ef8dab01fa00540078225159a1584299848d114a2a94511939b1c1a288c9af9399273f1b9c79353999766300c5ec8e4f17094d7e5da8c0517b6393c5c34acd8fd239bc44988f110f24d7c5668d7f04ee22945528aa7153e38345118e6d150a4e6c3749399241b48349cecbb50fde2eca906c32d151615fc9068bf6a73721dc43c939b18014d7e3f48e6f112623c443b887911c61fb417382f104ee22945528aa7144639b4542935f27324e6e5d88bd71c9e2e0a9ccc6e9272e305c5ce875f10714e5e39987550ea22e7a9afcc031802301437387510e6539be31c863117e536ae07b80db0265132e26584d10a65268e02c85c9111e23c443b887510f24db49c886230c32069c05d817b1fae055c27684b509624e648f347e990ea1fa473788ed183636ac604888f112223c45ef8c2126be2ff49c8887726da304c43c84e309da268c2a98489098617249c9861d034e02ec9bf80390a02019c034815707f64e5a9c9c5230a01268e2518c1b0ea22f7c6048bb90c4618643128fd702f64e4c9c38bef0fde1edc7618f3d14c2124c67489a2a7274e4c2e484b1034e02ec9bf8157273300e49cbc42b272b0a5c1d453938946306c3a88bef098611d44d18a1f19623b0a4d1c5d30afa01043a886e716da2cd457b8e011ce23d2c8888b8b019e316c0238ba3060e098c4d18cb11ada1ce42db8cd30cda42129c8d3810c4618640bd938f8a5219729c0c54b0a3e15ea9b6cdf90c4618640bd852d0cb94d7e43b887518261d4443c8bb90c4e4d7c2e38bef0ba619849278b8b26da287c5128ce91ada31ec5258ae90d7a1ae406f81b50ac23e142718ba3091a2ab29b6d24f17164c042e98b6d166a3d2c888848d18b613a42718041008e15845d186b9060e4db4526535f894615fc3a886e726bd3ade2498eea9b5721dc43a8c1311da30843a888f117be22444478c090dce21e45dc8dab0d322ff42bf8eb70b96128c9afc32d23d3443c7614eb78afe189c06f85c523d22e2c2f08e011d6e3a1a8f4c57f0ea21b9c19687b7254a480c5d1848d23d136ae43a8dab17dd3a1e0668e869b5721d443b8c131812308432f8b6d15ee21e487c8bb883c3077c0f0817d1b554b1e0c183faa1f30cb42e9857d0ea21b9c71a895d13f212a42538a65145a431464387ef1e1939be43a87e91812306c43b8c130dce2db459a8879177239bc87c88db11ba157440b865f26be4dfc5f781a50d3e06ac2be85d317fa189c963938110e626044e58cf51ce23d2c88880cf18b60d1a9c0c87510f20cb45dc52c78afa0ecc1d58bcd076a0cbc5ef89f908da28b41be8e73171543e643a8c0910ee304c373887917720ff419690f927064b1c5ef842726fe14d440a88d90cbe4e02963d383065a0ff43738b6d166a2bdc1da8bcd08564dfc40a88d90cbe1a849c68beea1f321e443a8bb910ee304c60483fd258e2364179881526fe062421481ad03522f7c87c90fb17dd43e619686e716da2cd457b857d0ba64e3443989810cc219a44e58f1f19ea2ff4760825506920d8c30e8207041e031c11d862521f14b1e19683fd0dce197c0d892c726fe14d49c0c6a117de15f42e988731c6a3c7c2539380a58f197c19683fd16da2cd457b8f45179a4e345f7869917fa189c2bf92c6a71b15f42e98f3b10e612a42538f1f1dd54e0e214842d17be0ed45e6535f90ea23749af86a326fd4e061968b6d166a2bdc7754e6f90ee21d46098c1b18421fa460486e710f22ee43db8e6f11b6237432f855d10420bb4173938117de174c9c188750afa21e45dc83b307522f341da8dc717be2e2c1be846aa7070cb440f8b8b1f2a2a6c5d1538191ba1a645fe832d0afe189c4ae898118f633d49c18e01171539be43b88751826308460d87ef0fd230245b68b3515ee21e45dc832d27022fbc2f693872712236432f869903622ff49bf86270afe10ac7378bcca7130bcc41053878d424dda9c0c32d07fa1b9c2be887312ba3c7c63d8f2b27062e2a3f4c875183621dc6098879177223bc9b88bef27020ff43f488d90fda0bcc9c3937f0a6a20542a8938918414e2e3c884e2a7131d443738b6d166a2bdc196889d17164e0c5298cb118b21ccc2538eeaa70725549c1489d865a15f407480cd0bae31dc4e789d519d225c44c685a30c4a22729c3c3fd10ea4dc45f788791772))) (q (q (ReplayFast.packedGroup 6 0x2ec43df8baf072623645dd8aff0cfa2d1458682cb0cfe252c50b8c43159e13bc5518bb50fe2327c53a8a71154e2a044528e3f0c82190c2b38c67055220f2551c78b00b213bc43c8875177221dc5d887bf0dd20b2c1c988d917762bfc33e8b0d168a19fc6218675175a15f456793d10e8e2ecc4008cc9193e29cc53a8e0d12fe2a9c4528e3f0c4a190432183b3071618746338ba715460f341d4814d171e2ea4649932c95ff023c43c839311b22eec2be8ad5175a2bfc312861909de45249e288c719f620045da8bb30ee61d143a3848905c63e8c28053c590f221d45dc887717621efc3748ab3156225fc6938a711c7e1ec41d982832791452643c8875177221dc5d883fd1afe232c5588a71193e1fc44008bb517661dcc3a34aff90f221d45dc857d10ee2ec437487bf1c0a4eac5528a9f145e338446588c719f620045da8bb30ee61d14251835b0b812b5643c8875177218c457f93c5153e33844f188cb118e183409a87f1100245245da8bb3174e1dcc56a83b0a78b21e443a8bb90c6221dc7028bb095ff21e443a8bb910ee2ec41fe8aff11950e4e43c857d10ea2ee443b8bb1278a0e4c5dd88ef0d261a5434488db22aa2eb421584270c622e9c5d48d39278f0cd481c8aa4872721e443a8bb910ee2ec49e38bb30d622ed43c593c510f24f1c5d98875177221dc5d886b1176a24142bc8edd27a621843da93db22aa06c41c953db8d622ed42bc89050dce15643438bad0c62229455285f3274a13ac70688a1091a09cc38593d98eaa2e3a1c9c05910f221dc5d8865f278a4f1c5d9887517721ac45da89050af23b7416087b50dce15f40d2868b03562eb431888a527562a7c2f98ce113c61b94465860d263e0e4c1d58ba6a7af4da49eac92f21194f4e43c8875177221dc5d886b1176a0c645c7831b17524f3e4008eb8a78f4f1443c93c7120a1dcc3a38745094615649e7868b22aa4f461718f64a79f21e443a8bb90cbe15f443b8bb1175a18c437487bf1c0a4eac5528a9f145e33842e0835b11954f1e43c93c50afa4f1c5da53cd8bae03429e5c24503f94f1e43c8875177221dc5d887c90cbe1ba467d8ab3156225fc6938a71114e229496683b30c620a0c1c78779175a2e9c3a386870d1635fc1d453c58cbe21e42be8875177221dc5d887ed0aba4f149e38bbb118e2acc5588d2714e238143188bad0d16455417682f310262ed459d92cd114e1ba41d9897f27930ea41c78ba6a78f157434a881b22a94f162ae87ed0cbe21e42be887517722d14567887717622c345d986e7278e4f245dd86950d12235c9e29155175a2ed417686310f923b2454f903193c640dc3069031174d4f2643c8bb310ee2ec437387ed10ea2ee43588bb5118e2acc7068e6d0e66128c2f9878b0af2138c2468fdaa78f197c2be874f0ea21d545da8b8f0be624147ca88a116ee0dec2eb8ba91ce628bc55993c51b522eea9e2c55d0d2a205c8aa53c380b21e2c2bc85f306be1b6c1be837b00924f0691984eb090a37a29d2c78b0be6138a300c2f30fda0ff443c8875177221dc5d888150dd245543df8429085a06a45d48ba7066a0eec4ae8a8b12fe29d454f89dd193e22b41cc84ef0c02188c5d64e0390f221d45dc86391c064ef49d2888f277f224427153a590f221d45dc8877176218e47018bb50f9215f446e88d905e64e9440c9155085a1ba469853b7866a4eaa9d2c7ed10f221d45dc887717622ed43e485d30c7215f45a28acf17661b9c3a88ec927562a945538e0d144639b45428d4b0b463c349cd883b03d202ac16792309c0721e42be8875177221dc5d888ed192e237440b88150dd245543df842d1a634eac544c335174d135e02c88791756174c2be898d094616dc32f866b0cc2135c5dd8bad176a23b464b88dd101e205464c84c30352380a26bc05910f2174c2518875177221dc5d887c9244a2eec413863919ea3d2c246898d0afa1ab432f8661277a2eb42de84d71132225c44984ed11ba23646f88c990ab610b40d493a50c461874259939289af037c41393bd10f2174c2518875177221dc5d887c9244a2eec31c8f4b0afa168c05f848d01d22ddc2fc812d025e06d402084d7008e22845c788f10ebe2ea49db83071eb62a0c54489a7126634c413053bd90f221d45dc8bb50c721ab443b8bb10f9215849c88bad1f063b149dc53bb989614129dcc5d30cc21ae29cdc87710f22ec49cd8bb2a76f1fb446c889311c621e443a8bb9176a21dc5d887c909c64edc9afc87910ea2ee431c843910ee2ec43a384b709720bbc7978bab035a068c216857d0ba62e9c19a83bb153249fc05f89f1025a4d7a9dbc87910ea2ee431c86ad176a21dc5d887c917664ed42828bab0ba622949aac87910ea2ee443b8bb10d622eec3a887c90dce2d145678b0d154a2a9c7068a23145e39b45428d4b0e16168c6698493276e138c25185bd0e6616dc39c819b014e1fec9aa53b790f221d45dc887717621f24447879111b22e3c3f68f5aa76b21e42be857f17562eb42f686990a094ece5ec8bd517b62f5c5e893b18dce4ebe31c87c9275b15f49d5d24111494ea65e48bc517222f1c5a48b1113d54e865e2820d17214be65d48ba707764be24d1c6230c3205ec0ab450590ee21d443c85c70b922b34447850526da4e444d18553091213b49d088e3035a35fc66582eb05ca4ea407b80471fde) (ReplayFast.packedGroup 6 0x4d568d4865f10f221d45dc887717621fb47fd52cd882a4a4e4fc8ab1119d40c643c857f2352197c43a8bb910ee2ec43df86e9168a2b3c5869030a35321e443a8bb90c724f4a7fdcecf1c09380e43c83930d222eaa551c879104e4a4c551855d1c061964411877901160bc43a584b917560e4c3544e03a5262a8c2ae865f0fda21e443a8bb9168a2b3c43b8bb1161a235c9af8baf0c724d54702881b154e2a7c8aa8a7513c61a8c34f81ab19462eac5d682830afa37ec1d88ba695474a4c3f6887910ea2ee443b8bb10f7e1ba47018aa326e223bc5d588dd0afa3fec70293ab154a2a9c7068e6d150a17cc8d4855b0aa220645d987511a963c34620883b049e12349c58b8ea3530bcc43c9155085a2a227fdc2f310f221d45dc86250c624b345d685570c3a06a48aa4aa390f221d45dc8bbb2526209c32c8e030fda2d14567887717622c342f98c4b175615f48d484a30ab612cc41182cb05da0bcc55186250c82190c96684ef0a02327c9e2851f14ea232446386db154e067433e89091c7e310c7fd8ba89547016443c857d10ea2ee470192930fda21dc5d887bf0dd22d145868e0527562a945538a9f145e29d46708c9f1946232446393c909de07c41c886750cfa2e9c5d68c4307520ec430c89b102f2191c5518290a35321e494988270cb2380c2f98c4b175615f43bc8875177221dc5d886e90e960bc441185570aa24b3427184eb091a310475f875f0bae2e3c0238b769c074a4c413887710f22ec443a8bb9175e18e47028a9f19c2380c5dd86591cc2436c5d54e0390f221d45dc8baf10ee2ec431c8e0515522a945119293104e4d5440d881922aa06248b88bab09ae46a470151718bda4eea4abc6391c0a2a9c53a8ca3193e2a7c4f18a85154a383455487bf0dd23104721870d107220ec24981e70542158c166908f188626c44fd90fd123a32a427c8143018a45c41e286b712ad4d5643c8875177221dc5d892930fda18e47028aa7150a2a947368e0d0dd21efc5d9939b0ea2352c2518f0d188220e441d81ff045212342b082f7049e2e3c3c882791132138a949c82710ee21e45d886e910ea2ee49498bb30d621d445dd93b511b223bc4788891175e2ea4282863917563814620857d0ba64ef42469354a76b4a4c43c8875177221dc5d88bb30d622eec3a88827273a1efc3748acf161a4d7c5d793b50c72381462093ab154a2a9c24684931c1a39b45428a751a963c34399883b193e328c0ff81e9054208a4251824f09de0a0c0fe848b042229b44c880a512354d7e43c937107262eaa949c87925264d7c5dd5293a52621e443a8bb910ee2ec43df87790e8a128c8b68bab07262ebc9ecc5d324494f4e5d7863107262eb43428baaa6bf4a4c9af88db27a31de49e6c1b10e8e1d142ac8d7ea6bf21dc43c8bb110ea2ee4477888f175e1d1431c8e05155245b426b529390f221d45dc887717621efc9498bbb11b2238c47788f1111e224c4488baf17524d7c3a2529390f221d45dc887717621fc49498c9f09de4b347028a9f155233843bc916d0e8a2eac9e684d707162eba9e6c88f0e8a21e43f888c90816135c5d48909175d4b3643c887517721894318861917594a4e43c887517721fc443b8bb10f7e2d145678a7514e22a9c55a8a811d9238fc31c916d175e2eac1c588c919f6242433e8ba9238210ec41e4c9390f2324c5d98745111e1dcc46c9149976a1fc45dd4c938e4620049ce8c9717752bfe14b887710f22ec443a88e307522eec1fd896103fa4f2c114823f17664f64729496183ee4a4c113438b90f221d45dc83930afa2d14567887717621ba43df838b15662ac44bf8d2714e2229471f86250c8218c43218bad0c3213bc3d88c9f05b207c41c782a3127e26bc148438b80b221e443a8bb910ee2ec43df86e9072623645dd857d168a2c341c58e0527562a9c53a8961118e232464f87ab0cfa19d433f84ef05ae2eb462186191362192c323914915470a740354961871621e41c988d917761fc44008961176a2ecc04587730e8e0bbc5518afe871721e41c988d917761ab443a8bb90c4a18c45d6861907161fc440092cd176a2ecc047808b0ee6324c6bf874687170164312839310f221d45dc8631175a1864277861d10ee2ec437488d917761ab42be88c9193e0ff45398a7512fe2a9c71f83b307162e9c0a9814d02aa0ea4649915509fe13ec044829500d54b3643c839311b22eec43a8bb90fe220045da8bb30ee61d144b086250c622eb430c8553091214042ba85f30db5258643c839311b22eec4008bb30fe22ed43b987450946201c4048875177221dc5d887bf0dd215f45a28acf161a38149d58aa5144628bc9e48c4312c24b3419c833700a2247424985a1279a169a9e4c67f119606642e052cd80b221e443a8bb910ee2ec47028aa714ea2a9470686e90f7e15f49d5839311b22eec4008bb30fe22ed43b987470e8a20245678b0d132626c419a8ba706720cdc48e829109261ec438884ef09ee08445d6824d0c46091c25b815300212bfe02c839310f2236c5dd8875177221dc5d887bf0dd215f45a28b0d05962bfc33e86750cfe2eb462186191362189432586471c0a4eac0358aa7153e0a7453a8ce1259a2ed418a914910022ecc3b9874710c60ba416383a9151145268a487aaa59b1fc49669149919207c41c88290992721e443a8bb910ee)) (q (ReplayFast.packedGroup 6 0x16602c931ea64b0164992532180b24c82004c0590011004602c8010801f0164007401380b2004a3edc0590fb53d3e02c8f4e9bdf01646f74d7580b235d26f8c0591be133e602c8cf898d701646354ca580b23292024c0590091326602c8c9880d70164035543185620f52a17d42d182621d4608542d90f621dc612542b85f650a65db942790fe3042a12c5810b063202a11c753041e32bc1588346a8431dd4408941f896e1d22a0ec0591e5e003c0098011007e1d22659c80f19661d1425b8d7ea69b1ba49a6541b85860892a0cc8f31ad144f602c8013227938f602c869d0d3e38f2a0bcc2308162f6aa0ac2331805504e02c868f1ad223642168c990b8d4c9e02c9326a82324ac9b4540f8c723812a06c1bb0cda44e2a05c0590ef2139c27185f9009150262e385cf0bde03f289fc059002644fa7afcf5f1071501e2ab90f38c46337c30c8fbd82f64dba4f2c42b07520bb4471443b83623ef2154c2330eaa1b9c106870f14a629746588c59135a272c786873906c60d9c879825d068e0d2c2a38199055210ec0b6894b13c950161788246a807005c00a84a100d208929ffc65f0d3a4ffc61454019d423c329ffc7f7012636429fec0590022003c0098a38a4cf2acc526866b1cbe18e47d89267101a1ae47ab88a9114a310c28982b118cd4b461bd890725a14fee00c8298a7f31dec3a3495198ce2474062813b12a133363be8ccca7ef085c7fa53f59036238a9b7c1a726dd4fa60d893e8a7e31dac3a35285829a0eba38ec2fb176e4fac38e85e316ed479e3a98bb28e3b4fc417d8bb727d6221c3a785d127ea479c5d98c330eb61d4c5c78bb1008e177c5d7857909da1c7494282f305ca2192942d155250a06b42e451e780b236146258d5105e606c48f353f585f64fce9e48bb6a7e30bec5db93eb0ba24fc49bb85d517554fc617d8bb727d6221c3a785d10aba40049e6804717661d6c5c753ef8d1a4dda9f6c78f26a5479e07b91e6a7d70bec4448bb6a7d306a430e505ba0b603429f3cc3b17614f965da8c3d1765266e4cd8990a7c72ecc17d8c3d176d4f863ae8dc4a7bf08cc11c8210a7bb3b245da53db879a0c1422153d383b21b8a9e4cdc917554f1644485d11a1d49ee3088609032e49ea9dec81511b14eee18a8866a76b10a42139154a7372374365846ea7170c842394e099c121b929afc415119d4a16346869122a946fe02c886310c20c842bb8f4f19f2230207dc0fb010946a65118e7aa34f073c37151818c7219ac2e9857d15662ac455b8a23145e349c5278e7b1ce216dc45288a925ca12540b684a90faa46fa87dc86910c615843da91a6a1434284818c05904e6012276ec37f1f6934c65588c50992703d40424aff914a2a8e4978da887271ac45da438b8162051217dc87905f60e2c9af8baf15462ed443a8bb910ee2ec43df83930aba205c8aa869f175a3e0c43c838b05f615745518bb5102e455434f8bad11ae1fb443a8bb910ee2ec43df86e9154e2a7c53a90310c030a0c3d5439390f218045d5857d05f60e2c8d48aa3176a23b443a8bb910ee2ec43df86e911b606c457f839322a92bfe02c887905f60e2c9af8baf0ba646a432f8aa3176a23b443a8bb910ee2ec42ac854f1dba1e2c43082c1246e01ac29784e309ce17e40248b7706462ea40e191391c09180643c82fb071646a45518bb511da21d45dc887717621efc37486990d421a8c5d691550afe0e4e7a28d30871721e45518bb505f623b464b88dd102a205c8aa8601035a15f487d8baa85f721e443a8bb910ee2ec43df8bbb07260bec5d5838b175e18e433585d31ff648943f684a319250e2e43c8bbb05f62eac5518bb5072621d45dc8877176224142bc85f327860e2c36d8ba90fda18947028359a50a2a7a17dc359072621e45518bb50bda17242e384b522aa068457f82fb175d2bfe1c985ed0b9221e41ac85c7096a45540d38bbb18962ecc4008875177221dc5d886391ff62bfc8c04e039dea24bc9b44aff8c4618742778625193e32747024ad5848209f226bc0fb02a202f21acc35910f221d45dc887717621efc5dd8ad5175e18e44528a9f19c22aa45518bb509ae2ecc4008aff1cbe17b45d544d7a206135c7f84aff90f22eec1ac8875177221dc5d887bf15aa2ebc31c88a5153e33845538a75154a39b404583931002332464f8e5f1ff60ff42778bab0cca171c2e48bad09621864311817b017619744d1803f00d22bfa1acc87910ea2ee443b8bb10f7e2eec56a8baf0c72229454f8ce1154e29d45528e6d05960e4c5518bb50dd22d145678b0d0fda204c3d58e5f17662eac6648ffb033a19bc2f68c430b8e128c6b281ed21fa0d649d54ad595aa1fb417382ed05e6380a9aac5e90b8d380e02c887915462ed44828393177621d45dc887717621e2c2bc85f327861b6c4358ba90c4a37bc1638e0507522a7c5d38ce11de92b5643c8aa3176a24141c9887707162eac2f485790db61e2c02c886910c20c546f7439390f22eec5518bb50cbe4d549c5880117661dcc3a38745279a380c045931d1bea0ba49cd839317561a145d6857f15a94e6e2ac88790d521a9c25f810514da33dc5d34e0390f24e2c4008bb326aa2a8c5da87730e8a46a443a8bb910ee2ec43df8e03175e2294554910309ad380e43c83931c062eac3469154a71746a432f887910ea2ee443b8ffb1761) (q (ReplayFast.packedGroup 6 0x2f72a91cc15184e1ba4a915535973630346648ea113ad54ce60b8e7917b154c65d28c29183a308c7f1823314a632c4631551d8fe23ae2a8dd5212a3a54b4a8d952fa15e2e52a96d0af1749544638b9510aa57221c5e555299dda2edaa88c019094237e40339510aa4f4114a9095232a3954964858866aa47197c387888b14a6338446594a4aa4353ec613551fa08a197c3a7879310ce2444342951d0e1e294c67088cb174a42bc613551d97ce3054a8dd4f70baa53eaa8cca5319c2232ca8bc887184d545619a9202aa235444a89c1b10352186aa88c01502ae1882a87c08d011e10daa86d509020a2f3c5e28bc70d622f22a85c17702ad54260828bcc9a470cbc69142498e2e09220bec12f026205f406d550797922f6c5da8c0521922e1aa82c57d17d55056a0a8b98aa0715f45df461f89ba13242e342498492023c0468019002a12846fc806702ae187c21b55018e165324452461f8d3a187aa7fcc111fb63092228c45508a2219aa7ec08f011a10d2a7dcc11183230946648cab1fb544866139121110953e6a7c88c8a9ef4114a7b888b21c953e64008c0c8e2723cc36d42498e261e2c38987810e260064246874f094237e403487750f1e0922a7bc8c915663834a7ac70f29e7221460854ed8d3a1862124c08f07fa188430c83a50cbe1a5c343869d185609240fe822710fa53bca76888b184953c64458c18a9df222c61354ed91962acc70694eb910a3f6c60854e9984e2e948578c14a9c31e1ca7054e784663c22154cc13166a2db460d8ba317720cb415454e398522fbc3358c08a987530c5f354c5980619ac5f454bb96e22ce45d28c15183a27ac5dd54b798462fac3358c048e2752ec3c294bb296e0064246874f094237e4034852709921de43c8871329b14ffe6108c2917de304c60487b70e1632ac73050458dd24112389c6870d2e197c1fe8621074a539c0ff822710fa1c4c6108c1318362e8c11993fe8e272ceca6294db11962acc7068e6d0e26538aa73c08f29c1539660585d317e1538e60689d71735538612481fca9bf30a47848c1aa9bb33eca6dd4db17e152ee38b94baa6934d2460f54db96be302a9a4d349180d536632c855ea9af2fb43358c06a9ab2e7c60790af183d44866059121184d534e55a8a850fe220eaa68ccab0e1552eea5b8019091a12846fc806709ba137ca5d54cf9d062e0aa66cc21184a532e9538c12a98719ac60054bb802a0ff43a786190c42197c34b8687074230aca6188a310fa230406d871d122a116c22a8439026645768ae94bb14aa33a469d94bea987197ca63874f2985532631c8c00a98f30846148c25239a304aa62ca1f144a338463d88cb1fc5530e61594c3298a18e475f886d0afa31045f354c5980230ec60354c3983e53066e68c04a97f2fb45f38e3717d545768ae8b8d171247345c154bda97a174c2eb8b80a97b2f942f08b7ca96f1c5ca5b54bb939e22145c48f2b17d952e662688a50c722f529f3d3e7176d52de34e94b59bf218629f3d3e7176952ce38b84a0a3f705340c183aea16347ec545841b216138be1198e2ea96332041b1525da4ba28faa57c2ef086952b60d380bb020152ae60d863117ed52a6033806907f1529e48593d2a94b177c2ea8c0b0d0a2fc2523c411148d528e11888050e6951c60089470a943149c29686e4a3d31bbc8f4549f86461ddc13f407f945a273c03f549d9cf616842bf8be2a937126427394998a3e122aa4bc21515a9375e2bc8dd6a92b15e43705493808e17d40995491817e04caa47c7450e9a1dc4123548d84320d5aa45c7710e8d414e09e9052a8b712e4a2d54899bf2139aa42c6a32909521e3ba8748a90b1a84797548392aa1edc8e1548187820284a3fcf9107314af640b92bca8fb1df413c547b862e09daa0fc819283d51e625f803ea8ef0f2c2225475a67a1d2aa39c2e510cd51c6007801314f951be2ae81b105e60042a36c8111026332aa35c86910c20b041925469932a250aa33c7db10c9032e065908ea8cb203c47a88de8c0318041d45463860e3d8aa30c4bf0982003c01f545f8bce1732549c013001e004454942dd9a720e6431282dc857b09fc13e82bd065151766938f82a8b71df43a454599032206c6655457896a1732a2ac31910c91cbe0f282d505421cba6c1cd830d7d0f5e74680e91d62207c31c863b0c6e3a1c10783d6a26715f479d4cc3901244ca21ec43d1b19216e318861090a7216c42982c887db0fb41f5806a93370f2c0308443068e3fe4127872f847a266c109400b88161cbc378800a85570f2c4f98aa5156644b42228c4d1bfe0aac986816b198545361e589f3154a11146ff81b5229935e62218d79068d48164748d6894572fb45c48bfb17ba2f2c60383ff0cc228aa15cc6e5240a1b6a005c3cb065a23245598ab1157227147528d2712660d8c1b28dff189a3fe41a488c502de146c005429b85720a6aa29ce27211d3c264008f091ca5514657086e71a6d513e3e488a4871f2acc5588a7112fe0e3c3d5544d8cbe512e3cd8608a89330f45f45447866a2a2aa22c81b11b5510e1ee83db00d551063b78dd487d30fa41f3806aa87f13cc634543d88162f42a1dc6e91c7e1efc774409f9516027aa1ccb950ec22f9a7a8c2ad1ea150de19b822b250d50d614a83a8a86750cc5cd875b181950ce3a9876117394c7e603862717f5) (ReplayFast.packedGroup 6 0x1a6434e80131afe0bac172874d208a22f416481ff10ea30aca7a939994b633d44428e7b17d934ce124852d09be13746f484db099237e424693992b4a197c31283fd0e9e53fc3c587910ef254c482295a31842556c6998c1aaa672e74a998c0ca9ff197c1fe94feab4b09246fc8de9002e567c31155a391620ff4a7cd04529f154565f791d1184953e64528aa5153e383467095510e1653e29ccc0172b3e18943a786230362235446b86990d3a1a246bf80130cba1d341728427020206140c0904510ce04ac45895670f224e645e68c1317de15f4a8a5399a97a229443c82fb154a0cb451193991cf64d62ad0ca551a4e2294aad559f82f606a40ab559da976308aacdd115156555566088c27184a555460c42498e2e0922accc49f00d5565ea8f95959d423322aa0cc7d2a8218622aac00f0aaa4d0aac9c8c5133543de5e58c25183e43dc5db55919836275c5d1558f979e308c5d28bbb183a2fc41979570ab1b563cac68baaab1f0cb45069503178e2e449528bc8ab1b2ed45d38b8f2ae62ecaac5c5cf0b8e17c48f95529910e54a2abfcbcf2afe30a2994cbc726522e42ac4cc2b0d0e561e2ea8a92ab0b208c7d355299796309ca948ba0a583115496055839796307c5db832f0f725202ac0cbcd18522e8c7768bb8aaff308c87b8bbaa0d741ac5ca557d97962edc19783988217042c563557b8f722f22abcc7b918453a5e1978e96aaef2f2c5f68c19176e0cbc2be95638dde40a4664555f99922f62aaecb8d1d3a309aaa7c08f085d550679f8487011154fe9d08ba6aa4f2f145df8bcb17862f2433591ccaa332ee45f78c1b171620047958ea7119d544e32f83fd091a53fe3a794fea2bb2f2455f8bb4965f2a9c442936917b9116e1e5925288a32f145e5844b98762f22124cdf92a261144a8c95270c3254fc46a824911fa10d2124c4511bf2549c30c953f11aa197c43e88a32a32544c12483fd091a1d3caae95410872112c481845b0e3a18840aa8f93165e004c34b94ad1856457426e812c965f2cbc26e8feeaa831864a9f88d50cbe544c48a95410d0e553ca9c555d88a237e4a9386192a7e2354a8c9513120210d2a9fd53f1181549ea8c824907fa549caaf95632aba52d2ab7c77b0219557632f848d0e9e5572ab2c00f003548865478a7d244228faab1c2492a321e2caafd52707fa12343a794b50cbe53faaa7c013001e44f451f91cd0035549e6fc9513099212343a794ed0026003c665937f147e337c3df8a931cba294c65891d1227a1e2c3bc8791003644fc954951f8466318aa8cc4511bf2544c264824907fa12343a7808f05e60bbc210842b05d60b94310861902aa0e840a6865f010e546443e88c110ea1c743a690452a3e55048db551f8cbe13243a788ff0d52547c06f84dd0b95547ea8f95271566232aa93cea51c55547e6058dc5184d546626d84c9091a1d3c24c806b059207fca8f95190ef2557aa8cc65f2a9e5462a8fc78b0eea1e3ca8f5519aa7a46dc4658ab31c1a52fc8e89124a9ff546444394fe88a31144a93444b88aa112c46055279bf2544c21b8df929da2c1e3108013001e2c1c250445189b613246fc8249011e022c17982ef05ca188430c84dd09be1144a9395652ad255bc35488752ac555be48188c1089e1b92ab1c74d0f26558c43e88c12836112c13b556388aa116cab155699202219aab2cdf90c4218642289527086146dea9c88cb15663834a5f91d1182246dc60f553997e247446134e37aa3252fca9c8c15184638dc61355278116109c46a8b3f918221f41fb8179167e1282228cdf90c42186432f83fd091a1d3c22895692ade549caaec7792ab955862be8ef2aa4f022c26f84dd05ca0bbc179808f09b613241fe848d0e9e553c35495612aca1e4ca9381ff04ed559617782f32ac9558622a9560aa1702e4a855575910e3042aa7c65f298e2cec342874d208a5484aba88cb15663834385954eaaeb305461194a5254d55be6fc86210c3210c4ab4c3fd0d121a64ab487790f2255bc5e68c1b18422e8c5f79573866a55c62be92a4aadf04d459d82fb275255b61969480aad71c2c9018c7b2a062a9c9b45569891a1d3cab3cc2b110a4d266158c2517da15f49a4556589921d32228c08b09be137417282f3011e136c264886711aa5594a92845108b61aa4ab1c5cb0176558c8f9556591aa10c2ab1d50b0265558622986e4aabf197caaec7912a85556e60991b71841556659d88a6aaaf30a45f08fe92aa230fc9b455558d62307aaa9cdc5181155467f18c28aa9f3714600554d97ae0f2c5d8554b982a2eec6118be11fc630fc62755499c1a3f6aaa3cc1517762e9460e8be11fd20cb41e58a9aaa770c1c5eb55118bca2e32458cb3b2a76304a124c2492a2222c438d95470022054c0d88f3f0c35551e177946f852e07f292ac42b085a0042458d511049200641fe848d0e9e12846fc806700d2137426f84c90c3206c4a3780111afe0a5c2158ff324aa1e443c5954510fa22c2aa2c65f2a874114a98953511962acc706870b167654ee3db8c20a4ab06c4008842b08420a5c6bf865f002a1d3ca9d887d01b607f411382710f1e5504080812f27ce54f44438bdd17da2e242be832d24a955063428621122a0e84460553daa7a309aa9fc3a10c4154f660a8c3b184554ee3a783fd110e5482a9cd1d1183e54de6088ba11cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231aae1ccfb179155a6ab48ef52b862f0ab1ac3130591435e86b8bdaac6742e49fe908d28e12b965ef8bd515ca2f42b18c61d0c421a7479f562f97d239cc5c2562d980658ae61e8c04ac532f945d78d3b1701589ead98bed0bae2e22b11cbbf296a2a82afbc69f04922122af3c3cb177954ee66a8ace929b05e44a6506b977e2f441ff906aaa530cd479d5527a0a22d62a5ac63917c946de235846f06f23dc27f9d46904213e9e1ff8bda960f54ec5cd4b019f4e3fcc580410d9bd204340468f3f0d5d02de05b803a821b579c6f48b07091a1d3ca5a865f021a1a243429527208a54e48db841517962f148e68bc8aa4f1d3c3be887d2a510436af38de9296a197c583848d0e9e043426e84c9094237e403386212c4657dc82295392a4e46dab11c65f0d3221f4b115625903e2e22b11cc2b27ce22145798b691822301c60c8bed21f2307a086d6231bd252d42508df90992019c26e877d0c42055c9b780150b961aa4047855d0219588eaf38de9296a2c1c34c874f0efa21f454493e72c4230445d08bed2ac2307ab10cc2b1109587e31c8c02ac3b31445e2561bac321fdc59b8bc8ac332cdc5e3525d801e4dfc954801124ba51c2b0bcbef177234ec5c5561597922a845da56139822309460c95ab183d58463e480a0abcf37a4af3560f94a6326c3d4560d9036582e121874cabcf2c1c26484dd0e9e582424684a11bf2019c30c862126de197c2e595e72a715826ae69606ac03238cb008618ac0f12346fc86190d12559aa90c8872a4158163588bdaaaa332acaa8560381422ebaa93c4152a4d58062ab8f3eabff197caf3953cabfb102c5de55fb83a24c22afcc1052a5557d68558396abcb0f041ce55cb9d423bd2ab4cbe117a2397c5ea4b3f8c3257d43104a89865a2a22583cb07091a1d3cae58de9296a197c26e84db0eea1e3c6fc8621026a06acafc88ff0dca230459f845f10fa0eccab487ed2be257945308ab126be4ca2af2ca5513b63d64af255f9ab9637a4a5a84dd094237e431080670eea2c1c82284c90cbe1d3caf895f7185621f44458bb715e62cc45b48bcb180e30645f6832d082a4e32afbd36f0b9557d60d5950aabe7076498455e7910e2f2c6088c250f7e2cdc6558d98ab97579c583848d0e9e1dd4ae595f09cb339647ed55f1984e5294a775511ab96309c605951129dd572e44395caabdf301c2f08b88abd310545e65551882a57a202dcc151852016caa855ed89ba136c36d55eb979a2d4c60d55e99fb62f12af3cde9296957965e2953f0dd21c3aaf1cbcd080a2f7aa90cbcb17ba1014a9055cb97961054a905075841a2ee2583c24920ea37a442492bd1bf21a7c34e8b06a0eb137426d94ff099257343c782490e9e41d447a88492b46205cad3c31b10cd568e34e869f2b4553fe34488f329f337a436d50758eea1d3cad4848d18565754597c7bf1fb631ec5978885179535ae1ff8bd690973814ad34249ab96126c12444558fe241d2124c4552b9653fc243884b049214b4312848d0e9e1e2c3c887791ad621d41fe94f8abc31a1c2af54f9aa6222c482294f92b3e2984ac84d6b803210ac2128d6b0656188c0bd83a5074201ac16488790445577e8228aa5154e383453a870b181e3f9c606484bab96126c42555db8d0e004aadcc2eb05ca0b22425c24909ba136c42595cb090a121c22a8625091a1d3ca7f95db0c9256e4aef86592bba578421080130d2e157aaf0cc6b07ce10d417585c70c2a0ebaaefd5cd2bb956e63a795b92bbb30ac8dcd399297e53cc8e891b9183d56e6adc85c6abb709244258625091a1d3caecc88729eb304437494f4abab2f9c8e88c10aa271c2c63d8a55154e2a0441d8e05184135ae215869d0025212e6b58455049231ac1f386490f1e1dd426d95cb090a121c00c94ff2a261084a91801310fa15741118623074a212aa89d5d50e9e0ff4a8995d79822309c5d08c192a374f3c5ee5513aa2654d444590af0bbe2e62a89cdc5181535ae124852d0eea1154ae58487090a136caea878f09ba0ff4246874f2a264db4311864b02a60e941d0806b0b8e212c0ff951a90a735ac4eb484b90a60b24a39884b0abe004aa89c4552b96121c24284db2a265756215842d00261a7440a855eaba71ba45f354ff836253faae8c6992b9a326446c55cf97de2ee47958b8aab9b1a642e355cb8492572638b8de8ab8f06b46655597984e2e8460c9597183d57165d08c19183e2f745db87b90fde2b22ae1ce5f177d4be697c8bb8ab832eec6fe8b8cab7f04145e755bd8c9601aaadcc1b10d2e35fc00982f30e9955eeadc957b114956ee2be8beeab732a849ee55b797962fb460c8bb70afa39ec377832f18ad56d65df80e916f134ce17988d888ab1c5c699445388a6115437155b38bc617545be53d391ee4f4aad8c335254956be5f68bb7113a2e22ad2c3b52b4956b61e083bb175156ae3738c40ab53306c61290891745569e5e28d3917ad51ce1799472ab4b2f345ef8c1b18422aec5d155a39c7a004c446c011001e2232ad0c74d2089567e45895a0a9ff02340d48f3f0c4553d66088c251882307a699c2490a5a12346fc84c91bd2005cacf8d330c4621d43a794f5036253fc21b5523864255a2a7fcc6b0e9e197c17982ef0e9a411417282eb07fa10c467c82c903fe548c4658ab31c1a1c3caba54f583621924635862511ae) (ReplayFast.packedGroup 6 0x51ba13ac01501b6197c3a786870d0a004411f94ad05ea09d40be81db2c495a3632f848d298e3f8caac83b307520a5c00896618d2e1a1cab34fe3954a2a7c7068ce120ee3f8ab00c74f0a420a541d483e72b47221caaa54ffacc20434b1881532a6e1c5c1a982490e9e137426484db2b9a580434e94ff257a0042a7fd4ff2c620534ad182970752569c1fd80690941569e40b88f52b4d58061249600acc30434b18814d02a654dc00a871706a609243a784dd09be1324ae696010cbe1a743448011052e0ea41d996612572077c06d9625a95a4f9c09588872c4a2fb2b30d63102a6580434e8011052e0ea4afbc3b3091a57daaefcc251cb23042a9ed5df2ab154de086874f2a8240ac9a18887150d148630c861d0a42053403554d382a60ec23a0c7750e8138dea698cfa8e831dbc0868353049212343a784a11bf21324034877d26861abc30c82270cbe1d04b30968b0cbe1a5c343855d2ace1d347c583df2a7a38dca0b840b2a6e47345eb568ba8de09140085661950e28fc00d91cd14f91d0634e966128de1d045805689852a07f2767c4551d9d3ba63dc8ee913855a1e46e88db0d3a3fd44105685985653bc5d08c11176e3064b1d9683841a20049038f5caccb09a417a5661950e28fcaf6cc3b003541d683a8ba2abab0cb47795535810e02240429584a9db102c5ec53e194e21eaa673cbd9182e2a461e589c2921f2f5c2059534911b1efc5eb4353ab92137443c83528e7f411445884650e1631ec52a8aa7150238fc5d18c1b184259945ef4465a08a22c46068c13181e2e6c5eb94c90fde0c1cacf966086a71c5c264810d0492339c9a1887d091a11943ba888d0e7e243c548874f2ace171c34b8352a243304473ccdcd18012a46046808b02a6208c1d881fb0e99243e5438a3f00364f84546473f8e2e11943ba887d04921d3c39f9606911b1c5c2328775094201a4086887d0492339c9a1874f2d0a223448783d907522a44043829895230f641d496851f1607e4a3786870c31243e3be8775091a243ca7495ed0d0e0d4c51e8a3f003639e454843538022091414b946f06a60ea2446d64d2c0d119638b810d10fa09246739343091a1d3c232888d2baa53b489086190d5e1a5c008829707520eccafbd5751cb2221c612512190fa12348228827224230acb04968100462214a788b69184a2fb460395539002460472f54ed8e2e09240868ce70e9e123443e934308ca2234aea84c929da57dcae68011052e554c1d45681ac1230ac387888b2732309431c8c06aaa758241d98e592aa63092b04cc2b29e557565438dc5151922362328717021a21f42648ce7268612343a78793111a0854b0495670c321abc34b9682911b2a1c01d808701120214b3e8cdf1119119638b84a100d2043443e84db0492339c246874f2c9a5a043c7871308ca08840fc83a907b253ea232c48d021a0924673887d26861c5c25096810f1e136c38980672d0e4c2448583d903b257b41d480d90d0e0d5c232952505da2092a7dd5d529f653a2b43c74f0e2653a4b2695d529f753ec8e88be9172a4f3c5e854fb97ba102ca7d5681821a339cb42871710fa132426d93430f265a04b3e82150cb25784b41568582a61a2c30d5683a8de08fc92e56818d121862b3fc5d517d13b6e76d89c2a8c71fbca31546fa8de0042389c6890e25339e38b8df8821b043443a8ce69667023c599567d810e0224042925cacef306c6098c21174654745ef565f8d622f1290bd217185159265068bb0a4e32e945dd927117c1339eb2f8ce7021a1e2c3c887792cee5434b3b810d2cbe1de43c8878b19ce12343a796492b1a54c2b38ca892ce259cc9d45329954a2a7c7369328acf730546148c1d1846302c37396798c723102b3bc879021959d676d8ec8ace32a245e68c1b18422e8caf482330fee59c2b39ca0d176a2ecc5c782330fee1054b38cea918a159be70c8b8e95772ecc5c78abb1751485e5e78c1d242e308a673c10d2cde1de4673566f90ea04329d4d3a9174d59b66068b9d161e2ecab35cbb52cd308346ce5667981a2e745ec8ae11765381e3e48e06a42b2e6c90a8bd6accb1fbc7ad566387fe2f62673c249021a4a3c246874f2cbe1284264806700d213743c587912b9a339c478887911ba236ca54869f254611ac237837d03b9339e9478ce71e6b21e4b318bc52a7e2f0c5e38bbf0dce3cd2b31d6632cca304c60d8ba317de2ee4373820d1e6b15f479a5665acaa2a945118f4b17ce2fa4ad58beaacc7598c6024f358ba63cd2673d28f2c7e21e467352718f9249c2673d61f2cba598c31c8c1317462f7c5dc86e7041a339c5705663981230045cc8b0f175d5986540883aacbf1e1408654b5a96a2fbaad2d5a517bd597661086391809587eb0f8c1aa51f23bc947410d8e2e043239fd5cd0e7e3dca9ead3d51a71596e69c892f1de959663fb8ef4acaf08cc7a45655915256b45d396539bfe2ef2b28d5ad2bce2e9ab27c8a50f722f2469c8bdaac9b1a1430c50d7a11a435c46355ebab223a84af5510f97962e8460c8bed066a275c377857d221d592e46588012c79570e59b95c2ac931a1430f564797961054acb532999c2314499456459846309c7668ba4ac872f245068bb4ac8302ec01d563f979a18e45e1563d978e10145ec5639835e58e2b1dd4d7184d359e6b38bdcac73069c30d5637ac36)) (q (ReplayFast.packedGroup 6 0x57acaa89076911f121c00b848d0936136c3c887790e9e18847ba89091fca2cbc0ba889f0dc91e1e34b869b00251d062ae88228e7f1a1c34580128d5f1e1c08684870c420534357852108a209243a0888f0d3a004c3c8849b091a1d3c24c877900d61cfc1498f9895cb52e45528e0d1446366457294cf2c51223e3a0810d0a423f8c2284741821a121c310814d0d5e114412487410d3a23c400993ff0f221c6e38d8019044653723a0c787021a121c357852108a20924a59888f112e1d049f354dd8932492aa59c65f002615743c88485003212343a7956f29661e14a9854b3891a1d3c83b8ab3156238347368d272b22126c45890452a0150d65f5881f170d4ffe1ec837127cd1e1e08684870d5e1a1c009824908a24a3c310814d0a421e1c9478fe38cbe12343a7849b10f23f8c815954b18513f8e4588ab3156238346938d991826303c5d88a9117ad3dd6a9895332a8a243cb3b86b1282d1e1e32f848d0e9e242438d8fe30ef60dec18b8f750f0d3f8e38d865f003221e47f153e787520b842354fe384461de438d848d0e9e1e1c24c83b31fc51c6e38d849d2497510c7f1cfe300d548fe18d846e965f25347f245218f16114608684870c32043424380170e9e197c2908b2f0c421abc59f8fe525da05d4460871710fa137426f923f24961a64475962527ce11441da8bdd17ae30ec5ed524b891a48fc32f874f2be2221c8a2523f8e9e239c47f878f2bf148e62be8bec9cbb2f2c20a9576965f04343a78e5d0d322cbc24d9606a39739cc5c04b2f9cba1a2434e84db021a121c35780130d321484246874f2b4e126c6159609165e54526b5cd6b17893976086852109363974246874f2bfd3976124810d0a42121c24d8621002e3f940ba86af25da12343a78e550eea5484aab8bce9cab1d3c655923f0eea1e3cafc836f2a2132ae485868708de0c6c00948d1ac96231a290c10d090e18840a6852110fa005c06d87170d5e197c242801904921d3c655869d0d321a2400992bd11a2206c989960d0e9a48e411182e905c6137426f84992c4a397403548d1a57a1e4c24c806b07ce0c4446088d106a532ae0868499021a121c310814d0a421c5c357865f049212343a7806b07ce0ea414980130d2e1a1c6158cab2a7239548a2cc11183e1edc8e54cab8eea148438b887d0cbe12343a7878f2be2221c60c8c1117422edc400820d118e32ac8a24521821a1d3c29086990936581c08684870c42053429086990d121abc34e80130eea492a9cac0e91e49492e24d848d0e9e4114b4081ff093201ac149831505924c9c4404e5d87660b22290c10d090e18840a686af0a42397424c874f091a126cb308013049201ac149877d29d2492c99383a8a4970064111924aa397304460f91cb1b31492e32f8887176e30945d08c1f0f7233ec3f892db1da22f7431c83db1fc6576c603522187b63f8a815c8cb19f6505a7f1c2932c693976290874f2b46126c0864521821a121c35786210eea14826aec40b17b929166d48bd68a430534290849b0e9e57da3a0c49928851486124874f2a2e0ea4141849b208a12343a78521184a30646088fdb0f7e20045298c9b0f5514861d484990e9e01ac14980130d2e562444243a38c723b421a9c2932cca0b2213ac54f0aba219a138cbb5180a2facb2e8e8d170d0436138810d07120d4c246874f148a0ecc13a86190c3a550429084ef1e7e0e8c3bc83e705861e2c04794e111621e44a9e82a884eb09c443a810d148a40ac35783b304e20d4c12482750e821a740088a6d1ab9396670c8b9a9abb1c5c3bc888f2d0e0b0c3c8822694db23b47a2474184e229141d987790cbe12343a787410f0a1e1e8228e5908aa231c5598ab11c1a349caac955a8e831e2c1384275a0564d0c246874f14da022454782750f16006c3c395590f7230fc72e4275a056197c3a08274948b09c40868353049221d45229541286a1482522c48d20564d0c3578d5d251e1a745229395002129163a78a6d151e2a343c5801b0f0e28fc37496788f0f006c3dc80870e9e1db43c38a45104228f43f788db1592492a6aed02b0d5e197c246874f0f1609d47c583a9052e00442ac855d0d2e1a1c3a68785116241149ff8fe3114a5324b2e8fdb14a6296c6708cf529b909d681593430cbe48849a18a7d0e9e1db43c382748e831dcc3c693430e9e29f413aca4529ce28f2138c2710f1e5524086827520561abc32f82710e8253fca9b871706a60924246874f2d0652cc46083a91f16141caf8890111fe087ca3788870a6a1a5c5798b3116d22edc5d08bdd18223064b008c2b1e12083411883c9078e3574a7b56838cbe12341d995f1110e2edc5d08c112d063062b00c8872d095526138878f2a91396660a8e591851552638b8353021a09d481586af0e8254dc8228249091a1d3cafb83a91f16087ca3786970d0e5a04615960920ea55244428aa5281e301a13ac2710e8253fc08695370e2e0e241a98249091a1d3c290878f052a0ea41d983e707b653a44878e59055109c63a0871729fe0434a9b835304921d3cb00865f20561abc13883a91f162a54a3786970d0e30aca9c888529e22edc5f6832d203909c6086824906a61d0438b953729fe58048158621029a00543a786af2d1a036c1ef83a30766197c26484df09ba19643c9827503be589434b85cb002247cc11f8fb504e2) (ReplayFast.packedGroup 6 0x2302a7fc3c9088953ee2fa94f7833e05d40ed54eb8af2179c36d54e9841a4d3288fca711a4e38147cc8c9e871f2ac41c7911ea9c312c401f54dd94e21eba8e6ca7515691c563c491cd0f12370c3c0874f0e2a591aa6cc6f10e65533e9b28545150639b473154c78b9e134c2e454b387820cbc1cb54a58cfe233a9ffc8cb118e505c3fb94ec8e33115446447158e2a1c629ddc90d08e54e9e5328c629abb357461353998a024d0a994c14d07f54bb67cf8dfe8aab155463e52a38d3a4ef2912c81510cd47363c096448e3321ec38c513d87620bd40a980108e331c646e18c2694b32964464471990fe1c62887c4a320e739b41f344dd82aa137463e47198f121c627fbcf990f513f9630e8619029a13f40354f998c4a13bc30c4edb82aa31f490c83ab0c4629140c385230cb91c663a787810e32197c83b8ab114e2349c76d8455110e306460f8c250dde270c3dc83b30c011c663a787811db61c6479ac153001348640044edb910e3cd238cc7191db53dd652284e09db71e04086874f1b86306460f8c252b8a1ee479a8f751fc600240a6806b1f3251bc1148f8b18c60ecc76d4f998ad613ec30c94d9148a128c25a8f989fc70f6c7c596889eeb3dd40048155029a2a1c03584fd0c32122c52284a309623e666158c07244a2fb27bac06900ca4864925815518922ab279ac3fd2b2d002600483aa89c31b8427086de989331240444aad801e44f2522c6472b7923862f594a68e37108491f4717929626e418646af89fe004a30fc069274d13763118523264e0eac1d782eb0531119649089b288a30b0c1fd43e79cc63062086c05b0ef20432188c01302a6188a086c10d0622192402d84510c4a12343a78465099213743ba85c72bb90d4ea618a448623119408684c900b61144312848d0e9e13743ba85c72a2a53d445888a5154a38348e894be8493171c2f58f1880b7016c43a8717021a016c32484dd09921894246874f0492573461591b9185612343a7878f10fa187a124c10d08a2016c1248649099213742e38625091a1d3c43e8c2b110a56da124c7171bf2043429684a108a2016c3118c6b09b6132412483e702a61abc3c986590abe004c18883528d5f1c5c086845100b6192426e84c90c4a12343a7878f10fa171c615861fa732221460c8ba118222ab45db405b8e2e1144124861f00b64a3c9b6405b8d5e043429687170c3e1e443c584a1002e137426d8df908a21894246874f26da188c3258157033e1b8c484805b2bd61154994884a8d5f043429687170c3e1e443c584a109b637e426484510c4a0924246874f26da188c325815300d619642af801305261abc48493ff0e351abe32c88b1208a016cacf84552a662984540873504520bd417b95131076303a30fc717021a14b4250801709ba136c6fc84510c4a12343a7936d0c46192c30f86af02ae067c37188f3110e584a357c249021a14b438b84a108a24db4264861f1bf2188c312848d0e9e054caec86af11e62384009461f8e2e1d3cad1861f021a1c5c228936d09ba136c312848d0e9e3cd4a5396272a2a4e64a754f358e2e1e3c30f848d0e9e53ea72acbdd07962eda655cdff1761187e228861e991b105490d489f8dae11ba42cc9c516851b1ea8495bf2caa24bcab446af902a237c42c855e89bf00fc01d85cc88a3114408686150cbe14b4124848d0e9e137c35786850d321a5c34d84dd09921e143c887790b96332c3638875113d1b1e64686c718d5323632e818707552cfe60e8ba517c22f3ca8f8c832cad2cbea2183ac8d5f114443a86ae8d9715f462b46af8d5e0924228928f09be043430a852d0c4a12343a7865d00ca06040c384650f221de459783ab1e691abe228887508ca137c228810d0cbe1894246874f0ef2016c82290772b3e2ac226fc78b08a1121e6048bc327aa2f52228c6af0d320434243845109be192432f848d0e9e126c3654ae58cbe1b2e3659145184d1b2e32f88851b8a529460091cd18091abe08684870c9230ac26f8625091a1d3c23291b889bf1abc124810d090e31ac22884df0f0e0c54324864f090a14b43a7846509ba1dd43c786cb110e575a447cc191822546c5d046cb920233e4237846b1fee046c2e546c787ce323226fc6af021a121c3248c6b0c2a092426f46af821a121c63584510d3a1a7c47384db0026205c9dd44df98561d3c3ba878f243222148878c26890f1144086865f0c4a12343a7848709be559c34c849b116253d4a63805b114a2a7c6708dc520e5137e086852d090e19740c3818108a218543128249091a1d3c26f86990d36119402d877507563954a90452190023fea26fc10d090e1144312848d0e9e30ac24d95152c124e647ed44878cbe0434312848d0e9e1a24342848708ca53d402d91d117d647345f34487821a14b4325806b0d961b1c36484510e7e1894124848d0e9e0c5443387ed08ca121c34486850d16197ca8a805b118e2ac4693884b11520ecc6554487821a14b4325806b0c2a092490c446589361146ae4810d821a121c22888750c321484086848708a2005c124848d0e9e1abc447928f2c621a7c34c8b3f1fca4bb403281750936137426f87910ef22cbca56812b10f252f482288b108ca1c2c52d8cf525f22a245729616965f23c423792a311b5223e35785210cbe04342288249091a1d3c447849b0f221de444fd67b2a86))) (q (q (ReplayFast.packedGroup 6 0x2cc4579865f0c3213bc9958a7314ea29c47068a231cda2ad45408caf103a36444648839040e0b6c87f91eea0e710e460c8b3115e60934312864d18d633e414e831d019a178487c866b20e543e63db8f091a8e38dc55982cf0612383451189b91d6a426470050738f6e30643738b6915e619bc3388ae520e61c345298cb1284a3642839c58118321fdc5988af303fe081c16490fd0506281465184ab20e629ca572c7b718321fdc3738b6916622bcc67985a30926287c6708cb1151623241f38d9106620ccc8f849159b861d3c38a805d0f260934aff805b183e59145db810d1d42301c3db8c1917122da4598891517ba1f9446083b315ca43e2060c0c12cf543e66038b6915e6443ca6b90f917d92b9632f8ae51a8e2acc55889c524122d8c060863b18b5443e30e91f3298d1f960e187f716d22cc431280cd0bc22d8c4b58a4b14c22a045588e87022a1af46c8883b21be066c02282cf0fc92d8e2f08a5519d235dc5b18caf1c02444462d887104a93a863db8c190fee1b9c5988af30c923a8448188c119f20f7c2b98533179613bc197932b14e629d45388e0d12fe432c55a8a81195e160c8bb88c7119220e4103891d23dd3a865c480cd18321fdc5ee8ea117960cbc1da959b1de93a865ee864918321fdc88786851d4251ea887cb890c921ab43db8c1916d22cc457988a30bf62fb4b1396770792207c1e4857d18321fdc5b48af30cbe19fc30c84ef265629cc53c8a23138a39b472b8933253203041f3910f1b2151ee3db964d0d0a179c277861d2656054c53881db150251ec36e56818dce32bc62d870aacf7388462d56798afa4182b3bc0cd0dce15f467984950fee59dc5168a611502039c6c8883b059e0c1449f9545129559de0668ce91aee487c93b8644ac9727ec8f753639d3a2e128e2ce9d170d443e16d923096d718dc2d44277975e17945bb405babfe1c5402e87930e9e011cb258379238a370c60c8c1f0fee1edc13b865f2c7617bc8878b6b199231441fe8bcb07be4d8c30c84ef27024cac5398e0d1cda016a9b1cc6b116a0c7423542778f6e41dc7848e37156608a417b8276a21f4d8c086805d1b86307c3db8c190fee1c543c995ff2c964714023874f0bde2dac6a3865f0c3213bc9c0932b09ca443c539536380ba370c60f87b718321c543c995ff2c9647141bc80470e9e19346358cf9063a59dca6b90771e122acc11482779c1a4d8c13b5677821a1edc023874f0bde3db40ff82c904ee0ba40fd824aaccb2acc4665061a0764182b2cc155011147161bc80470c92240c0ec85f509c247143459330ac97591438a805d0e9e370c5988b691832307c5db8bdd0f6e5964603964b0ba217bca6b8bed228a41dc2be8ab3156e333c7068a4f066632bcb30d2fb18b5592e02e8dc3183e1edc60c84550e2a1e4c023964aacb301746e18c1f0f6e306422a87150f26011c2fa964b96d635746644b6b8e9e2daab23c40d211d2dae5598ab51c1a39b454288390ac2016e3a786e70fee016c5b54f6d8dce1fdc6578a5314aa32c454087331eda20e2b22c87d2bfd58d66288bcaac6313ec27e84c2ac4b30242f28b8aac271ac4602560f8bba2212b06c74f23a158262f18b82a8f7158441c4a41847e51ea322c05714821912b03c40b055539ae9b784b11cd558066108bdf2cb22f32affc05d0e2a370caaa55f98c8e15cc36d554197d61ac45f7552d87be10848db83aa845b1b9c49f8c6725ae280c48d8a192a8219b4116405d8e2a017460a8c270f1e54b285dc1b1217557de19686e7041a275c6308a60a50b4a140a695f185d60eaaaf5c32f15155776277960e8c3713bc30d55db85260ea2aecc9cf06c5575e64d8a52a403004c90055c9a88610842374c6194aa35dc63055c5802a0362adec36d043209da02ec78f00b9568e9098e28ab3f0ed4221559797860cbc5d755918136025c3615589974e42345d451b1a33e46c2aadc32306da242c1f6846aaaaf207461f8996aaa318f43e988a4a33f1f548cf554b914a0284b1f55499216341aa73cbc315422eba72ec37903b211ca546cbc71a722f622d8c6391519017638a8dc3183230445d0805d0f6a16c44008e5d118e2acc70686c5279f21f45db4e5d8b6201743f08c6b1aea370c38a865f1cba3a860a6861c80bb370c38a874f0b62017472e8c1929ce2e8272ec65f17962e846088ea117ba240443e81051cba1924a754ea1a79e306202ecdc318322e843a7805d29cd223e50c954080bb370c2d88ba118321d3c32f888f12020f7c43e88c1176e1924b1d94c701be275c119805c911f1c546e1888e8b63370c5d0871518221d3c61285fb0b62197c60c8801223e29844eb45b1983220045b48af30b62231c75083e6aa8b202c2548732aa8738345279520aa83310c2b481bb0d7d54f68ab8c3f256554e60218262aa6f025c04c8446aa6704145e2513f801e44faa98c5390e65548635e86b915b2252c50b8569092a1454385551b9aa6417446551b1a36241729b3ca170ad108c6118880d1e193dd603581d71ee93aee01b80350e710c06180936699d70f4c675405b8e9e123475d805a998b0adc662422d800a08b42558738aa2f12543e9870aa0f3150494b45b1918e2ac45388d27156638347fd934d1fb638fc64f8517055a05c429f9079252d11f62a285b108fa12aaa89c90b2a2307646eb550187be) (ReplayFast.packedGroup 6 0x3f9a76acefb1ee504de60887b718321fbc3738b6916622bcc612936907763b545528aa72bbe3ba4b5383051c1a2a1453a828f1a9620e47f3851108f214dc94b8a131332015c49480070422100c09b83332901487607780c724395ab64ee8398ad57109c2148aaca75b18e49d6547f866a0eec9b483ff28fd5aa68608becad4f0bfc3fd8ed4ad4b2e743778b95171e15f4af556a397523ac45bd56a197862e9c5de8e8716f15a7e5ed9657173d5a7694d864911d218642ab938911b95a6e29b828d0b6b16d41845699a80e39aab4bd4c726de02ec033940909621402b49cbdb254e2f5a45acc6b11b23dcc75a88b52d25553e6e48bd09df70234aa74e6ba98e39ac2f78efb01f93ad675a8f72ad2b2ec43738bb2ad2756e421756918bd603f2b47c8f72629501e2ad9406ad1b1bc424b568989625022b43c0bb1df6188c291861cad0b588c5d551478de21bcc48e9231228e16dab41c4b52b993f9e3778fe69fef3fdc452567b85e610a49fe92a900260044549800f147e0cd42be86e7151558d6b1a88dcac9720e427784a30ac2157ab1ac2f31d6a531c64c94071995566e0d181ad0261491e0078011248e28faa27cc17181a587ca27503faa0a40fa735d4c71cd65732abac31d08d1535e6938a710f521fbc5e4936917b53a865e68ea117dd532ea658c20a94714c430c547b97de487c5dc422d8f0208b28f8d657183144160d1842e9093148c3114843a20a2e3a116c05d1b86210c11688491c7a443e21592bca1f3185490c484991ce2374215842d2c6908b66e1805d108608b471e842b05961a64344865f184a306460886e716d21d3c2fd90f9149628b43df8c0717da1b9c5b48af30e9e30ac2be8639281e43142db86bd27562a94057818d1c1a1e3c918934d04062e82116c84300ba55d402e822d109143e652a8d2714e247c2116cdc300ba210c215842d155a4a8c02e8dc3108610ac2168aad102a14d41fe8bdd184a306460886e716d22cc457988270e9e23cc60386390f7e503c5528aa91556383451189a71d4a39b452789330f1e545c9a68fdb1742082c24982330d8a528c1b48363176e02bc887822d17da30ac94c48439b860174a3d88e71086535c9518e3d155a10a442448439b860174a3d88e721f22fb45e58c1918221b9c5b48b3115e62f74421959b0cbe1a2460383ff066a4e32acdc8e70afa566c81f8a609087370c02e947b11ce43e45f68bcb183230443738b6916622bcc1fe83351086197c344938d180d210e02e88e707fa43e43a788430c4a21f475b864918553ade60c86e717da15f45e5833513f2298451689cf16d22cc457995b719a63adaaffc429084e58d2a3dcdc300ba57fc60c8c11184a23d4b25947b1c7a59de40b88daa8f71b9cacd947b14c1592e6e195ff00ba10a42138aad00ba23d49515645866a0f0454d559b8e9e237c3f687350466566ab1ad2a3155957fe6e18c2518222f2c5ee83bb1c7e2a947528c190f1e595c5d0559b8f1e2e82abac4251091535e21392bca8f7447c3f688dea61f205c98754478baa2fba979c0f118d14b160088013147d43e634c90f8a3e338147ed8e3f0f7e4d340128517076605c415683a9127e0a0c50587ab258a1ec28a2c66d25f5443e63f8f73298e10ac66584b52812005463e861f09b932ae6558bd686bb1ce41ae8a8aa1f32454a6392a31092205cae35073811a023c40a842f11bd210e95188d91092210c40b88c110fa0fdc30c93e90d5e1402812cbd726d22f1280fcb9b17ae595c5e24eb58d3206b4a634ea18afa511a425c84b2c7e53243df9369281e2f526b0c1d70dc1356e1bc847096c756b44534ae5828e356c18549158d32236245fc4290d3e237a3f2c0f700751c565ea8d39178513865328a850ff63c34167883a87cf1f2c49f92d50696426438485a48577409486241bd818e316a02ec05b183a01746118c3d184d04560c681c680b71d3c38a95752bfe1c5402e8793049a1d3cb22805b1b86306460f8bb7171224540de82bb022a10e475a41158e9e1c5402e87932bfe370c60f9645176e016c5c48915037a0aec60c824d17ba301c0e187b716d22cc457980cd0bc247c46a38e3715662ac4182896d16c6045485292f28577301c3db8c190fee2cc4579824d0c4a31ac3f2829d17ba03342f090f90cde19ac57285810b060aec5598e0d1cda32bc1f38207203e12aa15dcc6b05760b0445a88bf11920ff48db83ad2c6906f602e8dc3183e1edc60c87f72c8a2edc38a8793049a1d3c2fd81bd087213848a28f091a8e38dc24a8ab315622ad41678e0d14e22a1440e932b10720c2429b85b5a52e28444df44e1abfe06f4481805b1b862e24b228bb7019a192402e8c1f0f6e30643fb86e716621d3c2fd865f299e13840da8d6117da589c2be8cf3092a16d45398a8315664cac651883b1072232494b82cd2c9516d64b68e6d07ce16d40884d618c92443a0dec05b1b862e24b228bb72bfe1924356805d0e2a24546b08c1f0f6e30643fb8b6916622bcc451874f0bf62f747508bed2c4e59dc1e481bd1aba39a67348cc89d432f74b26947b09de2f2c99591cd1de9245602e8dc3183e016c5c49645176e3064aff87150f2609343a7810d1d42301c48a843920e63ad660387b716d22cc457991f11e12351c71b8ab3059e3834511881d1d6a0c2487f89baa3e3301c3db87f716d2)) (q (ReplayFast.packedGroup 6 0xcd47784fbd9f7a1054b3793d51a7219ac5558b7d1266448ab37cbd115ae2d348c08db0acd719ac9ea55df95a62d24aef8bbeac972f1c60d8c1d298a4f545ec55df979e2f345e28bbd230236b2ad2cbe1182a43c469c86e7066a4902ac7cc0118162ebc5cc958d8eaa57daab8d5612ae21972ab0c5312ac155c60c3818108e55586294886aa98f30a4a638beeaa3b2f945c083c1144d542e54481052a062e9ca9f8cef16f1531eaf48a8915ee2cd45b68c1329c61b9c9c65481977e2f945e890c916f9426e5cf8bc9182e303c5da8bdb21365a7aa29cbd71de62e4a9c2cbe717562f44a418b9488b72ec45c78f5b175104de09b887508b54be6a0b9506a28f5474ac750b397ae2f145d88c15180242cc5c14f75820a2f1a7b1ca0d18293cc6acb8b99175e55845f24e7598ae1682576d4531e51116e09b878508b6542c60d8bc72902305c09b87912cd9116e09b878508b52abe55792fe917f332c007817c8eff2a245d396731775116ea859481026e3cc422d8791298e17b406f85c7159a23bc47892f9117e1dfc90a8c0e917f56945e6477fa5f22a249d4958d0f922d8c5528e0d1d4a1b147248b9288b7542c5448f31290204dc3c8845b1842304c5d18bef2ac22ee222dc1370f222a2422d8c0f173655c45f3445b826e1e449d48a890e9e2bb43bf88dd11b20ff43f688bf08b51dfe47788f10efd22fe3e486e70f221d3c7b1857d1cea480c4bf8a8b13f217ccafc802513ba2a945298a611eea352c75d829d2cde0f0469186c5115a2d0432188bf027e316a7b1cbab2c8a2e5273ac57d13f2298439a93ad28292bb63738bc9228e2bb44788e7488b7451c3e4824f17222ef422d8ba6849f4d642be95ad0f921b9c5b18f63154a3834736897f1a961cd4197824f171d451e3738bc92a0a2e7c5da8bdb065e4e128a2c00f147d430e83490c30802451a3bfc7c90dce1e443a78b63154a2a9c5548e0d149e1dfc6a5870b2a2e124c9ac84e122894d665d5832f26b1451673686e71d7628bc2be897f2b2e0cf4197833b0ba62e3c5d48b45123a334c96e9145188556365e48b9f2cba59aa798c1370f22542ca4081370e9e49c4aef85f312122a24ac693550946133c37181d92c962c3c6098ba3185257a4b4b86e71e612c3e587903eac97303c373964aab1b542ca40958caa8b2f3457b8b3516da30846098ba318522fbc83a9697065e1b9c2be903b10e62a2c5308ab11396294c1189545220e42d482e893f119e19fc4a5569b953e22b2587d671182a2e945878bbaa4e3563cac0903f2d3249c460a558fac86308aac6d58d2b1d5a663589648ad2f30843fb8c28acd3303c3fb8c14acbf2f346148c0917162f7c5dc95e3219151eea3d8b8aac972e7c6078b87176a58d61068cb5819a32d2365c6e70d955876b388bbb2ce230a45e78c152cd22e927b6cc13185241d47b655dfaa165204a865573a49a238a90ad215178955a6b0e8c14aacb0044ab2550b90f204da7afcf5f114940fea858bce95db2e7c81f8aeca58b003c962550bacbe2f22a7acc0f180253245f38935926a3982a40c78b026d4f7e0fb803c9f7b2f5ca6193d49d6f2004ab44eb5802e03f2735c80117e129fe8cb8bba917f0cd4373857d12ba21cc9018a65092a124c39987351ef212a411d8c8712a2310a2dac8d90b6a237245acc8b15590fd692688be826f04dc3c483f48b6b501c9c443f5845a370c60f83f5184a1ee460c874f174216d4a63879309de3f9c5398e6d2a3d1e4e30c8fbd0c4516d660f8bed17423064ab98bca87eb21ec09bcdc3183208b402e874f0f2604dc45a8dc3182208b460f87b7179604dc21c83f50fda30643738793049a01743a785fb11d658d45f683350afa2a2c4bf91e912ba480c5298a7f14e612a42708495195e20ec7f382a70b6904de6e1822d183e2f2c60887b707ea493460c86e7026e187430c84ef0aae3f9c5399697066a5aa209bc05d045a17ec3a78dc3183e2f2c3c9824d17ba04dcb4e8c110f6e0fd492687ed18321b9c3128c6b0c9a193c14e8e6b067e5a6419a8bed18565aa48dc857d14e612548f489f912ba3f9c2548a6118f64a5c39a8caf142626649ef4e6b8bf61d3c6e1822d183e2f2c3c9824d17ba04dc327864d0c4a0174b4e83f5249a3044b4c83ff1d690fd66e1822d0f2601743a783f51cd623ac46c4e6b983222d661284391822307c3db87ef179609342fd911f150220ec17b88b50c4a187430c84ef193e29cc53a8e0d154e352c87b89c303fe0db41d983572a1610a40cf8468916b307c3f78c110f6e20ec41c8c2529ea3b242888aa5154e383453a8d4b1fce328c153969a8c370cbc439895d136e29d474b8fe7026a186a0dec0cf03790fd61168dc3179617ec3a78c1f0f2609345ee81371d6e30443db8c1907ea187430c813509de3f9c53c89b71d2e4f3a1fac05d0bf61d3c6e1822d183e2f2c3c9824d17ba04dc94d8c110f6e30643f786e70c4a31ac735829d07ea0cfc10c88b5066a2fb461591b92d5215f424a8a7315062a2c8f48fe7194620e45298539252e0a3c6578a131332084275bc3ff17b939ae6e18c11176e01742fd874f045a307c5e58793049a2f7409b929b0c4a1934327948107fe39ac75acc2b1d6d39ae75a8e6aa903370c3a7822d183e2f2c1978c110f6e30643f786e700ba3b545f696a90afa29cc54191e92c96) (q (ReplayFast.packedGroup 6 0x8cc5c78b75078237f2a63c0d9218623c443c8a8921fe531c5e293a317861ba42da93ad177d531e06c90c305f643fc1e094c7153e22a4453965d0f925322a63c8f1026e0bec45088dd07fa23644ec8d23026a188c2ab85ed2cf5430e86187e901b153165e68bb918120ffc86450c390f2430aa0acaab126648329acce8316f1165e54486e72b5a2a8488a8aa50f921d444bf8b0b0b2e3102861d0ff01b245c487f90c31802300c6028bd52b2e2f945d786e70afa45de9208c4ea18743fc09b90c3178e2f64a278bb3154a0cbc74189c5170a39fcb3350c3a1fe04dc31c9655154a2aac5118a2f126645dc436886f0dce5a549d98ae7164a303c5ae8bc517ce3a0c2e98b83222239fc8618b9aa2ef43fc09b86392caa2a945118e0d22ee21c49ac8bc9177e2f145d385d31a960d142d15359865e0bea8bbc6392caa2a944bf95030afa4d645d58e7f2665448e19a92232cad43fe06c8c97102e1fb482288ed2546237443c87e91c8a06a40d684290c46187454484ef0a462b442448cdf10962a94553897f14ea15f464f8be69c8b003c00989a315a2019c29181570c39036606c8e451e4543068608ab29e4730246008c032c26302a722ce4501b2306c606961f182e513c5528a23153e33845548a4f10f22ecc5e3832f0782271460e8b6116522bac7ba92a122ee3c8c5c285e1019a437c1a68c43041e081c87f4e4581b221e4a869123179a2bdc59a8b6d182630a4610969717721b9c3a8832f1e462e2c0668c5115662ac455a89c512fe318454292d51c42083c85b8e44a6eb30a45f794e32cf1448e06c88792a1a40fc7919123171a308c60a8bbb019a1f2455fc32f157d448e06c903f0c7244543fb8b130d6224bcab4511595122ed45c39615078203348c34f23826e39fa778c32f275939fe2fc804726da4e442764cff9512344a243c97f0555036606c848718122b8c5908b591786302c5ea83bb080a33fc43c8baf2b2e34a45c085f10b92037c6a6c2ab1a773a947244d29819a346e88a82aa99ff121c6058c091806036475b892f1095226619a89f9139e4d82363cbe111322eea243c6c7090e17b42e485c70c3a18649b784891a511b1e06c86c72c3e592a363c87901b21b1c5e68c1318522fbca718bdf17721b9c42fc57d0e2b4234365d03b15611b1e43c80d90d8e18e4b2a8a9f19c23ada363cbcf17c230548788bbb065e18e46ff86e72481038e50d856881b3121c43c80d906f60df47ba80e3181230045e18c0b175e2e64a0a8af902ef105468d900481c7038c2f685c923e61872071d4c70c72542a06cc879120e04dc45080e301b230246008bc318062ebc5f2959707821b9c2be8a8b138217e46fe8b8081b3038c09b89071142174443c80d9178e306c60e8c0d2c3e2ecc7ba8be9298a0cbc2be832324fe43ec5588e7e81c704dc4838cfe81b304dc48388a10ba2121c43c888305f6187406c963f296a0cbc2fc8639166a2db4a178b8b0dce18ec2be903b151628b450f89c11e4634ec0718c5b1d61036648382fb1142220c2fc80d9179a50bc5f7947b065e1b2a06ccf7105f603645e78c1517e243c45c6832f0dce315c90f40d9826a209c06c8ad316922efcaa98bc481b30bec4838fbd065e0f045508323153e11c44ec83fd073102e605c817701b1121e36389070c4a17ec6a6885f18122c845ac8c011786302c5ea84870e2a1b9c1dd84052cb615245528a9f101a276419a839912fe065c2be86809a9b189460d8c1d17b258f4b25889105f62af42e4485f8d8e217c44885c70b924ddc25893930f25338e19796552b5a4eac5528e0d138a1c442cb834c951b1d549a6485f8d8e241c30f8625104e04dc671887911260bec9b68d4d10be2a326a6cad316922efc5e78bcd2a062f145de85d30cd64604b2a88c71b1a2a94406840f144628bc72b9111246216da42fc105008e48cc274856f10be130c14080190449338eaef86251de12a3685986e7151a30a45f08b8d177632d61978e82951b2a34197951c951b2eac5dc966b175122667418b8c8d8f226417d88790c4a209c09b912311421b1c7ba837f15191b1e09b88a10c4a17ec36385c901be1e4c291865d02ba32d46048b2116b22f0c6058bd529ce121cad684052cb62a9454f8549138a27646a64cb5996a2f345de965507962a9451189c51c9e2de41bf8a8927420d1a65ac10506fe338c6148be1243622e2363d5a5196a54cca8481052b7e1b1c373965515a62d245df8b111722202c4068aa51552174c33591810eaa550a891c2fb0c4a448c5e38c1d18062f64b1e964b21924dd2891c5ed224559beb2a8d9b1c9d4de66148bdf2bc64de2891c2fb10f218948918cb52b4b30246008be52b2e539c373857d248132d6ad28bbf179e2ef43358f95196956961978f9521661b9ca8ed33317de538c5ef924f17154cceb2a8aa512fe15f49998bd0996b493c5bc489985f621e431281372b4a0dec1be88991eea54742e384a3020a2f149d08b9116f21b9c3aa8cb4ac6b1b9c3aa9634aa3b2a24a858c092a3a2f0aad2c879114255c41918f75224717b44138fbd15a62d245df8bcf179a2f14aa98bc29f7b21e40824a8d978e306c60e8c0317b258f45c28a8d1256448a671c41519c62e2c5ef90c91771338e20a965519c62a7a778d64b1f7a17442fc8ef09f7b56946144ef19f7a2fbca718b8b17be) (ReplayFast.packedGroup 6 0xe246464b0f8d0a2c3ab38c689253541e62859078a52f142c94b4059858e016211bcc67127e310c11b891aacdb28b433680f1218954866038bed0afa595c612832f16d22cc45798c1f207650bc5168a4b14c22ac44c0895d19a633d463d901b103a59ac613963b1b1a231c40695210c764172b35c90125465aac5785657865e18e49208aa0a6af0de49ab56018afa380435c86c30cda0712359c0970132112206cc6b32c020362b25c66d2c3b06ec35e42378ff608dc39a560181822fb42be8bb7065e306437795eb1382294c5ee83b5069242fc063887b2b97307c60c8b69166230c460887b72d010366060961701820364b1695cb27c9036660380d9176d1ace06086b32c2d56de43d8bc49b27201411d8d928d6758040608fe10182563c35980c1186d1ace0608c2b018204dc60c86ef176e0cbc5f6857d13f228b4af589c113de0ed45b48b3115e6209c1a48f3704aa031cb0e95b721da18dc19783b50692031c12a8f370afa2b841078207214a24fc4dd891b0146129c35985b6ac3b07fc5b48b31091a316c60887d90e41580606096012c2f2f2c5e18fdf177d580606096011fc1584e9209654ac03572c5d98bb9175618e4377857d2caa2a94aefca8912fd572e6e680d8ab4b37245f740d9865e30645f68c250afa03648c2558faa9e2f72860c32f21822f545e8866b2cf142ae2028ef521563a5a59fcc1d167e1d645d25569975e2ddc074805eaabf52f4a828beb170e52dc7395215978e2f0c5df9503242943062028ef521825202a83cbdb080a541a200cbf115f62ce45b88b8d17762f8460584011845554e7528362aa8b2e345dd90c917c1550eac78c02a90352045d54fd99fb2358c79540c190ea0302a8ec3492bd62702a85d2231e55539e4ba8146818321dc06053c7882a557c7539064996b2f845dd8c29179e302c65a8b8c9c9b162472652f789464bda9e0d24113854ea65508d9b243d4baeb0b85170c894b0671c8f2aa4e30dec7e94edd8bf23b7290ac66b199d45362fb9054a1ff0cd497550a18bee0ddc450509b9d42314282ac37f11413d3620294e69d6f31bc5bc4401876a0cbc2be85d3038603348648dfd21de100c20089c1139235dc6b68a4f13e23d342248c43060a4292750d0171561399606c8dfe9a9b2a9454f8ce11d6e43c49754d039a065952127cefb11c503669758aa4818304dc06c80c11836304c373824f26aa17a42518d4d1212441443c88a117160bec1bd80cd174641d492f4d4d961e4d5425185e90b92304c60d8bcd026e165c5ef8c2918425a5cae58a968b2f24142bc90ff1141093e0608c1b01b204dc2cb824f1212304c3738bcd278617cc61088a10ea20dc41bd8ea1177255145d189c120fd165e0608bef0afa306c60986e7179a036409b8597185234ec82a96009a7724142f988a1278239922cbc7e90183036409b90a1018217a42e48b0f0b2e2424882887911420dec8f9861d0c4a58722cbc0d901822c3c85093550bd2172469d8597181a426c5eb4b0f8bd2172458793549a772f1c81f8b0f91de2b322cbc0c101b217a42e480df2142165c60b8bd90f924da45528ea517b221e45448e488b2f030406c85e90b92037c850859711de2c3c35887c917c24da419a8d3b15492c3e6118aef165a2d945ed8fa705f60cd46a6477f90f22ed22cbc0c101b217a42e490a110f20bec9b892711f2a47cc30e86250b2d030685080d9026e03043bf8c0d178a303c48485f3049e228460a837106f65a623bfc0d90182428409b877f178e093c81f477f81b20304850877f161d441648485f706fa2282587c909026e17cc12788a1183a0dc41bd96708eff1b9c06c80c11212428409b85f311420dc41bd8a89049e531c3bf8873161e272c57c8b9e849f24242f988a106fa0dec024928f1be25a3c21392c108a613a42b680131bd1030606c80c117ce17cc6068bc517ae428406c824f11de426e60a96691676380a127d0a1181e303406c813711422f5c5e29215066a35ac1bf837517062ec463b8ea52299030685080d9026e03045e3903f177e2ef494788ef11b20bcc2f99105178e40fc47788a10dbe21e417d862527522a241e58a2706fe2de2060d0a10182305c5ec8be90afa1f24084d3c726d1030637380d92142030447794c70211030606080d90be6428409b88a106fe0ddc84d92710ea223643f6824e818342840608c1717b22fa45c287c90776229c5528ea51c95539e1dd832f1a51392e19a8e4aa98f541435890f0821321e417d95ad065e25fc552955881831b9c850810917d62d4458c8bd11bca2df43e483bb066a229cab58aa505f62714060920882131b9c85080d910f215f4ad68a8912fe2a2c4ee8aa51382531c94783fd05f60e641a48135019a18745c386250211531e2be8a8912fe2a945b187c918462f6c5c38c6f1769430e251856109c5428606c89052786430c06c8905026e42842f485c90af243fe9e086e30db606040d081daa143036486190ff026e42849e0c9050af2375c36d81272781428609b94c71ccb24142bc86e30db606040ed808d0116428473254c7920a4a3c64b8817222b10bc0d18d0ea1ff17cc06c50c381b2241409b8fd281b303643f480d9218623c446e83fd21fe531c1b8837b06fa4ea488a965d2c3e532431c87c9175e59145cc5115a7522a2488a8b13154a2714752966d200a))))) (q (q (q (ReplayFast.packedGroup 6 0x233a4cbc68b0d0e1a2432f86cb121245e44cb919323163e543c28f62a3171e448c5519392124414938918b87820cbc19f8a0d21e234dcae04997865e531c54589f9153e2ac45508ceb0142265c32087c9165a2bbc5b2951b184545e6365915ba1ae1e2c2f9857925a2217e024932e8d970cbc3658b5117e22b6c58c8bd117de4f5420283b50c82190c8468ab3156227144bf8d2713b6160c2c0859522b60e5c1a6894303ce2482365c57d065e0cfc42f8a8b13f22a7c5588b632c661ed46e586cb2af1372e482878b0af2372a84bcdfd170504fe09f887720893a5674a8f2a9a9b241c1bd83231f9e1aa40d88fa09a0721b419f85d30c7259546819179154a00945118a2f1ea616da671d0b924022944741937e827f04fc5f48bc7180635342c7c875183504fe06c865f067e04fc671858f212e2fc45f587f7118e2ac469396852059425e2c790970b1e338c32f918b067e4304082518b865e15f4a5e89f9145a557c3f7906120ad163e478869f0d3a338c32f858f177e2f245e193fd0ba6109c46d82e723160df423881b510ea2f0c5e6963f0f7244e4452518b96f221d45e6963f0f723c9e90f8d9b1149163e671869d0d3e23c432f918b06fa4854549842711b60b9c238846b036a0ecc43a8beb17ca2fbca5a87b9115a595c8c98aa50b1e21dc7068f2717cd485643a857d065e48546028c0907824f0290acd4d0fd1462e32f8875297a0cbc90a8bef296a2df41e0918aa42b15f490a8dc7171548562be832f13f228b46a691ca99c721d432f8ce3177e2f0cb1f8e8d21ae2de2671cce321af0df42fc835e99c721d432f8ce321ad43de90f8b8ca1af435c5f88bef2c4624bc59b50d7a1ae2e0460483c1103d435e1978d4d15ee2db459a8c292bd24e326a6c57d2cad338ea5e865f0d3a1a7c47c8a9319c6294247cc427080323b4b3b413f81b2100409f8e648803036447c833f1a9a041420090c18bf2011c3c890010d5206bc0d28f848d971b2c86b4401867e1004a8387f7218143b62ca834891f3036409f88f91cc9425e5e7833f15124852732c875179923e606c813f0cbe0cfc6a681051cca217c47c8f9490bf2f7c5f7885f1851399643a93791811353606c813f0fd1338e2be8dc68e270ed41978dfd15c22dd209fc8a30e2604fc32f8877065e228c19f93b31a9a54142be858316a252d4b118b1917ca2f9c6f28aa90f92338cab58a4f0b1e59826a6c32f2cae2a2c6028c01153e313a669c52b0af504fe451813f0e27540c5de963f065a399209fc13f11460cbc6a68877109504fe43b813e86d7161c2538f3a827f23b419788a3067e212c5528a9f138a25fc2be94b517ca2f445f3933315c23e54b5240d98182306437780c1027e304443d80c117960cbc5f6857d184a2a2c54f80d906d5186e18e821b26ad0dae19f90f681b3036430d890b01822f2c1978bed0afa2a2c4e083c10e2504fe30d80d901822f2c1978bed0afa306409b813f0c920dac30c84ef183e30643f7932b148f29d44ae436b8c92240c2be966b12fe309c30c8a73100213bc2bc87a90dc21ed4460845f10d504fe37c832f17da15f460c8b3116d22bcc61283c1151621cc4ae89f914a62a7c78f89b714ca28b484b8c1f18621f24a8b87cd0e1622b4321859918ce5a046698a4701de0dac11d8d23027e310a84bcbed0afa2a2c4e0890b0e2754446fe8b888c37030460c86ef0e26030487680d90e2603045e58bdd17da15f484b861aa51b17d40e786de8c37307c3248bcb18321edcb4e861b080a309a84bc649076a0cbc2be88ff151627042bc8dfd212e1b6a389c0c118321bbc389453b8a9214ec41e4fc98bea15e47e447fb927e4a3448d471381822f740608bcb184a0cbc5f6857d15162a7c54887128807100c74b471381822f2c5f680d9067e1c4c61384052aed1c4e60f83b50afa0cbc5458a9f1a7218944e08dfd171215e42fa871281b3030460c86ef018230ac5e587fb01b136862ba8da0aa3f2cc45b48af3103a547ab4cc0cf0c76168aa8fd05d16b51fee6038bed0afa30645b48af32cae3094af58a53143e547c413903b14c221ec6188c112c521feab36c7f720c158a680d87cd18ce4294a90c0cf0b451fee2be8b3116d228b4b368cd30ff6310a3e6c7cd041e32ba3fdc7fb04761cd2a8fcc0717da15f4b2b8c25065e307cb358c272c76418489987292a4103660608bcb067e03622a1c57f0a850f5e2e983d69a530f2c69452678ba6499a4a0c80912810e3e3dc838e8bb31edc2ec496192c2089292cc32d24b152c63ac951e90b715fc42d4ac386662b0a96bc36501e203bca5851538eaa4b5a828d05122a50f9e3e683e68a8700842a142bb8ba60aea4a8d0fd12a1499e6979266a19b468486651c181364702815c8c32055002e01a800aa61b02649864f53806e3d4aa96c3172a594c1ea5e962892c32a544b04d7d895235f254ed30715395a3e3a896a689c31d44270471781321c5a935c02324d5092625f8248a7cf10849f3525d802649729cdc8f727354f0e48393c28a0b4dc428253018c764c0297ec5d325f93bb619f8eeca48f004c923567b91ce41ca118c75504613a1e2f08e86a2e34dc48b853b98c4e4ee2879c69921e546fe48591be99671dd46595679865a3922561c583158559ce34a968eab7b0c74ade55238fc2548aaf2c32f2bc94e962bc93a4991b) (ReplayFast.packedGroup 6 0x306c5dc8c1315ee30a4a718b6d166a3084b4b83d7171603b45d187912d0b430473f43d7865a15f40168a2d146a35dc4b983d6acef174c31c8e71143e288c6708aa5114a55e4b36c66b20ed24d66018c17183a306cb0f89349c17382c6a3566b865a333a95aca2312fe168419c83372569588e614916f2c4559863df8afe8e531ca472f5463981a2f5c5cd8c130eb2518ab23c3391241297e52f8c1c921f30346078c1517361d64487562988aa2332636c57d18d9588e60d8bdf182630a475c8ba286a721e41a94e8185d209e252fcbe11852308c5d295790fde1d64a588a5f1d0157fe53688ed2546531c549556ba22241248c1956a9ebb29b447692a325223d7485c55c1a4320a6251bca3718510bfe20382ff088d536625394d8841324dc49f80430412098aabbc1b51db955ae1989042aabf2e1c53688ed2546531c528551f880e48c2a8dc14d07611b2e19686cb090d541e5da8a6d11da4a8c8aa94c78d3e52e621688dca81b2e049fdc32d1bf911962328290a7bb070c36088370892111c1e383c9081e591a1a9c87706a53b162b2863d0d723b149704f5d8d3e2372076cf5d0ea2174c33586e70afa3c4425384a91c1a288c5178e6d0f9a42d4b14969900be08c48cc8943188603b449041bf8c7606fc35e53d78afa462a9d9d00d16814c8e52a8ce92c51470e8e186c486a721d41a94cf3944625b44e292f495330bfc41d435386a62a645d58baf17522ec45dc8bb3176a1d4431c85d3159e2c345a293dd273a50344ab47ad8ac61fbc3a886e70ba615f4621908f136227ec06793012d3233cc83c8a1f0f5a32c49098c62a28b10ac92a842d00264512948c42b085a42e254cc35311062a645f78c0918362f7c57b8b3516da1fa4a179697184215f42e986e71852538c3a893011e22129c3a886e7118e2acc7068a231cae25fc3e6901b2645483e6538fe695332a645f38bd7299215f46ff8aa5065a41144bf4a9986a62a64a5a8be917ca2f445f58dff0dce1f243a88aa5154e31049078e0d14462a142468b951a96393c3c881ff16fa17e4023837f05024a442764a9986a64ecc5948b6118062f64b0f8c17079637fc3e48a99154a288c4e28b5f037a3b029d9c57d06a64f5c5ea8b15169a4ecc5ed85d306661f243a894b9154a383451196992d014f5e373857d27ae30146718c4ea7af1b9c2be8639278116267368ea5065a38b44bf85870b1248c449087330ff2253a243c32d0816121a9e0cdff19c7462c552435390ea338c17d904506a64e3660590f118523fa431c8359865a4eaa1a9c35317de302460d8bdf15ee2cd45b694e308160cb49c6435386a652d45f48bd11bfe39ac1ac43538afa0cb48228a8b13f22a7c55894b90f7e0d4a0efc1df02fe4a127f5c08b02a6187431185231fae187c1d793fb0a01338e17d88751106485453688ed0fd24a8c9e0869f001e004c0088039065a338c7f5878b0bf24dea9e0c8ed14da237492a842d208a003c0098a93065a28fc2d8857d0f7e4eaa9d7d54117cd4de62fb9330a4e358145eb5215a42a3064377921524e2309c5e5963b17da15f482c5271a4e2485402d8bb717da2f2c43f8c1910fa0cd460886e726f24d7e47a935f254638f4b559676a6f3309460393af183d4d7e47a95ff11b91aee27381b50ac21aea938d21518321bbc90a8c2b00b649c45e55333850209f4171824aa4e32f745f6857d180e2edc60c8b3116d22bcc43e942b184a0eec2c786391a7219a43368aa51552288cb548a4f16be406c738833d0676124c48e89231432310c4b1968f0ad21b0c0e181c101a1485602d82faa0c32acc517805e92bf52c45c94715990e318a2c7c5d30c7215f469c8aa51552288c517897f149e34f45af8e712376460c19e833b25f61af448d81c312be034206cc7511eb6297c70c405b81b204fc60c8bcb0b1e1c543778689184e016c5f68c190d12309c3458687155a15f432f90612cda307a830c57d20762ac418d8f670fda4d7a38ac13f01b2163c3448bcb17da15f460c865f0dde309c38a8bdc8b1f04fc60c86ef0b1d340e6038bcb1a0630922c7c13f1856301c5e5832f17da15f460c80d90cbe163c90a8c27207626045459133156233d45299061114615f4b4c84a9285e406ca8f872926bd41868308c06a42b0cbc5f6865f0d3a38f4b55921510f64af46188c1f18220b2c2be8c1916622da4579898115163cec67a898d14a612a4b4c90c52c52310c07695caa42b2fb42be9061acae30922c7c13f180e2fb45e580d918322f741978b3116d22bcc32f83ff271904fe06c813f0b1e41843778bc6a0c31a2434390610dde307448485f322b628347b4c37b1ed1418643a86890cbe1bbc60e8bd9183658f49eb88cb1562276c82ec79d29651b2e00592868b1f036409f86890d0e197c3658be9178e30742be903b156248542c78be90afa456c5e383c1183a0cbc5458a9f20762ac45b08aeb1652305c0509061115233ac8d688cb0a361ff482e5215a11a2f627b1c78d20a91b2e06c813f0d121a1c345865f0d962f3c9fe8f632a06456c5e487f723b7231c8c9cab323170cb44bf4f63979e21d45de8bcd1ec62f243fb88c7156245e66938a909ec72ef45e68dcb0f6a313454f8ce111a11b2e43a86ca932f17cc8ed46cb865e036409f86890d0e1a2c32f86cb132e2fbc614857d13f22ac48ad96972bd2)) (q (ReplayFast.packedGroup 6 0xf7406e4b2f97720cb45dc8eb11715210e125827e83bf02340458153010a0c4414c8523165d02ce06481df0182197c43a82fb10f221dc42185f10166542408295331eea56fc5de86e7206902ce06481df0182197c43c887510862a2443b82fb0d361a5c059837f278e212c8fe53c7954a2a7c7528ce11e8258cc90d93c6a3fb30a4af1916f26fe38ec18c91fca78f0c6497f91fd84524fb2421ccb52cbe210c7a08ab11a4e418e31c965483bf077c43a887910ee418c32f91fd2c46550c59f892f195547f6aa38c28a0c721d443b887905f603242f681df0b8e588caa184a32a8e32ac5528e6d23f62f648318b92a3f7411481a4cf3925e4be2655c63919551b1eaf883ae8a4321ac43082e70649077e05980c910f214846058875185247f436386970d36077a290c877019202cc43c824d110621d417d91fd0cbe1a5c34d81df1086148460d8af7285e2e2c5ef8b6d166a33cc6a341df8bda21e41bf8047117e0c640ef93ed1f0a04cc17480f723f6036a8fec8750bda21e48fe93770b8e17241bf8feb096203dc6658fef063208fc9f645218c724f1c5ec852117ad4f1e31c96611ea134d67f780fd1a694c1e54f8ce1167d4be645488a722eb1efca645147ab16188a81ac32d0796102c6898d271aee27e487688a89957503c6554f519706496c5d846c78d8e2eea59fcd4729da232a533c5c70b924c1c25a93fe90872b8c5908b5917aa30245c08baf08160cb4694457b85d20bbc1d443538bc2070c3608837088d042e27584e90a4e15ea059c0b306a6042c59f8c22821702cc1a9887710f2299ca9981051eea451c5c840b386a6030432f80c90bda21e4544950725f208dcaa08ab3138a3a94736810b0166210c85940b386a621e4a8382370182197c05948439512210c54b84a30b96037c1b290652bf908de5e7921b2a8a302a059ca892a822acc4e280b302172f0c5ea8b81175e0ed46fe40b3aa822ae44998ab7149e2ac44ed8ab30df24be412685fb08aa210c4e28a89016617845bc8b7b16ee0ed46678591069102ce4b6810b138a2a240598237177a2c545d493c72d46105471d90cb1bfa038411c891b077a26441094237837e549c4b6810b1d4a2a240e191670d82158c11b841522ea111c5868dd123fd08de0e186c10ac6459c0df952712da042c7368ea5138a2a245888ba72d423ac49ee90cb0dde102c6e880e11ea208da059c96d02163a945448b7916f62ddc5828415076a3d64802967925f6432c66780ad016608e481a5541ac362cdcafe88ccaa0f3e5443a8912a89f513c60d484390862f62935ca710f6e328c657828724d627e2533c1051779210eb1e8b85176643245e34353819217b443a80c910ee22c47918a672c46210c32f835314bd4ffe8f993938c464e4c30e4843921e21e4421954694cf21d443b8f23122603241268f9510f20bec8fe865f14ce00dc9ff8c290d8f0cb436353ff91620d4c9ff8c1317be2bdc5b68b8b19e72acc2f08cf2a3fb17249bb968723f94e5e5dc8bdf1842520c5d14ffd88aa4ffc5598ab51cda2a149cb8ffd17b1299e822824d2a0e30745f08c1518162bec59c8b7118462e343f7875110f21ccc5dd8a6114ce33a46bb897125e9541e12693ff15662adc55c8a2312da27147368a4f126621e422a90452a0e550439e8a97006a2f6c6028b6515de2ed497a8b86aa832bac5948b6118062f645c28bb325eb178497a5507981a2b9c5928bd71802303c5d88b830e6617849ee4ffd982e2e7471cc7b71eb5210e4218bd917522e4c7fe95f69087102c2e480df1c7238ac42183689c73115471c53ffac52351ca7653078b8e172424491f30c45499e1618226a3fb17249bb8feb01f939ae16383fa86a7391c54f8ce127fd0326441921506a603245f48e6b11e21094aff88dd10ea531c46d8beb0d3a52d45f7882105ce3b245528e6d29622e541bd8f9508e211ac0bf81dc9cd70bec0648be517e20d4c8fe887517de52d45f4887717ce1b9c58c8b5115b639ac3df940f1ff62a945538a9f0ce219bc51189c514ea338486b87ab11922df416b80cd1c02310c96a90fca3fb032443b8be717e22fa443a9540926b461c45440ed98ae3802064c87906a603b443a8907104e220c90a80c9084a23e495188dd2a0e531c9bf865f240218e474690d72abd032643b8875208a03246018bb3181a306c3df893481930d4c076887510ee220c90a8389208a15f49338baf15c62d646008c0b1812550c40092d1065a174480b895d10e62a2c4e78a2d14ea272c50f90d7193e4c1c5c0850b01d239cc6fe8c77019247b42de83d123f9499e2be90452cda18e49338bbb065a2a2c50f90d721ed499e2be90d724ce2004b3b5267968a2c345dd9569145a28bc6748d2724cd59de8c98e5eacdb2ee46098af729c6435cb3640ed90f221dc1a98883242a0e2407688f1084a237446d865f0d3a208416582ed10ea15f4b3b8c03175e2c845ac8c01180a30244f5832d1732405c7ca8a2d297a472ab3bc8b111e2109446e865f208a10e4b3b82fb0fd20ea41d986390ba615f44578aa51552288c5178a4f2d32487c8dd90c50b6e1af40c684a922d559de5d98935183559b65b683d7171524d619693ac81db21dc8228875116224d479180ed275a59dc31c88a5154a2a7c7068ce12cda2eec60a8c23068a1d4438640ed90ee3c8c44192150712) (ReplayFast.packedGroup 6 0x4f1a44ad4790b8e2254282445188a25a2a2cbc597011e023443b80c10ef212dc6ea8551115e21d476d8a5f003232846f4940a94bf4db462448af8b2e03043bc80c90c31225e1838aae8d5f0cb45d84597818221d443c8edb1fd61de42cb8fd70752561428282972609165e06087790012053443a88791fd63b6cac2850526f212cc01f83a908a24f2a282c74b0e8a0bc4411445b8ef63e6a1d2d47516010be617c8c0a87431d1c12281fb29a65072195d4b7286a2ed2154c6e9226509ce5f38c15298645ea09fc74b267a1d12064c5570aa61d12060c0c9027e2c3c4778689251e0304924842b085a21d417d887910ee1fa41118f5d25460f2c96292a905520cb46d387bf153644fa111c13f0fd221dc43c82fb10ea032434480c107124a3c21688ef11b232642159249161e17ccafc82730ada155c36d86e30fc6188c3128a4502aa0e94a5683a129ee488419582c903fe088c00c84a109c61d3c2298bd9162a2d345c98bd713d62f6a229c3cb08a509ce216842b1996003c13992210551114e4589045115e39f428242a9885a10ac1fe915525224dfc54992eb14a109ce216842b07fa455492a92910026003c954937f227e551400d413f8192220c17d8273027e1a14060427390ee21e443a80c904e61a142f485c90552114c4849377278657e466584210d5d114e06482730d0a17a42e4887708a61e2c2cb445384e603242f4868526ee17241548ccb26aa12c443b887905f621d422983fd295e0b94533845b0e331e441bf935288a71a142e482a919963b6c9e38659208a0a5c1d48453076608fc282962314be40d4aa042a982a606b4004427390ee21e417d8875019209cc48482a90cbe1a1c34585f322b649747b6885f112e4f9c1d994430c8e1b940ec8f26855309cc0648909071221dc43c88750be63da49e195f90d5e108c21082a924b91abea2180091db60ea40a9814d0cb21f8c357427390ee21e443a80c90e32241469d86870d1617cc3c5857911424cbc9ee82730702049c4cb90f9148909ce3c593dd04e534ee38c887701921e2c69d4da7920a1e348a6471990ea21dc43c82fb208a0cb438c90f118462f8460a917718511c6682291fd0afa369c4bf8e8115661c62910c047227b0dfc0be445b88b6297a229d13d07520ec415f9328855315b436d86e308a618940ec88a10e9e22c4154839290bf24242f98f69220a217a7b6c5730d9e510c189928500d51abe54a806b1fc64884b3e86af24b93c9e9d791fd103e31be7ba8b8a85530124154959d23fa3c9c7ba42a998363084154848d1ed909ce3c58f9504e631bc434886b05da39ae91b8e6b07514f7656293dd0869557e37787aaaa8f30a46098c2117be17645d1554587960c1c1198aaeaa87306c6148bb917465a5c19693ff846638ea975c3cb24b1470e5f78af718522db45ef8bb917164ffc79585d707920f1c4e78ce925d651ea22dc8b108aa470c4648ab1156a349c54288a72a9a55041e5845b17695506b028bd8a387306c6098c2117be2ee48e18ba29b4f2f7c5dc91931b4d4ffe5ef840b27fd1abe2b684af0d5e5782a99cbd11d122dea673cce71765546ea8d8450aa4f15c434388690642115c52286e0aa1b3e743ed4f7b9ef6232aa84c40b11190c9619282b5057e0ea2a83ca451fc9518e2be89f9139e4a1c1b380e916f5513e045808f05da4cf41d883a904f6053422853ff97de2ee492c8b8aa7bb0b9443453af97e22eec40f8b8ca6f331f414b82931fca021a637d0b926fe2a4ca388a5118de4552189c3132b9149c61be81d926f147f69d78be89eeb2e145c386b117053a06a76941708163a02767d27117b13a063588bd69c432b642224da788aa369a589c32d126914164589463181d032606480b30d320304924887510f214141af88ed0bda574446e45058d3217b428243e7a49a31fa1afc08d1fd502ce06480b306be030434b869b05f621e443b85ed07ce4b447ba95bf020a2e44ac68bc487cf17b443b887905f621d432f888324ba54343c8831707ce3074a27892f2c310f9ea868f23162658dc1f38ab11a4e3884a17875118412c4e1968bcf184630a460a83c10c722c4c5528e0d138a352c6fe81ff26ae2e321f3d50d065a3c8cb1b8ab31562383451189c51cda349c710942f18420f9c54b80470946042a710c639207e2c4cb0a43e795ee50bc5e68b6d166a30845c586e70bc20334710801d07ce5a021c9cbb317762ee41c98bb09a6b03341a6435f81660324441835f10ea17b49ff865f0d2e1a6c17d887910ee3b3c48390d70f1601248fe8d3500220a5c210831b0752510c1ed8e811f4547f634d8697002e0554007937b0d8e17148fe4ecfaa860e2445893dd0c72567476788a4a7ff03242f6887506be0e24059888314ce171c2e490d701f221dc25184b509625a1c6659045116259f4210829707520ecc1ec83db044e0beca37822927ba56744538455154a3834736873d181a305c4aa8b9ca7bb306c614942f2b1a2e8a679ccf3118d31a65738b2516ba31a29e3c03f0076173a740c2271fe90d7e43c80c9016621d41bd8877278e1a5c34d85ed0f220d7c32c925d08420c5c9ee8e81052e08fc89e4e819a6a055490c83b1044a3a029eec04726ae09fc54a81f728360ea29e3c877019202cc43a837b0bda1e449bb835f0b9239fc8f980090846108492e51fd817a))) (q (q (ReplayFast.packedGroup 6 0x1272679c42b27e9207e060881f0012004440c8dd4903f002406084bd87b612f458793f5002512f640c84bd0e89185e060877900124a3c060868911de361c215925500263b8a122cd3b1fae4e62113cc6b1fad00260608227048a185c004868b0d36054c0d8877310f23f5443a865f1cd60e8421d87ed10ee0ecc86b93af19e6207a735c08b1eb9399e6fa80108c2f089c06082450ee6241c0048fd5027e185c25c86a88c2f3f5430b80111e4d185e409831b1bce3e8c36795c889973b4c4634245801209140d880c11db6022c04688231f35091643a80c10ef203040048fd5161e56141748e7f027e089c43c8e672d1609141d883a910ee185430b94430fc6499c1bd84cb04fd399e06080091faa3a02113c0090182089c3b988751faa39ac00c8df500221a2c0a9843b10f23f5c69d8e669edb102c5ef4e6b818200241138e6b01163db2735c77310f23f5443a8b0f1cd60f6c0078f8b85d233da735c7731faa2c3c00b80131f16204c1748e7f120a21dc73588629fab15642ae8744844f21d41134f9b8ef20e82228cbeb2a0a16da113c2270012030443c8edb0ef2114404581b110460e82228cb0f00225a2c14b951b08a13b6e06087791db53e2e3549479027d3dde45487c92a993b6e76d8227001203042828f7701162ccc1748b0f19ee51e27bbc0c1044e0024ac28f6d82a606c47aed5c107613c9e345873f1dc7003c1ed4edb8182089c004868b1d032c3c09f958505d233dc9824e7f85ce0b8c3a342e985d20bb43a34227818200242ae9260821b021c04288230ef25072004c0090182089c0868773120a20442b880c910d221841608a450c312c065f38f2b170525865f88bbb1e562e3238cd39718250a4e0938048821b03043bc80c10012089c0868877003210cc06482410c3237a42b68b00821b03040048227011e21d41498e7f0eda1f8c08687192a6a0554311855712c139fe06080c90c46055404484bd0e8a154473ed105121217cc2758f6900910a4e14988498ef20302149c00910ea030411388790a6a023c04683890bf610cc06486190c4629140aa80891cfa11d425e848b0e8a154412387450fda0a743128101091a08a435682fb10ee17cc2759221052621241e5954d17c22f44374832d28c50d167068711068a25fa149c8b1008e21244548aa5154e2a7c7068a23138a29d46708293193e1ba4a1d8711040e2cbc99b902b05ae067414889b51362284427c804f08162c546214b2fa1ee2fc2149c6af212d089e06082270ee60a4c00c8df500220afe0a993928527002406082270ee60d7c1ed9507057e0a4c1888f3f09124e92149c77301160a4c58783a886570cb462b42bf8182089c3b9800906be0cac1ed9507120a0afc02c8f7688a307dc0fc8747112a0ea2113cb2f001203043bc80192726054c0088245052e5a2c43b887910ea141458783a105ce0ea422882c31212089c1bd827f09aa2282228c0191a76140430c86230c96054c2284e7da8f24d52597c0c10ef22cba2cbc59718512cbe060850506be4c12424cc2917be102c8e1459797be102caa3435f82aa212463e400981820d7c3b98b2f1bea002404685969b7b1d0c4324d3b80ce3f5269acc090ba62fba597c0c106be1dcc004881101921d1431184bd2cb100261af8875001203043b98b2e98932eec60a86e92719127630f865d0532061c9a7435f90ea12741af80c110ee1de49b69391018210cc1208b00988f0a541d7449d86be023c060849d0aae03244b0c5532add12761af80c110ea1864311861f029a0554035808912c2127425e848a909321247714b2f961e108c43c8fea86bf0024060835f08461084ac2435f81821de443a800901822c3c43c835e961f04fc6bf8c990e8d225617988228be31fc43db86e901fb1ea48e688c88013002406087731b7a03f22cbc8111ba903f6060877301fa165c43a8edb01821dcc1ed832b0c3e077c259813e81fb03043b980fd0b2f37d479a801081fb21d476d80c10ee60f6c19580fd09120c443118813029a1d1c32e82e30a6214a443243db807a00fc3a5432b8c3218740a9813f091200fa07ec8750c3e03043b9874b0e8a204c99e829902a621e47eb83ac8013030443a8edb065603f40608597065621e443b85f10012054cac2968b052e09141d483db199a089a2f8c0c110ea0cac76d8894865703042cb88751db617c4195887712c22c3c3bc8432961f00646f48f8b0482510c2948b01896e502a4b0c0c12a6a4db438cc4bd188d0cae2f880c10b2e2c043bc80c110ea187c43b88b10c4a14141d0874310460b9c7fa82ed03fe0ea41d983d9044e0bec38c94bd0656207c4528aa51446271458785a312c203345c64b0f90e215f469a8b7c9603030443a8edb2a6a1de4259850494bf0dec121831704f117c62cb80c10be2297c30c4a67982630845d195d51771297e0478557019213ec2a9877b28864ce43a64961903e270c5528a9f144627145178ce119f625845f294b516fa38045d549618cd65034ab4481fa9c62fbc5c5881f177117c62cb887518fa030444186190c3a13bc0a9958526f217c4a9a850110f20ea4b45806910ee0ecc0ff822712c21dec3f68e7f0656299c52f932b1829297e9958a5e94cf29cc53a89c5154e55645974a5fa9ea50ba2f8d3791fca0f6c1d440fd811a13042e385cf0be203f2457c0130022) (ReplayFast.packedGroup 6 0xbd631c8c1917da2da45988af31bfe2a945548a2f2d52293c17a917a8b1f1a6461b45259c3a2f9a17ac4a709520ccc19892311236592c0dd8a170c6e44ea122c69918560e8440b869f0d3a197c17a86f90ed637d458792bd10fe3a041229617151222245f68bdd176e340c6d942f58d3230ac1d0865f05ea21f4ab78df51d0214948258c2b067e22246038bed17ba30945e586e90b1d149640b842b02aa33dc1d582e1264e15d443280590a4a4d0a17ac3a10d3a1a6432f956f1bea3a0412282f51856205c5448d792242563c79886e91b653cc6a978bec9b6715f46d94d79979623566e48bbe85eb37d418c824305ea560c1c2947c85eb205c54a822505ea0b1446a8862848b005c2158155257a091436343a18d320e84060849d10ee4a443a78d7910f2303c3748bc9180a2fac2e98bdb2a0a4c026bcc6990742030443b9291093a21e4a29874f0cbe4fe4798881b1af1514e5e293f90ebe2e42948c3a110ee1274060869925223014a828beb17b62f242e988790ef2303c3748beb2603206c32f8bb5065e36ca948c3a1093a030434c8879252136d67528a2f1b6a0d8a948c81b26023b14798d3a11e622eac5e88be725222e52798c5d31e6230029d0cbc30ba62efa980c81b0cbe1de49d093f91af116e62be85b89af32a246bc8bd10afa4c026bcc3ff28a62eac5f38d791729514e1ff857d1b661ba43a38bb1160e08a41da8aae9b670ffc79d887309463c7c6d98748a7431de440d865f177a2efc5d38bc50dd21edc9fc93a117221c341838a5314ba35b44d6825d04523bfc3a453f990363b12980ca8928a62ea2762c24327f10e861d08ec526024c6e43f8c30a6033b1498083a110fe197c60c869918562fb460f87151a4e301c608940f10fa3092980d30110fe0e82980c6992bca3b161d086991856197c40d8ec526362f2c60f8bed0afa21fc60893010dd21d7c5d0960b094654a45f65301a6361a641d08ec51796307c60887b70dd22fb45ee8c07103630ac32f8f8b8afa2da4598833513022a2c79d9203131a293c52984a329a6124c86292fb0e1a582c07792dd17413b1640d842b11b621f448b43a18d3230ac32f83a11f162bcc5988c1f180e2edc5f68bdd183248542be86ef26021d44ae587b90c722a449d68ec51d7e2a941998331145e460c82155cba85a30c2980c389183e30643f786ef0cbe1a645f693010afa0b2c2fd8f110e2a349ca838a9110f6309238ac7ef0afa1bbc78884a709522da45798a2d14c21c548625507983e30443db8c190fde2da45798a5514e2572c40e8e430002015c4a38a13136a0a44a834f8b8d32575434c83a11f161d5c5f48fdf1805579661595e19862221244bca0309550e8634c8c2b0cbe206c1d0931b183e2edc5e58bdd065e0ed4af08c11010208a41218ba107fe225aaf0cbed0afa206c3748ef31e762e84251960aa637206c34c869f0d3a4c6c0408d7f288a21ec48b531b9036588498d95d5980a3f7c5f5531b8e9e1d743b1931b173557265e486e92bd50e8640d86991856197c21588db122e21ec1d08c1f176e2fb45ee8c112baa2c9cae455d5903652bc5d055c992aa08341838a5314ba35b44d6825d1b6b08a42be8db50b6d0e86215869f0d3a3e2c3a783a09f171a64b1043a187423e2c74055078f5e541c6cc52e7a5ce11baae0d433110d567647a88d8ab1755143115585885a238aac1c24304f7011c13d556f8eea08b2a43c80f290d4ece9d98b44aad3011c99755478ec22e7a9cac7c91769104e5f78b8b272a2ee213cc38504f110465e58bb7183e2da45988af32b065794a3f83fd0822104c14788e312421fb44de894f0612158c41e55458aa612249c9524da49a06a44714db986f236e20abc06709fa02140ab53798856576a8ead37923a9327664e8c9eaa831ea464e9558aa6b1ee45538a751fcd546e6108bb507822f220dcc1b9211d541e29f9296a9a7145c28886b8a95f1df498d54638dd2304a580cd6b160150d65da875d17610dae378836aa83b2f6460d947f178d0f0e1e1892b27b5503618f821905014f2e18f8281058a219214bc011052e49541d453af8d32093a0a8c15127254e668f985cea4c302349305397863a11a413382c8a71b2e845ee9483176d40964588d2714e24e3464f9024a71b30849958c12a6e723d49885355ac062f0a9a9cd2713b64d4c626956d17794d4e5e68e9717bd3c0e0e68f02a65330443df8c24a60b090ca4552eb9c1a1c34443820d176d4a465708ce512a94a1625984e2a4cf1e4c280939300ce4dba930c8e303524e4c311924989121d12127c819049d325e4078c969af30c1c10683b5065e35e291ac69d0d3e004a910c3cb1625461e1e592e1065a461a8e1ce0d1a9545de20492312469456e77d842f1afe4dca7ecc3ff179a2f7c6048b8b17723f645f750f9acce2f1a87bc69d1b0d3b4e3b98ed29feb23c434f93149d6f2e9c75b8bbc9fd70324244813e805b2efca81802d16f13f9601f803d010e208c3a4449d801212747ebc69f1f3710b479a4f2782a63b8e2168e6a9da7203ca0e449d81821de4004849d0d3a03041d08ed3001e10ac7c543a18022495440d83a09db710aca224ed38012127434e80c11d02004c1ed4e819036021c40fc4b30e89127630b8009018233cc24e8779103d1276060800919e600540aa8c7d001e188c40c84fb1e5a)) (q (ReplayFast.packedGroup 6 0x104600782a88743091478a82eb085a1044a6a887d05d610b420883a1185653cc4b782eb085a10443d6938c92df091478a82eb085a1044a6a82eb085a10441fe83a10f5a301c5ee8c110fea1ba43db887d17420c1c5988af3176e4bac92989f315060f1c1e48aec8f5b0bac216841107425882208c0d90efa37521f2c3a1183e551c60743a1964e47245d042eb90f60914471881906be3c5406c8f35055320645568013002257b496240d9811e0364060824527ea022c3bc8b0e852f2f7c19a93ad17a104866d98bc281b3091415487ad180e2fb406c8c2502424d7c60f842711c61ee49fa8c1925622a9c53a8fe709de188c09a87ed2abe2a7c4ec8a85154a39b437782e7011e022c99e94b11742048c5e590f313461e4c19a8287094602942e490cb0e6613542088f1d1861048e04586b70fda023c1af80872812128c9fb8c310e6504863d68bdd01b2301c6128639048a0aa414b842b179634e45558933153e27645528ea507762fb41fe83350732483409a8b890c4610ac5e582ef05e62f74045808f272655141d08cdf0b8e04dc8f881210246456c5d0429791ba238c40b891681b3091406c842707c903663d6829717962f741ff82450b620aa45f68c070116023c06c86b724ce17242f78b89219221fc5db40d997960ffc19a8c1f1662022c0478c110dd21edc1758c1918621fbc06c86b724ce337c2e484a30bde3b0c5c48a6114d2432452a8f1f06c608e493546b7802e5a22175c08b011e2dca14bc7ad048a0bac5db82a90d6e2f745f685b1180e0cb46448a2512de271c12a887b19e6307c60c87ef011e0d7c5b48b3115e6022c6088c310f6e520c97a968928122e249c98087094617bc09a82971d863cf42e483b314d2037c7608ac318b532261228cf30f5a0aa460c8bed0b6229946444e81866a0b7271ec5df178537d669389db05b933de1228cf685bb0eec16e4db398122f5460087bf28fd1eb6122808f0f5a33de61b8cf71111340e43d8c3099ef1744ae685c90962499a5b9d3f510360bbc1d092670972337a3d6c24508561eb46e68b72986b30d45f54b73ac562dca644c87b08563dcc3f6808f048a0d7c679808b208a30c439984a328112dce1228cf305eb373460142a9859609142fd85ab05520bd46448c19242a10ac3d683f88cdb3094377857d0c722da45988af318224ca4a0793ad154a0ce419b8a2f256a1c544a7923116e50fe66128c0716d22cc42d58c1f07f24d2495887b90cd219b4553892914ea284c94b8fe6994f30d46104c898b5630da501cc030eae30123d6c81711c51c5633692be85eb0aa42d58c2b048a4fd4679881b05de02044448c071796304461293290afa1ba431c93b6855321ec15485ab05ea485412285b12bc90bd612282a90b620bd435b8bd917aa2f747598bda8d6f10ac1f2c8eb11b90bd62d582a907ca0bd234fcd3d1406310a1f2c2a90b5630ac16582450bf61a7c60382eb176e21ec60c8c1f0fde2da45988af3071215f46188c110f6e0f94336866918864c8c54090b7107220ec18291ff0f5a5a6467a8a7687cb30c460c86ef183e1fbc1c4857d1e221adc38a42eb87ca0baa35bcce918625a64a83469f90f616ac15495e48b63205c64443b7a7025222175d1d526f231aa154c5ab185609149fa881b1e2a4c4c177808105522f5c5ee92a717b50aa62d5881b048a4fd4177808b19e60e84040857d07fa3c5461582cb0b620aa433686690d3e2bcc5988b691796307c6088c43066a0bac05290e91516287c4f7901b14050bae334866d05962cc45b4894f1276310c047881b05de02046088af305d60ff40458087161e1d3ca578ba1060e329c4f88a81088e05a435b919b076d329e1838b3115e615f4674901b140627cc4d38ea503fa392c0ff953894074a641dbd53723fe319c1db84428d3f023c045960d161d1a761db8c668743005c1d0874c855316c42d5824527ea0bbc78a881b19e630ac0408dcd1796307c60882a909461d24ad0874f0f6e3e2a154d3f519e62f2c19a881b05de02041548c108d331ba479d45b18b563f821d0c4891345091632f86990d3a1a7c12292351526003c9008011007215f401f85d307420304769801b194e4dfc2d88ec91d7e2aa42468a4f0ef2280a653c87507411db63b6813e9407420c27343a1848a1a7434f8e3d074248022c7cdc915250e8634f869d0d323f7c5494245848a0e8406088f126210e8612286990cbe17ec1d0858f18324854501935f07f330945f68c071856307c9a487b925622a945538d27145e29d438a917b1fce1d442548ca682ff11ac238944307da0b1c0bf83f8940723ac21383df07520bb446d43a18d3230ac122937310360e845f68beb254e22145f387630102090c5ca43a1848a4c4c9b9869918561a7c34e865f1b92307c6039349184a1ee431c88a5154a2aa47068a23145e293c73894d30d721af42b1816707423bfc09f45b989261d7c96e934c88030db418b824328f90e865b48b3115e61c8c3a7877d0ede2e84608934d0926082c96e893f014e280c25685b8848b0e8440b8245018210043b993cc85eb372490a4245848a1a6417a8c37242931565de95eb17510bd634c8245074230ac41382cb0cbe443c2c78b3116d2301c5f68bdd1832309437786390afa0bd45db887f1822503c5528aa9144628bc527901b22f61ae4b2584a918a9) (q (ReplayFast.packedGroup 6 0x3660ef8061093a030406c82451b0e055e009801102ad077e0ef8061093a0364478842e82af003c9c989a3001e055c28041df80c2030406c824511c62064007801300221de41ed411190ea0182065c98d0b7901864578c07019630940ef8061048a044411390f309de08b460c82bf183e4d7c75942bfaa6a4ac2116c11100c2077c1138cdf01be0914a038f7307fa22bc0658c251796301c9d78513183e4ac419a8aa51d4a1d341148360844f018425a811180c2091406c88af155a0fe47b987ed180e032c612863903be2f2c0888cdf21e603e45c4822710424d7c5ee94151a71089e2778c07184a18e43348513183e4ac43dc8aa5154e288c53a8c9f0f5221b4700942a822322bc0ef8bcb066a018412280d9155a0fe47b98c070196309431c8c8b10424d7c5ee8d3907760ffc54f89d9073204d4ac540cb83be018412280cb280e23644758eb2819722bc122806101b22ab41fc88dd11d62f747b98af11042307c3f688a303be301ca17818916622bcc65284b91712337c87985e10386037c8f984ef0c3a4cac3128c6b14e629dc53c829d12da293c49981110d860bfc06541df844e1be44578c071166309431c806101b209140ef935f17ba0d7c40a8f7307fa21fca158e551bfe2aac499844305ee08b455e8cde845b0afc2a9854d045a188c432814d0fb5077e4598061048a3ce40ef808d0aae156c45b41df848a3ce406c81df1041089e4578c111166018412288b526be0d7c04684b50d6e089a45ac8af11663094603940f154e29d403080d9048a3ce43f68c9f09de188c0a98155155a156ca0448b3915e301c03080d9048a22d443d88b2916f188c0aa94089167304460f87b718fa337c2e388b7155a17bc45948b781be340c5ee842d18fe054ca6380f90fda188c30e8d41171213bc45b8bb7075a3a1c14194dd12d531f615f84b519110afe26084bf057e2ab23eec7dd10c922be0308245115e317c2e344dd98b238aa14cc76b0e89089e11380152811089e06c8245011231f430f829909ba089c9a748af80c212d44574eb3a80e3b52459d40923e631f431188b30aae245267bc5e30bbe2e02652c0f921c1322e25c8060915f0d7c67b43f9835a06a4ac58cde873b003c457435f80c20364122835f191622ba0efc061048a03641af83f91ee619a41ce81532726187400c861f03bd0fe6216925500264f1a1cecccb194a337a175c0bf1f1d01ee119826080c330ac12282eb00c210e461b8c0700f648545e58513184a18e45f68c1f25622a945548a4f153e276451787b90afa2cc457985fb066a1c549d686e92856288c2be9699073901ee61b806105d617ec77f8c1926be30945f68c07183e4d241fc87b9256201ec5538a7509c23aca77fc24500c2109461b80d911c6206479a8aac9da74d5c0fb824a873b288c888959121961bdc1ce891b0aca260cb004de18dd24eb21d0c3a11ba936d63a1810a8d3f250c49f89210d3e03bc8f6439d9236248449f8979050e0ef40a3839c8a27203cace40619856018461b82eb180e2fb45ee8de1145a30643de86ef184a18e42fd8513176e21fc6da4eb38f72483a6dac6ef184a15f431c8b3115e63044336940f100a2a945538a23256a29d473d8a0f252e327a289cdff065a5aa45524061848a30ac1758c37180e2fb45ee8de1139e309431c866907fa018419f851317960eec69c8aa5153e288c4ec8e7117da2cc45798e4b066a0e641cb90cb02c202a4147905a80c30bac3918c3717da301c5ee8c250c7237844f889cf0afa2edc6ff8aa5153e27140308411179519a647188dd101e245a208c32f17ba57ac7a383ff0dd21bdc4cd4061985630dc1758c25180e18e45db8bdd1bfe2a94511911117da15f4b4c89c51caa09146f08a4b2c9627c44e78b6916622bcc208880f11c60ff419692ff1b6a3fe446280610cd242a26f0cc250c72349c6ff940f285536ce6018e1d1801322e793815300324e4a289c411048a203c471842d196512f6407944088230bac48b824511b2361c06c94c7097a1042175cc2b01b20914175851311d621ec68192152bc2236446e842919163912681c8eb255d144e17580d9048a2bb490a8513183e22d647394c71169144e1758aed242a2fb46158db3139e28b45308a81279e3064603857d0e2a091406c8827191214d45ee8b6916622bcc451832d0a2628a44e582551a061d44a174d038fde1eec6c9908f1886378441c45138a6a209c681857d2d320cb438a87ef0a263aca6d9cdb3279d3ace3f792d706c6000c00294d9047642a47368a830f7536ce60c8bed065a15f480b4c89904256145564aed9b9237345f247bd89522bb23ddc3050f79144e8d08d3d0afa1c542038c430a261eec82f4513a34234f441d88390a2647fa5b9c7ef04763c32175c0d9048a0bac47588dd1b0e10a45498dc92d552c9e80d8cf11c852b7640c944092df00dc0198add16311a7e4a5891b01de4b8a25ec00f00221dbc25e42eb90f6091478a82eb17d6372460f42eb85d6091412787231856036461b8af316622da46038aad17da2f746088bcb031215f419a86e90f6e260467a901b066a15f44bf8a731302263467a887312663c7c1ff836512de03bc3d587a9051a0a3c811869f15db19a48bd496f866a0ffc2be8fb322161a7a3d6d1d116310e863be926085d721ec175842d048a3c5406c83a11032) (ReplayFast.packedGroup 6 0x93c40c88e307fa23a461288f3183e1ee429a8b6916622bcc1b086e907431dbc60843618afa25fc4fc93ab13e62a0c4e786430c820c041b2929525e5093e040805b00c21a24556824f06c20fe46b4436181020e841b0935f17b90d861d0808100b62ab412794c717960cd45f6857d06c2306480b89cf00c21a2472588b517110e86040805b155a093ca638bcb066a15345f6857d06c23064377897f154a309460f83f51acd0d860408bed0afa016c556824f298e2f2c19a854d184a0184344872311b259cc4078bdd183e0eec3dc88a7154a2a7c55589c51d4a25fc49986e9082250a2127c05b01022ab403088f311ee23a460f8bdd184a1ee41278123026a054c334424f810201844748c2511e6307c3dc88f717ba2fb42be824f17964da4552836121fe30621b0c081049e2f2c391808100c223dc5ee88e9184a23cc60f87b926d22aac4998a9f154a3a944e28bed0afa104419a8bb712fe1ba4a13424f8102016c7eb8aac81030184344824f074202041b0940711b10d861d080610d12093c04090f7026e0f6c48a8dc9049e020487b8360922b2054a9388de87b70e840308689049e020487b907307b50206127805b00c21a240408d6907f20e722c7cb7927f62e9a0abc0610d12055a040c05b010201846e48a932ce62f42040c0810742093c2c780610d120f6c6e48bbf07760cd41ff891513e2111474e81b51bae2df248ac0610d1237d245ac1cf1bad163e04083a1049e016c030868911b2237440783fd1b922a4c5df8beb03460eec4e18889110e2a9455585d12b661d3c3b1875d1d4a24cc36f8b9517ce40147ff8a4504520bdc10d827a8743093c02d80610d12531c1d08d69116a23621d0c05b049e0e84a63858f254621622d9c7c50f8e250a289c0610d123fda1d0c5b5298e43dc2c7424f849e048c03088f300b61a242d9924d073a317cb4142a9896a144a127c2a900c223dc479808100b637245df8bd117d60eec3dc89c3154a3a941ed806111e62fac47b8bd11d3a2df45df86891d9a221c5ca874f0742093c4698a93066a51fc0e78e49026a037c0d942bf8f9e4792154c2a900c223cc15f88b78baa0d8215fc2a900c223cc6e48c3517d10aa6154805b11122064046806111e617545f59441057d0aa6030805b0d123e6c2c7408180b601843448081055235a446c83f9116b0e74459cc990aae574466f86230da717ac8f942a98102569402d80610d1259c432488dd0a9a32641548cdf2c9a155c66542a98552153402d887b0da64aa454992c5115f175470e46d380c21a2432496710aae18622aac5f50db50aa62a680612ce2016c34490f7055239122a6c0610d12237432493e8855301843448f150c9259c402d94c710f61554154408180c223cc47480810a99154e4d98a0f2b45020603086892102020216ec3b5217e1fea084c307045e45a4223408180c223a4ad2405b80c21a2404085b11122154c08486d317da306402d8bcb0afa1bbc5db8335151625fc54f89dd115e307c40b8ddd11be2f741fe82dc915f0cd43dc92a513864da45d083b317ba0c5c1b6842708d522466998d688da701843448081021216c409b86d290b337245f546d387b6205c46f82e51ec916d641383da8aa7018434480810b6204242a98c250b6a205c48a95a48b6b306c03086890b6a511c65345b1903623622a9c0610d1259c42d8881b2d39042604080610d1210ac46e408180c223cc47b88e90102154c6128c1f17ba1ee40918135021219a6a3f8bca82470184344861d2b161b4c2e341098aa601844798c1f11d230940408689085633cc7b98c190dde04245528e6d2962048c5d045538102018447488f711e6154c33485b3112201845e48bdb066a21644e78e491112037c2e88d5690b32f247d38d2713b62162448c7b911221bbc3ab88af14c23b0c62f84a32b9922be0308d2729ae593c27786252c9922460308689111250742e881352b16573242cc0610d122f247408bda8cd330842d98c3d183516ce03086892101154e03088f311ee23a43448cf30102154c60b88870e9e30c43ad8b9f10fe10ac7b982e71d3a2e1c023944e8aa730f403088f311ee23a43448cf3010210ac2a68f7305e20b9c2a9931b110d154e5ec8bb319ce0f2c74e8aa5170a271476088871d9a07fc3a7827b1739153660d8c3d1841144e030868919be5a442e340818102018447488f711e6144c5f68c19184a307c5ee857d0dde1ee42a68bcb066a49049b4454d8102144c60c806111e6307c3f788e9184a1ee43778689021227945528aa72d5229d419687a9176e13bc99386470c31144e040806111e60f6e6e48361a8922faa084c0610d123b244e1862507664752040c06111d223dc479868919e6206c9fa82ef010222c41af8bed179630945ee8c110afa04221afc8890baa2fac15fcc3b17cd0a5e0e68d5a81b32f0c9ac8ba680c3018443b80d8848b21645524121938a3b02088c3bb0b6624ac45540d980c2030412290db00c203043bc849d022203647fa82450242237446c880f0fda06a41fe822dab16188c3a584ef045240944e792ff05f5048603088ed048a04449c8936d116203647fa808d093a030414b9267272604d40cf822710f2224c4488a891f2604b4090822d28fe3f6214bc77909664efa116cbbf178a37845e6422797aa2ef45eb86e9052d077e19a86e92755))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x243205dc44d0efa011c05d84d8991f090c18b827e987f03d404284b329352cae08c844d0efa0de40239497023a0d5c6448ccb01ea06b4042846909662916132874a89b312dc21bc56b09cd02ee08c844d10fe08743be8379008e525c08e85ef0bea17e424c84c70a5e14b401d8999017621f421b83571912332c219874504ca20449dd44379bf21df42e883b307b2291413f8243086e11c4486946d09b1291606f83230c42323a10ec44d0efa17bc08c85f50bf2174406f837900b608741ab935707660fbc191887f191d08762fc85ef089a1df41bc8047292e17d42e8821d16560ecc1f783ed187e0c5c1328a44987f016c3be80df04fe090c61f8429035e5194647d4cd191e2a945178c9f194e4a9c5fd8bed15d2301a653cbf9180a2ba45f54c9f97ea30045748be6987f016c6659459096e15ac273848d0a5e21949a494cb1cde323c5528a2329392cae226877d06f2011ca4b811d19122914132847308d2234c2148dd4948b507c66580f526320212226ca450ba217e42fa85ef023a21fc2268b2a986b306c6098e1d18492cae595805b067e21f4a6688b11cde578433688a5183e50ac60c84e1154d2cae47a8d06889b291402d837910fe04742f785f50bf217441d983ef07b211340ff8b2b186a0c8c47a8ddb27da357c2148d7e986b30c444294f1183e2fec6128c111a9630fc0154b2b8e9e1e3c44294f1183e30945e58c1117da301c3e48b2a889b0f641f785f90bde17d42e8833f089a1d3c3c7888529e230945e5942b17da301c61a8b2a991f39bc4544c35983e30943e4942a96570cd437393ac889b0de452285ef008e4d5c13e8317089a1184125801516562372522c379023221fc2f785f9148a30d41ab83ef157930d62fc85ef148a087443e8abc948b04741bc804706461e3c9f6935703ee210c1f6821d0bde17d42fc8379008e21f455e878f0aea30d410a821d09ce1234297887d148a0c8c432827f05e2092a645ce6f0c4e2ff2421c8431913023c045831704fe35fc2344c7d86f2011c7da84eb09d2074c2938c6b87da52340354c3586f2011c61a80f7096a12c407c803b1b82332a61ac379008e30d413f935703ee280e125808f0116280a61ac879064621f443f8abd986229f6aaa91d114ef47f45f84a459862559a501c4c3002e0402336cc1917da19b460349e586f2011c3be949713ca12dc2598a7d1332373ca3849e590fe305419f82fb184e0de4023877d292e1d2c3a289e514fa4dec4cc85d1027e20449538c2293cb0de4023801729360fb41ab821904ca01ac0e981291f6a11a42f781ad0201266607a81cd1f1d24ae2a8855d0dc524561198c8f1c3122d62bf8bfe9167172407c839c8d1308dc450800910ee2f3c43a82fb182a30a43448909120a2f846118c4f0f922afc55580bf019a24cc5c695771c3d1a2643a887710f231240608009179e21d417d8c290782302c31c8aa1154a27149fd8b8d0d12354407c84b9027d1a260608697189508de1bf837b06ea1a24004823706f61a24004921b17c20dd45dd837f171a2f3c1da925917e22126060868521011a261ba8bbb06fe2e34066837b17c22ffc43a8c29079618c4589466990ea30a22e1cf41125e59522dcc3cb081637fc1558aab138a3a94499834725b24a1a2a6c439067e595229cc3cb0c62289a289c40b26c2141675282aa88cb2f040508bac88232f2c55f8bb687f308a43a443db80b61a5c2e185048743177c501416980b605a20c7c18f031a0d921b0c337204505a634b84b90a0904260b4883f0a720422127c72f25fd08b62ea8bd082af079c29b85670422266450e41239b922f9a030c6e90f6e534467d405b8246016c030868911de030487b85b1093a3fd40ab412380b621dc030805b093a1a24060887502464a3c47785b1247a23643f683fd192e08b2091c84900b50206009956480b70204127805b02464a8c60f42a9a02e5762091c24f00b602340308689024635a445988d8824702045f6857d049e016c87b8827024630943dc8c190fde1bbc1548bcb066a0d82154c08100b6018434482a9255e2f72154c08115e6093c02d88270246309487b8bed18320e841968bb7066e0ce41c48b3105524c6c20842a9849e016c41381230102309487b838917da30645b48b3115e60f6a091d0f700c21a24b4e405b80b6048c03088f7049e02343448eb302aa0aa21fac2832abd016e0408af3049e01844798c1f11d230945f6805b18320e84196833706721fbc3dc8535166217ec1fa8aa5154e38347368a751fce0fe4a1544118f721fbc5538a752abe2a145528e6d29b2364c9ae846487f31d449cf94d9202a4a5a1fac08115e62da403088f3183e23dc5ee88e9184a2fb402d8c1907420cb45db8335066e0ce459883db93860afc6ac83cd127e26bc48d84a726361fbc3dc8ec314c239b45388a832abe32a477043a18fde1bbc2be87b906c325fc5398aa50a25057e0c5815f22d1016e1278819011a016c6ea808100c21a24127881911c60ff45f688e9184a23dc5ee88f3183e2da4598874f0efa2e84183836106720cdc1ed8aa515563834499816907421ee472185b91b310f6e040806111ee2f744798c1f17420c1c12788e9184a14d45b48b3115e61ab44e182bf1ab20f344a1892107421d3c3dc84931b3229548e08a8110810d86040806111ee2f745d0874f0d12) (ReplayFast.packedGroup 6 0x4fb407a935700324f7a125c117036a02cc2f785f50bf2174402d835506461e3c12543559862545461888851406307c5fd8c110f9230fc6cd8f82823b045c0da80b30bf217bc2fa85d1023a016c267824b064630c45018c35110a18e45fd835517d9133e3a7878f140622145fd8bed263e0d563308c6c8497092c09b411d8bde17d42fc85d10239049661888852aa9045e05985ef0bea17e42e881170946134c266887f024a0c8c08e88f51e8604da08ec11d17da14945f4411d823a3094603963b0c7231b208ec8851b6615f408e8a2d19d2168cb0f86390ea6304a08ec27322f638743358c1c822f11341aa8117011e02cc2f785f50bf2174443f811c889b00ec1bc80d703a63e3a1aac87f011602cc2f785f50bf2174408ec11d026e0c8c092431180b6113209bc379008e3b4c13f4117816617bc2fa85f90ba20de4023811701aa003c43f8c6b062e04dc08ec78f00ba047209bc27f267a04942ba88650a5e139a092c11d00b630dcaaa4117808e0de408b80b30bf2049409b805b00ba03d41258f2f1ae24972125c03b008e0de4094831719120d449ab4137816617bc2fa85f90ba204dc3c4878f023904de0238379022e02cc2f785f50bf2174407a887f023903d61bc8047281a03d40354125808e0de408b80b30bde17d42fc85d1024a21fc6358137023a1e3c07a41378bea17bc05d85f9008e016c02e80f5076e59f424c92e90c3103d61bc8047064615d49f684e7093200f2059c03b06f2011c0978dd90a0636e405f80d5036a073443e80f50622045c267813709b6092c02d80b300ba0d5226dc137062200ec6dc81cd008e0de43be887f191e004c9bd424b84960d5699784e90216149ca06806a84971e243c78791049504de01d804706f204bc06a80f51b7207341888117099e21f40da80bf0a06376401f84b30912136c1aa8791026d0d5601d8db9008e0de409780d50622073408b803f09660d5226dc05b0166017430c938f265d133e2e684b109bd0c4607a803b28ae133c07a80470076140c6ec831100b602cc02e84db063a01ac2b584fb09da14b430c44db899e00ec0238dd906f204bc02d80b300ba0354281827f26ae07dc01e8219095e526c03544cf8a06011c3be84b709d615ac03584c984320c749ab431190f221f401d8db9036a011c1bc812f01aa02fc6ec8137062221fc125431186f2011c191856f04fe4d5c27581f7095e00f2125cc2b023b280c618811c826f30ac3a787890f1e280c08ec88518562fec5f6931f187e198451040f590fa00ec0238dd901ea40042ac854f0e9e1e243c7877d0f220174272848d089a1a84615888529e2307c6128c11263e56aa07ac03b1b7207340238379025e03546ec80bb022e5384023803b1b7207346ec80f4822f0854520801081eb172c05dc6a500b61aa201dc87d022e02ec08e879101ea04dc3c480f901ee1e3c3a78379008e1f8c125803b0a52085426d84c91bf2290466593872aaa19642af868d099d092e05d8503026e03d408e879100ba011c00c84b10622139424c83ed00d60864ade95b90495140e1bc80d703a63ed2188c4db0916147c2a58502822f04dc07c80f701760de402383110a5212c42729499022d046660f8c631831045e05d8379022e3ed40e98c6a822f0de406b8117023114a601d82151482332c25a84e50a9e4dda188c13701f203dc07a811d0f221e3c3c4874f01760de4023831103b2045c0e98529199631ac24c803b042a2902294d38708990c4609b811d0f1213243c880f501f21e3c3a780bb06f2011c7da80d70232126405b82151482332c9c395550622133e6e28f2286231a34421413781ea04743c8805d0f1e1e243a780bb01be0de40238137266206d40ec8c2b140622145fd8bed263e19847478ae880bb016c02e4137823a1e443c494ad0f1e1d3c07a80bb06f2011c046808b035a07340d78fb5017e035c08c80690a52132426784c3091214cc09b8f4f27a629f209bc1370622350432a4137985618943a781370caa29141f785a308da287c4758ce1200e570ca774533835a0464299887d0fc514a60d681190f221e3c3c4874f01be2af405b849909ca15842b985290a3e58e46158b2a957b06b408c81af0f221e243c7801910862af2595ca03110a2caa61fca451916168a595cbfb17da2ba476f93b8957b06bc0d6874f10fa55cc2264a458afe15f45f14a03980e30149538c00908715cc27284679bd21b72226cf231b8a555208ec0f50176011c08e808d01f221fc226801926f9113605d8379023a07347da80f5008e0d561aa9332823b03d405d8379008e04747da8c7d10fe21e42268ccb096a40042ad8101002a21f4125827f0646119c22b88df1579113605d8c7d01ea0de4023831726ae09fc10a8a0301ee12c42e293c6823b03d405d8379008e035406b8117043a02dc08e84e90962040210ec019042a21fc6df8011020212d49bd411d816e12641f6806b063a210a07ac0bb06f2011c3be8c8f01ea332c25b8c7d09d603542a88d85020103d63be8379008e525c05d80f5035a07340428fb50966035c27584e90a4e04661f6957500d502ee1bc8047089a1df4a4b80bb011a2cac61f83ec8177011c1bc844d0efa323c10e8119023a17bc2fa85f9199612dc05d83ed193e29141ab4c9f87da1df46478ccb096e21fc080801710fa128423984e70ade)) (q (ReplayFast.packedGroup 6 0x189c5994c358022004c007803f00721e2c53e4b2b8f160044009800f007e00e45954513865a144a294c66b0a512cce3308e90874b0044009800f007e00e43c583a515262cae2f68a7c874b0e9443c915500b62d5c0088013001e00fc01c8abf21ae480452884df8c4e198474643a59e5e004c008800f0072137c1d286a790f2455226fc78d19f90e961d2947100122d5c0088013001e00fc01c8abf21ae48043538a510c4e059454985ed09bd0e96a388013001e004451c8415227e00fc43b8875147e4dfc1068cb713823164802823325521dcc1d24abf8be62caa092c40b065a0492510c5851de522fe52085d10022004c0078039157e2a4c2eb8a51144221e445f4a218022003c0098039007e17445208abf1526174c9008b2b0036175c5288a2106fa0ddc1bf90b922aa44fc196830716661e143bc8a3f2552083411986e704ba269452a8d771d452cce52080110026003c01c803f0ba229f2595c78b244d2afe00985d1150f003c0088fee9483004400780130ba23fbcac38aac944317440088013001e00fc01c874f14824aa45438aad0eae288255ec87725892a1e2e880110026003c01f80390e9e29f643b937a9483003c7978011002600fc3a7874a9443020427585790bbe4802501c6750fee3bf446345878b0e45ca4f2c5e71a41149e0c3865a843b149c29686e081ef17bc023837301f203dc10e803e933318e46144963a6160cd45e645c58b8a06bc09f484d8bda210e25c87790f97171c7ea813f035e172a2a1c543118d1ca6a088ffe8e3f50143a546a5808e211442384ed0e3e4d5a34ecd51220603e4a36466d90e20d2232acbf1171a2f845e785d71d15173636d86e30302076a158c4f510061ea20b6c9090be63da2068cb5500b62dc2001cd2719d215fc01588a50b420ac40b68519127e249c02b89631402000c068834322e61732001c00301564daa2e6cce92222092c48d457ba41248aa294c5db0a510ee61dc869c8ad730a43328bfc8abf3604560454b97ca2fbc3158be28a5314a46d6453399c22b02294cab31d4a28bc7cb93608a4b121493445038afa2f9227dd0f100b62912274c3af075206a456244db87fa0ea4269d21b191a57f2267d0052b6a0da2266cfe9185113265fa87bf17f912be2058bd2893318c45ef4489991a40121f1ce7f1bcd0e9e1f183a688c738347528d990e22094c1b4444f98525a5c463444d957e579c5854437a4324b1c1d543a397c22eec69f8c2886ab3144afe88c88623505c7158bb4858b03a42ed8ae885871f2c76b42b7841a1d7c3e49208820f0cb45298a5d18b226b44e58f2504be041c1a5427f88ee12aa139ce6f17fa189c60442658d1a515a125c33102b71bdc4fc41258796346a08ec4a326b5045e064850081eb06bc05d40b38c36566202ec4b30936139a01ec04706f2323c01d8323293e4d5c79781cd007a019416282b70586086c9cb84732b3606b409480db280601743a184cd27950176273884d1fe100f6023803b06460de4a4f9357048200f40e68c8f00d6089402e93df0966126c27380b3052e11cc0d68183025102ce426948e80bb0de40698998807b019c0348575044a127c3ed8dbd09cd00ee1bc80470076113401e877d191e525c02e806b01660c8ca4f9357022e3cbc0e6812901aa03d425993de822f15d426c88110a5e2192059c44d00ba01ac023803d0efa0de4647811701aa266400784d90a5a00ec7c781b5016617d425b887f076e17e443e85ef0ba23f543a286190fda2064501826513ca401c45883a32995045e226805d00d600f41bc80470efa525c05985f90ba2049443f811709660472092c49f0932047208bc03d06f2011c3be9497016617e42e8887f023a02cc023803d0efa17d443f83b71dcd017601e877d099100f643e80b30bf217bc22685f50ba200ec1bc8047022e008405f887f18d63e3c0da81cd007a017413f832327da08a4092824b017a0c44139815b0af604da139c575002e141c0aa921504e6197c9b684e7098658c42ad94a310c909ce44282730ea62d845948c0317d230745e383550afa292c5248d2719c235148d88d8c84e730045f38c0d182a532435e8a4d149228bc670872904e50d56b0f86bd18050c4660d8c13184a538c3a994de84ff21fc05985f9186217d41888379022e02fc43f80b30bf230c42fa803b0ba217bc7c781b504fd00f601d8379022e02fc7c781b510fe02cc2fc85ef0bea174401e805d8e9e1e3c02e827f910a09965018c1f17f630946088bed0f924c7c33091391f0504765438a3f254e006a01ec03b06f2045c05f8f8f039a1134635804710fe02cc2fc85d1023a085401e827f06460c5c618826511162a1a132c49906aa004a01ec03b06f2045c05f8f8f039a11346358047007a12641328d7f06ab12bc21b4265807a02cc2fc85f500760de408b80bf1f1e073408e8265024a092c0da844d18d621fc2f785d108d604dc48682cb05e22ccc07a857510ca12243da85310c3219b48038c351cde22945548a4f0d7a36ca125c0b30bde17d409b808f05e20bbc05d88e2824b045c05f811d04ca00ec1bc8f8f039a1134635887f016617e42f785f50ba2113c2318137011e0bc405d8fa311be049208ec03b06f23e3c1ab845f26ad045e43f803b008e0de408b81b50252035405985f90ba20474251824b024a11341bc83230f1e) (ReplayFast.packedGroup 6 0x2fd2708cbad17522eec5d586750c622bfa248c91d0922319a13cc78f04f137d619a8e9292c32a9454f8ea519c2233c4b044c3a32636a20f7c8d911b63d140f0c1b1021905f63138bfe821717e4023879102fa3e1400b81e1011a130c08540b18dce124c0128e6d0afe36443fb897f1d76231c0f78ab1156a27dc5388a8523ae4684058892113661edc71b8ca31bf632a26f3c7ed22d910d61d783a9035210d26ecc7f725dd373e5e88ba91d1a2dea6e2cbaf17ca3a145c04d899b123714216842b021937166c488dd288a1a8c0864dc18dde36f619680ec9b671994768444f889e306a21bcf93086d36b69a38d819b36009a20bc80d082e23226b8c62b207a3e0a6b4cb37178535864858d609acf1bc48434d5f8852109c0864d5b984a309c5ee965b1795355e25f8d538b8e1a342e2c5cb0b8a171a6a1c7f11719346e2f18b868f9733dcb138d1b0ba2171c342868f0f9533de67b95ee8f97174468d96270b8e172c0d78d431a82197c3e58c1117f621f46138c1f184a34663e486311a311f2e6e185d11a361f2cb134d438eea34826a0c76f1a433f5409f4d1b8972589a043c08717e9341e60a8c010cca2fd2681c0270c62396a67ec1af266133ce21183a884d31d14134874c963f108c0864089963e2222043c75d17f102160428089010e0432673d443084611ba66fc81310220432665c67517f932ee88094a518851196458957b08ca18ac9aa450f896e3fc2152c05b17c507ce4ee8a3b154a0e641cb8609115a07cc240850f054a414a653cbc717b2392c5c24c9f984a132c6134c8f97ea1d7c5cb4c8d98261d7c5d14c8b97f22fac5da8b87180a30842ed8661038618ac7084c7d8af23d0a636c8f7262109e613d8278864f0ad41934c358fda3f2a5abc8f30d1e237a017c5f5008e00ba5a5c57f27552cce57e8cd124752cae347908081ef12c407b4b1797c2016c5e94af593c62a7a55ed44b11492ab635186a102192a4e01980351e490b7e46382df11952a3e1bc8d42950f0dc448488a094fb2e1c7ca8b9e94a32cf45a08f9516d11c4e1da8713212d28fe5e991b5172d28f6752897f0dce407a51ccefb11b6157446e4a33a502308a0fcc3af0d8e07e47c64a21808e3aba4f6cce113c64a024d5c7c91f0522463478890935318c470249158ec253a244dc6410f8a2292442d4d30b4120866a9880b0a8a1cea353c75b1109185e3b8874a874b0b04194410d801e2ab445f88888213437c083d16b0d7900fe19680398c4e15fc677402f8af21e3c275401b86461e3c7b34013865a3ac2008c98d0b75003e353803f217200e489f8011001e004c1d2801b060e14a4549810728e2043445f8a33005e102c19687f110422a3c3a7861716ae161433a8afd1d562a1c5598ab5157203c45178a85126604242db4617801e004400983a5021a480401c810728e2185c5068a3880730cfc0839471021a4804008800f00260e9400d803919961fc44108a5106fe17dc0be4821820e51c401f90b9081614a49608a92820f043490085f3007e004c008800f020e28f417d80130022003c01c8ccb067e208489e8a5090430cb402d8b57217214a454988750a724dfa3b6c32f28a1041e008800f00260e9400d810725521d642948a93007e42e4183805b16ae1614086920111de22fc51989ed04661db407780f110f2455441092ff07fa101c46d88dd0fda197c44d92310de6080448a489b9e661cea410c2330022003c00983a500361d644e989a904ba083455e476d820e4aa4119803f217200440078013074a006c3ac852915260c1c02d8b570b0a22fc51989ed0eda26342de85bb0cee20849d389d290430d9c1b48339066e547a3b6c2331356275412e836706d207a44378339080e45da083c76d05f500fe08692011136288443c9155007e041c3bd8820820f00fc3c28529255221e401f874f22aa00440078013074a006c01c8a3f02da44fc1069271046629440838954807f0044009800f007e00e453e4a218022003c00983a514422a3e43a8fe510ee59f2543d23b0cea2d2a510c3a510ea21dc3bc925c913704342f99200821b0044009800f007e3cbc0868cbb255120863b6913e821b14a4549810d00b62d5c33086ad074a0044009800f007e00e4410810b0bf2294431388791d1a4552410c5291526043402d8b570cc2161435680bb117e004c008800f0f0a28fc37388210bf2226c5288a2121724abc6e38a389443043402d8b570c4e17e45288529152619842c288bf1d2120860098011001e1e1451f86e70e9e2884391810d00b614a435680bb074a2a1c54788211e592a1e0098011001e28fc00d803f00722c5c9238f5f1ede3102510c011001e004c1d28af4821b00440078013074a006ca38810d25521fdc29486ad28e2003c0088013074a04349548a930cd622fc01f8039150e231c3a78ab3021628bc2fc8b2b14412a1e2948a9328e219ac4638ab3165639b45434b2b8a5215f45494a878a522a4ca6c866b0022003c00988bf146627b44638d7d156628bc2dd8a87190e1cd2543c6ad0a522a4c1d288bf0022004c007803f00721b9c9628785021617e4510ce7314a11db619685291526004c008800f007e1db451f83a50036016c5108b568a5317b40098a86874b2cac54980110026003c01f8039157e0e9485c9201117e15f461a85f914a214a4a38805b16ae))) (q (q (ReplayFast.packedGroup 6 0x3b62228c84d17f23084602862b17d619842c2810316ca2bbc2e984fd145a292c57484510e2a4bec35e86b901be03bc25181b50ac2142473d848d1f0a502a284ca1f1446278c55286090c1a00ac2848145079a446a27ecbf9184230143158b65165a2bbc6748003187d089611284d790ee303a112c05b17f2239461088f117b623bc602862b17920bec6ff8aa514460cbc19f884d17d616147a582250dfa584a22dcda5068d113615583cb1efd10ce3bc84b9186a36121edc1b1161d0c5e676921e84db308c1138bf90cca15fc3c881df2cd6305a113c87701b1089602d8bf91f062a9443b8c0f0dd215fc8c541519752102c5dd40dd97c22eec2668c4c81b3030406c80dd0fda3b140a840dd81821dec06c81df00b617e434488791f2a03740048875044e369c11241518ef6077c02d8dd50e8e1d1412084b3010a054434590c0844f31241aa8ab11a4e212c113422580b6134c43a88b105f60d54558902526a613bc09a86230d92188206ec0c10ef603740efcf1d1b090376060877b01b2441443a805b21ae5a1206cc0c10ef621d402d80d901ba0dec4838323263a05a40b68d4d2ae2187430c8f7114de11c40d4810c82d317b496840dd81b2030406e816921b6516c34d8cde82d3030443c80dd01b21dec12082430182016c004887504da36eca3c8085021a34242e287450f0e1e4c2f487ed09de42ccb2f8c9d1095037643a887901ba0364060877b00b600240b485f3120a15e445081df0fda337c1aa868b044a2ac436d8d270c4a5952112c3171715077e3a3826b10d105a6859965f10962a9454f86e90f7e05a40ef8be517a2496c5d541df99c2288c2be897f18aa565c727866b2b1105a65bc8b8116ee3bc45be40dd81821dec02d80090d1217cc65a40d990f203043bd805b001221d406c80dd03be05a42f9868883bf22c411281df062f518c5e695bb17de22645ef41df9512077c066844c844b2e1c5c58b8d1a862de47018b7a83bf2ea48a48bbb1c062e9a06ec84d0181036606c80c10ef6077c0b683db062e037452f810d0d36436a06ec37b002a21e4060877b2836089403280dd09ae2c3c0ee846887b721e402d800910ea05a218bc0c10d2e436a0efc31703be242406c887901821dec02d800910ea05a4136c01504da0434a308fd509f909b634d815082d352f4624816928c637dc5e641df862e0dec06c80c10ef6016c0048875114217440b683db03be0ecc22d936d2722054408684b7086609b427343db802a0f6c0a8810d28c213f6064914682a3005c046815088b73f5435481b1034a11b206cc0c101b21dec40f805b018203644b0865509fa12cc22d44fd81821dec27e805b00121cfc411808d1345258600c877b28f23fd422d8f190e95195643a805b01b2030443c877b001212cc32a4169a97a2a240b481de8cab52f43a287ed151231240ef8169044f518c5e69375177105a645894f50dd205a41e08baf275a2eaa0b4cb7917862e9cb1f950301d903660608875116221e43bd805b001202147e1824119421d1c41182e7112a05a432a84b9297a077c1d980d906f611a47b8939281b32a24113965f2b5a036232ac0c1010a090466680c10ef6021412087470fda016c004816d0be61a2426988c915662ac47528d272b9e2d8c75b8bbe82d303043bd808500b609043a387ed10ea22c443c80090cbe05a4342816d0caa40ac2698ab312c23a9451795cf16c600b20b4c0c10ef63f0c02d82410e8e208c04581690d5113f602d84fd1fd537de5c594e32025077e4588df718162f3c60a84fb185226640ef4df7916240546fb94b6a02b570c5598ab1145e349c016955928c62e2c809d5bb1b8e2fba6fbd4e3114e2a7c6708df70cd60be46288bc29bef2efca5a87f11bed195627d86549fef2eec6118c151de62e927f5cfeb2492045a7fac4bf0e893fae2ab882315a2022c7f545b191ba361c2d88fef885a043276fc6c11dbe39ca7f4cba9065a4a945c94fe58d1e23627ecc32d0b710ade62783cb056e2a927ebce6f1b0336046ff4a37971a2f8451b8d9b1c0133be1968cee9f97302c5ff803f17192bd657a860c9f4f3b3c5ef4c6f98de2e32350c6a127793e6e5ef94c517153e5e1208ccc9e333e5c411808d1e313e5ea4287409f1f2f7c8318bd49f1b13d4a1f4f8b865e26027b9c65119f13dbe2bf8bf69ed715fc5fa4f658afe2e5a3b6cbbb182a2f3c5f08ba50eda30727a3c08d0116209279ecbd3080a2f0205ec0bd01093a2e5d58baf20262ea47458b769e734af47428af087f3128c1fc4f3591b606c446c4f33885211ba798c17b07553cbe5e7832f17752d6e20a8b5a9e4f47745fa4a3d9512271451e90f89e3b17b43bc84b921b63c462ae85c49e1b23c404e4eff88161762508c541052226d4508807d0cf641e277ec8dd08520432239c1d9121611ca76bc31b084e11c2230c86508c2218276ac7bf17350fc61f88f4e9da717d4af943f187e24e2a759c1d90bea1b9238fc71f0e8927861cf89e10c2106e635e81b90d710fbe1f78eaf92062302755c28f20a53a4e5d590130cd6016c5dd4e91a0c23982065c9d501d2032a742c6931d093a3e2ae80ba9d0b1a5408649e1931e27820d7c559035e0432740d27706964b541a783330792490a72dc5e709f5392e81e88a49c931d443fc9531107139164649337156218c46938bf91ed6) (ReplayFast.packedGroup 6 0x2c633286270afe1d446ec8ab3144602c42d0454d99422de4060854d179e2f1c5e0857f178a1b9c4d48879174e2a2454589c10026163ca9f816d2ca239921b8c37125a526a65e186270cca17845e3857f0dce2b4c5a48b111b663ec48f182df129e21d495a8bcd154a26a26d9c5e10cca189c2bf8ab315622adc95a89f7003a293c4bc91d7037e34240a24ca1818215345e78bc10afe2f1c5e28ca11b65393e43c8ba69b672ef45e386e715a62d245888875179a21e42438ba68a9b03045e0857f178e2f143738b4916220bec3f486311b662de42a688ef1f2a2e444f5832d179225fc86b8aa52ca5153617d8bc3065a25fc55289ab0a9a2f2486b8bbc9b670bec6d98bbf26e236f45e14db385f60cac90f4ca1a1ae40fc732473190de1cc41b348af91de3e542c74551840e3284498402d91d221d45e5802d11222352016c55110f62f1443a8bcb10fa23a474288dd174e10bc54481a318762f246eb802c8aa321ec5e28875179623a46d98bc9115e3a147278e6b11ba154446c48af91d24c4c4488bc7115e2efa2a8c08d193215447e28bbf1d6e4f4c5bc85dd1d293ade2e88e95978a2f1c3a8888a9b6723a443a8db3179539ae4748e851abe2372727ce851b0e59cc9fe4e498f1e3d0a2a4c54905a6252a225c889187a112c5e34d41864615e43c7801b10d61f643f08d751bde35840eb855d117f42ec23782f30219112e71e90811c7a12e42f18b791bee35045e2868d117e3924409844a9c9312e4b0590af172137de34880f913c936ce43e8a89174e016c5e0887b178a36cc5bc8df70baa54443478bbe9bef07642bf86e91ca24b245c880bf06f2524a6d9c87d174e2a24081802d96f203342f18f3907fa36cc32f868f177e3a540164db380b62f042bf8f15178e1bbc96495b69b4b37245e54d73881e35ca6a6c7ff081a23226a1c773120a012455f85f30af2265c25b86db07c606949fe4d098ce24d42001cce90006009a65ac333018e0d2a650c86d10e2318264ece8511b9322e78a877718fa3a12248d0e90e1a1c2c103849098bb028462acf91296529ae2f38d528ecf29ac3b34c499fce17f44524c3f91ca236a229c8a308a50666010819885bb0cbc16e4c358d6246025b9cd3d2041176e2ed8ede96271b9c7244525803214923e6c32d24390ac637782b08d13016c34447bd8ba61ef2042c0851cd506fe2f081be82ab1d443e6414f8ea22dca042c14f0109034e069808481ab035404240db82aa0212052c0a50109005e00b80da82b3005c0ac4015802a0562080c0150201126624c8bd2961f06d436e4a7d987a221c3ad8b9e94bf30a4b4b884b119128ce313961c937b19dc07891ce93472eac5f18b7d019a36b24cccbfd181219845f7481f8012207a227c56b089d25860048b86802329145fe95cf17162fbc4ea80e90bae19d400848fd8c620592425cf6d185120862bf8bd2801f2ab4a5c800e903f322c5ed47938cea50f239fc7591e511c5e4cc8c0a8db318e470046c998063a645c2450589364a12132c5e704c9088e2d586ad0cc252dc02d8bf8814718ac6d940098012088c5fc40098146002460b81030a0a0bea354c755046626944e78a611562097495d823110421c5a282c32d067e2d94577887710ea303c61086e70afe18c44fc897f275626945588a3b154a1f4c3ea802b19d658541d989431276010c26b8b9f14fa05b44788a331809135e11987552355028e43b82fb0a0a002460b8c0f0dce262c1118bf909ae09345ed8b2d15de0f2c1968dff1626116c5528aab017e083c103897f12663b7484981b5137a028a111c00904451416004850504462fe2282c6311315135e4c584d700b62fe43188b9f10ee303c4c58bdb0a120bea26bc87709ad13f628292fe89af308c5cf8009182e2f6c60784551d710c4619686a8844b49141a741998c1a18240b0847918b9017e50682fa801321345f586c9001204fc61088fb00bd04fe0cc8bdb00120894611884d17d6541417d833f079604fc4e28ea510ee303ca0b918b06224c0c2d78f7a83330024364884d17d6242402fc5d318090026426822509ae52dc602800919d2292c50f8a2318462fac0818b2d2a0a21e45da898b1ada017c5528ce11eae18e46c682df1a8a37fc35e819922d5135e0048a230d92242447d8c2110f204fe5ed8aa5176a313443b8b3a80130bec36484d711fa30844268225121252dc602837d067e308c5f581032cba2d7c738848d017e17e43bc813f145a349c27e80092c2904fe02f917b01be128c096874509c607342a8813e89af135c5ed833f0d920894611884d17d62d945968aef0e7e12342fc88751842244c3c38bf90012590c1bf8a21008e1b64a4881248f0f102c8a5473f909a2fac2be85a113161be419f8225184618c45fc800901b2590a364c22518462d945968aef0caa2f6ca0b8877181e11441bf8377173e2ed4196820d089a262a354c20d0899041e3358a1f19d2288c6708d4514963d5c7aa82df020d0896112898a813f0cb4106809e8b8b0cb410690ea844b016c5fc88a3109a2fac2c2822510f221dc4588bb5181e1ba42e28bdb19c631322e2c7792209089611285c517b619561be84508bd3109423645c590ee301402d8bf90c56303c2e2837f06ee2e7c2848bb48b8b0894228c5f92219089602d88f111ca23bc5ed822507121142284c3cb065a)) (q (ReplayFast.packedGroup 6 0x32846cd88a303424ca44268d131d2a09cc6a08e8c85c7228c0d0932916761dcc3da91d883df2cec45181a126521dcc3da88ed10c20b8c6cd81ef0e9214220f7c8ed0b62153c0f747499146068499482dd85ba0dda171cb3b1146068499487730f6a23b44318e7f05c5119e4798f4505c73a1446c41a19b9a366c59d87b51112221c2e8874f03423ada0b5c3cf11924cdc55c816b13e906866dd85791aae12e47e381a10d22337c086886505c61d220d0c5792206279466f81a108cd3af66e68d9a9d6f1754689485183a2242c428857719cd39ae34a8e6a9cb315bc0864d078b0a18ac97685b699bb23d4912471390c63f3441242dd85ba22344518ed900b63adc26442dd91463af476a83c1065e1ab459d8ef1099218ac66e845b154a2a7c01182af041a08044e289e3164a2d743e287131cb20b7427b86090cbe325c6834713865e0aa43894ef19d7a0cfc356805b02093b7e3df8c0c9db33af419f86ad02093af64518edf099a3b646898ebd01b2132276fc8a300b613241e0832f1d7a344c451805b0992337454f89e3154a18ac2c28661289625fa76cc6ad1a8245d459d878d07821ed426593d50fda2234483932c9d7b2cec3c6862b07820cbc45185ed1d6e223449a80cd19423e5445788ed208a40d42664eb79676435c6508e658bc247e272cce951ed535161b894c9167621e48a78d9b1146435c4268ca11a263994746437196761ed41b887731a8a37621b8cb3b114641141548ca1018213247b5863106e2453c06686af1516287c01385a70ba212349688579009248ca1b8c37116750aa64418b5d15ce2c9459d88a3208a17e415492d11ec62f5c47680c11ed61334243837790f2453a154ced511464ca46069045055208cc1be837717ae453c3578e59099a016c2648f6b15162a7c5354e5997ae2d745738b252a1213f2154c8a3265203047b58c0d208a3b5459d82331d6e133447685f910f22284357874f202e0aa453083fd1d7a396275bc8a326522cec86b8ed511464ca406084c90c622d745738b2517ae3f64a154e9580b621e424e80d9020a0642732c66b209a016c2664dd99216337c8368dd89a8b399459d890b0f6a21e4882914f19424f0c96985791a8a21ac284845d087535164518d130afa175c3e287c716ba2b9c59291f907820cbc2648dfd144e016c4e089c50c8613346338d452202445a735c42928c939963da8b3b2102393e485868d0d22376666f810d0636218a0adc33702b536ce2e585c701f234826d2ccdf10c9366e3df8c009a871f1c3df8c689a8316ac3df94c29a53189476949d18cfe2742689c7bf17cd32863df8b8298ef0c8403548df9d0a237a625c7750ade218204ec8f5101e027261ccc39034e005261cd641034e05624cec1d11e6525cea5395a71d091d7e18f8e228b1f0cb495d400b80161d3c61c444d8cf6103c465444b91763502005c44d03222f2c4ce875f178e25cc0c88bcb0bce112c6258bcf177a2b4c5a4887f10f62e9c5e6858f001640d2225c5e70ebe2f1c0c88bcb18ee21fc43d8a89179a112c693888703222f2c3ab875b17922e444858579064621ac3da87db114a075c31293088897179c4b98bcf03222f2c68988871d3a112c1fe875b16f22f245c88a8f83b2242c5474c778ebe2f1c0c88bcb189732f45e24a6b879600aa4b9c191179625cc535868f0b8e172456688f317921d5c61cc1912a5529ae0c88bcb133b38f444449738ba2064482748af9b0a12e47888c4a8ebf1d7c5e4844d0322112c5e5475f889a15345e1819117961a7474c8b788a9b12e4535444d977e06446d243458af2242c1f18cdf1ba9094667092ac832315343bc8879068a2de461c8bbf0bae56d4a81844d0a9a1c8c5a48b11174e2a24066921f143e28a462c8d6d12e6272c79291ed25c6044c0c8801303ca253c128899e868b0bec732832d067e14245e4844d0a9a1c8c5698b49162221dc5e293a30ebe2ef4b288c4f056e461c22d8aa5154e2e4406381bd040e288c4e28ea5150a30e45df950316be0d145e186fb21d222bc94a899d047a163a61cc84d0a991d7e284887727462f142a69105109a228c5e1954b1552293c5528a2f14460df421c832d020611342a68ad316222efca8193a1275a1c54b4c911124ca11444c188f1038a4a7c5e7450990ee393c3af854d0ee630e45bc8bc5177a21d45e6844d16922c441e5832d0a1237fc910845b17222a940de8da714462f0c5af81df177d30e63af8bbd10f22e9c0668875179a1134910475f8ebe15343b9844d10f2241c9688ba7114221dca9f837d16f2004c4e48cf5109a487c5df475f889a2b4c5a485f30bf217b45e18b79177e540c3af8bbd10f2241c5d38e01143e316443b8bc507ae0cb463b865f0cd60ff446e8bce8ebf2f0c43a8bcd089a10e443c966f174d113622686ad10ea58fa226c8790a9a1de45e18ba70c4a15345698b49162217cc43a8bcd0c62190c3208bc100b62f3c61c8bbf2a0611345de910502da2de443b8b91019a175c6a18bc5274654fc5e4832d0ebe17140098b0b0dd61bb44e083d119c231646b68f550d3d113643a844d179930e625c86850b8d11363188bc100b62f3c21c8ba70a9a2b4c5a48b1109a62a2427e844d1a5208a40ff8b790e8e1fb446492db17220dfc61c454d90ee15324d4cd9b1bfd163e5e78ad316922c445de84d309f9) (q (ReplayFast.packedGroup 6 0x1fb48814acb9d3a2dda55dc6b1056e2e72536cc2917c2305461182b7174928fe51f8c2292bf29b4a76840b2cea257a536c455160528fe6148be1182a381c5d248ef9096550a0f9c191242e560450695ad1575020643b81f301023a1440d904505da205c46b9371118621d417d87e909f622c40d08ce3114d114e3aa85c483430ecc1e083a9032102060f9808111de17cc7b4805b10ea2374b398df105e604342b6892b0db64f4c0eb80490cb614b42724081a6e207cc3f681a10be623bc02d88c3110628fc179887910ea0bec27d80811a2610b43f48c99021a0aa42b6881512561b6c2e686250302040c7ca80090cb614b4271874f14da114c7f48bd888a70aa48228c4f1592114c58d8aa7173a29445658b09040e13842c44a6d97a22b245ca408183e628fc17983fd0be623bc040880f103204340d186df0c4a21d445882fb03220cbc461937109f621e44778c5d2ca229b262ec2fb10ea21e45f78dbf1f2a299a536c8ad14da2a92040c2fb03220cbc461937109f621d443c81f3147e0bcc0d085f311de016c3f49045055259445458a9f115a189424c86df0db6313c0d1856d0af20202536c32f11864dc427d9039034128fe47788dc91f30bccae341f390f207ca1e1c585267d0dc63e4936883e723bc1e181910342016c461837111f221d417d93710fd2236c46c84fb07820ff432f8e85084e28fc3738b2915d62d845fb94ab17d22f640f98d9b1f2a28f251fc42700b606441e088c309f606844bf8f8b15162a944c689c114da28fc3188b07855222b2536c3c111de1e447ca9533189e4fec63e896091f323bc54483c391b623642158e8486e323bc46d93d111b1068647783c311b60f0c0d0805b17ea21e4477888326e250bc62e88dd1b5e1abc5f3863106e2197c7428c0d208a27e454588f905ce28b45308a9f181e3a24a5888ad17062e6c1d98e5c8a73074408643c3834221e45d885f311de0ff4212842708522a24742810d078624ac2ad881918ba07642e390451706542c5f343c38342109c74288ef11b106860d083c314da119c40a91448787068443a8c1310f21abc5eb805b17ea2ec42f988ef26e2317451c8be70a722e0c7b183c30ee634ac1ed8c9687872e6c0c88bd7181a411489141a18342220ca1741a1981e21e45d88bd711de553471081911ad60f0c0d095590e522a945838ea50ef64dc48a68b00878738840c888791762016c1e18bf498bb016c7b543c3981a303c1e18ae7164a2d7415490450fde550462e947f09ee13cc7554e2190f2016c3578d13208a55645528f6b12fd36fea31950b171536be4778d449b37306c29c8b849b0303345bf4a6d91de29b464e4d45a88a3272689c8ef194316c476d8e8498ab408c2e04aaf85f6468a4a0cc55154122365528ab31f622502266c62b0b0a35c43d093aa85bb3fbc46e42a991460684557932905ba32843df82a885bb228c55793291a8a0b7426685e10bae366c9b88d1285bb228c16e888d1a8a17445579329034241142eb8d13206a0bea6a2c8a3155e4ca40d080c1099218c416e888d1a8a03346c04d4591462abc17d9328955f068455795c0959b2b342e340038c62000a557caaf1d792cee652810c955f2abc2fa8d44955f228c55784cd16761e3c47985791e863a143da8861102a043437181cf1a8b3a746504d41881e3eba557c1a1167657043c7888905ba223474e8ca1155e06848228daf110e1d4c5928b5d1a820dcc8a784870b2204926a0cb3b1112177c6cd8e9d194217546898fc9110629048a788890baa344c2e882dd111a06848fd4a41896212d402385d101ee04bc09880d5039e08546df8a408e93103c7104529a68a22a2007c8ed14da1a84007450980ce15dc29682b885bb228c3a4932910f2228c3a4932905ba1422171ce85255d0b764518749265214a4266914f03420304264863105ba2cec48382e31a263a3486b8ca08a53453c55788a30e924ca40d080c109920b7482288010afe476a16ecb3b11461d2499481a10cbe0b7426680c1099219946a045098a52366a16ec65f1676228c3a49329120e4abc2848d4505ba366a6a2c8a30e9214a49944d41a786366a3a4c7491d793376485832319551d260d087492b8132ae2bc8e228e932cec2bc8748955f068476f474996760c8c4858e248a6715c466e45298f7e0dc2171c8f90d424c5c29441ef865a34dc9fd41a191462cec0d093290ee614cc0f7888d05c632848828e9485c7228c0d0932903de223443c914f065a1d2455989c50a66036476a8d45041a3ac20f7c74911460684994853301b23b5459d81ef101e133417192db229d1d2629988a3167607bc40784cd0fda06849948c51093a0642299c8a3167607bc40784cd19be06243f681a126521f142648533111a21e48a7874919422abc5528ab3118e232433c841b19d6350a557c9c51446228c0d0932910f2453c1968d45019a18c42bf8eb113eb1c242d34749914606849948b3b099214cc86b888c8a67228c59d81ef101e13343f6840b11922ac469382e314d6453a171c8a3034221e499441ef914606849948b3b05c624146cd8907111a07bc26688791d2a32ac26483778a662a7a171c8a303de133459d81a126521dcc3da886305ee0b8c1bb8879229e1d1c114874911420df4446950907962aba3a4c8a3034217e49944377914613340d0932906ee) (ReplayFast.packedGroup 6 0x2ff45e98b970f922b22093c11f010221d417d887710f2002409380c111de29b47d3840b15760f2c72296691819049e08f80090be6020443a887710f2049c2b088af052612746f381fb07660be42cb82a92ab23d849c28a9f04a2323a0fdc081023e17cc149849d10ea049c2b6857303e6136c174810d039e4a3432d818502f60eac0d6812b09a21d2c0fd871e852721d417d88770a5907ce1d484e9086a0bbc3a341278be6228415c81270dc60a4c2844127857217cc450811f010214840249325024e1b940f9887710ea0bec292849d0a5b06445068a3e8a4b3f5429384da83e721d408f8081001223bc0f986870d1a21dc1c9832d14da3adc76741f383e60304293865b087605ec363810c8a4317cc284c4ed09d6121475e42b98be6228408f8081057213b42718049264a049c00486e50dc6189432886470ab234ec26d81f311de0e244af88772975136e040811f0be622bc6f382fb0d56283421d81908573019c2f988a1023e020424f852d29421b6c15c8127039e197c80090a109d60434251887505f634ec4588597123e14241ed82e909b606847bd45099ffa243a08fc78b120a15e451e811f00d214bc290411f947a14242f9878b120a22842bc811f132e1b6c09381cf03aa400455f810d090a372c3ed84a0823f28f42f9878b120a228428490a10af221d404088771bd2149424280c1157e149c08f81270b961b8c3b6808f125651aa51ec5090be61e2c48288a10af221d49d29233024e1b94371855910ee3b5476c83e3021a1a2c51e4ed98f1624142bc85f31142142491981270dca3b5443b8875018228f632d8065246e14823b6c65f148a1aac045843b28d61db43f68a3c9dab01a42988520947b134c51e96649d8b023c04586aa8a1315e4482878b0be6012455f84ed090a142475ec87709413ade2058ebd1d6e452c5fb4ebd95b62f8c5a88b19172a18c42dc4eb788163adc8a58b969d6f102c96d8c7515fa3a945aa8b1d15be0aaa682c40b1a0a2a42755d0230c1139963748358923f39945d288791776247c5528877182a036437488b5231528865f894db277212342b08a209ccb21e45dd8c23123e2a9470689552225388e8039056923f19a461187b9114622943188bff093a21e4abf477f90f22eea17cc98b05f202047118c910fea1fcc23b877f17c20bec0408bf10f722dc459c8a9107960cb45528b0b1d4a38b46218afb167213ec48f897e8eff32444c582f9010221e427d9149065a05b443b8ff688ef262c17c80810cd10be664882f9205a0be4648898b17e21dfc23b87ed1de221e464882f917a239945ca8e2317560adc43b8be69ccb324417c8bd117ca262c5f8805b17c618ac711877f08ee1fb473285f906fe011c76282fb057a1d146ea9221048212cc64990f49ccb2f445f88b7d10f22f9402d8be30c562eac5488aa91556293c4998e6485f33b544c5877f1d6e3af4abc8afb05f2324439184fb29ca3aac1138bfe9dab0be475b8c911c46262c76a84770efe1fb4778805b1d6e0be4391898b1e323b647884ed585f6016c27d8a91154a0cb44bf833f0f721ba476a42f99d6e1dfc711847705f2016c3f68ef117aa2fcc2c2887705f6300454886e919c53af675b877f08ee1fb475e8f191dbe0be47788bd49e331ee47114edf93163b7c02d849d10f256fa76fceb71d7a1dfc4c584770fda3b7c788cbff17a63bc64788e7e9dbf19842668edb865a0bea76cc58515ae3b6275eceb71c46262c75e8ba51732016c5cb86610f7221e45c7832d09993af675b8e2310f23af45d782b722393af675b8e230f7221e475b8e231db63adc75e805b19223b5643b8ed49db70adc17d4ed98ba63aaa76acbf5209a1abc2664ebd9d6e10e4451898b1bcd3ade3f6847713161dfc6488eb6987f3cb41ed8c3e9d6f21d443b82fb0e8a13ec69a8c2928c60cb4251805b13323cea755c6611f0613346b88aa506720cdc51790230b6d39fe46d93cd11b104463dc81109bcf21dc53682fa9923379c3bfc98b1c461dfc3f48c910fde388a648ce230f72262c3bf808100b6324417d8f6f10ee41141ac4c91992218ac3f78bf69ccb1fb41e581c328ee11241fe882f11c6389632f86be9c47262c61188790fda21d46108bb5010230144b0832d1c463a0c5ed4e238102301402d8bf912c23c3473281909c431bbc9d54e078afe405a4c5c7f1131637c63f88961118621e48a484551be212748b0863102ca21345f54df192c20cb406688a30322546c8ae8d9b082a271488b4dbf943e35b491d4785954a0cd420a955281cf35cc66880e688ef21d423b477f8fde307223bc74f0fda1de43c2879108aa41146df88b11be2303c0048c23173e305c02488051006016c0408bf9046611dc78681912c8a1dfa23bcc050c5625845b28b2d17b622940e18aa5155238345178e6d149e1c2c1628d95091a2fac2518477095617b42728a090ac224a433386be9be31e143bc8dbf08aa1e443a787ef183a30345ce805b01022fdc64889ab154a3834a748879273936fe60d87ef184136beb4b8c1a985f30bc443431197b22ca45b08aeb29da0c426cdc3c127f508fe047823f28dd2c5e3f8932a8cef19843358b168ce719cc33b894e9ad7220c67b88889a2735442f784b922be1dbc07c85c70aba51d2650c8d911b610ac5564c7d91d2328262ece8505b92c6e47c89e49607))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce443e8f4308ce0ff42178b451d0a2d24a9b81a313de3be43778e5b2bd52d7603d8b4116ba27c44f78d2719c222242e88e1316e223cc7a184671d0a2d2436d86251a71119e47984671e8a205462e4b5d8132025c2238fff07fa102c5a48b7111e63d1464e46a59d3a2cf2344c3231ac5179603d8b41187a2d943c788831112221c2e885e50ea62d645ae801b19ba1a943448b3c9b1f30f45b2444b889633726c5c7ed0035179603d8b410646179459e8d6386f24fb26a1cab119910346330866b01a12a0e04b809b0cca18ac8ca88a894431e0c6cf49158cbe544a344c5e316d101ee03d8b6900da01bc02680710096013c3449089211501ee03d891e812b1ac445a407b812a2d94036806f009a01c4025804f0d12422c3ac891500f62a0a359c3cb0d6524565b2809901360be441f409580da01bc02680710096013c344908b049a02545a6887705f621e4634820d0eaa435c59e93b3134a35dc009471791b610ec74740958e2e0bea03dc9a700da01bc02680710096013c344908b0132025403d471787961acc4f88d270872228c344824d1bfe047c06082728d131a245a2871716d228845b6891516ba3b346a18b64922b08343b089151b16363a6a1cdcd16b23a746e48b3d16a2347e6fb8a5799be457a51bc3e31ba928863448b450e2e2da451b874f10f628843ba8b64946f0134038804f00de012c036887b18d239442e885d5115e2d42510c07100de01b4027804b009a31a48068d8b12a91c5e38b891f90ea2db238bc689109a2d445a2891f16b21c5c3bf491f8e2e093404c809b05722d9417c883d150638344aa88b590ee2d723bfc5d30c724694ac8471780e201bc036804f009621dc6a146898d1221e45b44689910e1d8443f8b5c8497026404b83ff088108de8088308801b003435e40dd849617cc48f824b01ba241411b424b8496247a24cd00702f9092e1258c0b01ba21d4968878d0d121c5c45a84990efe092c06e878d0d1222d443a871725a22f846148dff154a288443b8c152316077c68f4a219552293c5528a23049603743c6868917fe21d46148a211815126651b877e849721d4614877f0ba2228c2f685f90e2e13ec5f88b8d27522cbc5e78a1f093a35b471140a19aee42fc1258de3014235dc1e0832f069212645d2820120fe2ce452b8d271152031c6b140a1849a02846bb8d2707823eb44544dfd8bd648e2050c32f14ae12640118d27078222a4050851b0ee627e46bb90ec9bc7349c1e088a91aee0cbc1a485951bc5379eacc87209ac7008432085951ac6250a6f1cd270142276c19789f9082a4172125c05b14ae35dc69383c1065e02844548cd506923eb42d9824b1bc600ac58e4de3865e16540638d63a23227e2125c5950495311676b8e8496c718c45fa4af98dce2f9a55dcb3115e63112531c8db11b2109c74248219cd637623b9c2af28d2298a09fc773027e349c1e0882100562ffa11bc78d046e2282410c7731a4e228c0408d628ee721dc09f805b01b203721edcfd507b512661e08de2827f349c09f8499230a447224ccd270df204fc1e092f8827f04fc4848499018235dc69383c1065e208457c96111fa61dcc55d4af9827e12640608d77104221dc19f92cf0ee61decb24482187820cbc1bd837d06922d8c0668877170504fe24c80c1157e35dc69383c111460cbc19f83891f1e20841a48af9019a2e4c09f8b7a904321dc5eb4499957e349c451882109322a82410cd271042379a5b1c3c1065e0d2457c9094904320845b18d771a4e37f488288770ee62fd4b088bf8904320845b1887717e937f66cd8b7e9bcf228c6b1c27315412d8e69383c10055208669383c1104200ac5fb4821957e0f0419786b10dce27e452288210afe2fe45b181691ec92d8e6bb8a55041a1d54851834c957f349c626887705512aee6fe896094db1ddc9964a579a4e295c550413f8ef6369c882813f0f922d8a531c6ff238d295e693863101a202844ed8d7707820cbc20a8349296616548a14a3f80b62c72239c31b12160764239847100b251ca51ec06900ca196a519cba50eb64742110c35710fe08824c5cdc917e1257e2b186630d7124be06f8d54921f349c67548ef8bbe302a458cef70e411f4e3338a328f2712ac29f85450c111db6493894312f6248423c927a8cd32e5c5d68eed1781165e4c58ffb29e909465e882512a650d164638345119114b67938b831d122f9a292c231101a103453145098fa6295ca8b44e98be62a1a26dc96117f223f45f54381925e4d1a1a2c793095d0bbe2b9849f09d908966b18f4882fb3d2c2e9848d0d72430c8bd4127956e293c5598a2f14463d2c2e98d3d25fa55aa06ec87701ba049c60a8ba510f22eec3348c0b018205f45ff8c1d0eaa08345b88afb167208945f082451846435c7e54245868a26aa112c20d079637fc660845b154a1f541998331138a089490340dd90f22eec1778be110ea30a45d28c15041a091406e42ef909a0bbc5d28c1510f22eec106812718162e3443a8c2909f60cb47204345a3862a92177d0d7123d0a4e0e88ce6824f0d14093878b123d049e1778c1d0be6049c543910505262eea1a2c905123d0bbe48f82b98ef217cc08f857921ae21dc73e8049068a12cc2768de92bf50a4e5c68049174a247c55f8877094658d460a42518cea2f4a093c5f3114221e4093838083f7) (ReplayFast.packedGroup 6 0x23941368b19006e1a3c2338b1111f62cd448fd29b0fda343247dc033166200d41b48ea513e6273c6938b151a7222241dd86250ba2383c22248e5844a0d1459c873704da2c6445a88e50d42357a472c26d1632119c58886ef006a00cc01b8b570fda1cf45348f1f16dd22d674c8b208e6f30f4596437587b24abc9f38aac868b00d465e8b2500660d14792887f16190d1601b80350689089639b8375161a0894598875310fe2c921bac22516620dd459c87370eae2cb447987ad9b9a2c8239bc2250d4b221c5984375806e00d41a28a9286ab020c58a422586aa2ce443b8b25044a2cb44828b21100221d459a86e7006a00dc39e8a6114ca2ad4463865f0cca447c58e422586aa2ce443b822516490d5643b8b250dce09b458c8035006e016c472808111da2c7459a8b21165a1d444d58aa51cda324439b4345868a274a136c033006e09b458e858506aa2ce435285db010217045908a2d1a4e0dd447288f1166a2c543158dff0d6721e4586437584da2c742c28033006e1a942ed85c1145a33a41aa8b3901022c841ba86b3164a1d54584887510f23e5459a8b0d0db22c12359c8770d4b09b458e858516621a942ea91ba8d4b0dd45988753164a09b458e8585145a405c43f832d16190d561368b1d0b0a00d401980370cea0d542e0437584da2c742c28035006600dc1ba8b310bb617045188a6516cd176e33a866101ba020459043758b561eb2136c26d1662016c59c85ab006a00dc2ea896f06ab28c41a2ca651ac909b639180c0844b1ac443a8b3483e70cb49114169866e591a08ec77507c5042e7498bae81a3022c21a409b8f1e4cb204cd11101de36fa04bc273148a52f4a3d832d24fe14b204acccb17dd01ee17d826d180901c6425801080df3ddc452406d868a12741aa404f8c824062026c04b003e4634022404b83e62da4112804b01822d52025c04b02d22d4404b809b0b0a0dd40f98b690be61a945b6863103e62da40408b71009a07cc5b4807b16821d3c3c68098809b012c0b48b510bae07cc5b4808116e203a40b28b33168a102c5438b4c80971a945b6806d00de0134038804b009e089484581f316d201ec5a08b3d01a22dc40858b591b4e02545b2410b82d22d440f98b69044a2cf40608b5501a22dc433a86a516da01ec5a0809b0ba64ee45268a23145e1e442fc804716be04748bd40d1967a07cc5b4822501822d5403d8b4106fe05a45a8809b01022d6406885d3277229345288a2f10f223c4476810a81332d940b48b5100da01bc02680710096013c112908b0132026c501437596b203442ed410ba2fa042a0b4c1f316d2247c03d8b4103e62da445a8375168a0cb41bf8b3d02d22d341e586b3231227ca45ac1f316d208940608b5511f62d6431388b502d22d3404b809b10ea0bec5b683cb1bfe2a0c5548b71149e23b4712917091f722d40f98b6900da01bc02680710096013c112908b010223ec4828b7116da2d9443b86b118d122d60f98b6900f634b45a0416983e62da403d8b4106f605a45b888f11a5905a63528b6d00f62d040f98b69116a05a45b248b583e62da4036806f009a01c4025804f044a0254845422583e62da41128879168908964f28b4d116a2d443528b6d044a01ec5a081f316d21dec55f8b55093a2d2409f83c1082a2ac492c8db1167a44145ac4abf916a2d444f28b4d0d4a2db4112807b168207cc5b4877b012e026c318867502ca2cf48828b590ba64ee46c18a4d0fda28bc7c38faa93cb08943528b6d03e62da404b840b28ee2afc4f848b583e62da403d8b410eff1dec0ef46a583e621d45b4422583e62da448f8b7103e62da403d8b410ef608942f2c8ed0497203c73f422596ca07cc5b48b7101022d6403d8b410ef608946c28b510efe1f2445a422583e62da40408b590132026c3f687b9107a4bc454041f398ba0134027806d00de01c402586a518d2221c3ae8b650ea62d843a785e500f62d042bc81f3169a242c00d8cdf0e8607447e48d6283e707cc5b6804d009e01b4037807100961a9463488870eba2d942bc874f0132092c1128b7111e6119c4308b490f6a1ca2112c04d009e01b4037807100961a9463488870ea62d842f282291bc6102c4f989ef1d4a33841b488891b52037c32f85af13ca2d420f9c04d009e01b4037807100961a9463488870eba2d942bc85e500f62d043a98b610482090c3a788ff08962d3412588610fbe3ee41128b5d1cfe07ca5aec04d009e01b4037807100961a9463488870eba2d9447f807b1682112c5a6875316c217941148b4919163d245b88ea513e6378a112c5e504520ecc1f4822484970134027806d00de01c402586a518d2221c3ae8b650ea62d843f6880f193908965a4822504951a965ae8b6500da01bc02680710096013c72086a51a263752720cc3d2115388e4228e1598be1b925aecc5d00f62d043c185e500e201bc036804f009601346e4888916a2178c59e8fc90972422c5ae8df38646006c17881369bc7026404b840b088d179603d8b410bca2d846668dd59b922d4264ecc9d16e1358e59e8d631111363e06f89e49ac717442ee86e30d222d4264ec40b1be654da4cec78f0af23d0c742801b19ba0c8c40a810d03a2267402c86e08bcb17945ae8c5d9b9a2d625aecb4d16ba2dc420595371c2a27ba5aecb4d1b1e01ec5a0878f0af22d745b688ff1186)) (q (ReplayFast.packedGroup 6 0x2ac4162810898cb24844934c5d994e2fa2491c92312f5316e63a85e895f32be45f44c459a323032621c2ab1d4a1b2a61bc32d1d4130d648d873696e3247c39b4b6396c60dd2188c31118192aee56d8bef024a2eaa0b4cb9d0d622e6a018c03102d1012e0258aba8ee7012c3b94b6d8096409a3b6c03100961db25b4c0310096581a339c031009619ca093c031024d000e018804b00052d9e018804b25052236018804b11192d9602580311f19124602580310921152602580310a911aa601886a8833300c4025819889fb00c402584fc96c300c40258fd8820f00c40834a118062012c50843b980960ee2161c04b058506e601881b896bb012c0188cba96b3012c01890bc96af012c0188e808a8700c4025854296ab00c40259242824b00c402581248a27012c018851282bf00c4025815e96a3012c7f9469f8062012c34f4b4d8062012c85445b3809616ca1ebc04b07ad2d260188e4c8ff700c402587fa968b00c48214b4180963192104c04b04111626018804b0b112cf601892b4890f012c01884868d9700c402586ca967300c402591fe966b00c40258f4c837b012c01881bc8c8b012c3224b31809600c4b4043d580960f52596c03100963baa447c0310096223a340c04b00621a02594c0310096414a155c04b00620aaa592c03124c92c86018804b19852c76018804b21612c660258c3492af012c018895692a300c40258950962b012ca184b1180965092586c031009640da584c03121252c16018930c957f00c402592dc952700c40258c5a950f012c0189152950700c48f74a51809600c49054a3f8062012c8de4a31809648c24f5c031009627aa501c03121f927a6018909893cb012c85249d3809600c489749ad806243324b7c031009644024a7c031009642724a6c03122d5252e018908e928f00c482849458062012c817492580622492003c031000d248e0188922923b00c448e4943809600c4838493f8062012c83d49218062248248dc031123524a6018804b1885249e018804b129d247e025803112952466018804b125123ee018804b128901f6018804b00f923960258926916b012c4a340578096015a3d6c04b12851dee0258c668e6f012c49f46b38062412233bc04b210917a601889188bb700c40258dfa8b83012c64345bf809632022dccbd50cee2f42058c5d30161107e6d390d7023d0e86025803115b62eac5ca8bd11fb22fba1bac04b00622ec43578ae717ae2e6c2dc8c1286232ecc5ce831118350d566088c190dce0d521adc5f526410d5660c8bcb17ba448c5d04351866a2f2a136c1d90bde09b498441af835e17bc01d887f2b82370c457403791ea1a8401b4327910e0e8444441af835e220c1aa8c36844323d402d836f07b2345c2128351129a11ac0e6832102b2005406a822085c30b84193435580760dbc1ba84e886a30f642f4429b8baa2faa0d7c1af15d907f6438866b1b1a0d6c2dd410980620b7c7ab8108835f06bc48585be835f00ec274836f0b8221f42ed85730d660d5420f8eb30a6217d40ec94a10dc6370c23084e3125606bc355812d06a20a6c7a384b30e8607f406a46b386de107c43e85db0ae607642fa86e31d6614c41ec846d084604342ae86a59b8621822edc5f507da17040ec803b06de13a42bc930906aa196c43f80d70bb517062e095130b7d176e1ab812d198a52b41d745c186de1a1c345810d083e16fe01d84e99b922e547668bea883f17d40ec857908e64c221bac8f703b23114a8843558bea07644859309294e11cc236826d1d0a543c0d886aa868b23dc34786de84db15e4a53847304bf1a34348810c80eb12e46a940379bba0432018c031166200dc74e8b0480e71a4466f403780e62ca401b8b0900622cc401a807482ff12e42f384ea806f00dc58280311d3a2cc201bc03700622cc43b18b2d00e62ca434e80759b922c6201bc0310d4900d63be8033897217bc6d94031806235b40bf8b19006600dc01a8b3900b62c742c285db0b8100d603a8b21006235b462c817f163200d401980370cd638cc2e0407582fe2c640408b3900e62ca43bc80311ada316401a896f0bae2c1443c910506aa2c32018c07316521de40bf8b19006200cc4b4825f162a01d42749105161a2c1406685d7022501d612f8b15143e01cc5948b2100ea016c43c88f1163a2c349168655160901d6359817f16322c8459c866b006e174c8bd80751469097e0bf8b19006a00cc1368b2110f22c34196836713aa26342e98033006e16fc574866b04bd09b60bf808110ea2ce459a86b313822a7c01a80831bfe0cb41e589d5069226342cd896e84bf28fc59c42258ef641520f9c7ed22bd05fe039884d165101ce039872301822c742bf86ef05f607cc54940759e3e2a4a039cb31044a00d401b834516721cdc41388b5160a1eb421c86ef00e62c241bc832300ea274c532873d0e721fb43a78753265a21a47d18b250fb215bc6af817e80eb08941368b19006a00cc5498367161a0cd41ba8b1080e701d401a803100e600cc3ad8ebb14d226b478f826104be0a9c18689b913d20da41b38335083d1eb659887ad162a2cc439b826d16320d1459c8225006a00cc01b868f08ce2c441ff836911f6274c59a8a65123d22d65988737068a2ce44728b151d322c842338b1107fe2cc445a8033166208941a28b390e6e00d41b489d314ca) (ReplayFast.packedGroup 6 0x3b2454f84fb2bd6042a14bc29711861cb4803429781ba016c053865f120e0a5a2d8d4c304461f2446190070cbe03642fb8879021625545298c7b19362a9c58b8f99114916264d88928814f16c4334900711da088c05385f700f616e417c87b910ee41347ad86e91502349c5388e9b1149088e1118c04814f19a4053890888cb1ee45398aa51891029e05384650cd201ec2d8900711da16e445186e710f2207c08587c90ea2313c1e58aa5154e5a3c7068a851a96336c9b282070b122f9433389271612462a053c8790b6219a480388ed05f21c8c12685b91146207c08587b907962a445528aa7138a3a9453a8b431a7e0cb466a89eb26561ea43d7872f0dea1bdc15083670426029c48d899093d716c4334900711da0be403d85fd0c061ba4484c8772099237606380cf186919a62dc805b01ba12740c88669018221e4085813f139e2ac40418c5104521fb4a4580d88cd312740c8805b1f790a5e14b866903211e3648f8ca68b6316c4396c8771d2916c62d8865f200e1cb414b81908e5b197c2d890070cd321e41c48a8910ee325c5228e6f0552181682293aa8b6318142d84465980611945f445f7973211945ca45b181ba0be42d881910bee380c2dc460580b601ec17c85b1032217dc2dc887707764134374947f0c0a55022d8c5f7093a197c803807b05f216c43348be5180616143778e6f0cd74eac1968879175d19a603d822308ca199c43b8adb17ce37944ab45f78bee1ee460245f78f72088a232c66b0cc2037402d807a852f237446c842d102a34ca0e5c8dd11b220546af412f88520a5a080c0471f6a04bc0e58100854b2fbc5f38beb14ee26ac15242fd896e15bc275419f833e069c09840f5a00203d405d81a5026107ee3a98be683431dd4407811d28d501ee82082fb0bee0be45fc887717ea001404088a305fa01ec5cb833f12aa07ec5298c7b19362a9c651846513860a0c21281a08bef0bf403d8b9710ee2fd443a8bfd10f22eb42fb8bd3099233022fbc879175a01ec5cb887717ea083443a8bfd000a0bf437494e914a6297465889cb196e064404e8f0d1c362fda17ec87700f6323c5fc8005172e2fd4476874f0eaa092c5fb41bd841a33ba002c54717e601ec3348bf9023e06f43348bf90a8e2fcc00285f717ed00160028191110619a484f8bfd078201ec5cb887717ea10e417e80dc8cd3209c00280dd00f621e433442fd841a0cb41a38a9b1aee1f543544293aa4a15c42bb8293021900160de887717ea37ec5fe807b172e151c5f9800517f20bf4a748a53196203742fb89d717ed17de03d82b885fb01ec5cb887717ea1d5415c8bf6800b21dc5fa8dfb17fa0e2406e807b172e2b7c64787f112aa555c5298c7b14aa326c5538a8119462c5c76489c31dc2442428683d305fa14dc39b89af14160a4400284f88a8f220c84f80dd10ee2fd4356807b172e2ff413985f717c6291480385d30e5a2fe443c87c9191e2eb49ec8cc10b8a3b447468547020e2dca396c5f717c61ab48038bfd04e6037403d8b9715be21e45d68b611d1a2f4c86b8b7e8bef1ab45fe827301ba01ec5cb887717ea2b7c17d832d041a2d8422d83d10bee209c4268bf70dce1d5463086a88bef2ff403d8b9705f621dc5fa8879020a2fe44f5884d17ed12665528aa9044b288c5178c6880f721d403d827302da06f45e9807b04e6020411280dd17fa21dc1e584af05f23912112c07b04e617cc43c8bad00f609cc6d3808101ba2ff49688d8117a506f643c8bac80f701ec5bf8f9510ea2ff41128bf300f62dfc0de8bf90f1a241c4768bd30bee2fdc43c8bad1bfe2a945548a23145e293c2fc8035093117de0de8bf911da037443b8bf50dce21d44838bd30f1a2ff41128bf300f62dfc2fc82fb1bfe2a945548a23145e293c2fb849989322f8a2fbd03517a506f643a8bfd10ee2fd43e485f717ee1ac406e88f117a60bec9708aa51c1a352c9cf81bd230d17de03d8b7f0bee00d45f145f790ea2ff443b8bf50f9215f473282fa844b21d403d8b7f1b4e2fe404080dd0bee21dc5fa8bfd0d621f245fb8225121212bc17c8a5880f701ec17d466da802232203dcadf019a01ec2f08bf3010205b443a80dd17a604945fe407b90ea01ec5528bfd10ee0e0a03dc87517fa19b41e9872d06f6033443b8bf51c1a288c90f91110b522f8c549879103be34b40b68bf711e2241c6a5807a8cdb21d45fe80cd0cda4b2a396c0cd17a60f2c396866d9446271433685a29b032b7c6c081249bf7220c84f4de3811e022c05d435d90e232c46b6835c9927073c649812a9bbb27dc5164dd599f23aba6dfc7df1181152e146828716c904465e88bef172a152c0884c65845e31926c6ca07124d280602b8a00958308cc5604d6387720e62111c22317d5354eadc95da9a6702ec0868d3311b92b065608ea7250d34e60dd8b389a1b1bbc3fb94cf118e2acc5588e6d14e21ccc29f8fe699970be484840899c3a02221c1c2a9114909be096812b04de0e0a090c1211565330e35988ca99770d445454ca78f8e1f1439b4c9d980e2fb4b1d866100b62fea648c6130c1e2c2431687ac990f30948018935176d32062149651270531d6a73873686bb0d742de4c69949e05f2633c1890289042604c85851afa0cb41b58109020e34bc37986e70d6624847aa82df124d04262c2933b13f225fc20e8a2d1496))) (q (q (ReplayFast.packedGroup 6 0xa404b8101018201ec2bf863900722e745c281bd05f500e615c8029012e040443c86e7057200a404b8039104e0374060807b0afe042421c82fb0dce18e419689f9275603b43ea8b75041a1aa2084c63906ee113a080c039104e0374060807b1146435c43c831116c61b9c332857f0202232c0a8810919c600aa084c6e707960f445c9832d041a27e435441018c72157a01cc0dd018201ec33288a30c72220c43b887907260cb401c8103001205a462286b10fee08cc5608ed115ce132c4638e3b0fa21f3c1e98ab7083610745b6894b232100e6451832d0cca15fc31c8c6f0bc2033470080ed226200e46d68935143e33a437f82af07a6338452581b9181d025e3bc81df10ee0374053856b014e21dc04b80290572037431c887921ae0414a5e8191093a01ec154838313462a9454f8a2f19c2231c0fe84cc812f21dc42680290572029c39180dd114618e4441887907420dd42e185d30afa127403d85431f562ba441582a9070635c47088dad154a031c72b902280530ae406e88a30c721e4443b82fb067e140c24e807b0afe151c0848097005217e41bf80471f2a244c98e838305fa2a7c0868ce113c6067cacd928124323d7421b810107f5025e2a382b901ba140c24e807b0cca21dc04b856b857218e42cb41098a8e0ae406e8503093a01ec332857f05f621dc3c888a30c7215ac21c809723fa0cb42e981650212041c7ba8c0d0bf2150c93f8a4b02f9025e2a382b901ba140c24e807b0cca0bec19f88770f22228c31c92d10646241c86b85d121f61fb44638ab31562288c51780968ad70ae406e8503093a01ec33288770c724c1c1c14547857221dc31c85470abf2ac469383828a8f1dfc2f682b901ba140c24e807b0cca151a1bbc57f0c720ddc6de8b7a8a8f41dc9688b3e8a070bec43b82b901ba064409f8ab10a06157c33280d90a8d157e2f680dd0abe4b447a0455f81ba2134b1b450385f6037409f8ab1014e2cda23bccd11d11113e3328b771752157c63944338f2a231a1bbc63906ee37fa014c33f01ba0ae431c80a71b9e37fc92d8a9f00522df20dcc2df03710ae643b82b9180a30043e488a3086603046018f2300f639bc37387510afe11dc43c88f1175e17142278b991f2a3da45c0921f1bd511de15c8c050ea21b9c3e48ae317aa229462093ab154a2a9c2498495066e0ce40188e0d1cda2a1448d8a1b162626442b3873f10820c1454e444f8dce1f2450f8a2514462a2c63d8aa51a960d044564433980210cc737807b0afe0ae460287c90dd219aa219c84d0572016c06e849d180a30043e480a71ad22ac4693887926a90ae615c85ed0f1621dc17d88af1802030460186e700f615fc2198b81065a07bc54583cb13822f5400989071ed231e2219c78b0bda22bc601887718020bec86b8bd507961b9c5718487013e302c5cc88ed1ec50ae60538503086603046018e6f0572302c476887910ee0bec60086e7089e435c7ca8bd517320f2c04f444f8a063712219c78b0572179460542b9889e2f542198be510f20ae45d7444f886639bc28180a721ae21e46e244338a06029c5f2805b093a037443c8191175e04fc5168ab1089e435ca5e8432889f42345ea4433a1ae472a1c8cfd700f50ae63c3807a844f0cbc77a90ab15662ac44bf8a710c0e2c5a112c365139a044a085c33d07222474467867b1251025627b84f3050e30d2038c921136500160858c29012a001443c82250866107c15c884d044e01c2219c44f08660014085865f21b6538a227c005109a56ea219c225021630a43f48bde844b042c04a800510f22ee443b8c1318522bdc86b8b8b109a2fbcadd80111812538c2eb8f8107ad00460b682b8800b02543c588771826306c3738225083e15e42f98b8b10f20bec066800525a239f45d190750946497a002c225012a0bec43c85f3083e042c06080050afe21dc6098c1b0dce30a4425832d002227e44e78e2b01be172432f916f25250896060810b181215ac002857f183630a476d8cce812b0254426887917720cb40858225181221dc6098c1b0182113c3738cad0009089604a822510f22ee40b6810b109200142bf8877182630a4425832d08ee10cc60d44778dce40a452f42258216025442480050afe308443b8c13174621e46468bb9065a213460d8daf0dce345204ac095093a042c11388792b0102560858c2917de56ec43b8c13000a025440f89090f2205b460482731a6a150c7448b8b08ee17e411288c68a8728b45178ce9156639ec2d184930a8508965598225156d242643c95bb10ee299a40fc10b185202545ef95bb0fd321dc43c8bb928c6130a396c4950c5e39ea38ccab113ee2acc51186330b46058430645b18b62071a387c7ff045e38ea2fbcb210e6d14f629e85f68cd32c9438745f7923e4d9a2d8c8fb13110a5e2b380571439088e3a88a611502365c7bc8b13123a438a085c7e90446016c03d8081021621e42fc8bb910ee09cca31832d115e302402d899917de16144bf89f9130229345168cf502f9042e43c8b8b1772042c4788bdf04460204604805b03be09cc4cc924f17dd042e040805b109a09cc4cc8bef02160a5c5c5410b84463e5443b845110f239fc1be880f02150a5e0408c091d1a21e45dc42238ef21fa2085c2f90e31029e43b8879014e197c14b85b101ba23c495781910446016c82686e91cde) (ReplayFast.packedGroup 6 0x37484080350cbe4fec7f6406f801e01b4424807b010217cc43c80092ca203740158d2703222ea42028cfe80db003c04088790012064406e806f00da2ec45da8ba90f9237c4701406d801e0204004806f032204fc558806c81770cbc59a802524522b6a037c00f010200240b682fb0322283406e4009801e228c24e80bb02d200240b6806f05f6003c040807b0c62037426d8181154a22943e48be702ca2e0a0c0c9c5145e14b468c867516fa2e54053c20d002501be0078009220a1de405340099146003c04080bb02d221e424e807b0c6200240378a9f19c201b606e82f900d900265f58bb500122e1c5ed89a9243d05a624e85f3083e15e44828879002205a436d86e30b9a28f4a7b8181034649ba0b4c5f3083e24143c588a102d221e424e80810d5610ec0d28d3b0a4e265a0b4c579011a17347e79031200100463c5857900224f0c73e855910bd04b6290810d0a5e372a084c00f109a02042f982fb083e21e4318857f01ba1ab408f824d02122f6456b8bd716f60cb437380cd03de2a2c4fc83d107a6287c4e08969139e169cb518dd1092a2a4c3bd804d01c226140e4810e821318c46ff8d2701eb0cb492b40bb801e17cc42180a785f6127403d86310afe4114154835880531b9c05d400f90f221dc15c802900b601ec07a80a70b560bec007812d11e204242bf8639037a2bac60b8bd9065a26ac3e48169056e4884741819f154a2aa422d8b9d017e033c0638b850dda1bac7068ea5149e1bec1078edd092223740da818d21a906f615c802900b601ec07a80a70b560bec007812d11e20424373832d033f00a402d807b0afe0ae431c80ed27561f244b041098afe18e46068ae70d5e2f5c08492211d062a9454f8aab018e3a944bf89e312661bc4379891d124225944bc818d0c1a067c0c7840928ed067e0799679020106364b286630cce24a407991ec825b063409680a705f6003c014805b00f615fc15c86390bda3da47ca91710cbe2ab40cf86e72cae0644650842b05da0e0c1d88a9f026a278c8eb419f9ea22f5a0c6c12d05f6003c014805b00f615fc0c686af17364a94607418d8052016c03d857f057218e40c68009173e06f45c3418d8dce1f241ac412d85f6003c07a802900b601ec2bf82b90c72303460b832d0f921812007c2fb014e03d4822832d001d04467a286a1155a0b72007c02900b601ec2bf82b90c7225fc552800f03220f0458340bb8afe18e44d587c90ea2349c9d58c410672124c3f78222814f03d4014805b00f615fc15c86391146029c05d810310ee0444413819f0ba604b45d98acf2d2a2ec44d587c927621d445528aa7153e35c45178b3d09c20d7429f8715124d04b62e9857f0c7204b45528a9f1552288c51789e3149e34bc2d18b5f22222ba4304860d0d7a460c0ef818d12fe595c08083311245077e2e9917b222240cc0dc412d8c7237fc4d58c0d15ce04b20cfcbab054a2be46714111817600240cf811121ae2f42088c19f0176002443b80f5014e00a415c863905f6044486b8bd88223174c476805b00f615fc7ca90d717262f5c56b8110838b174c088419f90ee03d4014805b00f615fc15c8639038a0bec15c85d301ea029c014805b00f615fc31c8dff07960e446838aa5153e2aa47638a23145e278c52781bb16be182430693b929a614fc0cf85692cae285c4ba8100838b2eac57c93c082fb49046ff412d8ba615fc31c812d19d2349c4fb890f0b4246b415f860908f2280424b412d8ba615fc31c8a2d149604b42d18a23154a3d5c8d682ba825b174c31c8a4b0d7a28b4574818d22f6129c06780c7057607141e8898303be1bcc48d40bb85f602eca5e80f5014e00a402d807b0afe0ae431c922d143e35b46e0962e817703d4053802900b601ec2bf82b90c72228c5c28b77065a04b443b8b830dce1e444fc897f145a2a944d58dff04e254cc476832306f6376c0e58d5f1f4202ea096cb7d01ea2e14a5e80a700520ae431c86ef00b601ec2bf8b85158e2ddc5ba811104660cb41b589f910e625fc5458e75145a28ec50f87150c124444b4c850b168a2d644ac828b050a2d92088c32d06d61b9c71a820d13f225744398a8b1cea12a44d28a2d14c231ec4e58a1f092a1c5465a9699150d03d643b80290552213407a805b00f60ae417d8e47154a288c916832d16fa37845c140f58ef217e4457802902fa1de42fc85e5022204b41bf804701ea238c9fa88191b6a0af20bec8f10ca904b605382b900521de42fc85e500120be443c863910ee4e1424c8382822321dc43c8029057218e445187790bf221342f280a705f20aa40048e47154a2aa45118a2f149e04442288f9506fa05f49c241118ef217e42f28009109a016c47888d311261d143a384b71afe10b40d181ad032204b47c28111017e43620efc57f0c7200ac7638aa5153e2aa451189e3149e34bc2d185a10c1218344af94d3015211e40c58497168a27f44ba891f02021fd41448ee88373174c8bd8d3d1ea64ee20cfcaf90ba645ec69e93b9225640cc7a94169879655345ec81690f921b9c1a093aa82d32f6c5eb824517b104267c188a91bfe4e54aa64101815205840a240c1828e25dc4944097967a249a014c877005100e627b803080530ae40148097018201ec2bf80dd0c72040401c8b8310f204143578bb1032203347008935143e0ecc4f640398572)) (q (ReplayFast.packedGroup 6 0x242c06c807b17f633745cb81a50eb62fdc66f81d1278a01ec5fd8cdd172e06943ad8bf70e9e393c069437d92163eec6ea43758646288217cd0651ba203842df42dd865a49e20d6c5790f02218206cc2dd06ea2fe40d682f901b22e5c03d8bfb034a1d6c5fb910301a50be65fa837517f2006c17c8b96835b0dd45fc857907660dd45fc890b00f62fec1bf87b500b206b45fa87db03ae38520d6c37517f206b400d8b96835b0df45fe807b17f606b45d68761041a15ea1bfc37517f2242c03d86a517f50df61ba8bf906fa2fd43ec8781237d0df616e837517f20dfc485838507220df4367885708dd0e461c2837517f2242c16e807b17f604b44608d7503ae11bc37283230ba239445cb438586ea2fe4485807b17f633e432885770fbe1184433874f08be38221bfc90b06fe33e432885770fbe1b8422f886686ff242c1bd837d1aea215c7ce437d8aee242c8df8dd510ba227a1bdc90b025a23046b08d7486ef3b345cb435997ee090c5cb42dd85ba0d641bac07b17f6209c1ba42dd86f601ec5fd82dd06ed0dee03d8bfb12160dde5fc8375987a2fdc03d8bfb110e021c8af80d285bb01ec5fd82dd1b8621a21aec57319f10d662bc8bf8868b108458f42fb91ee298a16ec07b17f60b742bc8bf905f630f45fb915f068337245f143118f9e2dc217dc2dd0af201ec5fd808703490be603d90af17f50b7616e82e504be034a16ec45708b201ec5fd8c5f0dc506b603d8bfb035a222216ccbf50ea62fda15ec32306da11aa15dc18f03910ae647b8c6d2ce6298c40c810c81a7034c5f142b797fe23cc08842a5881224a2139ce85122d062e0c5807b17f630f44448ecd17ee2e5c2ea8e9d17c600d45bf418b80f62fec1528bff071210e479e81671dea0ed48468d4f0182110c169844515b209cc6e48b6681830ed419789f313e227144ed8349072e3a5c16c8197015205840604167876a0cbc5598ab1157227144ed89331c2e0d2444383971d2e11147fc844304ae059c166818b01522b92152cbf900f62fec15b827317e623cc3478e8517c6221c3a782a50af20c6408e8b970eb62fda15bcbf9056e06d403d8bfb111217441398bf311e6343a15bc07b17f6221c70f89f101422ff478a8bf70ea621ec5fa42a580f62fec7ef888917e617442ee88f316fe15e46ed8869102e3a148d3810c84e701ec78d426f8de62482133c07b17f62b7c44488870e9e00d45fb875717f23f2425a826717fe09ac5e98df30d1109ae5b489c51d4a34fc2c886ca84cf15e4479868f1c92375c0e7810c835f01ec5fd8887035e2e5c01a8bf710fe1d4c5fa41af80f62fec44390af1d9a1d6c5fa8bf91a3e2fda0d6c07b17f6178c0d78b7e8353124c38080311515069603d888717f504a643f8bac81a701ec6e48bfa81872fd402d8c14817b0374aae408186f2034c094400990fe230c3b783db017a403c0d68d5509f610b421481a311a60bcc40783fd049a1c8c0d4800901020e140d280c30452185c15e84d509a21b8a0d2cbed1d3a2df2061d6271512133c06189d5131a16f407481a48187589c26789cf13aa35dc4fc898d2a7611fc0d280e925c612b45028a09127a011411280c30dee24720d2c8891711002602d887b1f36002467b81a483531dbc05e900f085a2a2421481a3035a206446982f3101e0f6c02d88c307fa21dc01a804709f609ac615826f0252099c43d81a9091a1c841d28cd304f61d0c273426f90ee00d461588c309f610b402d80bf10f61c741398c8123ed09ae3b7928d0bea0bbc09581851e01099e1338617094635e44448af317da2fec98f8c9d176e2f748bd83b5145e250a05ec87f260a510421481a3035a1dbc3a284b3096e522c1208d8507b6016c1528877008e21ec05e848d093e1314263826f2b36034c135865b00d61b743ee8c2b035322249a440bda9161dbc3a29305288206b40d18d85096e10b4152887b10ee011c54481a9096608a405e80bf056e099c09885d10bea4fcc216805b1902222464342b7885a2a2421487210e3a1ed464083491616270462c8962817b090405e42a5885a10a446184fb07b6016c1fe82a5187e4a6cb1394811af23a2c15b8bd317aa16e45bd86271d190ade1da8d6b14550a96214842d00b60ff415280812c4e06945dc8bef17164e0c92c42a5854a00160048004854b52f47cd81a591120692144ccdf27e10a1610b877115a909c65268aa515663d5c35c88a51152251c28a8b1484a32224612424592fe250a0fec7db22c5077e25c9486837b08ec2038362803f007c0118262836f17ac0ec8344834b2e245e58bfb23f22eda0cfc8f30636211c46f418d8642339a0c0c32d23d905b6279862f0c1105a61bc8fd0827f15e4984812daa463d3a08fc3231cb90426234885508d90366485878306465434996406f836e103c734406d881613f202fc921141d005e1c08afc8023005c3f2400f869627044e48a8b19ea1bf42d3400990ee003c04080dd0012064402f841f05f604fc1e08a2d0022047c20a806d01b201ec128914b01762df2036c00f00be0044424810900f500463c58579083e05b49e1801100921a34348812d219d017e0048191001e020406e806d02da017a036c00f010200240c880dd00de2834004806f001e01b4424807b114602042f988792ca203740158a9f19c22a944e28d2702d203d47d341698102) (q (ReplayFast.packedGroup 6 0x106c387484590de316a421c8f3191500960128b568e3315fc38c4841830e3cc20b6c57f02d9072e47a81ca9067008446e40d199e603421adc35b09c520ae0118b5887e3240c1f840b38f1202ca01ec77d0079207e0128b548fd3008c5a847e5804a2d123efd52f0a4d0ade23382b685fb1dd417e477380461dca3eac8f5133908fe045823e8f97204462545058ede1412225c9030895143e408850e8c371e2430d479186da31aa02ec76f00b90c4e03483128f1758942a347878bce4fba3bfc80f27e11de668d857a8ea350d4281422d845a16223a1ce3d03211cfea23854684ef09dc281473b9866140a398c49b23d5188e31180728e3b37bc36d471788aa15ec27084db1a8e4734651456990ca218418d85688d93221c3a986c88e030ed4afa4005800a4392128c00504a10f9600283e48dff001464e46fd800a32ea37dc005214d0d4600283508097001402546ed800a37f2375c00522491b3e0028a408d9b00146ad46b1800a327a354c00518e11a9600287ca8d3f001467b4279800a09e2208c005082119ae00295e08cb30014a6a4655800a4ca2317c00523e118a600296a88c2f0014b55460f800a56a2303c0051ab918160028e548bf300148dc45f3800a55522f6c0052af9179600296268baf0014ad745cd800a52fa2e1c005174116e60028c068b2f00145794589800a2f721c3c005070d15ee0028c1e8ad700144864569800a24422a5c0051101151e0028c248a5b001448b4527800a2fb2290c0051855142e0028fe08a0700145db44fd800a2e22270c0051831136e0028c1089ab001461844d18c722a8c454438b8c1218440cb838a899f16fc2038368899b40242c280af225626044c7860c86ab00141aa44cb8b0a4eaa264c6eb0dda1a7a263c78f2ad113163c780470bea4cba261c00517da2f2c6e38b88895f02fc095405b800a016c0398bed0b0a327461290030c1104660028e6d110e046224ec005184a50ec60844998ae6139a248c33307b509ce00288db04e6238a240c817021911fe0028af31796050c09e83da88e30cd4917434186820b62227c44f166d118602d807288bf070469c4459992218a430744518f56152c3d4444f81422ac2002c875000910fe559888d1cbd10de2c48290885b25fc30881eb09022482215cabb17a1107e2c28dd30b750fee197814112fe5ab21a7c02100460d3a17fcb3908920bfc1e38b70832306445e540dd81ba309a1edc4f709e630d21d3c7f515310e968b386bd0e6e05bc1e48348873b1dec9a5439b925e3a1a14fc405160a10fc4bb877b053e0e6a1c9c05f09f10e4639885bc86b30ccc4904087810e1cda1a0d31315590b6647593131b0e3bf215bc90107be109438b8af084cf1cd439d86f10955078647d8a42835f363423e41a58d6e1f920d0c1e5042501ee2df8f2480e701ec5fd80731b9a2fca0c5c5651ef9034e5908c50806f23d401b930f155900de47a9315006d021e59088c680e70694069808700e601ec5fd875721022fda094c2a926d103662bc85e70b99021e06c8bad00f62fec444807b17f617542f1808717c503665fc812917fa03645e9818b178201ec5fd88890af223fc039807b17f617442ea85e31df21b6c5f18b7f03aa073c45e93ef0b920e7461c86c6825303645e9818b178201ec5fd8bf900e62b7c09485d517c60adc2058b6904d63a945fb8d8f1c5505d62bc88f3034104a603d904680e701ec5fd834104be01cc5fc807b17f6221c7668c3d06b20e92039c17517fa01ec5fd868f17fe03645e980730cbe06943a784af1b522ac455c8d27126606bc1e58128835f229c22187b505ee218c366886482eb03645e9807b17f61a3c5ff80730cbe102c43e8bad10f62fd44658ab31d4a4bfc443822900f62fec3b08753172e516c5fb4129975a3a74043c1af16fd01ce2ae81e100f62fec0398bff1d0a205c40d839317f101ce0438b9700f62fec44387630eb62fe45fb807301a5021e06c8bd300f62fec13387ed0cbe021c5e088c71e7a2ae4499812917fa221c1dd8e0308861ed417b883319562fe2094c087178203645e9818b10fa2eb2043c2670cbe1fb406c8bd300f62fec25788cd1566069455c8933156229c469389c50aba05d416c8bfd02522fd426480871c7e1ba43d58cdf07660a0c93941298e462b7c37c812906ef0f2c27e832d2b250b6606c8bd300f62fec32f887b10fa2fd40438bad0dd2204c261825f148905d603d8bfb11862fdc32c882505ce0bb444380d917a601ec5fd87ed0ea62fd443d8cab17fa1ed43ed8a59189a18945d68e2302ea0e9a133c2d900f62fec47f8bfd1112221c069825f10262fdc3ad8b970bc62dfc0d7826717590b6603d8bfb068201ec1ed8bfa83c30bcc0f040d985b20ddc06c83910aba0fec762882287f70b6403d8bfb072203641edc25f05e2221c1d2cbf900f62fec3b18757172e33345fb437787220b645fc80d900f62fec3478e8517c6206c5fb875706ee583c5bf437781b20e4474282d917f201ec5fd82e711ae23dc0ec847106f20dda1c9cc3d17ed0e4616c8bf900f62fec0d2875717ee42041a04385ab6622221bfc845108e242c3ef8d7519f2194c0eb846f0dc20bcc0d8855d02190b6606c837f108a211c485807b17f6221c44485d105b21b9449586e300b222fa16cc37f01b201ec5fd81d703a21f6c66f82d886ff) (ReplayFast.packedGroup 6 0xd5428186252d323d2c90f9111103e13f43ba8ff10f96078c3a58813007a091a09dc6f90caa00040c880ab0e5221f409d87b50a9e181a09dc6f90e5219540008191015603743e187c10b721ed4281813b13e62acc2a785958b12140c2cb88c91a9e165440481c529fe1cda2cacd41164223222a7c90107be440c3e58cdf068a0e6e0a983aa8277051c3e187c10b2e1ed451189c50d3a13f4066839b0b1204ec1aa439b819a095475892d50e6e1c244f485a486ab2404a8041df938a25fc2ca92d513d1051e34e869e827718944e28a2324f904862dc839b09f9000637c80ab01ba1ca432a87c30f821ba42dc85970f6a153c000865f0dfe1994338866f10fa140c0ef8415027627142dd812112520a344bf86e90b0616042e0805711ca284c4bd8e29028e0d5453c45c18b02160c37483bf220e0e5c10389df000e29d45098e28824327144f2877b0242441c1038a028b772714374880912fe432c2c185ba8277140c2cb89dd14e604ec1cb8657077e17da09dc503071216e42cb828d051e24a450189e50ef6033c1df85ed026a04ec30e86230096193423a850109821aa48fb41df8a0616e406e866f0ce21ba4270800503be24042e08ab316a5195e1cf87b3026a13bc31145c18dd2037400281df09c22714736897f2196160c2dd82cb0462170c191878f0e2516ee2cb892900961dec103910683bf162477a8405076a2acc558897f2196276c2c18397051a0a3c02540018df2195439480ab0a9e00040ef422b8d361a5c0864121819e288c4e285a70e12441a000c0dd0f861f0437485970f6a105443e8503000204843cc9293119e27a45598737138a42fa090c0010a0610543748597024208ac46787ed100e20242e085c3041a16ec1df8cd7220d16ee3bd8737125227a44bf887313ba3c7c869839e84572acc55890cb13b6007448d8397077e1cda090c415071216243808f408003140c20a83890dd2165c000828f040e41642bf85bb045617042c48f41076a04822e0c90114d908ae2e1822b164640122ddc7ed19be233c0c48ab3156227144ed910718ea0e7a0efc6f90caa02ac2a780dd09c2001443e86e916b62acc86589c5082a4a4c55c87c30f82165c28185bb13d220cc39b83bf03bd16ee374828f040e08e44ac454f87120d421dcc87d0a050d564db839e85cb0d4496641df8cae140a0e2c1c103762dc20ccc397073e0ee40a089288157118437c86550e52239c3da857f0156148434f803702221a840cc88d911b63cd45568d7f05ca077c431878f06a9066647386a1102e2ab459d40ab8b72118431386f90afe195439488e70f861f04374859703321fb440b880f102a02ac270810d0a4e1a8c01b811115e216240c8835107fa27e473a887312fe29843818493136e28ec6cb8f790f262ca46b18a048333239c0cc865f11b106662dc84610c4e15fc47387c30f821ba42cb87b50332149c01b8ca111b63cd40c8842f0ea251cc52590828333239c3da85ab11b23cd46f1810d0a9e218443e85030f6213843c781c50b8502ae2dc84610c4e174c37c87290f861f0437485ab0dfe205c40a810d0b7611842c2859719d227dc4fc87511ce216848eb81910156066409a81e31dc516ee37c8729102e205408685b908c2189c2e985850caa1f0c37485ab0dfe165c5168a4b099a16ec3818e7b1cea287c4f1860923ae04d42e082b71dc616240f192fb07b517060c8833b08fd16ee40784e108c216e42e985ab0dfe28b47d484a70b0a16ec6638a610fda1ba42cb85c10e69071623085ab0dfe16e431385850b2e07123d8c8e71e2a12f46f181b10f9604323a8c9f70ea213dc304475193ee27e48eb833b16511cee47988de8e5315ec3db84da8c2323a46a244bd91ce34aa213c7b90af509de22b8277175e12f45da8467174e23cc4078427175205d43ba8579108621844348bb90f6a0bdc39444bd897a115c2818dc91d3a2eac01a8b76897b140c7668b8e84ef09dc6e1850284ef140c3568aed08ae1ab425c8503111217446d98276872b29c44fb887110de1ec41ca861088af140c5d98457197a2ec222bcbb308ae21ec2138bb92ca21bbc2308a8910a90e2e4fb815b202e0ce41ed838a88af115c2818dcd08ce2eba22bd3e3176910a637b86f519d227dc7388e7b02da475c05487e4884f109c8a88502884f10a421387d5171d109e281842708522abc47b875b176615e408e8e8528c910a655782b90e75109e2138429276a2abc22b873b15ba1d4222bc74f084e3a149da842911ee140c40a857110d2218422b832306421b845c78def0eb612f45d948558afe4904015484d8a4e064437585851be90a266bf82888d570cbca8e465b9076145441f44c983aa192c36e430f90da13220dcc6610371082633a8208846f08dc187438b90e20e2a15bc037056d17ee2fd86aa8c4317ec32d40158bf600520acc5fb02b101ce31080728c331864039461d8c3a01ca06dc0db00e513fe27f80728c9f193c039414b829601ca30ac61500e505360a6807282a7054c039464d8c9a01ca34dc69b00e51a2e34580728d0f1a1c03946858d0a01ca325c64b00e5192632480728c8f191c03946978d2e01ca3b6c019097e1c7a264c86f099106e631381b88a8700843b642098b0a150a00fc01f04110d3e1a789d29093102c62148478cc2341a367c3730d9d02ee1da80ba8e1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c06e843f207657ac4bf8df5156227044ee8ec1072e0abc39787c105d110fe43d86ea88670dac281887b0733170c2bf81910b120ed426d86eb013d0dae43f887d0ca90ba61cc8397028204f43cc828d0e6e233c33c891e85b704d430e42b3842626542d941a187fa11bc23581d9070d015e3b588208003000402b81a0849716e4639858883bb15fc30491d709ee125c0b08a008397189c2bf80ec810b04f40a0878c80af015c06e800103ba02140e542478002136ca1681dd00ae037404282470976140a123c4610b121384377821f879621520e5c4e10dde118426d887f285e02a4230857f0b7250bc31587c5285613843778597039600dc32f85270a42087c1b58a8b143e125cb4c89ff0b65087e2908e748153181442a408580ae037423081dd0002136c2dc87b510fe50bca158079084e18ac2bf876b049623d42c486051bfe116c55281ff144622c202bc00100ae50aa03cc69f1a26148202bc001034202a400084db0ed6077404285c300f206441238dbb0b72015c2bf876d0c2a0d140d381530d36045e311861d0a46045a0d3c10d1cce0ba416d405789b61dac2e182471b760cfc2dc80570cca37b4a1786150c720d140d38a23154a22a41d983ab0752036c0a9821f2d15069e36c82b280af170c12385b9034e287c4e084330a3618ec02b443389b616e470082b39a2613f2123c8270b72165c29386ff0a4215f412381a7143e29244e0969900ae07cc35986b9224e0aca02bc8270b2e1ed431286390a8e015c1aa907d0b11069e6708433151501e603c8085800202140d0c427285d02060e98080810b000426d80a90a9e21fc28181dd0b72165c0d080850a4e1bfca17857d0c7210fc359897f0f2a397a042c3fd263a1dc46dd810d082a06446668241010a3d7425f81a70356173a0d0c4db263a21fc28185b9285e18e40d081f38b72165c29386ff198506862dc86390646136c43f85030ee236ec08681f303411936115861c83431f1c126859711924cdc55983b307820f4c4e281910b66108c4ca8f0309fa004c0d08e3a8a9f02a400084db10fe140c3b885970b12153c3a3822900da50b22a7c58909b621fc28187231186165c3f6860711922acc55c89c512660ddca1745198c0a181c99b434d8f061c4c43182f31f81096e18f87dc8153000426d887b0002136c0ee825b0152138443f8503049a00142dc85470dde165c28c8ab119920b447d8841b1232247c4948a13194e33ac1e980cf154a2a9c4e290cb12fe29d41a68a0303ce38a228cc7c50f8e1ee42cb8d27202e33ac65385b30ef627a450a851919920b447d8841b125114665598e6d0a3102a605484e084b7001427081dd04b6153a30ac4db10fe50bca1586050f8e1f1431c88a908b62a9449a8201219620ca2a7c5c31186181c9ff430d8a4e1bfc80e425b8a9e06442e184e10dde00140ee85b9046617041fe841d0836096c68a8f091ca615fc2c185810afa19bc5308a691252249c0258d7714e23c7c4fd89671c520a0c0f392ab0a063c9400980f284b700040ee85c1083610742e184e1046610e42dc85970eb250bca1586390c2a096c06783d31269096e3e287c7194e16cc45a891f127626fc33782d100860c346678ab3129e269c12d4615819a1bbc3e28639126a03b41e985830b02329c415891f1d62349416845c18b86138411980051c75153e2e184e1000a07742a745bb90fe140c2a9c0a11a61153e20a93fe8a331da47bc451585064aaa21bc2d7086d12ee000887f09b504ee327813a834b172465281a485b7036c1d842b385be14f2123c5150a3614649728cd91e95015e02b8a7b0fad0776000832d2855021e3a7876b010d070627786188003000419686f90772195209dc64d00d502ae0ac801501a9021e4eb84e0804b18ec06780250b4d000637c86550002064405580dd0e521ed404384e1015204ec2be852703820ff4303811b920221f41ef8355256e0eac327864d152a054c30a806b24963f8c190810d01b611ac23784bb03ba046c2e741c1827602ac06e8087000a138400086f90e5219543e187c10b721ed4123866f119e2acc5588ea51cda29c41b180dd0b7219bc2c08583000a13840c88597046608e42e189e912421cdc4d9863b2426325429f85371cc61d3c14585890382360a145c901064654b438942478b02160c37480a90f8616e42cb82470ce2233c5588a71051608e44908552851716e43388ea9119d091e0548597162256542be85810f821ba46b28e530e0a12ac5028a0913f6280c48c84f9051632544ac8a78827702ac06e808709c21be432a80010e521ba43da897f1566332406e819109c2333c37f865f07fa04ec20585888277037427080a907be0d5495b83ab0c9e19340a9806b052a1adc06d40a98b72199415940878df2000405587290e46021c09d81470b7215fc3748c570c4e15fc06e86650f861f0437485970b4625fc51d91d702c223944bd857f12fe28ec559860923ae1e5c0548145032a233a09dc5b90c4e15fc06e86650f861ba42cb85270a423cec20f897f13f22a2c4398e7514762acc5168a1f0e1218248eb84cd0b461e5c3cf902303260584467895905b62d92043c00103221be405580dd0e5219543e187c10dd216e42cb87b50276149c37f85210afa3cec4bf8a8b094629345598a1f048e16246b992fb010d091e2be890110fa) (ReplayFast.packedGroup 6 0x1bac06e86070a061f043e1832d13f22a2c4e789f11382020c71582550ef626144dd800f076605169fd81150289003e233887d0a0616242bf832d13f2273c4c0898f1516270406e887b09b623fc1c485970f6a23043128f4f02ca003c65585c2801f1f043e1832d04aa1cdc4ba857f041a50dc0078cb502c5059615a83150869051604f8441059e0c2a069c05700ce151c2bf80010f6a0f7c481887b10fa230426d86eb0e52140c3128f4f0ca20adc196832101ba2a2c50f89c101a6076427e80cd13ea004a069c32d13f2273c38d846f19ce043414983fd193209d43f692930a3619d4293408592060f7c4608f4f064246fc4358fcd10a21b5c03fc71b0219019e2bf8057071200042cb87b50552109c3e3863100ce037404285c3055e242c0c68ca712ea10cc03f81d703a237642708233071629846b284a30af221ac1ad83212b3101fe02b83890afe0aa421387c70c62019c06e80850b8606342cb8ca712ea10cc15787bf00021ed403f8dd90312034c4fb816509fa087429386750c1a18240a2879b003908766ec88a31c9e0872069c9a501a50876211890b11c217ac2bb86df10821882069c2af0002109c02b83890afe0aa43e3863100ce037404285c3031a165c653897508661ed4159807f1bb2062439185b3142a24ec48587bf0f7215e43b2886b05ee059427e80431bee544c13085270cbe08bc5b280d30c110596318942b0a9a0594293407f871215fc31880dd0b8610cc485859709c20874119838b2886298438d8d65035a20942ae892b2a2617442f384fd0a4e19d403f44338b2e1dac04384e1071629820c6c067055e109c000808505521ed40ae818d086601ac21f8781043b15dc485886b10c20c6c7a3810d0aba156c10e835a887f15dc48581d103b201243c0849f035a21ac24c831b0ab60432219c90b06420ba62bc8eee831b05742138001055e242c15480570f6a1dac6ec81d105d2063403542e9855e000421382a90ed61ed46ec81d1121618c43df857f0aee50ac19683d3019e47dc1a485d113821b8c4f1944d15150ace213800112160aa42cb87b50fda00143b58dd910c621840c483210aee2c84035815d194d0abe04285c300ce037431887bf0b2e16245b0942a82c70f6c93d408580ce037421382a90afe015c00085970f0602142938163000a1e5443f931d1b76140c086848702f216220b1c0850a4e109c154878300ce037431880570002058c43f931d1b76043428c81798f06242c19181d11b3e339a0b1c42700ce18c42bf8057071200043da84e119ba03743e385970b12181c99b88c9079e2ac465389750715021621382a900ce03740008675010a037433a86310afe21fc281832d02ca13f406986090f364a4c1fe8a8f0c0d034e4fb8ab125dd021631882a90afe1e543cb887f0c12140c8c58a3a80cf015c21384670001015e00085970f6a06441a882af0566129432a854700ce118402b86310afe13843778e071516260453089c1131e0214069832310fe14cc28186171b362a3c27e40d388c215fc48585c30466345439e874f094615e40d6835b2b4e20542468e85021a39d4a8981d1197e1792042c803100a1e5c042885a80cf12942a387c50f8e0d440c8859701ba1054033863108662acc17483c518a22cdc6a78ca7101219ec48f406781ba12942a3865505660abc1a8819100021ed403381790ed6376406987950b75034e0c4859710e625fc4db8ab3087e10541cf839702c6034c653417980ce064406e841506a2558c270406780020374252865505660abc1a887b502f215f429386851216019c311861d0c8e192c03590c70642173c2e38ddf0bd61b4475a8ad122c5019e2be85270d0a242c2f6806703ae192c36f86190bd6431c9cc4179832210540bc4187810e170a0bcc57d0a4e1a1437c8547032221fca1594a90142273c0bc81870976188c863851b9dca173a25dc191026a4dbc69185c913ba17ac4e28d9b09f905e6342861d02f217b2252c2af00020acc485835103221ed425284db0dd6146c25d84610c92037446083b307e6153c2be85270d0a18742f6d36f1a15153e43989b7072e3d643cc81352526197c30e44bb8a3615fc25d451b87fa105479c80dc897725fc5598873136e1f0c3e085970f6a12ec1cf839702c605041d987370a36034c06e451b921623047a783210a66185c9cd44bb90e63c7c3da843f01ba21f401b85030a4e3cac27e85790bea25ca252c8a3285910fe4bf8ab30f323142219c57f219625fc37b879d0f362ca44f042e993ba2acc17442af855e0ace394842728590abe1b58503032216241ff82af0caa151c37c80a113e22ac416d84610afe02844e787c70df20ed41ff859725fe08a43bf84e10c5e1bbc11c95eb0d56270406782b316850b6e2a385890b2e03741558cc9138a0dda157c1910b120dac28183b507fe0d4400088a3055e192443d942f0dd61f043e182db0866081c1478cd71d810b6e281819106921aac4e0857d13b2149c2f6868505b510ce0c88503076a0ffc2cb80cf10661cdc865858112ea277423880ad0bd90abe45181910b120dac28183b507fe0d442cb857f086613843778e070dfa0fec355897f1bea29844e080cf13ba08ec11c8ec1072e0abc3cc942f0f821c1441987370e66129448f4433886609342bf81910b120dac28183b507fe0d4400085970e46)) (q (ReplayFast.packedGroup 6 0x136c3aa88010dde00042cb838910fa140c19883330d8a294c6588c9b0462398c3d4955f052211ec03842c99e9e1f8447f85790ebe170c37786490afe00045458a5310f621f426d86c50a05042e270810b00020fc41648d7503ae0dfc09f85e70a4e15f42e885791ac2197c1f987d909b6112c2e188ff10021bbc261871b10fa10ec08685030d0e1b142408a530752326c1fa42c98896170c47f83ef11820d5443d85030766064493684da821713841f8844b0092170c2bc88ff1002230c00086ef0b2e18943248f4f1ee604b414e83210fc23d1c2bf886b10f61d3c26d833b0daa0cf441282cb05e60bb416481ff195e294c6708cb119362a2c73191990f52557c158847b02164adc0c8433d89b600042ad84e5091a214c6cc433b8afe15e4000859708de0ff4a39810d125617442f38527090219d40c888cf25260cf419d8ab10e320f6c1ca43f191fe2004377848b19f2047c2e18ed30af23d3c1f883210fc21d3c43543f183b219241f8857f06de3ab4281448b91fe15dc3288eb2890f15ec06e91931cc1120629384fd0af2242c1fe8345084a175c06e83d92a9203a42e1923b146a3c7c1b4822904665084270403f89fa00fc28142b58c622d2a0dbc89510460bb4955412f864623d4097878f0569061620d880d047619b2008c78f0c3601ac0e980108263118402381d90bea23dc7da81b702624cc40c286210d2a15cc9e941b78bea07647da81b7030a0d720d7c6ef256218e4338866f154a29649d58b111cda106c0d78d6488d711b41ee835c877f288c4bf968d0b4d0e2e2bf8f0a86bb17bc0238dab071505ce27b80010f56287c2bf859703220a3c14385db08fe20cc33385a308a21ad41df8172863b240c18e8f7306ba3aca220cb09233a248221fc5eb073510ce9a088c715062322188c4330d7e360c5258a490ffe1ff46938ce1235a22947d8831088673edc31f919484eb4d047d888c70ffa253205bc1d90bea02da01ec03d011a09d218ec9031cba230418e8f4e8737097c459436b8526026a175c9030c922302163c36b00210a16265852682d30c8c6ba890102d103c607880ef0095081e561891c8307161431385d3218a168c06f82ea8167076405987e280bf165c2be85830b02149c01a84e11a1a088c52a8a71273e1c3458b820700be4a5a099c32d13f22a2c4ae920315022ac45298a75107633ec628870d103a1eac58b9011040e2842059c903058e1f9c29580b2816f011c7da8db9050a02dc259873082131f6c0e983dd021100462f7804707160e6c099810d0022060c644439b81f20e2e2f78db886eb206c98240ff808e1e2407f42c7863a0b1c72e436b808e1e242b685f51f6a40047d242e78afa0cb467d8ecb15662ac43218a2f2196349c0ad90c5235a03bc61a42cf8cea18c4765416987e605a215ac8f506464cb47e6848085671a1c30c4131826233f436f42af8c4a1862008c92d00210a4e344878f06460bc409b8811007909d63c78323011e15bc6d281368167240c7a786e480e705340394081808e126c04080b284c31d643ab85c2846b15ec2a386ff1d9506b6324861880d3036c30e406580d2019431041a1897e122a0c6c6470c9601aa0c3c4eb0ab64cba043c1d119bd01b62b8855d10c1015e485818c801f242c1ba400180021ed402b800f00da034c43d8547084e021c1ec8781030e0516323864b18ee05120c3c781121607942bc81ad10d60b9c08686870aae1862043c06d0002015c00780d310f6151c213890b08c2037415987b50a060cb404386470c96510c0358321028a1d3c3b5878309c2170c11981a1190905164858fcd10d60d1444f40878a06003c23080dd00da000402b80d310f6151c15987c7084e0e242cb87b5010e3b4c27e93fb138e299453a81e5030e376427086ef03de15f429386850c3a05148f98d650946517a0c3c783030d0796485868b031b0744a4a41638ae21a1c3704087801e118406e8087083a106c1fe850300da000402b80d310f6151c213890b0b2e1ed41d983d3194e247c29a816303b21c6c1cd810c82c7242c0b1810d02f207441c3846c82c7118418d846b070e4c741a640878f6a000402b806d01a6003c43d8547084e140c196846101ba0acc3e38597031a08d41d983d3119238ec6538ab31d4a39b4865836501be021c27e801301c2079448d40879216118406e81d9023e170c2e080871bb2054c3458162846b0cb443d85470f8e1ed40c693fb043b3b4c27e418d88c203741c48597138e270453a8ce118b2233c1b183650cbe037c0a28a8b0dde13843b58dd902a607440b1c4230365051643685830b02186427787b3242607b403840d380da003c02b80010f6a1954394864906a901b6007846100ae00043da85890c0e0dac281832d00da195426d86eb0e5219243db87c10f8623fc46083b307d215dc06982551382316454583650afa037c29386850b92187437086ed29ed034e19686ad0b2e1cdc3bd89851376034c4f4897f13f22a2c4f989cf13820d8c0a2836481a70cb423080dd040e3b044e08d7718b22a2c4f88363286e15f411a852706161a1496f844080db0dac00784610c0e0374a168503065a16242cb87c70f8a1814155806d024a271486588c5019e1fea033c2cb0521003e033800f285a1ca2007c0d30b12015c03385470afe00043568597104e21ec233887d09b6) (ReplayFast.packedGroup 6 0x117c5028993136227ec3bd89e50422484c94b80cf079243420edc4d509b6138437780010af616e429386ff1a923c2438b8e3700c22ac455b81ed060a293c0ed41a190f61c8c00a86fb0286332c000857b0b72162437584db03322acc5588ab5156e2ae47068a2f14e22a1452789330f521eac71c84ef0b8606840fd80350d3e162427e81c30c0e111c1a988370cbe199415786c283f716e42cb85210a4e1bfc2be8e910b6e27e405781f12045068671c85c314e21ea427787ab0b72366438687bb074e20e4246849303ce14dc0ed81a1006a3e5c052869f0096207c33892fa83b716e429085270dfe15f474892fb13f202bc40f41998286005424c86fa828721ec0a18c2e82b3177c5ea4157806a2e0a0a1c87b0286005437d83b1111200d434f4143802a2bb20a0c5d503f503d62bf86332a4102163da8d750e1a1c2c0ae8a92810714fc3248d751176053436382270c39005643d80f501ba16240ab86eb002a1384002808303220d4404285270a9e381c5588158810b064403888ff0afa22640b284fd0cbe15e42aa408381ea138406e815700e2181c47f887d0a060cb404185270a9e15fc0429292810703d406e84db10fa140cac685c3065a181c2be92930cea0fa200ac0f509b61bac06e80010c0e16242cb81570e4600540c883510106149c0ed857f13f22a2c439897f139e27044db8a7310fa140c1da90bf1d2e0fbc9fd8451028602b6403894481070d440c8857d13f22a2c4398981139e27044db898f028221f428183b51c56020c85f8ae11d2e0e5c46280ad051a267c4bc41418afa0d440c885970cea05940b688071012066414387a50bb6184c31981410bed005607a84db0dd6037400086070b12055c43e85030632149c00a857f053a153218cc87d0a060cb426d86eb000215f414e89f9139e4a1c11487470fda337c94986750a7d076e47f887d0c921a140d6861d03b6431c29985c683b70fdc6df40f587c6055c47f887b10fa03d457d8be1182a2eec374832d03b6153c60e857f0ea6405c54589a514a6270470e94231c8609542bc85e70f0e178c3bd8b8d12720e6c02184d7174a1e3c023802f063213b42588da1094103d60ab887d10f60f8c0ed854f01ea2f5c65e8bd881eb411444488870ba215fc2ab832d13f203d22abd1e71761153e47f86490d0a53aa299c6d30b9d076e0ed83e284931dd42a641db9112221c2e8874f115d00560ab88ff0c921a1429f861d0492053406d80150aee1b6c37085eb03b50f8e43d83e30a650fa60ab878f0af223fc324853f27ba153c343810d0632368443483e91f81153e36d86e129f618721f1c3e31b921f7c5f343e382ae15e447f877507c6143c08688890eea15e42e885e5008e00bc0e784ed096637a4372453f8c9214d60a9868b0c3914ce4438dc903f707ec29540758bce1dbc03a452b9b922fa20abc87b02ad146e33c853f0c11146634285c6899715b427544bf888e3c5c222449b822a111a22ac25519da4a6214bc65b052d1066494891f0ef60b0c24a939e85db124c96142278d0e04320abc2ed08aa126c2c480dd0af6332c26d86eb0322055c28184050be2089c20c415785da115424d80dd0b12064420286eb09b6332c2bd80010d5a0cfc2f8815709de135484081ad0cbe0d441644157880a3bd42f885d915662ac455a8e0d14e22a1472181570e19127e25c960b04be420224dc5e709363a745c188870e9e135425c8db28937221c26a83e50eba00d48e24157994620e43dd815688ab115406e8c23182a474c5f8445585da0d7c2c48ccb0dd6149c0c8857d1dea2acc1a8897e85db0bb46118c1518760372176c49b05da1154617800088ab126c43e82ed093e30bc28184e108aa2ac4196843a88ab115425dc6071191129661e8bd8893f1354443857a85db0bb41d8c3e50cb2221c2c484db1dfe170a176c4b90bce42047cb877d0d22097c6ab85cb2c1659041768ac50761126e43e835f0dd6149c28193d71566037424cc57b0c0e3c12245c68b02190a5e14b883e890315fc24a91b2887729c47038fe7083313bc0d6c6850359101e01889268807571405c921087e7273c5808e1d18b90fc64d7873686b30cc41ac43ef8282100a1e1cc3b18090ebe293832d1e7507160e286c30d8218b41d743b9829e320c0de43af8ef60b920f0c1e10d050e6634e8b808677300465e8c02852b1a3c19d401580d60fa414a801507521a14a7e85010c310e5606f81cf025503466078bc9170e2fac19a86e90785005614a8c4701a2005219ec6610cca2fc2159c4ff05650cee56685c8833b067441442e58cce24a2152c40705490b562cb89270cee281c255873c812b00042cb87a9012a1eaa164c57f0002165c4ae897f252629d451d84190f56114431985da82cb0b940c8415980e223fc5ad80858cbe53aa038c87b010a01c427086491e9e0ee42bf83510dd62a2c4e0897f14e6136c0c880010b2e0a7485f81590fda337c0c4845082b31f8447f8863237e0c7c1cc408580e21384324857f1e9e1f8432986510c4a23fc461800107d221ec43e84db0dd6140c196897f13f228ec53989cf02b21fb414e8863010a059214ec74f0eee08c62e285c282b3230c00087a90f5613d427b828301a20ebc1d4813502b200541fe860d014a0d8c33d81ed05aa012a038cf4f0fc20a7447f85790ebe170c164835110f6))) (q (q (ReplayFast.packedGroup 6 0x3d483f816d0dee28fc3bd8b2909ea1e9c4b7839e81671e843d18a3f077a0e5a04fce1d183901ee3429080808702cc18e401590f60052016ca470f5500962bf8ce90b46168488889f7004a123c2a140258afe33a44fb91110b4624841ed897924f5007e313857f0b461ab42cb86ff03be077200ac01510fa09dc230802d013e165c2c485b90afe189c00f869f0a42009411386eb03222a241ff83b50d3a048412289f10d6a387a012c5b90ba61784290869f09b6162413b857b004a13540ed84e10dce11842bf8277065a010c69b82548087048c19683b9150229844e784610b2e01ec0218001162501ee1968a61149627c44e786270afe199c0dd84091c4e1afc1b2882f106a064c0758d9704462cc423d8a5313c6182a021c6270afe10644a58929123e249c52d8e0d0ef60b0c4b38cf5092a14742d384f1018e3c1c03d40258af61784230857f09b616242cb80350b860f94196820d060e00944d289f1150209741318e27045e010c49b8001123e158c7944025841a29546748d77216a009483e834b196a1cdc2ce8668803f00b404f85b909b6162400a887d04ee118400f8155104e091c0f889cf14961384313857f0dce165c19681bd12ba21cc0ac8e7514ea272c24a82b1030e0e740e241f1813e005400f887d03b709dc2308121824213820aac09f09b6007c00a8461005a16e42c4887d04ee15ec27086270afe165c19683b902b2048452587d312be247c0918737083233c4240412382aa33940c34121865a381a00fc015005a027c43e8277003e239c25e880f1e6a32ca00fc12312d626944e789f1145a292c540857b08c216e4313857f09b616241968159003e1d3c1f281db006a13f4090865f0495076e2bf85b90c4e0cb40ac87d30b2e149c37f8e89277216dc27e85610aca128c02384e7091a3d2c51489cb030e0c3c73a4159819e0f248fb401f8b7215ec230862712be1f4c26d81590afe165c0008b27074e2ce417f891f0386007c27e80350b8505662dc84610e46149c37f917b0c4e15ec4af84db000217e417681f0824711842dc86270afe162467480f52222168426d8d7708c215fc0c38931103d03466b3826f13f1027e01681db10fa00b400a827708c2222434f852102b200d42bf85df18022e6437483c3013e089c1da8742805b005443e8277005a0cb4230857f09b6162447480010dd603442e8812309c2381c545895d139e294c4e08a75037a1b1412a81870562170c14a84e10ba216242cb801510fa09dc29385e51c5a10642bd846704fe15e4263412390fa162400a88e904ee11843088c7d14720ff40c88123076a0cb42bf85970a4e11c435585af0b360912068c01508c200b4375800110fa09dc196857f09b616242cb80d109c2381c545898112ba273c50f89c1131e29d40de80f509020ac40c387370ef6294448f82a5032603ac0cd83630c2608e41ed4187841e0f1c76040d1805a21f400a84610b1223a413b861118fa28e41fe8191076a048c0c886eb065a15fc26d85970a4e21343e689f9151625741fd86ab139e28b450f89c114ea033c2408f37118a02541078fb322162dc2016c0d10ba200b400a88e9030e0abc34792051fca224451c911527110abe01680d1030e21f454490450ba2005446184fb0bca22dc2bc89f9139e09fc26385d520d509fe00a86932cf5061e2e8801511d2119ca0988b681a300b400a88e901a21a3c9028fe51122061c51c842f2712068c6884187802a034401682270cd50346016904510fa005413b88e9118613ec3358467151227e41f9888b0e9e50cc02385f50af23d0c0c384c70e760234217402d802a23a43088c7d1df6048c068887d002a31f454485d508c215fc0168277045a2f9cae983b515161aac04f8a530b3a2e5442185cc81a3005463e86111df623a406881238d1e2c6c7f240d1802a31f4016887d0c220ff4068884302e90346b49812304ee118454492a7076a15fc57780d12b922fac3748e51143e27043e692c91bea25745cf80f50e5a385c94588c5106617d43be804715260f6c23a848309464dea113c8e7022107ee33182e483e30e9c3e9892680c721c4031803083bf18dc4424199937212fa0a1c58f0d01005643d819901ba077c00284e109b607c42c1857d10e2037400a85b90b12165c0a188270c0e12ec75c8ab315723a9449981fb020621f42818e2b25fe06f411c8a0312ca26ec07981bb097d07ee43885890b2e13f40e18e3b037a12fc11c8a03137507c60cc80dd03be0014375887d0a0603748c984ba815f16e42cb85270dfe0c347058d491afa02bc5598ab1144628bc538901b22f6557c3d484a703e20e4a0efc143002a077c0f6c1470a41077e0cc86eb028600540f6887d0a0615f4293887101ba136c2c48607044e232c5598ab71572271452789331ff207ec4e285b90b12165c0e1824b03be0e92113c6070afa149c2c4865f0d3a04846aa896901be13720fdc69d09f907b60cc801509b61bac2dc887d0a0603742c48607065a27e454589f11562287c4e08ff920361652006ca1b001906660cc801503b7373419d41a19b9a2f520cccdcd0286005474e83990a15050e43d81430342138437780150df6332c000857b0b7216242cb84db09aa34340ed85ab03322acc5588ab5156e38347368a71150a3664721870d1d86318caaf8fe71c7220ec3dd81e704fe) (ReplayFast.packedGroup 6 0x13f204dc0dd0dd600042e184db041a0cb42dc85970af60f94665870f1de6255473b8c611f62231c2c1858114ba2a04337804b13960c0c96a80cf135900fe039850309b600f42e1958d09c21bac000820d065a16e42cb803f0136149c37f857d1e760a744bf8873094629cc4e5871f0e8a32d40f187ed20461ea204dc0730a0600f42e184db041a0cb400a809b07fa108c1a28cdf098236ec3a6874f04523184aec403f8712140c01e85c32b1a1384106832d0c4e15fc01f86651cea26042498cf5131a263c2d186090c1a13d434e8527075e1c54256810112fa2822039c87b15da048c0398461111223bc34f869d007a177c6008b99175e5634601409b802a0f7c08d83ab029a35d2039caed024601cc0a3888880e701cc2ef803d011350cc4454073807a30045cc8baf009b0cb42bf820d0ec21ba40ab888a8087138400286ef059101062c5858d123a24fc1ed81fb08b100f643d8043002a112c044801500862404020887d007a2fc45f28bab08c20cb4ae981cb00e62df201ec043007a005405882770082026c616858506462404126878f1b42376c67c804d01ca030c98982d921760432061d0450185039660084df1705030e0c9888a8163010404d8c2d0086022401e8585002a240460a8c0b17760cf419686e91302263403990568137010c044803d0b0a010400a80dd0dfe1bac15b8521098605a4097403d81120104230887d018653945dd84fb0dd20cb406e8043002a4b240668e1d171a00f460e4089808600542258088810700541ef808305d501863458060811302240208aec8113005402184db0dd6112c04d84e10082149c2be8043002a165c48085b90dfe148404487ed14da05a443e84fd0a06371c1eb40898082026c2708043002a000443e8089007b05a401e409b8082149c2be8043002a000446187231002042c37f878f02ca0a2c43e81690111010e43d812309b6026c26a80410a4e000402180dd013f048c43e8503065a11842c2857b09c21fbc3738597002a04848f4895d10e600b490189cf14c212a42538c7b13960a0c24a8f79165a20744198349071a4ae40c84043824615ec04d84e10fde000426d86e70082149c2be80430b72148405880ae8087048c26d857b013613843f786e700860004020887d01130224281409b8246026c375877d0246010437f85b90a4e0054290857d013e0374230887d04ee189c19683af01da27e44c08e75094613f45168a4b19ea12341bc80470d76060a04fc57d0b7215ec4618e91090e03a4281803b09f9026e04d80438bea010a04dc12310fa005415c80dd0a06136c02080010dd6332c044c52709fa03a419685e5019a15f44fc8873267e00b451689cb033a105497192d506920a8c21b40858cea107a020c87d10f60102026c015120201ca020c041002a2404026807382d20daa026c14b029e01040b9869f009a037404f8c14809b01040b9814f029602146ba815d0fc200543c789010d3e044c09d81bb00160134364808918190136822869f09b613f4281832f000a13842dc8597049a0134039858101ca026a0ddc015029a54b432640e5865a03346748d7727f60d2c96a82ad0e0e27a45b58736813710544e78ab106c6368c17c4085802a0c8c3c789011b4233e404d871311823d1c17992e680e709342dc804d0b06001427080150002165c072819105161f846ba80850276577403940e58b02160c19680cd082a321411c89e9126e011411280e50b7e19bc5ad8ab31c1a271485f8b308227052c34f8113029e052c2bf9045049a222c2ab819318022e0c35781ca83271d4c601804d1709044e0a5811282e700dc00a405f80be0372085c10b0029053e0208777002a0c8c48084b91b4233e40a78cdf10d2582c72c414f9bbe42ec6aa41138a061bac2dc84fd065a072a026c0cd065a260443980ed19ea25c44e586370c761694009820f15260134070811282970104225801482670d142374061802a0744324861d06fa052c6ba404190fa21ec09981230082017c06e86eb1996179c01a84b900c2420424f85cb0afe197c12f868d23e623e46b781648267048c26a84e10082017c06e86eb1996000426d85030af6165c196843b139e29840a78a971b223de425185e7008613f46e880610afe00b44bf920303de29cc24982a305623f9c17c8a11086e4a4a030c6851f89017e00a850308c20d048fa83fd0c2e048419689cf06ca037c132404190f6048c2bd801500820d0427087ef08c21bbc281832d000216e426d84d50afe189c016897f1516480c1418a3b14e612547f392b902e5010643d81230af6136c06e8ccb0b721bac00085ab0a06165c196804109c213540c981851a1a04cc02f85830b0213f411180610aa219c4025404182460cb426d80dd0b7215ec01a877d097213f406681cb00821a6c69040418d3e12e46aa80df23e6188c27783b7162e0104539896d0225018667d806115622adc6308a4f037e2a4a0c9c6650715014e86f86b90d7a14f4029894c824721ec0c981232981064e61d81231cf1061e78287f107fa1454651404380860052091c87b185e048c0aa41579516294c4e08ea282ab0f9444341239112055409185e31876055a0acc015120619240d686850a321b6c28f90c682ab174400a80430bc9048e14d80350ef102de1bc80b681eb0cbc33a8ce91aee276c4fb903b0b0e)) (q (ReplayFast.packedGroup 6 0x3c4859443069a1f6c0eb816300bd004600881370afe16e406e8665030618ac2818001011e391c051945d1ae20cc41998a9f100e202455884f70096278c465819523ad023e2bf86650306000405182b50f4235c2008c1370b72037428185970306004439180610df218e40478589024637fa047c137030616e431c80dd0a060184008876b104e10e404781050322022c00085270a421bfc723857d154a2a7c5548a23145e3384527921f13a20b7c029408f830616e431c85030b2e01843b586f90002391c5528aa91446293c04781090a4e148419693ad27b23d4c972408f8646140c0c180610ed60644208808f1b39077644485d1115d0536653814b85ba163c59091df123d042698e822b0211022e6dd876d068a069c045869b021104de030801100f22222084cdbb068a04340a986230c3a2104291814a80230044084850301ba16e40c186390b86138409b8001000a1bbc7238a59154a2a9c54f8a231cda29d467091112abe0b446a48d4705ae19c416a832d219504de2dc81830ba60cb409b8ab11a4e00047234137830618e42e184e105a23ec400080050b821bbc723841b27562a942c085831cda0b52084c0111b9a300c8448b98802300440c180dd0b7218e40848001000a181c52c41098b72060c31c84e10a06042400080050dde391c52c80a3154a2a9c54f8a7519c21eac3d482d11a8e0b5c277865f0ce224a43118619065a27ec0a681dd219601ac28384f882130c8c2dc81830c72140c030878303220cbc1e08d9d126a023e0ff80cd26ae13f2008d18f002237346018baf11122f54571826b02b10046576826f064601843c188890d3e0044210813680230c8c3c1869f06f204dc1498109011e09442ba801084df37346018baf02b22f0c032888684cb1f542e14197832e1822131cb211f7e247a032c0a1139e154c395906e8027004c0324235802608d212ec01305b504c6009813084ab004c3104251802615a2125c0130f15016e009805a848f004c24e423d802609ca118c013085508be0098250844f004c55d422580260e82111c0131095087600986cc841f004c358420d80260e8a0fdc0132b7507c6009841283df004ca3d41e380261cfa0efc0130c1d0776009861e83b7004c8b741cb802617ca0e2c0132bd106fe0099518837b004caf141bb802648da0d6c01315ed064e009856a8307004c2a3417f80262f7a0bec013177105de009852c82e7004c5c54169802630820aec013183505660098c0882af004c614414f80262fba0a5c0130cb904fe00987ea8277004c5d1413380262f32097cd471e122ac490993e0825b1cbc11e87af134213d403e4055865e3402028c01317be2bdc5e695e3065e0ed40b38ef5211a353c060959f0e921114169854913720c2c02880551ff2450414f4123954a2aac4e289330243102c1bb411b87fa3e72089c1d700bd042e2bc91e081a315fc06840ed802603742dc85470dfe1342072c0130a8e16e431c86ff1d1a149a067c0130a8e44dc38840c38b3616440be404d9c1a288c388804d0b45029e4858cdd0f6a0ad49d586850c4a53aa04fc6410a11026e1e98643019e24d2044c3d30c86033c8fb40838afa44cc97b8e7480e757acb4d407191e6203c3ba85f50af2047443488611d0a0b0438e40618026152a02fc3dd02650136321881e807b054c0f292190319004e43d887d0025005618b8eb08027013409184db0a0600f41f2801500260004375806101ba017c15c809f0a4d0186091857b007a170c4aa8a53193600040098b1709de01842be857f035a149a030c03d04610136026850309b61bac038801300c2118406e810b19be020c0c88649007a170c00a80730afa440c29340718002140c2bf808900e20372044c03d0b86004c00a82b908a61382038c57f000200f42e180150026240c085807100e606441ef835506fe35d40eb871b053a1d143a384b7068a4ce2039c20d065e57ac4e08eb10439013600a8013120600f4026807300c2222c3a7943319be15e451b40738c9200542e881591da61792026c013007a0054039809b009a2e940b982b901122e5204dc03d00e6004c00a8c1502e60ae45f380898baa0222026c073009a09dc5dd4073802a004c481803d1186026c5cd8b8f0dd20cb42bf8579014e2dd40ec8ed30bea01cc7b986531e9e04b46ba832112562094a39846e814f178c06692c8813700540098903007a42bc5d880a7178a0f7c06181d90e36026c5f385d500e60222061c013002a0f7c481803d070e2e0c9f385e30112143c058c345021a074423640a7802610548448c0d014e01ce2fa8072814f00540098903007a01245c18e9f0e9e15e444e817f17cd026e00a81d9120617ac21f825f0ae224ac1bd4073802a07644818ed30af21dd409f8f4f06fe44d201fce770e1a575c0c3401390fa21ec009852100e6140c196803d0b86136c01f846102e615fc779857a807f01cc06e84db00261484281803d0b86026cac6814709c1004e43d801308c215fc03984db0a060cb401e85c300021bac77985c50af61d3c3aa817309c2149c37f880f1f0e1a62009c07301ba136c281832d007a170c00086eb2b1a138404d803f0322105400985270dfe15f479d9293053a3e22009c0a7041a1d3c34e84b909fa1d2c009822902ed029e106832d0e1a318452e89cf1396419405380df1aa2) (q (ReplayFast.packedGroup 6 0x544c32f961880d3015c5e388871d3a1d6c5bc8b9106f209b202ec05d279201fc02e80110016262c1c285f5020601843c085790d5a023c0348132811f5944082407f80ba004402fced30709017600880610af2002c2f3805100be2eec0be8ba717525944318840527aa0174294405f80c20044028800b00be30740ab8bcf1e5e59440508855110e273c393848880bf018400880510bce002c02b805f00d30cbc2bc815d02fe06f41da857f00d211140da86dd0cbe333a034c9f313de25fc67088870e4a3bd202fc011001601840288057065e59440508ab1110e017c32f908d118e2f64392885480bf01442f385790dba06d405089f109a611140328bd880af04cc5e38ad3177a15fc42440518bce15e448593090db6075c12f87db06360ba2005c01100c2002c02881830b2e140c06e805700f601fc0af85270b12144c27e405780a2140c030800b0022023c0c18191014227c41e0832f01ba1dac03d85790a4e015c312818d144e13f402f8589043a101489687ed05ee1f7202bc07b0d1603740c1806909fa02ec02b8588811f014428180610016004466f81830322028455889f1139e037437c915f0a4e10540fa84fd00be0972034c5790306028455889f101ba017c2fa8589080a4234a3b805d8cbe2c3a028c06100160044028815f00d2054c345808d00c215e429a86470c9606343ed8623011e012402e8500811f1dac10d8f3f0e4101a60af8cdf00fe1dac2bc8069031a1f7418a831f064a143c14440698af201a4024805d011d01a60a194210d0e0acc120806882bf057c0e781530d1602342bc85f50a0a1b7432385010c45057e2bc85f50a0a023e287808e828b00bc25b8143a63a043203fc07f007b108c01e407f92161dac66f807f03ae050a03fc90b0ed6337c03f81438fb62184431857718ed01fe485864b07ba058c03f40c19216003ca21811e811f1dac14481a680a30144047898a80a3002c008805100f64f22028c00b0022209c028808f028605fc0a78133037a0ed40b3908d1dea35cc1978d4f0182567c2228549130605147ee8172828b053c3568103038e078c22a4143811e0044005805100c259441c281030ed61ab42bc810591aa02844f88ab1111208b4202959f088a3bd44048d4f05ee057c3f693352ad9023e008807b00150146030807b00a2053c485857900be05cc0e2889c80bf15e448595131da61a2c325818d19be07f2028c07b00c2014403d8142801704140c185970a060374270800b0b12017c293857d1091017e0828183001618142c484e101ba140c00886ad0b561a1400080050dde313409b8aa713e22ac453a87491192231c3d4840d0455002e08284e101ba140c005801100c2001402f85c3011e149c00086f9028a13f40e089cf03bf0cb471741c18afa1bbc6748a71202e45fc90f87a906620ccc28b84790fc904de6938a71114a1ea431281c0820b002c0088061020a307409b898b002201843428889110e3a7484485d10e9e2e345d28579099200bc02387db096a0bbc035831f0436219413c82f1087d04de60e805f174a1d6c04791d117e104160ef93c903be05f45d9800b0022018434281051752465c44388891d3a42243a785d116ee2e3c2bc84c9005e011c07f81510fb612d41778f3f026e01ac31183b30436054c6a9810c83bf004403081df0a56222413785d10bca15e43c0826b005e011c343855b05de132412d806a83bf077c03086f904a22f640ae809195d62224a7682ab024a27142cd8091024109460ef827303b6004434280610af21e042f38e9d211205cc09d84c9008e088c177832d00d6094471d427380c2004400581df0d0a15e42f388871d3a1d6c13d83cb100209ca13dc5e70f0215e43428b7b17261324017804701fe12d425882ef1e7e01ac311821b02a6036c11f810c84e7102c09bc137266d09be4438dc90eb62e52135c5790989077e008800b028a04141c241459216544c0ec8ed30d0e1a2c0c683130219017e007878300be510c32587db0289002e0088061001630740ab80dd17762f3c79780a1139e15e43c081df017a2f846e490890bea2fc45d28685008e1324177806b1e92094610d831f045209ea0efc0dd02ae1e041e0808f17e213ec2ea86ef11162a2c355875b138203345d28cb7171a0c8c0ff93568017004435680610016140c270819103be07ba115c5410d0107be0c180a1156227c41e0832f0b2e162404d8b35080a3bd43a484451a9e20342d841df83060f0419784e1011e149c000857d0dde18a43558aa5019a22ac69484fc8017002c00880610af21e040ef81ef03f737240a741efa792594403088d5014227c455888890ba217941168405211a3bd4221865f0fda0bdc264946683bf1ab403081df035a05f40ae81fb0266078c19781db0dde57ac4ae8a1f138229d485f888b0eb604ec66e87b50fb61eac3d4864b050e3b4c0f7850d0c89077e03080512792050e05088d480a3242c2bc8ab111121794a898ed30cbe192c0c688c70fb61fb48b1400b904e0414005817d00a209340ef400b8022179c2bc81050d0a59440058bb317522e9c20291972cb604de7348625161d002e08280110b561ab400580a1156223440508ab1139e0cbc2698d4f24f2050a091cbc721122e42082c01100c2023e485868529d6023c32587da811f242c34294eb05d20c840c6405f8646) (ReplayFast.packedGroup 6 0x27e4a25802480d30084005806900db0e140c1850309fa23f4293406980a2002c010857f001e004403080c100d2140c000806c804b18c4693815b004a0f44455406d83060cb429386750c62392c15a87a11da101a62bf80610ed61c8c37c8069035a05f40a781e30cea0cb42bc85f51da6189404180990dea1bdc2148007145a28247d590dd0946146c1ad8a3b091a46a2034c88903b215fc2e893092a26189432f85d515b62eac19680690136273c55888c70296329c72587a1056901a669389f7157a27e2028c02100160144081806909a6019403681830a0616248a5852680db07ec544806d111219d433d8679045a2b6c5df8bab04620aac2a980c71d4a2512028c5e5070a01440c1406980c200440078a89001600842bf876b00d201fc0ab80dd17762fc45d28bcf0782175431880a121de022451680c70af2544c32f8fa909460d6c2468e7b1cea287c51486f513c6272c0b6834e80ff2a242bf85792a2617d4769865f0c4a01fc0c185970a06064400083c10142105445589431562091454f90cb119e1bdc4ec89e3016501fe544857f00da06b40be8133029e078c09d81c501ea026404189cf145a2ac437a86f720de26f46bd8c6480db22242ea8bbf089e2eaa034c061002202dc007406593160372028c1910a0647e427e4023938a0d2c9f54021801e004401086912101008652b8060801f002c00781830a06037401085890c0a13842cb8183000200143778c4d154e2a7c53a8ce12abe0ac43d4844d1a8e332416b84f70bfa249c1ac86028043003c011800b0022018402880dd0a06019427e85e5019a0082032c7810af2149c2c2890b09c203742818ed32a26019421181ab000200147a386ef10c201640344065aa263b4c2fa87810af2149c2c280dd0cea242c27085fb0002001403685590dde1f6c02c84e302f612340328ab1119e0ff4034c3ad05060cb40164065830618c46748d271c0e169c1a188aa80af0e0446340218306009c50f8c9b0afe13842cb8001000a1bbc6818a8b0f520f441e983310921003e010800f00164f244c581fb0a56553c2bf8a6b11122a942ea8ea515b61b2a010c00f004230740ab8bbb17c2002c5358889154a271410686ef065a030a010c0211766015c8448b8e80af00840078bb314fe2b2c377800b002201842bf817d0c622ea45678579005e03fc0a884a3091a384cab1933702d629645598339066e0f342d9892107b6256a010c00f001600849b180571d3a05ca02bc57f1d3a2dec56388488043002c00781030b560084575815d17b253b431883cb05560cb40928529266e3a94063818f0159008601082230afe30dc66440218c62015c010922115ad015e2bf86ef065a026c4bf8873056a2acc78f814c801f008c005801100c2003c5dd8051183a2fc42c281570c621bbc02b832b165d015e5f880c114650146011800b00220144030400f8022008c005805700c201440a7867503c6057400786a70275003e485800f19ba030419194430fb6075c23783fd037d014602f805080af004403080230016015c02f852b0022017c030817904dd015e028852b00a218c4137890b001e3374191801b28861ed43ed87ed02362962028c7811216014402b8065009209b402e944308ba5582032c0510bce1e042bc890b09d60bbc25a8255021a0c6c089405d9216544c0ec871b04bd015e02885e71216003c191801b04aa075c49581128047004435680570a060374270819103de015c06e8023001600440c881830a0602844e783c1065e1384046805f0a4e18c451384fd04d6419c2e140578046002c008805d00ae30740ab8bbb1e5e594444490890ba22e9405e898b0c62073c07c8047095e24d202bc05700ba057401180111d3a07ec0b986910bce073c07c88870eb604ec023843102563e4c0d9405780ae01740058065175218c48cb965a80cb015c02e80230312002c0508ab1111259442f1806900ca16ac33a908d045901a60508ab1065e59445ec963d0c62215477a87a3128101960508ab1065e478c318802b126a2a94554802100fd015e02e800b00ae2e9a02ec0230016004402e815717762f3c79783c102ae3074046857900be2fc431885d5144e222c5c6875b0bea131c5d2405d8046004402e8dc91756017e0e8890b0af2010a02ec0230022002c030805d00ca242c0e8857900861e0402f862500d1017e48581d10af2010c02f4065911217440e8890b0af21b8c32f844e80bb0744485857911aa010e3488f208047008c0c8800b0a06060c1e0832f09c203743188001000a010c377860280470174312800b002201842bc8781004601940be806982660cbc0ab814f0cea078c0ae83850bea1bbc041406580464f24011898b0046004403087810af20174312800b0d5a019444485e3011d01963c0890b070a544c32f85fb00da1ed44528a9f19c2351cb0c40238016008c60e815717762f3c79783c100ab1bbc42a40238016008c0be81330afe0cbc0ae81db2135008e008805d0c4a002c0118bb3174e15fc02a8ba92caa221cb2d8aa50e4a577a02ac57f0dde221c3ad8b8f1512029a011c5ab00d20cbc44480a107822a846ce89351562221c5528a9f1552008c4ec806511a219ec2f1867900fe2f64b1e88552cb61e8c02a407f81422ac420b892712ce0f041978f0712922154379844080cb0284558806526c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1640e48045154a2a7c4b68b1d01c2043a04cc23b083638ea046c07d125226fc02c8309154e2a1414b40558086002c0e58055004102060c186310afe026c06e87f70b2e231c107805715662ac41e887cf138a25fc3d68773196a034203bc5030306154c0c8402384c2170c01085ab01ba1fdc356850303060cb4119870f1c76107421381191a1a3c2423286808043002c02185b901ba060c31c82350016010c04085c30b72060c31c802100c203742bd85030b2e0cb4387809b00ee344c27e869f019a02341e884271c8e3b4455286710cde288c011911104022d32046c0cd0c7222a449a8aa510e2288c36c4077808601da040c0430b72060c31c80610df2002c06e857b0a06165c21c80810a4e1bfc290832d01ca07cc04d86b30836107413a83111d8e0f444a540818042018402180dd00ee060c00580dd0ee216e48af8f97199a090c21388230e82028c04680c91aaa1adcb20862280ef002c6654021808616e400580dd0af6140c2cb818309c21fdc01085c304c201dc2938e5f15662ac455a8e6d1a4e2a148cc94d91f6e46b40c587370f5a2d241ac901680ef16ac0058043004215ec27082610b8603743fb80610df216e4281859703060cb4119870f1c76107404d82330fee01dc5598ab11cda349c8cc8e19235a0afc3788833010101de3fb82d100ee249c02c8a07154a39b4133402180860374005857b09c21fdc03086f90b72140c0c180210a4e1bfc72f8639024d00861268043004213f434f80430306140c2dc863900160334196893507a2026c06e857b09c21fdc03086f90b2e02643e782bf1da2296455286710cde106c5118e6d0046246436c91110bd2282423e8b110e7902663bd87ad00ee27fc5598a23077e16a42c08496810318e43fb80810f9e15947af40818fee1cdc3bd87ad00ee27fc5598e6d077e3de44f4402186f2010c2dc81830c720374005857b09c21fdc0c980610a06186c2a981910042141c3e7806b14b2074c1fe846a8043010c0c185970a06002c2bd80dd0b720184270832d00421fdc04d81030872020454f8ce1118e01dc3bd87d1035d020604d86390fee46b402c8e470e6e20c403b8ab31d4a02045b68d830cde247c11d841b06c50206338818f062101de7d880808043026c31c824d0fee10e403b8a811562062c9a080210fa20f4493182a708b501de04d86390fee1be469391ad00b20afc39b87ad13fe01dc0408ab31cda3de44f489f9077e1bc44194081a6820b444944077808e1e241bc824d087201dc7d8841d16822acc55a8e3b1d4a2a141148365107e09f406f8561042e020407f40438086026400584e88087010c04c83848113002c42c40438086018405b80888133010c03080750111023e125822e81132bb46b580431a26018203fc379026101b621291f480b346b415f8ceb0ef5010e021852b187a0162021c059008601a67668c3d1739010e0308059008630f402a936280cb23ec493898912760aec4f340599112002c60b8a7d0086002c030829b00161de402ac37903b21e24163835c8087002c19340218ef62d04219883e802b057461e81688023002c9f2400f8c622bd4452400b801609dc2308061001e00442c48015101e0a6425180430042149c0c185b90a42211a021c0152512002a00ac00b08c209dc0078011065a138437780a903050046007800b00c200540088021901e23cc0ba85790012047446f4011802207ec00883850016005423380150bea15e4008800b11e6003c13b84610042131c349907280435944091832f11120154b3f401180160054479868f1e26002c13b800f004205fc00a88f3022204cc1da832d0d1e1184030815d0dde15fcaf586ab138203341a381730f0253ac6eb81ff00260754008402180160054479868f001e0084012c57901b2010c0d194188043002c00a88f30222003cb28868f04ee11840308a890f0253ac6eb86250026075422d81ff00210056576806100162d3c00a8dcd02b1005617a800f0dde06840058277065a087c23040118fb6379a007c00b04ee0184008800f0306149c1968021004a119c3bf8191045202844e7801506ce03a427e402588c2161419684e1202e273c02884fd03be0992010c5270306118437f8021101e027414c81910946028451685211f51008623081830b7218ac000832d09c21bbc142400f8022002c13b846100c20084007814f0b0a00940ae880f0efe0a6411484a3002a05cc0f885dd019500962308585065a405c4e787d500a204ec0ef8172801f008400582b9001d00567358cb300b1003e0108011001609dc230802500a217940078be9170a2e74318832d019a03a474f801504a60964873400f8bca15fc3778065065a003c4c080cd19ea18c494e40658d4e2e5202cc1d911ea15e42fa8ed312e601640cf846e80a3076447a85790bea3b4ca89897300b21a4c7428d5f247d009601087d5001500865768011806e002a007cb850d4e2dd2005c02100ca0094010800b001e060c28185890a4e181c8a5400f804a0084007800b002207ec03686311112174411685d50816089c5d58225117202fc0a280470729009603480bd00d22eec00580210afe2fc4028838900c2003c3b587230022030448a8157065a03742ea80890c622bec0128a2d20123ea407784a30af20d6c2468e7b1cea287c37b89e31d550096318832d13ee) (ReplayFast.packedGroup 6 0x1754a1c407f80fe221c444805900ee050203fc8890bbe07b419d407980120dbc1ec84611a2e10949558cc505c20d5c23480d7039a02aa030c00906460f6468b842511ea46da012c69f004a179202cc77700c2016203bc009005e1e3c36740738d0e122a035c00907da556caa4950f05e614e201dc03b001101a600480350d49019625c8db6804318d40104061801215e42fa887f06e6011ca0684ed0a5e04fa02cc0090af21dd42fa8373008e00bca4b82fd0966016406a8c9280b3337ca2a810c80ab1dd466f8dd91ece06ec18d832100d6043429784d8808b002400d80872a9100ae47985790f1e17d401780471c9213b42428e8529f1009634788f3004900861e288aa803f178c5c2401590fe0022008c643235d002e19f8009801600242bd8183003e18142c485030b2e005406e8461065a00841c4857f005618c404d8aa5153e2aac910845b1d4a278c49980cd018e011435680110a4e38b402a85c3060e11240e38983130e25d4080842c80ab00240c1801501ba118400f86050a060cb40158aa5049a432c0048503065a060c00f8605002a0374230863108b6004442a81eb0b1200ac5528ea50a4e38b402286ad2442031c0668aab1266026c03086f90b2e247448d89851322071c7188212808b007c00481830c0a005406e846100562aa45278aa5145e288c03086f90a060cb42dc80110a4e06e442a40118012007c28181830b12005406e84610c62488406684fd00c2344c008402180c21be40048011002a0374230800b0af6007c2c4850303061c8c0c880a107fe273c4f890690c6236741278940802b230c00580090af6007c2c485030b2e060c00887230c0e0184196812505561be44e28ea5024227c44f78d2719c231346ff91ad1a9a353c95d87cf02de2dc2004c00900424f22004c00903f6002c004816900c200444438763027600d403a808e8013007c03086f900221c8c00580150796008402284fb10b2221c3b1898b08c245e44e7888909d217442f2852106ea0024023832d0f72270c5858aa5154e02fc4e2897f14ea2d0c37b823d0fda20640868189039e04ac06f8f25030204b2022c021002a0224443804513e22ac420588c9105a44b2022c0151a4e35dc6ff88890b3634fa010c01100c21dbc0ee4015803e553c00f801100162f6c4438763172600d474e8b7a8023002c00f801108c2115c00a81830b2e1624302857b09c20cb403086f914d618c442a809b154a2a9c555922108b61bc43798ea5145e2a1449980c7019a110448d891d130e26444b28021008a1d6439385e906c63c947188409054a03cc3de8114808b1bcc02a8213108a01145644055a7b64d74022c7f9054900863e787d11065005600a80450022115c230800b0796008460b93630c620cb4443888908b61d3c2e885df03fe01a42da962d008e1a3c0d28055178e08fc1f3810d096a132a02ac01f0022115c010832d008a0f2c230863108b621540f58a6b155624cc5528ea5138a018437c966313363d22010cc3d008a00842d5801108ae0f2c230800b15de29ac3188e9d065a2a94443922110aa3a9406386f10de61c9c48e83631e4a259420480f2808b007c5ec800b187a2f6a021c7ef0f72557c6c98f790521008e373924106e100860058c3d10b10046005801f0022060c28185890af6138406e87f71a0900460058011183a30f461140118042008c010801f002a004403086f9187a0242011c01f0949008600f80150022002c60b8aef17b621240928591111100560058014803f008401182b900460084230800b008615ec28181830b72018431586f9084e0cb47c18aa5153e2aa451189e3149e01e42bf8e011d7e444427e8d130dfe016c00f816d09ee0f443f2820508b5008e02184e100421184005857b0a06060c01180450a4e161419692a50b8601fc318832d0a4e13f42f2921f01d2287c62c8d6d07222a2a022c4610016010c281818300da064421383c10dde15fc31880728047010c270802108c2060c2dc862b0afe140c0c1800b084e0cb471040218016010c06e857b0306011401082cf0a4d0086030802300ea0082022c04300ca170c02a8527001603746658045071215ec281818300ee19fc33e832d0e1e026c02c407780860154293857d001603746658045071215ec2818597030633ec7658ab31562190c3208ea51a4e46b439b87ad12ea0cb403b815b2196166c49080ef016a0d940ca814880cb010c02a80210046018400580dd1996060c213857b00ca140a02cc57d065a165c0c1892912ee01640a48aa51556432c4bf86f701e2081a032c183065a026c12685270df21c8c3568597087202dc27e85e5019a03a458583d100ee19fc33e8081156625b4752818100c902062cb81832682098c3b3808c80ef3b2c32082e680ab008403d8022808b010c03b80dc8047010c281800b0af603740118183084e138437785270afa165c0c1832d0136405c31493ab199e2ac455286410cfe19f413191ad0e6d008e00580430af613840118043001615ec27080210a06060c02a84fd084e1bbc066824d0b5603743fb86ad0b2e060c21c80450d0a0cb409b809b01322c2c4e78a6115022ac41e88dd1118e1a0429d8545046e2d046b289b90c8208e44f493aa808b15fc066824d01ba1fdc3568597030610e4196809b010219e433d809911f6249c49489891276)) (q (ReplayFast.packedGroup 6 0x364270862b114a2a9c53a82b1153e278c4ec86ef03220d4437e83bb07fe51fc1cb813d050e0a3c14680408023005400f84e1000a1bbc23080110a4e161401780510faa13f42e180e90466119c00f819106a2488c5b7402f81ae007c00284610b7218ac00886ff0a4e161426d84e10dde00bc2e1875500ba030c06084fd297a04d47398ddd1a39017606b801f08c216e431585270b0a00041a8897f21d628ec10582031a3a11fc02d402f803e004437f800508c2149c2c284e10dde0184290803b0985004601b8004800f035c31c8e4714b22a9c1fe8a750c01001600a801f01ae037426d806b0a4e001433a86310021001600f80d700d6149c02e8389000e162427084db0dce03740008005005e170c3aa953d0a4a027c0338011070619fc33e8aa5125239b404985ad1cc5019e06b80d90c86029c45a89b500ce04ba017c01f09c2037426d800700d61624000800500de149c2be86e7005e13f42f280e71afa024c03b89288127007c06b857d1afa000426d86e713f6024c0538383154a2a9c5118a7501a239ea053c0d701b21904321877a8127035c00f80010b12136c37392b3079a2a9c54f824714ea338415087a91a8e41e4067407781ae0b2c2068073015500be00f84e1000201ac26d80dd000a01bc13585f50d0e00ba037c01f0a4e15f43738521015d01ae00f80d701b201ac003858909c2136c37380dd0c0e00040028cc914b203f45598ab10c6a17fc4bf8d2702b60ce495983da80d7007c035800709c2136c37380dd0c0e0322035c01f01ae136c2dc806b0c56029c06e406b81ae007c03584fd000e162403b85c309b6037427085252a7a1d542dc805d0712007c06b80d909c2136c37380dd00020014049840f00de19c452c8171025e18f41f84093803e035c06e80050002138426d86e701260e0c0088aa5154e19bc7068a7512523f6c3d489fb252d024e06b80d90c7e18f445a877b136a24a4337812e80ef007c12680070b1201ac27e85b90386138426d86e7104e181c00f80d701b203742708001000a39a46648a5902e20f345588ab90c7a22d45388933137e1eac22382cd097d01ae00f80070b12138426d80dd0126035c06c801f00d6040c00384e109b61b9c06e8607019201dc0018d428193007c06b84e10d0a000400280ab999204dc55840938b86001475c406b803e035c2dc800701ba181c31c8001000a2962033c67f0cfa24a2017c5790f1e00bc02384ed090a017e6fc8de90c31017600f80070b12064400f80d701ba00040028e02800f007c26d80dd09c2001c055890b00d603242e1875500ba149c33a800500be13f44eb8f0f1d11017e00f85c3013202040ec846d07fa024c4eb405d803e001c055806b0192037400f80d701b215fc27084db0b861d5404c83890dce15e402f805d0bce0124000800513ae3454530833714aa29c48ab8fdb0f56123424984e5006212d44d980670219032600f80991216037408f80c9000a13f41fe83450f0e149c33a8477119d01ae00f806b0b86001c2bf819109c2136c37380dd082a08cc6fa406b803e001c05584e101ba01ac293867501bd01ae00f890b01ba037c32f801b19ba53ac298806a81bf007c2bf84db0dce362c0b240bb86a2105499f40ab81ae007c00384db01ba16e431580a78cca004600f80d701ba00147fd4007803e035c06c84e109b61b9c06e8011014e000400280ab0b861d544eb8a6114ca2954538801d156a2a347ed87a90f56080c2498283000e031c50983fd20f2233a055c0991216022419180ab023e03249f381d7068a01cc3c78cdd14de100c30c86470175029e00f80dd03220d4405385c3003e138411984db0eaa10540028c84814f007c06e8191082a0d4427084db0dce0934000800501be149c314857d14e62acc37e802d25261ea45298287051e0a3433e8b5d132627ec05392970e21037e00886851216006ca75864700d5004600f80d701ba16e400886390abe026400f80d709c20004002838319922a9c1fe8a7507ea0ea2008c01f01ae03642dc84e109b61b9c06e819106a2037c2e18755046603845598ab1163239b44bf8d271c321ce42c080111016225a06fc01f01b216e426d86e7007613f434f80e501de2acc5588ea512fe349c00880df13d103be20a92a105a22324406872b123e1e14008c01f01ae136caa8801081cb007c06b80d90c72136c3738185013e03845598ab1156e39b44bf8d27149e004468489e922b2247a070c0d7003e036426d86e7013e061420a92a105a2232c48f8919141200445528e6d12fe2c4423e8d948023007c06b80d909b600448cf873681bf08e483740d9803e165a06bc01f030501fe3f683f8806b35cc590401f803e00d405e8888803f0054444888700fe1d4c00f40d58eee0422068d2970f51007e01a801e80ff00d4b04403f8352249a01ac03500fe00541af4035802a00fc01a807f185d00fe03f8154801300fc00440cd830e0022065c1b70011032615e80088017002c13840c7a5560022061c2210011030668b8008817b1a9400440bb8f22002205bc0f7001102d600587e88167100400440ad80160f52055d549001102a66298008814f002c10840a186ae002204dc3e1001102661ec800881230fac004408f84320022046c215001102261b68008810f0dcc004408186de002203fc015111201fcae0869d110e) (ReplayFast.packedGroup 6 0x109c0058461002601b40c883511c0e15fc53086fd005a43ac9018f79153e0a1c24a80210169004e00f80d901ae001401485b88023001406b801f0006149c26d87c908c216e4315800d050a13f403c8350801b001406b89ab1f3e0b12005c003003e00540e540058006007c2bd4003802a000a000c01f0001000e06b801f001615fc00985890022000c233801a8007007c06b80d9002e004c2c4800b01ba181c002852724a22ccc55880e90005001606b801f0026181c06e800b0c6200140068b0314b1005e0088005017a01c400f80d70026002c06e86070032149c15480168033001434e80bc8023035c00f80d9002616240058631000a1c8c2dc80010dd622945a38aa5153e037451789e30022006429386ff050a016c266836122f5006606b801f0016004c2c480010b722d1c06e92890009004600885208027007c002802b0026037440782fa8027007c06c80d7001600642938675005e00ac318857f09b60014375801309fa130c74480e91b8e02645168085008a33a44fb801d0092009c031860d00aa05844bc8c668027035c00f86eb005615e40028775001600642938675005e242c31880811da617d40098473010637bc1a887cb013202c2017c01f0056242c005857f000a174405e808103b24c243ba951300e2004c32f80dd0dd637bc6ec810b03621fb4236809902c900ae06b801f001a002c002802b013a1bac1a882b48057007c06b80190a421bfc2dc8527001a10e400586310afe136c41380dd002e0824a2e819d08363a245258ab100a50066002824901ae007c2dc800d001618c42bf84db006e1bac06e940f056a19940518a9f06720cdc7258809100e338427b8fb1009500460a380048017007c06c80190a4e004427e80e900161184303858901ba001405e857d01ce136c3ba800d0dd64cfc19c8337006600ac0178b2112362acc07e847b22c900ce00f860701ba2a9454f8ea5145e33841b485bd00fe12ea015c0d701b24acc6ac889b0e6d0066002807b0031004606b801f0022149c2be846102060064356800b0b12037426d800500b2170c15486070dd60094019802b003e035c06c86eb0afa136c1c18a5915fe2a9440488070cfe025a015c01f01ae170c2bc80050eea149c2be84610d5a162431286410c8600ac2cf8535091a124c1ad84b7096604341658035007a2acc5588d27003a056c959804c807b007c06c80d70c0e162406e8d4f1ae600bc493873700624904959403583fe2afcb4580a48067007c06b80d90dd6181c293857d0b12037426d80330926166452c8aff27562024403867f080d00ce00f80d70dd6181c293858901ba136c015838315fe2a942d784628057007c06b80d90c0e149c2c486410c8600ac385871104a6082c12b80a70e6e26140178ab315723a94499849b06d100be00f858901ba00d425d402b803e035c30385270b1203745298a5d19c224cc25d8d4f1ae60c0440480a71251009600f80d700371bac0c88351248204a200cc0d7003e16e400284610016162431c8383153e33845548a4f0032051c00884fd03861b0c2b080dd18e619bc32f8d09155624cc3ba84b9003601246f6805f09cd006e00f858901ba209c12686070976098c40481988033035c00f85b90c72037429386ff01da148421e400b803e009427e80190a4e15f4005846101ba0014375801b0092015401e80bb0321006e0058005008a006c66e809119be37bc0f24025801602042bc95131da611cc039401980160924002400b803e035c06c85b90c72118421c80dd09b6006427e869f004a149c37f8e89145e002a012c0d7003e00143ba85b90c72118406e8383154a2a7c7528ce1004a00ac045819080570194002402581ae007c23080dd0b7218e40028383153e338425c877501aa064462887ed0e89006600f80d901ae00143ba85b90c72118421c80dd0206020401d80330a4e1bfc290857d0016041c5178e710b6e02fc2518019013202843a581f70e3d006600f80d70afa18e40c883511b6249fc55840118d3a0012006c01f01a5001600a80d7003e036400284610032149c2c2800d0022162427086ef0002136c3188025005613f42f280e9005e0ce401f8aa514463a945178b3d0b423a2493a8cc70ce6124c267403fa68e035a017c2b501ad009606b801f01b2118431885850b12138437780010b861d541198025154a38347528e6d12fe36646c98cb90e720ce419b849301e228c42048368804b229406b4019803e035c002800d11e600442c484e10dde0004230811103220eec453857f0dfa2a7a006c01501ae007c06c800508c216e431584e10dde000441384db114a2a945538aa9144629d452782b10afe003429385210e5a4ee459e80e2801b007c06b80d9001a001400084e109b616e400884610afe18ac4528aa714ea0ac45528e6d1c1a2a7c2c488270b56010433380190b861d545468d93007e3f6a006c01f01ae0364002800109c2136c2dc801108c215fc31588a51552293c5528a230b121bbc41384fd004a070c0278b3d0019006600f8005000213842dc80110f1e209c23085890b56010432f802f022217bc0438047034a0064046937b050202dc4278c7f2015010606b80d90dde0ad419c83370afe18ac4528aa714ea0ac45548a4f153e278c5528e6d1ae205b427b891d140a223c255880504761cf2017c01f01ae))) (q (q (ReplayFast.packedGroup 5 0x1fd42bf863107062a9454f8e0d144628bc4f1801b0e9e0f9400e8527050a0d4419b8339001e008424980f10062004c025402181ae007c00080170016000c26d86310afe1bac38891290b4e07fc05e80bf010e011c050827d0502026c1218328803b002c3a78d848037001400080d7003e005c06c801109b61bac3188c4109260e0c5528e0d269a2a7c4f18a2f0afe1fd43f982b503d2006c29381a9067203c449380138ce63154009401b802e035c00180070016007c00086eb056a1fb400d8d89001e2cac0bb400f800e005c00080d70afe0304212813511c6197c007401b803e0d4200cc0250b11005e23080068013230c003c0030016007c002800101ae03746658007014616e4167852700ea000c00f80050002035c06c80dd000e332c02b86790c62296420d867b124e4d1c5538a7509b61bac99580390569001e00a801f0006035c06c8001000a037466584db0dd6005c0c880070b12181c25d8a590be22acc558850d1c1a349c53892b32ab2328c1d983cf050622d421a89b505960a440ad81e70b261c42003c01f0006035c0008005002e064437584db01ba10e400385c307ca027c004820b00322a9c54f8a7519c2033200cc01f0006035c06c84db1c0a556432180ac800f000400f8003002e064404c80dd19961bac00385b90016000c04c8019011e02340fc818d01b60acc25980cb04d10066005808900761df404c80b3014201cc05c86230152045c27f8344802f035c06c8001000a007c00186eb09b6037466590ad082a2ac41c78a590be2349c538850d2ab2467c65183c50e6e0a3c4f440118e46002e00a800301b2007c06b80050016162427084db039613543e486e708c200441c48631056a31044528339066e124c5528aa7124a39b45428a75136a1fbc3dd80428027035c318857f032e216a008c003003e035c00280d90396118426d87c909aa002c2c484e103220d441b883bb07fe51fc0118aa5154e2a7cb478e0d1cda2a144ec8caf16260e5c0f3893e8017005406b801f00061384213800b08c2135400985270b0a005c00885c2802f001400f87ef0dde4a9470c835114c210940638a7107e9004600f800b09c21bbc009800d11ee0934044801101324f9c17140118006007c06b80050016118400985270b0a135426d84e10fde1bbc213819106a21bf44bf802d21d62a7c539828f050e00847f384f30169003600f852709b611842dc8011001a00ec27e40138006035c002801f002e170c2d584d509b613843f786ef084e002c2308e19002629840368a551a4e29c40c88a8d004256c4101858d0129005e0028003003e035c12685ab09aa136c27087ef0dde) (ReplayFast.packedGroup 3 0x136c25c800907ca00747cb80691032206c556810d0afe18c42e783831d7e03ec553848d1dce29d4277932a8013000406b8005003e036400b800f0dd6136c2bf863107063d7c6208aa5154e14442498e0d150a29d49a68ee119464cac16682a70012079c27a8389052226d44d9803100fa22d449280eb027203144a9400981ae005c00280010012036400f84db0c620e0c5528e0d269a003c5538a851dc20a9c53a8ca3059a1bac62084931ebe14445558a9f0afe16ac0c88b0d26ca0a3c009856703c228640cd835112a1004e06b80d9000a005c3338956801f0014001800101ae007c00b80d900221bac26d87ed0fe6)) (q (ReplayFast.packedGroup 2 0x20f42b386610ba63ea2005c01701ae001400f80d90012149c2c2800f0dd6136c318838318822a945538a9f1c1a2a1453a934d1dc2328c0f38013071232a40d489b2800f007c003800d0015004e00b801f0012149c2c28019003e001c0058009001b1bac15c800c8013000c00f8007002e035c0058005001e) (q (ReplayFast.packedGroup 1 0x3c37584db00161d3c1f28631056a0e0c1a88335066e0ce45528aa7000e38345118a2f150a29d40108ca32656124c24a84f5204600c44d98a1b1952) (ReplayFast.packedGroup 0 0xa800301ae007c00880d9000a000400b80090a4e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476674 : (runProg 6 (evenMask 217) (s2476674,get4 s2476674 0) p2476674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h42 h53 h58 h59 h61 h64 h91 h100 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476674 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u53 Z2817 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3641,Z847,Z847⟩,⟨Z1536,Z4140,Z1536,Z1536⟩,Z2285⟩,⟨⟨(R u71 Z302 71),(R u122 (R Z2998 u106 106) 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3827,Z1003,Z1003⟩,(R u1 Z1659 1),Z2404⟩,⟨⟨(R Z526 u91 91),Z3305,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1174,Z3941,Z1174,Z1174⟩,(R (R Z1901 u69 69) u117 117),Z2551⟩,⟨⟨(R u70 Z674 70),Z3456,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1422 u91 91),Z4024,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u57 (R u42 Z2072 42) 57),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2855 u117 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3708,Z894,Z894⟩,⟨Z1562,Z4163,Z1562,Z1562⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3103 u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3874,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1744 u106 106),Z2425⟩,⟨⟨Z562,Z3321,Z562,Z562⟩,⟨Z1204,Z3963,Z1204,Z1204⟩,(R u70 Z1938 70),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z717 71),Z3505,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1457,Z4045,Z1457,Z1457⟩,(R (R u42 Z2138 42) u58 58),(R u53 Z2712 53)⟩⟩,⟨⟨⟨Z141,(R Z2885 u64 64),Z141,Z141⟩,⟨Z928,Z3749,Z928,Z928⟩,(R Z1608 u28 28),(R u42 Z2346 42)⟩,⟨⟨Z424,(R Z3208 u125 125),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3900,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,(R Z2460 u64 64)⟩,⟨⟨Z596,Z3373,Z596,Z596⟩,⟨Z1274,Z3981,Z1274,Z1274⟩,(R u7 Z1973 7),Z2627⟩,⟨⟨Z755,Z3563,Z755,Z755⟩,⟨Z1488,Z4081,Z1488,Z1488⟩,(R Z2196 u59 59),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2906,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u28 28),Z3786,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1628,Z2383⟩,⟨⟨(R u27 Z477 27),(R Z3262 u123 123),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1139 71),Z3922,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1842 100),Z2485⟩,⟨⟨(R u6 Z638 6),Z3413,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1343 27) u28 28),Z4003,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,Z2011,Z2662⟩,⟨⟨Z790,Z3595,Z790,Z790⟩,⟨Z1512,Z4101,Z1512,Z1512⟩,(R u42 Z2236 42),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u53 Z2821 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3651,Z856,Z856⟩,⟨(R u27 Z1540 27),Z4145,(R u27 Z1540 27),(R u27 Z1540 27)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1015,Z3832,Z1015,Z1015⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨Z531,Z3309,Z531,Z531⟩,⟨Z1184,Z3945,Z1184,Z1184⟩,(R u6 Z1909 6),Z2560⟩,⟨⟨Z686,Z3472,Z686,Z686⟩,⟨Z1428,Z4029,Z1428,Z1428⟩,(R u57 Z2080 57),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3715,Z898,Z898⟩,⟨Z1570,Z4167,Z1570,Z1570⟩,Z2331⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3878,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2433⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨Z1213,Z3967,Z1213,Z1213⟩,(R u70 Z1946 70),Z2600⟩,⟨⟨(R u71 Z726 71),Z3512,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4050,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R u42 Z2143 42) u58 58),(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨Z188,Z2890,Z188,Z188⟩,⟨(R Z949 u91 91),Z3758,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1613 u28 28) u64 64),Z2358⟩,⟨⟨Z433,(R (R (R Z3233 u59 59) u61 61) u64 64),Z433,Z433⟩,⟨Z1105,Z3904,Z1105,Z1105⟩,(R u100 Z1828 100),Z2464⟩,⟨⟨(R Z604 u5 5),Z3380,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1292 u28 28) u58 58),Z3987,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1978 7),(R Z2643 u113 113)⟩,⟨⟨Z763,Z3569,Z763,Z763⟩,⟨Z1493,Z4086,Z1493,Z1493⟩,(R (R Z2219 u105 105) u123 123),Z2764⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2910,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3792,Z981,Z981⟩,Z1634,Z2387⟩,⟨⟨(R u27 Z484 27),Z3293,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1148 71),Z3926,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1849 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u6 Z647 6),Z3432,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4009,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R Z2034 u36 36),(R Z2673 u36 36)⟩,⟨⟨(R u1 Z800 1),Z3606,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1517,Z4126,Z1517,Z1517⟩,Z2255,(R Z2803 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2838,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3668,Z866,Z866⟩,⟨(R u27 Z1545 27),Z4150,(R u27 Z1545 27),(R u27 Z1545 27)⟩,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 Z3090 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3839,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1699,Z2415⟩,⟨⟨(R Z550 u28 28),Z3313,(R Z550 u28 28),(R Z550 u28 28)⟩,⟨Z1190,Z3951,Z1190,Z1190⟩,(R u6 Z1918 6),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3488,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1439,Z4034,Z1439,Z1439⟩,(R u42 Z2121 42),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2871,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3721,Z905,Z905⟩,(R Z1582 u91 91),(R u42 Z2335 42)⟩,⟨⟨(R u1 Z385 1),(R u122 Z3195 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z3882,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1774 100),Z2437⟩,⟨⟨Z578,Z3337,Z578,Z578⟩,⟨(R u57 Z1225 57),Z3973,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1951 70),Z2610⟩,⟨⟨(R u71 Z732 71),Z3519,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4056,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2181,(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2895,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z3763,Z954,Z954⟩,Z1618,Z2369⟩,⟨⟨Z442,Z3245,Z442,Z442⟩,⟨(R u7 Z1118 7),Z3908,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1832 100),Z2472⟩,⟨⟨Z619,Z3386,Z619,Z619⟩,⟨Z1312,Z3995,Z1312,Z1312⟩,(R u71 Z1994 71),Z2648⟩,⟨⟨Z775,Z3575,Z775,Z775⟩,⟨Z1499,Z4092,Z1499,Z1499⟩,Z2223,Z2768⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2928 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z3803,Z992,Z992⟩,Z1638,Z2392⟩,⟨⟨(R u27 Z493 27),Z3297,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1155 71),Z3932,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1857,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z653 6),Z3437,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1414,Z4013,Z1414,Z1414⟩,Z2045,Z2677⟩,⟨⟨(R u1 Z809 1),Z3615,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1522,Z4131,Z1522,Z1522⟩,Z2259,(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2849,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3690,Z882,Z882⟩,⟨Z1550,Z4155,Z1550,Z1550⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3094 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3861,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1720 100),Z2420⟩,⟨⟨Z557,Z3317,Z557,Z557⟩,⟨Z1196,Z3959,Z1196,Z1196⟩,(R u6 Z1924 6),(R u122 Z2582 122)⟩,⟨⟨(R u7 Z703 7),Z3496,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1451 u61 61),Z4040,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u42 Z2128 42),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2880 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z913 27),Z3735,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1587,(R u42 Z2341 42)⟩,⟨⟨(R u65 Z399 65),(R u122 Z3201 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3886,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1780 100),(R Z2456 u64 64)⟩,⟨⟨Z584,Z3352,Z584,Z584⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3977,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1965 7),(R Z2618 u59 59)⟩,⟨⟨Z746,Z3545,Z746,Z746⟩,⟨Z1484,Z4061,Z1484,Z1484⟩,Z2192,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2902,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z967,Z3780,Z967,Z967⟩,Z1622,(R Z2378 u106 106)⟩,⟨⟨(R Z469 u106 106),(R (R Z3258 u123 123) u125 125),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1126 7),Z3914,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1836 100),Z2481⟩,⟨⟨(R Z628 u69 69),Z3405,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1333 27),Z3999,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z2002 71),Z2654⟩,⟨⟨Z784,Z3589,Z784,Z784⟩,⟨Z1508,Z4096,Z1508,Z1508⟩,Z2229,Z2790⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u122 (R u121 Z2976 121) 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3809,Z999,Z999⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨Z507,Z3301,Z507,Z507⟩,⟨Z1164,Z3936,Z1164,Z1164⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨(R u70 Z667 70),Z3445,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1418,Z4018,Z1418,Z1418⟩,(R u100 Z2054 100),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z824 65),Z3625,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1532,Z4136,Z1532,Z1532⟩,(R u100 Z2269 100),Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u53 Z2818 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3642,Z849,Z849⟩,⟨Z1537,Z4141,Z1537,Z1537⟩,Z2287⟩,⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3828,Z1004,Z1004⟩,Z1661,Z2407⟩,⟨⟨Z527,Z3306,Z527,Z527⟩,⟨Z1176,Z3942,Z1176,Z1176⟩,(R (R Z1902 u69 69) u117 117),Z2553⟩,⟨⟨(R u70 Z676 70),Z3469,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1423 u91 91),Z4025,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u57 (R u42 Z2074 42) 57),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2856 u117 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3710,Z895,Z895⟩,⟨Z1563,Z4164,Z1563,Z1563⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3875,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2427⟩,⟨⟨Z563,Z3323,Z563,Z563⟩,⟨Z1207,Z3964,Z1207,Z1207⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨(R u71 Z720 71),Z3508,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1462,Z4046,Z1462,Z1462⟩,(R (R u42 Z2140 42) u58 58),(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2886,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z931,Z3754,Z931,Z931⟩,(R (R Z1609 u28 28) u64 64),(R u42 Z2348 42)⟩,⟨⟨(R u42 Z425 42),Z3211,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1100 70),Z3901,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,(R Z2461 u64 64)⟩,⟨⟨Z599,Z3375,Z599,Z599⟩,⟨Z1275,Z3982,Z1275,Z1275⟩,(R u7 Z1974 7),Z2639⟩,⟨⟨Z758,Z3564,Z758,Z758⟩,⟨Z1490,Z4082,Z1490,Z1490⟩,Z2201,(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2907,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u28 28),Z3787,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1629,Z2384⟩,⟨⟨Z478,(R (R Z3263 u123 123) u125 125),Z478,Z478⟩,⟨(R u71 Z1142 71),Z3923,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1846 100),Z2486⟩,⟨⟨(R u6 Z641 6),Z3417,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4004,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,Z2019,Z2665⟩,⟨⟨Z792,Z3596,Z792,Z792⟩,⟨Z1513,Z4123,Z1513,Z1513⟩,(R u42 Z2239 42),(R Z2800 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3661,Z858,Z858⟩,⟨(R u27 Z1541 27),Z4146,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2298⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u53 Z1017 53),Z3833,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨Z534,Z3310,Z534,Z534⟩,⟨Z1186,Z3946,Z1186,Z1186⟩,(R u6 Z1912 6),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3473,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1429,Z4030,Z1429,Z1429⟩,(R u57 Z2081 57),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z900 27),Z3716,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1575,Z2332⟩,⟨⟨(R u1 Z376 1),(R (R Z3182 u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3879,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1768 u36 36),Z2434⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨Z1214,Z3968,Z1214,Z1214⟩,(R u70 Z1947 70),Z2601⟩,⟨⟨(R u71 Z727 71),Z3514,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4053,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2170,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2892,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u91 91),Z3759,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1614,Z2359⟩,⟨⟨(R u42 Z434 42),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1110,Z3905,Z1110,Z1110⟩,(R u100 Z1829 100),Z2465⟩,⟨⟨Z610,Z3382,Z610,Z610⟩,⟨(R (R Z1293 u28 28) u58 58),Z3988,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1988 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z766,Z3570,Z766,Z766⟩,⟨Z1494,Z4087,Z1494,Z1494⟩,(R (R Z2220 u105 105) u123 123),Z2765⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2911,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3793,Z982,Z982⟩,Z1635,Z2388⟩,⟨⟨(R u27 Z486 27),Z3294,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1150 71),Z3927,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1850 100),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z648 6),Z3433,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4010,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u100 Z2038 100),Z2674⟩,⟨⟨(R u1 Z802 1),Z3610,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1518,Z4128,Z1518,Z1518⟩,Z2256,(R Z2804 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3670,Z868,Z868⟩,⟨(R u27 Z1546 27),Z4151,(R u27 Z1546 27),(R u27 Z1546 27)⟩,(R Z2302 u61 61)⟩,⟨⟨Z315,(R u122 Z3091 122),Z315,Z315⟩,⟨Z1032,Z3840,Z1032,Z1032⟩,(R u42 Z1701 42),Z2416⟩,⟨⟨(R Z551 u28 28),Z3314,(R Z551 u28 28),(R Z551 u28 28)⟩,⟨Z1191,Z3952,Z1191,Z1191⟩,(R u6 Z1920 6),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3489,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1440,Z4035,Z1440,Z1440⟩,(R u42 Z2122 42),Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2872,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z3722,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1583 u91 91),(R u42 Z2336 42)⟩,⟨⟨(R u1 Z386 1),(R u122 Z3196 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1079,Z3883,Z1079,Z1079⟩,(R u100 Z1775 100),Z2439⟩,⟨⟨Z579,Z3339,Z579,Z579⟩,⟨(R u57 Z1226 57),Z3974,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1952,(R Z2615 u59 59)⟩,⟨⟨Z735,Z3521,Z735,Z735⟩,⟨Z1481,Z4057,Z1481,Z1481⟩,Z2185,(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2896,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z955,Z3775,Z955,Z955⟩,Z1619,Z2371⟩,⟨⟨Z448,Z3246,Z448,Z448⟩,⟨(R u7 Z1120 7),Z3911,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1833 100),Z2473⟩,⟨⟨Z622,Z3388,Z622,Z622⟩,⟨(R u122 Z1313 122),Z3996,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u71 Z1997 71),Z2649⟩,⟨⟨Z777,Z3577,Z777,Z777⟩,⟨Z1500,Z4093,Z1500,Z1500⟩,(R u42 Z2224 42),Z2770⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z994,Z3805,Z994,Z994⟩,Z1639,Z2393⟩,⟨⟨Z496,Z3298,Z496,Z496⟩,⟨(R u71 Z1156 71),Z3933,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u53 Z1860 53),(R u57 Z2503 57)⟩,⟨⟨Z656,Z3439,Z656,Z656⟩,⟨Z1415,Z4014,Z1415,Z1415⟩,(R u100 Z2048 100),Z2678⟩,⟨⟨(R u1 Z811 1),Z3616,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1523,Z4132,Z1523,Z1523⟩,(R u100 Z2266 100),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2850,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3691,Z884,Z884⟩,⟨(R u27 Z1552 27),Z4156,(R u27 Z1552 27),(R u27 Z1552 27)⟩,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3095,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3866,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1722 100),Z2421⟩,⟨⟨Z559,Z3318,Z559,Z559⟩,⟨Z1198,Z3960,Z1198,Z1198⟩,(R u6 Z1925 6),Z2583⟩,⟨⟨(R u7 Z704 7),Z3498,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1452 u61 61),Z4041,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u42 Z2130 42),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2881 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z916 27),Z3737,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1589,(R u42 Z2342 42)⟩,⟨⟨(R u65 Z405 65),(R u122 Z3202 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z3896,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,Z2457⟩,⟨⟨Z586,Z3353,Z586,Z586⟩,⟨(R u57 Z1234 57),Z3978,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),(R Z2619 u59 59)⟩,⟨⟨Z749,Z3546,Z749,Z749⟩,⟨Z1485,Z4062,Z1485,Z1485⟩,(R Z2193 u59 59),(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2903,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u28 28),Z3782,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1623,(R Z2380 u106 106)⟩,⟨⟨(R Z472 u106 106),(R (R Z3259 u123 123) u125 125),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1127 7),Z3919,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1837 100),Z2482⟩,⟨⟨(R Z630 u69 69),Z3408,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1334 27),Z4000,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z2003 71),Z2656⟩,⟨⟨Z786,Z3591,Z786,Z786⟩,⟨Z1509,Z4098,Z1509,Z1509⟩,Z2230,Z2791⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u122 (R u121 Z2977 121) 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z513,Z3302,Z513,Z513⟩,⟨Z1168,Z3937,Z1168,Z1168⟩,Z1880,Z2545⟩,⟨⟨(R u70 Z668 70),Z3446,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1419,Z4019,Z1419,Z1419⟩,Z2061,Z2682⟩,⟨⟨(R u65 Z830 65),Z3627,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1533,Z4137,Z1533,Z1533⟩,Z2276,Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u53 Z2819 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z3644,Z850,Z850⟩,⟨Z1538,Z4143,Z1538,Z1538⟩,Z2291⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u53 Z1011 53),Z3829,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨Z528,Z3307,Z528,Z528⟩,⟨Z1178,Z3943,Z1178,Z1178⟩,(R (R Z1904 u69 69) u117 117),Z2554⟩,⟨⟨(R u70 Z677 70),Z3470,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1424 u91 91),Z4026,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u57 Z2076 57),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2858 u117 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3712,Z896,Z896⟩,⟨Z1564,Z4165,Z1564,Z1564⟩,Z2329⟩,⟨⟨Z368,(R (R (R Z3179 u58 58) u61 61) u64 64),Z368,Z368⟩,⟨(R u6 Z1067 6),Z3876,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1758,Z2430⟩,⟨⟨Z566,Z3325,Z566,Z566⟩,⟨Z1210,Z3965,Z1210,Z1210⟩,(R u70 Z1941 70),Z2595⟩,⟨⟨(R u71 Z721 71),Z3509,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1468,Z4047,Z1468,Z1468⟩,(R (R u42 Z2141 42) u58 58),(R u53 Z2716 53)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2888,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z937,Z3756,Z937,Z937⟩,(R (R Z1610 u28 28) u64 64),Z2353⟩,⟨⟨(R u42 Z428 42),Z3231,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1102 70),Z3902,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1826 100),Z2462⟩,⟨⟨(R Z601 u5 5),Z3376,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z3983,Z1277,Z1277⟩,(R u7 Z1976 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z760,Z3566,Z760,Z760⟩,⟨Z1491,Z4083,Z1491,Z1491⟩,Z2214,(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2908,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3789,Z978,Z978⟩,Z1630,Z2385⟩,⟨⟨(R u27 Z480 27),Z3291,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1144 71),Z3924,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1847 100),Z2487⟩,⟨⟨(R u6 Z642 6),Z3424,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4007,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,Z2025,(R Z2668 u36 36)⟩,⟨⟨(R u1 Z795 1),Z3598,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1514,Z4124,Z1514,Z1514⟩,Z2242,(R Z2801 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3663,Z860,Z860⟩,⟨Z1543,Z4147,Z1543,Z1543⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u53 Z1019 53),Z3835,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1693,Z2413⟩,⟨⟨Z540,Z3311,Z540,Z540⟩,⟨Z1187,Z3947,Z1187,Z1187⟩,(R u6 Z1914 6),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3483,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1430,Z4031,Z1430,Z1430⟩,(R u57 Z2083 57),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3718,Z902,Z902⟩,Z1576,Z2333⟩,⟨⟨(R u1 Z379 1),(R (R Z3183 u58 58) u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3880,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1769 u36 36),Z2435⟩,⟨⟨Z576,Z3333,Z576,Z576⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3971,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1949 70),Z2604⟩,⟨⟨(R u71 Z729 71),Z3515,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1478 u125 125),Z4054,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2175,(R u53 Z2723 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2893,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3760,Z951,Z951⟩,Z1615,Z2363⟩,⟨⟨(R u42 Z437 42),(R (R Z3236 u59 59) u64 64),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1113 7),Z3906,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1830 100),Z2469⟩,⟨⟨Z616,Z3384,Z616,Z616⟩,⟨(R Z1294 u58 58),Z3989,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z771,Z3572,Z771,Z771⟩,⟨Z1496,Z4088,Z1496,Z1496⟩,(R Z2221 u123 123),Z2766⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2926 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z3795,Z983,Z983⟩,Z1636,Z2389⟩,⟨⟨Z487,Z3295,Z487,Z487⟩,⟨(R u71 Z1152 71),Z3928,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1851 100),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z650 6),Z3434,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1412,Z4011,Z1412,Z1412⟩,(R u100 Z2042 100),Z2675⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1519,Z4129,Z1519,Z1519⟩,(R u100 Z2257 100),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3674,Z873,Z873⟩,⟨(R u27 Z1547 27),Z4152,(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3092 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3841,Z1035,Z1035⟩,(R u42 Z1710 42),Z2418⟩,⟨⟨(R Z553 u28 28),Z3315,(R Z553 u28 28),(R Z553 u28 28)⟩,⟨Z1193,Z3953,Z1193,Z1193⟩,(R u6 Z1921 6),(R u122 Z2578 122)⟩,⟨⟨(R u7 Z700 7),Z3491,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1445,Z4038,Z1445,Z1445⟩,(R u42 Z2124 42),(R u53 Z2701 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z909 27),Z3724,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1585 u91 91),Z2339⟩,⟨⟨Z391,Z3198,Z391,Z391⟩,⟨(R u70 Z1086 70),Z3884,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1777 100),Z2442⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3975,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1958,(R Z2616 u59 59)⟩,⟨⟨Z739,Z3524,Z739,Z739⟩,⟨Z1482,Z4059,Z1482,Z1482⟩,Z2188,Z2753⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2900,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z958,Z3776,Z958,Z958⟩,Z1620,(R Z2376 u106 106)⟩,⟨⟨Z450,Z3247,Z450,Z450⟩,⟨(R u7 Z1122 7),Z3912,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1834 100),Z2474⟩,⟨⟨Z625,Z3390,Z625,Z625⟩,⟨(R u122 Z1315 122),Z3997,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u71 Z1999 71),Z2651⟩,⟨⟨Z778,Z3578,Z778,Z778⟩,⟨Z1502,Z4094,Z1502,Z1502⟩,(R u42 Z2226 42),Z2771⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u122 (R u121 Z2973 121) 122),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z995,Z3806,Z995,Z995⟩,Z1640,Z2394⟩,⟨⟨Z501,Z3299,Z501,Z501⟩,⟨Z1158,Z3934,Z1158,Z1158⟩,(R u53 Z1866 53),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z661 70),Z3441,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1416,Z4015,Z1416,Z1416⟩,(R u100 Z2049 100),(R u100 Z2679 100)⟩,⟨⟨Z814,Z3619,Z814,Z814⟩,⟨Z1525,Z4133,Z1525,Z1525⟩,(R u100 Z2267 100),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2853 u117 117),Z35,Z35⟩,⟨Z886,Z3696,Z886,Z886⟩,⟨(R u27 Z1553 27),Z4157,(R u27 Z1553 27),(R u27 Z1553 27)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3097,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3868,Z1057,Z1057⟩,Z1725,Z2422⟩,⟨⟨Z560,Z3319,Z560,Z560⟩,⟨Z1200,Z3961,Z1200,Z1200⟩,Z1926,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z706 7),Z3500,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1453 u61 61),Z4042,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u42 Z2132 42),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3739,Z921,Z921⟩,Z1590,Z2343⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3203 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z3897,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R Z2458 u64 64)⟩,⟨⟨Z590,Z3359,Z590,Z590⟩,⟨(R u57 Z1235 57),Z3979,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨Z751,Z3547,Z751,Z751⟩,⟨Z1486,Z4077,Z1486,Z1486⟩,(R Z2194 u59 59),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2904,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u28 28),Z3783,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1624,(R Z2381 u106 106)⟩,⟨⟨(R Z473 u106 106),(R (R Z3260 u123 123) u125 125),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1129 7),Z3920,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1839 100),Z2483⟩,⟨⟨Z633,Z3410,Z633,Z633⟩,⟨(R u27 Z1336 27),Z4001,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z2004 71),Z2658⟩,⟨⟨Z787,Z3593,Z787,Z787⟩,⟨Z1510,Z4099,Z1510,Z1510⟩,Z2233,Z2792⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 (R u121 Z2979 121) 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,(R u1 Z1655 1),Z2399⟩,⟨⟨(R Z521 u91 91),Z3303,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1170,Z3938,Z1170,Z1170⟩,Z1883,Z2547⟩,⟨⟨(R u70 Z670 70),Z3449,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1420,Z4022,Z1420,Z1420⟩,(R u57 (R u42 Z2067 42) 57),(R u100 Z2683 100)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3632,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1534,Z4138,Z1534,Z1534⟩,Z2278,Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u53 Z2820 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3645,Z854,Z854⟩,⟨(R u27 Z1539 27),Z4144,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2294⟩,⟨⟨(R u71 Z309 71),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u53 Z1013 53),Z3830,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z529,Z3308,Z529,Z529⟩,⟨Z1181,Z3944,Z1181,Z1181⟩,Z1905,Z2557⟩,⟨⟨(R u70 Z679 70),Z3471,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1425 u91 91),Z4028,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u57 Z2078 57),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3713,Z897,Z897⟩,⟨Z1569,Z4166,Z1569,Z1569⟩,(R u42 Z2330 42)⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3877,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2432⟩,⟨⟨Z570,Z3327,Z570,Z570⟩,⟨Z1212,Z3966,Z1212,Z1212⟩,(R u70 Z1944 70),Z2598⟩,⟨⟨(R u71 Z723 71),Z3510,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1475 u89 89),Z4049,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R u42 Z2142 42) u58 58),(R u53 Z2719 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2889,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z945 u91 91),Z3757,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1612 u28 28) u64 64),Z2357⟩,⟨⟨(R u42 Z431 42),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1103 70),Z3903,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1827 100),Z2463⟩,⟨⟨(R Z602 u5 5),Z3378,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1291 u28 28) u58 58),Z3984,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1977 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z761,Z3568,Z761,Z761⟩,⟨Z1492,Z4084,Z1492,Z1492⟩,(R (R Z2217 u105 105) u123 123),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2909,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3791,Z979,Z979⟩,Z1633,Z2386⟩,⟨⟨Z481,Z3292,Z481,Z481⟩,⟨(R u71 Z1146 71),Z3925,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1848 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z644 6),Z3425,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4008,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R Z2033 u36 36),(R Z2671 u36 36)⟩,⟨⟨(R u1 Z798 1),Z3602,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1516,Z4125,Z1516,Z1516⟩,(R u100 Z2254 100),(R Z2802 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3665,Z863,Z863⟩,⟨Z1544,Z4149,Z1544,Z1544⟩,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z313 71),(R u122 Z3089 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1022 53),Z3837,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u42 Z1698 42),Z2414⟩,⟨⟨(R Z548 u28 28),Z3312,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨Z1189,Z3948,Z1189,Z1189⟩,(R u6 Z1915 6),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3486,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1433,Z4032,Z1433,Z1433⟩,(R u42 Z2119 42),(R u100 Z2692 100)⟩⟩,⟨⟨⟨Z88,Z2869,Z88,Z88⟩,⟨(R u27 Z903 27),Z3719,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1581 u91 91),(R u42 Z2334 42)⟩,⟨⟨(R u1 Z382 1),(R (R Z3184 u58 58) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z3881,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1773 100),Z2436⟩,⟨⟨Z577,Z3335,Z577,Z577⟩,⟨(R u57 Z1223 57),Z3972,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2607⟩,⟨⟨(R u71 Z730 71),Z3517,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4055,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2177,(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2894,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z3762,Z952,Z952⟩,Z1616,Z2365⟩,⟨⟨(R u42 Z440 42),(R (R Z3237 u59 59) u61 61),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1116 7),Z3907,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1831 100),Z2470⟩,⟨⟨Z618,Z3385,Z618,Z618⟩,⟨(R (R Z1295 u28 28) u58 58),Z3990,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1993 71),Z2647⟩,⟨⟨Z772,Z3574,Z772,Z772⟩,⟨Z1497,Z4089,Z1497,Z1497⟩,(R (R Z2222 u105 105) u123 123),Z2767⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2927 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z3801,Z985,Z985⟩,Z1637,Z2390⟩,⟨⟨(R u27 Z490 27),Z3296,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1153 71),Z3931,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u6 Z651 6),Z3436,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1413,Z4012,Z1413,Z1413⟩,(R u100 Z2043 100),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z806 1),Z3614,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1520,Z4130,Z1520,Z1520⟩,(R u100 Z2258 100),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3689,Z875,Z875⟩,⟨Z1549,Z4154,Z1549,Z1549⟩,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3093 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3854,Z1041,Z1041⟩,(R Z1716 u36 36),Z2419⟩,⟨⟨Z554,Z3316,Z554,Z554⟩,⟨Z1194,Z3954,Z1194,Z1194⟩,(R u6 Z1923 6),(R u122 Z2581 122)⟩,⟨⟨(R u7 Z701 7),Z3495,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1450 u61 61),Z4039,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u42 Z2126 42),(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3733,Z911,Z911⟩,(R Z1586 u91 91),(R u42 Z2340 42)⟩,⟨⟨(R u65 Z396 65),Z3200,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3885,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1778 100),Z2444⟩,⟨⟨Z583,Z3351,Z583,Z583⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3976,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1962 7),Z2617⟩,⟨⟨Z745,Z3534,Z745,Z745⟩,⟨Z1483,Z4060,Z1483,Z1483⟩,(R Z2191 u59 59),(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2901,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z3778,Z964,Z964⟩,Z1621,(R Z2377 u106 106)⟩,⟨⟨Z459,Z3257,Z459,Z459⟩,⟨(R u7 Z1124 7),Z3913,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1835 100),Z2476⟩,⟨⟨(R Z627 u69 69),Z3403,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1316 u89 89),Z3998,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u71 Z2000 71),Z2652⟩,⟨⟨Z781,Z3579,Z781,Z781⟩,⟨Z1505,Z4095,Z1505,Z1505⟩,(R u42 Z2227 42),Z2779⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u122 (R u121 Z2974 121) 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3808,Z998,Z998⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z504,Z3300,Z504,Z504⟩,⟨Z1163,Z3935,Z1163,Z1163⟩,(R u53 Z1869 53),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z664 70),Z3443,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1417,Z4016,Z1417,Z1417⟩,Z2051,Z2680⟩,⟨⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1528,Z4134,Z1528,Z1528⟩,Z2268,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2854 u117 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3707,Z892,Z892⟩,⟨Z1558,Z4162,Z1558,Z1558⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3098,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3873,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1731 100),Z2424⟩,⟨⟨Z561,Z3320,Z561,Z561⟩,⟨Z1202,Z3962,Z1202,Z1202⟩,(R u70 Z1935 70),Z2586⟩,⟨⟨(R u71 Z714 71),Z3501,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1454 u61 61),Z4044,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u42 Z2135 42),(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2884 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3743,Z925,Z925⟩,Z1601,Z2345⟩,⟨⟨Z421,Z3204,Z421,Z421⟩,⟨(R u70 Z1097 70),Z3898,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,(R Z2459 u64 64)⟩,⟨⟨Z592,Z3372,Z592,Z592⟩,⟨Z1269,Z3980,Z1269,Z1269⟩,(R u7 Z1971 7),Z2626⟩,⟨⟨Z752,Z3550,Z752,Z752⟩,⟨Z1487,Z4080,Z1487,Z1487⟩,(R Z2195 u59 59),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2905,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u28 28),Z3784,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1627,Z2382⟩,⟨⟨Z474,(R Z3261 u125 125),Z474,Z474⟩,⟨(R u7 Z1130 7),Z3921,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1841 100),Z2484⟩,⟨⟨(R u6 Z635 6),Z3412,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1339 27),Z4002,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2005,Z2660⟩,⟨⟨Z789,Z3594,Z789,Z789⟩,⟨Z1511,Z4100,Z1511,Z1511⟩,(R u42 Z2235 42),Z2793⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u122 (R u121 Z2981 121) 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3826,Z1002,Z1002⟩,(R u1 Z1656 1),Z2401⟩,⟨⟨(R Z525 u91 91),Z3304,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1172,Z3940,Z1172,Z1172⟩,Z1889,Z2548⟩,⟨⟨(R u70 Z673 70),Z3451,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1421,Z4023,Z1421,Z1421⟩,(R u57 (R u42 Z2070 42) 57),Z2684⟩,⟨⟨Z845,Z3635,Z845,Z845⟩,⟨(R u27 Z1535 27),Z4139,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2281,Z2815⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476674 ok2476674)
