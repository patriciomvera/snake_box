import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2434324 : Store4 := (node (node (node (node (node (lf 286739) (lf 3557187603) (lf 1810525) (lf 3277083)) (node (lf 1252017190694215698) (lf 11658617006051033448476) (lf 827491) (lf 3391859)) (node (lf 10805829783) (lf 57729796874309) (lf 68726792429613) (lf 138553498501216)) (node (lf 128104447402149) (lf 8781650092566125297862) (lf 14020102025499227553884) (lf 128104447402149))) (node (node (lf 1417373) (lf 103366442524836) (lf 123709890978005) (lf 3391803)) (node (lf 7969822186296669536392) (lf 12819325087) (lf 128108474179749) (lf 3359103)) (node (lf 123705863938201) (lf 58829979607107) (lf 16980484269) (lf 123705863938201)) (node (lf 129204361715875) (lf 745555) (lf 2105473) (lf 129204361715875))) (node (node (lf 5570224147) (lf 3825541145) (lf 9298167940976408625308) (lf 3391829)) (node (lf 981886983952629915) (lf 55531042086981) (lf 7047258185) (lf 102266661453876)) (node (lf 1351717) (lf 7315497035) (lf 16040927409) (lf 1351717)) (node (lf 12684992683) (lf 120960776315076) (lf 3416479) (lf 12684992683))) (node (node (lf 86321931657363) (lf 105016045559963) (lf 123160269373598) (lf 3490145)) (node (lf 12684894365) (lf 1026937276696404162) (lf 109412288176133265261609034) (lf 1917034)) (node (lf 810742502202319010) (lf 1695823) (lf 1666398938913718322) (lf 810742502202319010)) (node (lf 11879702695) (lf 123159866572952) (lf 3244303) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 1482805) (lf 68725718605909) (lf 3227941)) (node (lf 10671546515) (lf 139100906021037) (lf 876643) (lf 3408249)) (node (lf 12819095707) (lf 12101532530700077006856) (lf 16980484331) (lf 12819095707)) (node (lf 8560118009301034123428) (lf 1513262256791076940) (lf 140754468831452) (lf 8560118009301034123428))) (node (node (lf 385055) (lf 846777897163456660) (lf 121510733455565) (lf 3350935)) (node (lf 50031738724379) (lf 6644342851) (lf 127558718357668) (lf 3473791)) (node (lf 123156108116120) (lf 120410416455883) (lf 1957999) (lf 123156108116120)) (node (lf 1053937981860438178) (lf 6107586579) (lf 8658067553) (lf 1053937981860438178))) (node (node (lf 10403094675) (lf 101716973658265) (lf 794719) (lf 3408215)) (node (lf 6241361947) (lf 112713432342723) (lf 7047258185) (lf 1523770)) (node (lf 55528894308389) (lf 7315497029) (lf 17248886961) (lf 55528894308389)) (node (lf 12684992677) (lf 990910679573102740) (lf 3547567) (lf 12684992677))) (node (node (lf 117108525670547) (lf 104466222637210) (lf 12987084341976450695200) (lf 3424613)) (node (lf 14832607389) (lf 4899528771) (lf 130857723322570) (lf 125357748158536)) (node (lf 3154452519) (lf 7449731147) (lf 25233784888) (lf 3154452519)) (node (lf 16040452267) (lf 104576584825608357357961242) (lf 3178773) (lf 16040452267)))) (node (node (node (lf 40134926082057) (lf 29140480991253) (lf 68725987057749) (lf 3195179)) (node (lf 31337759301641) (lf 851282596235411612) (lf 7181459491) (lf 3506553)) (node (lf 14966841503) (lf 128106595131529) (lf 130307900350669) (lf 14966841503)) (node (lf 58827831861283) (lf 123709085556937) (lf 139104060407996) (lf 58827831861283))) (node (node (lf 1695919) (lf 12819161239) (lf 139103053766813) (lf 3375433)) (node (lf 87421711769747) (lf 13624713411) (lf 7449894983) (lf 128653061865496)) (node (lf 6644080675) (lf 129207314784459) (lf 7449960495) (lf 6644080675)) (node (lf 3020251173) (lf 46734814781461) (lf 3187075) (lf 3020251173))) (node (node (lf 46730922074131) (lf 33539064487963) (lf 6376087583) (lf 3391835)) (node (lf 4093878293) (lf 125907840311491) (lf 15638241449) (lf 125356808634426)) (node (lf 99517145063587) (lf 13758980293) (lf 1071986469257216176) (lf 99517145063587)) (node (lf 1433647) (lf 188021991850006) (lf 3178765) (lf 1433647))) (node (node (lf 117110136316053) (lf 1548349) (lf 141302345490653) (lf 3457383)) (node (lf 4228128799) (lf 598087) (lf 130857655943338) (lf 123159530176596)) (node (lf 11745435815) (lf 14027448519) (lf 8389615707) (lf 11745435815)) (node (lf 8781505959783715651750) (lf 122610379350171) (lf 3162391) (lf 8781505959783715651750)))) (node (node (node (lf 11275534473) (lf 11363464594523139899412) (lf 68725718556749) (lf 3391797)) (node (lf 119309428007061) (lf 4228341807) (lf 13134568226422340206660) (lf 3375485)) (node (lf 1297054836638056472) (lf 8560262142083443753096) (lf 16980484325) (lf 1297054836638056472)) (node (lf 102815948431523) (lf 696403) (lf 1720445434587889758) (lf 102815948431523))) (node (node (lf 3422724115) (lf 1515577) (lf 139103322218701) (lf 3457357)) (node (lf 120407194820755) (lf 46734412128323) (lf 1612349146718060582) (lf 116559507521576)) (node (lf 6644129827) (lf 981897982156300482) (lf 16040943791) (lf 6644129827)) (node (lf 7315234853) (lf 1531274456545656852) (lf 3252619) (lf 7315234853))) (node (node (lf 46732801155093) (lf 94905178124558541550665754) (lf 778271) (lf 3277149)) (node (lf 10537361557) (lf 125908377215173) (lf 1925227) (lf 1736788)) (node (lf 99517413531813) (lf 14832738501) (lf 1007699) (lf 99517413531813)) (node (lf 4228243495) (lf 123709622493337) (lf 3293453) (lf 4228243495))) (node (node (lf 954862087519248530) (lf 68723570860077) (lf 9445746397716005191888) (lf 3342701)) (node (lf 4228112407) (lf 13423403202) (lf 59930565189677) (lf 123159932829786)) (node (lf 31338833174537) (lf 16040714443) (lf 1007675) (lf 31338833174537)) (node (lf 11879686313) (lf 122060556427418) (lf 3490073) (lf 11879686313))))) (node (node (node (node (lf 548883) (lf 3959840803) (lf 53332555817045) (lf 3178785)) (node (lf 87421443301523) (lf 103916399665325) (lf 7181475939) (lf 3506547)) (node (lf 12819112095) (lf 12101532530700077023300) (lf 13429788191944845590572) (lf 128658162139236)) (node (lf 128104984289447) (lf 1712209) (lf 14020102025499227553852) (lf 128104984289447))) (node (node (lf 1679517) (lf 103366442524820) (lf 123709890977997) (lf 3440955)) (node (lf 7969822190145161576584) (lf 105015844126878) (lf 130307497435301) (lf 3383707)) (node (lf 88521290514584) (lf 12175256455500821782594) (lf 139104127590605) (lf 88521290514584)) (node (lf 129205167055019) (lf 680003) (lf 1056893) (lf 129205167055019))) (node (node (lf 3422773267) (lf 12416622761) (lf 1826911) (lf 3424597)) (node (lf 981886983818403986) (lf 11953868503918762827842) (lf 7047258153) (lf 1474612)) (node (lf 29139809902627) (lf 5436448837) (lf 17248919785) (lf 29139809902627)) (node (lf 15906218155) (lf 120960776315028) (lf 3449251) (lf 15906218155))) (node (node (lf 99516071190675) (lf 103916399583387) (lf 123160269275294) (lf 3514795)) (node (lf 14832378013) (lf 1026937276964839618) (lf 109412288176133265261609002) (lf 2064508)) (node (lf 1026915284316102818) (lf 5436465223) (lf 25233981544) (lf 1026915284316102818)) (node (lf 12819243183) (lf 1794139) (lf 3260687) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 31339638579221) (lf 68725718605901) (lf 3227943)) (node (lf 86871620378770) (lf 139100906021021) (lf 811075) (lf 3424633)) (node (lf 14966579355) (lf 128106595147973) (lf 15906726093) (lf 14966579355)) (node (lf 8560118005452542083208) (lf 114912858317001) (lf 140754468831420) (lf 8560118005452542083208))) (node (node (lf 148439304618014) (lf 12819308695) (lf 139103053766869) (lf 3178821)) (node (lf 50031738707987) (lf 5033746499) (lf 129757741613220) (lf 3506559)) (node (lf 1335331) (lf 129206509478091) (lf 909419) (lf 1335331)) (node (lf 1053944578930204834) (lf 1744981) (lf 17249050849) (lf 1053944578930204834))) (node (node (lf 10403111059) (lf 101716906541208) (lf 6510338127) (lf 3424599)) (node (lf 2214830101) (lf 117111478853827) (lf 7047258153) (lf 109963645616186)) (node (lf 55528894341157) (lf 7315628109) (lf 15638077617) (lf 55528894341157)) (node (lf 15906218149) (lf 5570617367) (lf 3383707) (lf 15906218149))) (node (node (lf 117110136283283) (lf 855787295844155546) (lf 12987084341976450596896) (lf 3457381)) (node (lf 8117414157133615939732) (lf 4899528771) (lf 130857723322538) (lf 128656283091016)) (node (lf 1324083581899038754) (lf 6375989319) (lf 206716776808504) (lf 1324083581899038754)) (node (lf 12819226791) (lf 104576584816600607743361050) (lf 3195157) (lf 12819226791)))) (node (node (node (lf 145138219417609) (lf 11363464596172608782372) (lf 53332555767837) (lf 3309867)) (node (lf 10330428900450345598996) (lf 1135011022429847708) (lf 1876069) (lf 3539321)) (node (lf 8191210140627843104918) (lf 8560226109437932765320) (lf 130307900350637) (lf 8191210140627843104918)) (node (lf 10994736874783114616866) (lf 14027432137) (lf 1153060608667254972) (lf 10994736874783114616866))) (node (node (lf 13825851550) (lf 1564839) (lf 123709890928845) (lf 3457353)) (node (lf 120407194837147) (lf 111063963566275) (lf 1612349146718289990) (lf 102265856147496)) (node (lf 2886000675) (lf 129206509461699) (lf 909391) (lf 2886000675)) (node (lf 4094009387) (lf 1531274456545771588) (lf 3195139) (lf 4094009387))) (node (node (lf 46732801122323) (lf 34638576115755) (lf 6376087631) (lf 3440987)) (node (lf 6241361941) (lf 125908377182403) (lf 128108474212521) (lf 128655343566906)) (node (lf 125905424130211) (lf 14832738507) (lf 1153052362329948336) (lf 125905424130211)) (node (lf 7449485359) (lf 188022797156374) (lf 3195149) (lf 7449485359))) (node (node (lf 117110136348821) (lf 33539064504365) (lf 123710025179345) (lf 3391851)) (node (lf 6375612447) (lf 581699) (lf 1941613) (lf 125358553464916)) (node (lf 11745419427) (lf 14966989007) (lf 8389615675) (lf 11745419427)) (node (lf 167129056133164) (lf 121510733373595) (lf 3211543) (lf 167129056133164)))) (node (node (node (lf 13423018121) (lf 11363464596172608667668) (lf 68725718556701) (lf 3424565)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 13134568226422340206628) (lf 3391869)) (node (lf 1297089471455674396) (lf 1663051) (lf 15906676941) (lf 1297089471455674396)) (node (lf 129204227498147) (lf 6107603027) (lf 1720445434587889726) (lf 129204227498147))) (node (node (lf 5570207763) (lf 31339638497305) (lf 139103322218653) (lf 3178833)) (node (lf 120409073901723) (lf 55531042021443) (lf 1612349146315407398) (lf 119858042454056)) (node (lf 11208532131) (lf 1053955576194228418) (lf 131407344681134) (lf 11208532131)) (node (lf 7315365933) (lf 121510599237829) (lf 3260675) (lf 7315365933))) (node (node (lf 46732801187861) (lf 94905178124558541550600218) (lf 123710025195727) (lf 3342685)) (node (lf 12684861595) (lf 125908377247941) (lf 61030211084387) (lf 1785946)) (node (lf 125905692598437) (lf 15906480325) (lf 811091) (lf 125905692598437)) (node (lf 7449468967) (lf 119311307448473) (lf 3326221) (lf 7449468967))) (node (node (lf 1237015) (lf 68723570860061) (lf 8302034753247350751392) (lf 3285391)) (node (lf 6375596055) (lf 13826064583) (lf 68726792478797) (lf 138553095848026)) (node (lf 89462576903014139050622984) (lf 14966972615) (lf 8255266907) (lf 89462576903014139050622984)) (node (lf 97318457409704) (lf 999920078253801626) (lf 3162395) (lf 97318457409704))))) (node (node (node (node (lf 548899) (lf 3959840787) (lf 53332555817037) (lf 3211553)) (node (lf 10268893331) (lf 103916399665309) (lf 6778806339) (lf 3252619)) (node (lf 14966595743) (lf 12101532526851584983048) (lf 13429720636300764741676) (lf 138553766936676)) (node (lf 128105521225897) (lf 53331750395977) (lf 14020102025499227422780) (lf 128105521225897))) (node (node (lf 1679533) (lf 101167217803412) (lf 139103322218715) (lf 3277117)) (node (lf 7969822190145161560200) (lf 4765294659) (lf 129757943210180) (lf 3408255)) (node (lf 123156108132508) (lf 12175328513094859710530) (lf 139104127590573) (lf 123156108132508)) (node (lf 129205167022243) (lf 679955) (lf 8658067553) (lf 129205167022243))) (node (node (lf 5570256915) (lf 12416622745) (lf 6510338139) (lf 3490133)) (node (lf 2214830107) (lf 11953940561512800755778) (lf 860233) (lf 123157382692916)) (node (lf 55528894275619) (lf 6241787981) (lf 17248919729) (lf 55528894275619)) (node (lf 11879686309) (lf 118761551593620) (lf 3482023) (lf 11879686309))) (node (node (lf 117108257235091) (lf 105015911211163) (lf 1843297) (lf 3375461)) (node (lf 12684861589) (lf 1026937276964864197) (lf 109412288176132714901618730) (lf 116561655005256)) (node (lf 1368103) (lf 6376005711) (lf 206716776808504) (lf 1368103)) (node (lf 16040468655) (lf 51133398278171) (lf 3293455) (lf 16040468655)))) (node (node (node (lf 1597603) (lf 33538661834789) (lf 68725718605853) (lf 3457321)) (node (lf 1253401) (lf 139100905971885) (lf 811043) (lf 3449251)) (node (lf 12819095703) (lf 128107132035269) (lf 15906726061) (lf 12819095703)) (node (lf 8560118009301034123400) (lf 14027448521) (lf 140754468700348) (lf 8560118009301034123400))) (node (node (lf 1433759) (lf 1564857) (lf 121510733455517) (lf 3195205)) (node (lf 10404224882845128286226) (lf 6644359235) (lf 1062977070777794724) (lf 1245208)) (node (lf 2885984291) (lf 120410282221763) (lf 7449960495) (lf 2885984291)) (node (lf 1053944579064422562) (lf 51132995625029) (lf 17249042656) (lf 1053944579064422562))) (node (node (lf 84672462880915) (lf 1531963) (lf 6510338079) (lf 3473751)) (node (lf 4093911069) (lf 125907571876035) (lf 7047028777) (lf 116560715481146)) (node (lf 10773132750418941878306) (lf 100344827939109294114947140) (lf 1153052362330144976) (lf 10773132750418941878306)) (node (lf 15906349229) (lf 188022797254726) (lf 3178761) (lf 15906349229))) (node (node (lf 99516339658901) (lf 103366643761306) (lf 12987084341976316379168) (lf 3359079)) (node (lf 1302559) (lf 5302198343) (lf 1071986469458493610) (lf 138551887888456)) (node (lf 96218610196643) (lf 7449731143) (lf 1024123) (lf 96218610196643)) (node (lf 16040452263) (lf 104576584825607806998102042) (lf 3227925) (lf 16040452263)))) (node (node (node (lf 145140366901257) (lf 11363464596172608782356) (lf 68725987057741) (lf 3178801)) (node (lf 119307280507029) (lf 1135011022027194524) (lf 59930162520133) (lf 3187075)) (node (lf 1318945) (lf 8560262138234951729288) (lf 139104127639757) (lf 1318945)) (node (lf 102816082665643) (lf 15101206729) (lf 8657952863) (lf 102816082665643))) (node (node (lf 1543675923) (lf 1368215) (lf 139103322218709) (lf 3195211)) (node (lf 120407060603027) (lf 1613893) (lf 1612349146718289958) (lf 1376296)) (node (lf 3422871587) (lf 129207314800843) (lf 909359) (lf 3422871587)) (node (lf 7315234859) (lf 1531274456545771540) (lf 3219847) (lf 7315234859))) (node (node (lf 29139004497941) (lf 34638576115739) (lf 6376087583) (lf 3490139)) (node (lf 6241624093) (lf 117111747322053) (lf 15638012073) (lf 138550948364346)) (node (lf 99517413499043) (lf 15906480331) (lf 1153051262549885104) (lf 99517413499043)) (node (lf 4228243499) (lf 1540282755110715414) (lf 3244301) (lf 4228243499))) (node (node (lf 810733705035423890) (lf 33539064504349) (lf 141302345490649) (lf 3244397)) (node (lf 2080595991) (lf 647239) (lf 68726792478821) (lf 128657088397396)) (node (lf 95668787273890) (lf 13893198023) (lf 1007723) (lf 95668787273890)) (node (lf 11879702701) (lf 122610245001371) (lf 3227927) (lf 11879702701)))) (node (node (node (lf 13423149193) (lf 103916265447573) (lf 105180088500219139439820828) (lf 3506485)) (node (lf 7969714099905612644488) (lf 1432179320012783646) (lf 13134550210374361710628) (lf 3416479)) (node (lf 88521357631641) (lf 58829979623499) (lf 15906676909) (lf 88521357631641)) (node (lf 129205167038635) (lf 5704933443) (lf 1720445434587758654) (lf 129205167038635))) (node (node (lf 1812127763) (lf 3825639465) (lf 139103053717709) (lf 3211601)) (node (lf 120409073868947) (lf 46734412161093) (lf 1908841) (lf 125355600674856)) (node (lf 11476967587) (lf 1679437) (lf 17248936169) (lf 11476967587)) (node (lf 11879686315) (lf 119311307415701) (lf 3293443) (lf 11879686315))) (node (node (lf 10182836931263069331474) (lf 94905178115550791936065562) (lf 123710025195679) (lf 3318163)) (node (lf 14832345243) (lf 954875284611965122) (lf 59930565173323) (lf 1835104)) (node (lf 125906229469349) (lf 15906611405) (lf 811059) (lf 125906229469349)) (node (lf 7449600047) (lf 123709622395033) (lf 3162383) (lf 7449600047))) (node (node (lf 1677910035) (lf 68723570810925) (lf 9445746397716005126304) (lf 3482023)) (node (lf 6375858207) (lf 13826056386) (lf 68726792478765) (lf 125359358771296)) (node (lf 89464347826477860678582308) (lf 16040714439) (lf 8255266875) (lf 89464347826477860678582308)) (node (lf 3959857203) (lf 120960977551514) (lf 3195163) (lf 3959857203))))) (node (node (node (node (lf 141841429446674) (lf 11289668610479358230546) (lf 68725987057755) (lf 3277089)) (node (lf 10671562903) (lf 139100906021045) (lf 6778806307) (lf 3375481)) (node (lf 10671579287) (lf 12101532530700077023240) (lf 15906726117) (lf 138554169589866)) (node (lf 6789194545579406164104) (lf 1513254010252525640) (lf 141304224653501) (lf 6789194545579406164104))) (node (node (lf 13691617436) (lf 103366241058964) (lf 123709890977949) (lf 3277119)) (node (lf 1269787) (lf 5033730115) (lf 129757943210148) (lf 3441023)) (node (lf 123156108132504) (lf 113813212455107) (lf 9298226494919463764140) (lf 123156108132504)) (node (lf 837765199746654370) (lf 6107586627) (lf 1056865) (lf 837765199746654370))) (node (node (lf 10134659219) (lf 12416524441) (lf 6510338139) (lf 3359063)) (node (lf 1946378261) (lf 11953940565910847266882) (lf 860201) (lf 128654940913716)) (node (lf 29140078370853) (lf 6241755205) (lf 17248886993) (lf 29140078370853)) (node (lf 12685025453) (lf 120960574849172) (lf 3514795) (lf 12685025453))) (node (node (lf 99516339626131) (lf 104466222637226) (lf 12987084341976450695248) (lf 3391845)) (node (lf 14832345237) (lf 1630279) (lf 131407411765419) (lf 123158724870216)) (node (lf 2751782947) (lf 7449747535) (lf 25233981496) (lf 2751782947)) (node (lf 12819226795) (lf 104576584825608357357961290) (lf 3326223) (lf 12819226795)))) (node (node (node (lf 13020446866) (lf 33538661834773) (lf 53332555767885) (lf 3162411)) (node (lf 18143619768341) (lf 139100905971869) (lf 7181459523) (lf 3473785)) (node (lf 14966579351) (lf 128107668906181) (lf 139104127639781) (lf 14966579351)) (node (lf 8560118009301034107016) (lf 15101206735) (lf 1153060608667254972) (lf 8560118009301034107016))) (node (node (lf 1695903) (lf 1515687) (lf 139103053766861) (lf 3342661)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 7449944135) (lf 116558433779736)) (node (lf 3422855203) (lf 129206375243971) (lf 7449960527) (lf 3422855203)) (node (lf 1417261) (lf 51132995624981) (lf 3162371) (lf 1417261))) (node (node (lf 1220629) (lf 34638710399003) (lf 778331) (lf 3490135)) (node (lf 6241394717) (lf 117111747289283) (lf 15638241481) (lf 123157785346106)) (node (lf 10773348923201055662114) (lf 14027432139) (lf 1153052362330144944) (lf 10773348923201055662114)) (node (lf 8707709976289488486564) (lf 188022797254678) (lf 3227913) (lf 8707709976289488486564))) (node (node (lf 117108525703317) (lf 104466155389082) (lf 123710025212113) (lf 3424615)) (node (lf 2214846487) (lf 5302198343) (lf 129758144315562) (lf 119860995244116)) (node (lf 11342766243) (lf 14027448523) (lf 8389615723) (lf 11342766243)) (node (lf 16040583343) (lf 122610379350219) (lf 3277077) (lf 16040583343)))) (node (node (node (lf 110512261243017) (lf 11363446580124630417428) (lf 68725987057693) (lf 3277107)) (node (lf 119307280490633) (lf 1564735) (lf 59930162520101) (lf 3219847)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 139104127639725) (lf 53328528777241)) (node (lf 129204361732267) (lf 1008921229322191048) (lf 7449862207) (lf 129204361732267))) (node (node (lf 1812111379) (lf 104465954029718) (lf 123709890928797) (lf 3342667)) (node (lf 120409073885339) (lf 46734143692867) (lf 1612345847780524070) (lf 109962437656616)) (node (lf 3422904355) (lf 129207314768067) (lf 16040943823) (lf 3422904355)) (node (lf 4094009381) (lf 1531270608053633044) (lf 3227907) (lf 4094009381))) (node (node (lf 46731190542357) (lf 94905178124558541550665770) (lf 778319) (lf 3178845)) (node (lf 10805813403) (lf 125907840344261) (lf 128108407095464) (lf 1638472)) (node (lf 125906229436579) (lf 14027432133) (lf 1007715) (lf 125906229436579)) (node (lf 7449468971) (lf 123709622493385) (lf 3260685) (lf 7449468971))) (node (node (lf 954848893111279762) (lf 68723570860085) (lf 141302345490593) (lf 3309933)) (node (lf 4228112411) (lf 113812943986883) (lf 59930565189709) (lf 138552693194836)) (node (lf 1384489) (lf 14966972619) (lf 1007707) (lf 1384489)) (node (lf 11879702697) (lf 122060556427466) (lf 3277079) (lf 11879702697)))) (node (node (node (lf 147339658756124) (lf 103915996881045) (lf 105181121531399715726983196) (lf 3522869)) (node (lf 7969822190145161576596) (lf 12819325103) (lf 13134568226422339960868) (lf 3441021)) (node (lf 123705863954585) (lf 58829979639883) (lf 16980484301) (lf 123705863954585)) (node (lf 102816082649251) (lf 5704933395) (lf 1720445433782452286) (lf 102816082649251))) (node (node (lf 3422740499) (lf 3825639449) (lf 139103053717661) (lf 3342673)) (node (lf 837756402579759250) (lf 55531042054213) (lf 860261) (lf 128654135607336)) (node (lf 93469629776035) (lf 6241755211) (lf 16040927441) (lf 93469629776035)) (node (lf 11611234469) (lf 121510330671253) (lf 3350935) (lf 11611234469))) (node (node (lf 10182981046451145187346) (lf 94905178124557991190806554) (lf 123160269373646) (lf 3440993)) (node (lf 10805813397) (lf 1026932878649893058) (lf 59930565173291) (lf 1867876)) (node (lf 125906229502117) (lf 8707854109071898132676) (lf 679987) (lf 125906229502117)) (node (lf 11879702699) (lf 123159866671304) (lf 3211535) (lf 11879702699))) (node (node (lf 2080579607) (lf 68723570810909) (lf 9445746396616225063072) (lf 3359091)) (node (lf 10805829787) (lf 1646665) (lf 68726792429645) (lf 128657893703776)) (node (lf 92919941079177) (lf 16040845519) (lf 2072701) (lf 92919941079177)) (node (lf 3557187619) (lf 122060489179290) (lf 3244315) (lf 3557187619))))))
set_option maxRecDepth 524288 in
private def p2434324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b240fc2990fc9207620782c10765206e3018118903317f438947f987420f3a3f7c4690eda103c2dc47e98d6a08f436146f98892113c37c47df86e60dec18b47b7834a1fe23d1c779004e0b6c25541ed83d207b409f46a3834a204c275469d902613a20e1c03106ee13c40e181a68d2f15cc2b786d28d2b0dec17e468589121e8a341c10b017d19fe24084f509311186241849888bf1184017845e8cfb14f42a184e88cf7043c0454663837a13aa328c0090ca1197601180be8cab05243a2465180d6193e11282230392058a0e1c4e9038613c2314c5a50fbd007e314801e8057197401540078cba001a2ebc67b0bad16f633d85bc8b7719ec2dd45b78d0a16da304c6850c1117d634285f48bdb1a142f645cf8d0a173a31ac6970c69184634b86108bd71a5c2f5460f8d2a183a2f8c6950be118e634e87ee8c431a7432846178d3a18822edc6a30bb5179633186548bc7198c327434d8cfa0d322b0c6830ac1176e33f8560869b18e41a642078c2e081a015c5e50055175e2f1802a803f176c00f45d58baa007a2dec5d7003d001e2de80068b7716ec00345b78b6e001a3a3c23f0f6d12ee24484ba8e7b130c39e47398ada1ce2346c3510fd11a0634e86810e8d1a2e353868d0d161e92406c017062d1a6e34d85668ce71a842cc461b8d1a186a2efc69d0ce5174e2b688110a5e00ac2ef86970ba6203427e84fb003d205e16b84ac902b1444274835109491a6e34d86889027142c28680268bbb177401547b985e21ee2408c417101f09fc2c2480d8b06160413f827d082a007a405c44d0b39202606982148bb3007c32e85d8900f113c1d083cc900b15b42c1463d89021bca2d9c5b3000d18b631e86970c59200e00b809a8d371a7434d8582900306fc13347ff8a56166231dc3870c7600aa3ecc4470fb11ff617b82cd06291fee16b84a48ff309bc13380db0e451de628e877886ab0fdc0e680db06aa009a3fbc4c505e2158c3d983d2819b1a7c32f8417019a16123fac43f087a009a21cc4390876009a3f9c023004a0a423f8c2250442039403b47ef8d0215823f6c153094d1fae0e382908bbb1a542ee47e985620cea3f3c0e50e2d1ed62b087b507991f9601580810bc619ec2fb47e383fa084a3f0c56f09ea16023efc56d0e211f762b685808c871a3432146a98fba1aa2066c0cd08d11f7633884b28fb715d42cd47d98aee169c3e847d785e21f561e684b30ce219323e9c7510b311f463c485988cdf19bc2cc47cf8eb215923e6c5630f971e141d94775899e1dd23e4c483093517862f0802a8f8f0bc41e8474f8e9e158a3e2c7590ac51f0e01585e30cf6181c08c46618cc619823e0c07b07a51efe2b982770b091ef626285628f771e042c247b9891212ca39ec1490e7919be353868d0cdd1ede02c87970ad11ed6324869d0d011ec612087b08f67189c34347b1899a15a22e3c64f0b8e15a23d7c39907651eb61cc83b48f571a242b447a98f16126a387c5610e1e15a23d3c52b09651c4622485988cd31c4433447a5897e158a3d1c52b09691c762d585888c1715bc27a85828b671a5c2d945b98e3a00aa0b5c02b0bc216e4305816a89cb1394271834106451e8602a82148c1b016430645d18ba2007a3cfc23f0acd1e7602c83b48f37132415f84988b631a242b145af8b6216ba3ccc2f107991e5e348864507691e5634f85c38b861a2c2b3479385620d4417147918b1a162c21f87168f1f0d5419c452786ba009c21d85268f1b0d6416e472986b20b8a30fc4310e51172630f85c90ac91e2e39985628f131a9c319c7650ac5186633e86328b83170430c478789e612923c2c6410d11171e2e386908f0716043c0c6a10d31192e3a483cc8c8f1a3432546278d46191a14ec02b053a178c33d86268eff057426884a68a431484146858a8ed70bc4259458f8a1210942c745e782ba134428384a686cb0d943b545c98b921a4a2dfc02b0b7e179a3bec27704b119b633686a30c611dee29985988ef3146c01347778d4219923bac2d909491c5e28f87168ee7120425b4771889216723b7c1eb00651db62d3844b08d61dae1b385988ed31a7430c46678d3a199a2fcc6630bf112ee29584ba8ecf0b541e047658b861a2a2fdc6950bf517f634b85fc8ec70f341b685988ec30b6c013460d87320eda2e2c5c50c191d7e16783c08ebb1494013475b8b0a1d6634487578d3a1a6a3aac5a7088e16722e0c5c10d12159a3a9c5c90c3d19162e386448c831a7432047518d0e1a8635186a08e9f12cc3a086868b971a842e586870acd1d3628c858a8e97143c2c547498c961a34353474789121582398c7310c311d160fe827704251d0e2d185648e831a8c336473f86b2009a39ec48109350d561a983548e7712a4253835b0a3a009a39cc5a30b351cde0f780328e6b120c272435586aa1622399c6670e631a7434446718cfa19c238ac715000d1cbe134811107f11cb605e83f88cd71714335472b8a1213a2394c42f004d1c9e14587258512009a391c4eb09e207341aa80268e4314242c8471f8662009a38ec5df0b6b007c2da85d28b5f16bc003471b866e13ba38cc007003e16bc34a85d08c7718ec2ee47178a42009a31dc6950c75145628b8515004d1c5601585b30d2e177a389c5df00551c462e1869e8e1f19fc35186868e1b0ac4274470b848e028a384c0d9004d) (ReplayFast.packedGroup 6 0x1424370405188561e7c11e86890ed21a4c34786190c1e02342e085b500a21b5c1f084cd070a0f0415a830880a310ac11e879f0d121da434986670c1e0a6c0fe805105b20f1c027805b04290ab603e85b3074618e415683cc867708f42bc8449002a07f419d86db0ace0e84344882b0c710cee11e81fd049a10ac1fb83f90b9e1e7c344876909ee15e42ce808d0ea60f1c1a882b10f3e1a44330823d0d121da434986870c4e199c307829b0b3207f41f082d900a20d841b6876d06760f4c047821504e21c82028c23d00a21b7c2c882710b911d4e06c804900e9173e11e85790b3a0a6414d859903fa093435685670c1e1a2434786910eca1da430c866109ee0f6c36b84cd019618542e78753070a180c23385dd068e0db418140cb8af2167414c829b03fa09d40a380cb04291d4e2da8119070a11aa27bc42b07820f0c1fc83f7009e036402480bf05620d4410a802f04e20cec0bec5150b21016e138805a82f7050c02f8216828f07f40bd405b8b22014628c85090dbe1b840a484cb09ed005636e801510721ad4028805a802b05f400a86b5028e014602886d88827143c2c840518af2167414c829b0ef601420a3c1470db105ee13a8808828f104c2bc859d05320a6c307817a802b1ad40a386d908960f8c30788450b8200520bec17d0ea61ad436c85790b3a0a6414d87628f03050c10b47638af21e7c02886910cc20d523a9c6b5028f051c36c469383fa09d43d0414787c61a4c02c823b0af207f43cf86890ed2051c10b46938532112c226805180b208ec0fe879f0c1e1a243208769042e050c028417d8d6a112402dc6d90af2167414c829b0c1e016c0bdc8270d2219840bd4015847a15e40be801480b708f42b3873100b5183e11e860e8ba709e42c181b504ad170614d82990e250d3e1b2836d060d020604086c2822f0d3c1cb40818d6a08f435a86dd022e15b42e086930102159a2e1c4070db5032e1aa84690bba032c40d45c18b82101c32d40e381c602922e0c7950b82170c2e94693880e111c3df87810b3903d607a803d015d196e3ca87be8cb31204261849c883b10742de86588c0b170410a44158696107432d801f10661d4c34984c70e8502060fe82770d121a1c3ab87690c2e1a843df881104b2167420a844d0c0901061e983cd0082020235dc04f0785197e26f81928c470b6425645d38d4e188c3df841510220a6414d81fd04ee1f8c4198605028616d42ec825d0e26184c22581930ba6166230ac29905361852325c2d9078119161d2803d079d18562b386890ed220cc2da87130896173a302c1fd106608542de80370c0202ba2e7c6a70cbe18142e787128c1f170442145cf86ca0464235439f873e014c1da45c588ae1d8a236c4570c961dea1dcc567073b08f40fe82770d121a1c3ab87690c2e1efc2c188430fc6016c10a834b0286014c1d785d10baa16dc2ed85fb0c1e123c057819304b90d562258644822f045c36142b98b1a162c292861e80a31774389884500a2075c3cb405180ae01442e882b90b650aa624384850b65097e224884c822f045c36e41f38a561bfa08bc1170dc5075e1ce839f0b65074e14d881e82fb159c34487691066016c34886610d0e1a842bc8143028e214414d82990b2e05ea08bc3550d7615e43f4811682f71e7408c87ee802b07f42b386890ed2085c02c80531066016c34886610d0e1a8434785c50c2e166c2ce844d089605f415485dd0e26173430186150ba217f44228119015e11b412f8385026600540f9817a82fb074c0eb81db02f6097c0be80af099a17fc2e780148553159c34486411095051e2b386870d421674225844d0b361a243b4805b0c2e19040a181fd0552051c42285350e250aa61dc8853073a0ecc154863890a716ec2db86010bc202bc0eb825e90a3159c344876900b61a1c35086410b32166c226844b0532212e2ee85e10e26174442282b9077216da08bc6b50892045a1dcc39f00a61e5a15cc39d05720eca08bc5cb03fa167414d82990ace1a2434887690cc2016c41987ef0f3a046402c8117077208523cec6030c0a1774422864586ca119a08bc059042e050c08b461d8a321b7a24fc2bf093d0ee6138884b0b19045e2c5858904e2100402c82150c3a1914330879d077211a4233883f022e0d0c2e8484f833613aa426c399079d212e218871680b707f413a805b04290d5635d83550dc514c628984aa86130044184435586aa1b6227bc4830a6213da1aac24d06a917260a484cb0b921f8a1aac42b0b1a16240e6829106aa036c07283fd078e0ddc284868c86ab16342c4835507f1212628a858a908f0ddc34647978f2e159a422c413081e16d2421c23d106707f44194841842e0ec62ad83b1093920fe1ce839f0b5d20f61d485b68e7b0524240873d0ef6127438983490b6920ee370858b0b1a10fc28a4839888e1b6a41bc3a70c71059e0b481670e291f4e3e98564880b10141c28466906b14642a6483384e6051c109482d891214ac31c86a50b311aee36186b50df21aec41688318d4e20be3b28826905b15e4415c23d0b32156c2b386870c4e12c41e646bb83fa15e441586bb07421ed431c86890d4a158c2578598905707f42bc882b0c720e8436d482b8d12209a27bc49b0e2613dc2da482985360a642dc4827847a159a412c0ab0e31208e2848588904307f431c48199032)) (q (ReplayFast.packedGroup 6 0x209e20d8584857b106415e83b2890b121416245c58c4e1a842e247878d4e1a9432187570f0e0eca40fc33707ed206e2b187330939206627a849a8f9f1f3c2c0479d8f3a0e1a405c0bd07f9081e2dd820690130ad42524787856a1e1c2c047db80e20f0a17ec31705fa0c623e4c0e70f1a002c03b47bf834a13ba3c0c225044203943c0478f84421e161418285004d1e060e68026883f09a413780e90382009a1e9c7410c4e1aa41e683d30a66156c1d183a5083d1aa63a086270d511db61ae80e9004d1d861d3883c810315dc22385630d121a1c34887d90f9a1884350866105820afc040859d06aa119c07b81dd0c751d163a2843b08721c5c144858a8e9b0fb41f380f701922062056c60101591d162c6858905161c5a39fc515051e163239ec5a30dc51bee00f86790a090ee61dc83f88ddf0c3c3c646bb8aee113c2cc469386a20ce233bc0db017d19d621a871c8cb706fc0d346578f0a0eda315c2f10c4b0e8422283cc843711542ce405584fe015410d445788ae1dea30ec52b0fb5186e2e680128c1f15dc227859c8c0f0e8422283ce8bef10443d740f387ee0dfc27440f181e203cc2ce45f381fa0a722f5c287044d17262b786808b1f10242b885848abb0e6c20483b48a5f068c137436b86d612ca289c1a904d90bb622b82ed0799140e0538268850316f4312828089b7176c34344cd8af20a6c405434586860d143d7449581aa03443d644858eae16043208639092a0eca229c485090e16ba080c0a501420404092441f896e01fc0b3441585820aec38c43b986ee0ff20a5c14b0f910ec62898511004d0e76038822286db0bcc17a871486d30a34147802686cf162c2c4828d051e1cfa17ec2af05f90d3613481c104dd0cfe0ae84a685df15741094123820a048a163c27d0a02160a13ac48703fe18e2139c5b5049f0dac07e871284770f0c1e280e90ec1050e229877a80b7050c11e805b05320a6c11d84090cb508ee11e85790771050e02d86030286119436c83d90d5a08ec13b8579104e183c34486870eae1da435087bf0b061a4c1a585791052206c3bd414380b609dc2bc860308ca08f436c85c90dbe093c36b81d3099a1a2434387570ed21a843df85831066051c20a880902860e74177424f899e0b643258401086e1efc3bc869f095a186c0a0874483a713343a14143869615e42ec881b0cee166426d850480b7180c02d81430dc608f40fe8271104e1a243b48215049e014c02c86870c4e15e435683dd0dae0e64178846d03a60f42127c271047a172436f8273086a1b620a1c6e3028616ac3c886d880b7180c02d824f0dc608f413885c90dbe16ac0fe823d0af2093428c8273084a03a436d8291073607040e484c70aca1a2434086e10a6213bc275837905621e3a139c5190e39093e37181438af2050c11e81fd0292132c2b286890cce1da410b83b102f7120431c41438dbe16ac3a6408187360fa2023c04700e9016e301805b0db208f404085c9028605ec263856482f708f40fe86890ed2085402787ef089e1bea040c2710101016e301805b0db208f42e486030dc6050e2d58435023718742c4408181021b8a02dc82f00b502062d5879e80b7209c138805b0db215e435385990ca6093c1398275047a07f434487690236050c2e088290bd602041d483a700be1e042d941438a5e0b1a08dc05b0db21a9c0bd827305320a6c13a85790d4e09c408d85790d4e1ffa08dc5d70bee1a1c31386890cce046c263873d02860bc4020417b8af2166414d836d02f50b1e08d86e282f709d411e81fd0d0e189c344876900820f342f985f7074a0e8c2f5817b0b75016e41385790d4e1664329824f04e609d4343862700b615e41d083cd07da0fa41b6833f1051050e37d87050eda1bb208dc5ab1075016e2bc827304ea09c411e8299053607f4232805b0b82175c303811b0286013c36c834d0fde1bec156c5ab0b19050e34885f90d0e189c3448769042e024c0a182ac80b71a1c313868f0c321664297836706d20db402d83d3079a01f41d182c70dee1bbc37a85ab0b1d0b1e34487690d1e08f4232841f058e085c02783c3069b10d421086fa858f050c0a485b70b5e19d42ea862b0a060b1c1a6441f8d121da4200841f0cae16bc0a186bb042d1cc63988214836304b40d88192826304c40a7481b883a114c414439d8d121d5c3df857904ee160c1a58769047a051c14d82991052114c1ce84149013102c206882886170c2c15782de8fdf10841e1475d8a461d723d0c2bd06051e7e21a858c8f3b007c31f476d8842192a3b1c2f10d5312cc2ad83cc8cbf105c13d85848c2b06e42c14603802a1b0a2f8c2b106a20b7a1c2c39b07650ba617483848b9f10ac1e141398272197a177c53305de1aa43bd44f785b20f121c2c3a307990d86350834f8ffe1b8219dc0a10146037c092430987320f32028c05107ed046628384a4802b005441886b4802b005436e408187d20cfc1f64015810200542d640cb80220c1200ac0150d69014608583fc802b0054224833b00a215e42ce823d05320a6c41386890d0e1a443b287690c4e198406586150612175c303811908d60d1423443098b320db43b681190c0617c4020405180a2117a02dc4cd00220d3a028c42b0f3e1a4433086870c4e1a243b4823d0af216742cc81fd00a20db4297876d07a6023c10a82710b22) (ReplayFast.packedGroup 6 0xc4346885f088602942c4859107fa168406d865d017e002c231822d08ea08942e787f305ba167426986a711971d9446140a584560a8c018868d0622128414b84bd045a0ff432e8225014a13443f440cb85e2032a42fc22b10be0a8a115c02f0d1a2382052c73d1195027604e822b0149092e04e824a86230c44485c1eb115202f448483f704c2164446f84bd0eef0a7c3bb845b00651dde39c8443052e1dda484c2b1001d241e15189058062118a42bc8570d8123f647e83c2920714ac37043118622237c15181ef03c6217c018846311fe2406454865d0fdd23fe23984750aa523f632e88a890bf00c442f48fb8d1e158a47cc52b0e0d23ae45c88e5861a0d5c1cb431186221e4c47588e491ef1a84313859d11eb15642ba87990dd523ce1fe88ef817a003a472c8e50f26238414b8739097a23bc46ec8dd006523be3c983f691cb0a7c188c3110f26238415148dd8886116c3bbc701116519de33b8590862300b43c9831107ee078c0f780310ede1dda3f8c5790aea1b4a3bbc5530b56118a188c79303d60ff418883f68cbb012446e44778d2e1b542be8706862300b432e8311061e078c0f7876f056a154c26a84bd052e168439c84430eee16b4472859d08ee050435387650aca08e447780a30c9e01243f848ef8096022c46e80a491db180c36447778fd2159434486870cce1a842cd88c50eee1b8a32ec2e105ca002c32e476f861a0d5c172436f8046009414941eb83d60dbc46f88ec83d70dbc46f803303d612843b7803303ce04fa46fc11102120fe20f5c8e7005a07ac00488df061e0f0c46e88a891bf00b4006800905be008c05f88a883d70dbc00688df11de12840f58033017604441fd868d066223520f5c1eb11e3067c09f48ef91be0dbc3c983f7022223b614f803291d7164413083fc91c71cf446348df91c6133c46f48e98ada15e436a48e783de079c27548df801a0b8c3c9802311bd239625e85530b42231a471c00d05ba008c1a888df91be2386088810907f5237e00480bf07f9237606c80be91b70c3c1e1477d83fa1df232bc6570ac5236605080a301be01e225ac4890969235e1cc86cc91ab133c16e48ad915a1bca1b7c36f077300c401782a286df0ee4132836f094208ca469c49d11991dde45a8776919b1c0c374888f85e2196a3bbc49d0cfe1b1c0a486be86df0ee4130859106de0ddc3df845b0e721c0422182970b3a1a9c3b28591097a1c042b147398ada15d438347018b46169c380436f877209842c880b704ca003414b82b5097a0fdc194833506f20dbc16f8027061e135446684790b42223c0a08155116a1fa439c87050eee1c1a39cc8b50e861a2434386670d4212744628738919b009c15a88cc919f1cf446748cd8b220a5c2d68553038a1cf446688cf91861a2434386670d42233c468c61d0e0d233e39c88c50cfe1b82466c78f0472232e2b586870d42232630e86e08eef12743bb861c918f22d43c4881b118b14ac38148c38fd215aa460c6870d42167445fc5750dc11e263c4859a917b052440d48bb83f622e62d68552846708cc09f48b78442089c12280768cdf15d433748b58902122438148b38f121672458c16f027d22be22486fc915b104437e48ab8906206a296c4110db905a60b4852d096922a61dc868d07f918161e3804f0c09229e2a9854d03be06f426881fa914b09c42d185849147134419f4825840a176a054c0a9104922860b88236812b0f1c04a83c0913f11d423883c0913b021c11b489b848e007404e489983c6154a39bc37f02221cda44bc6090ba922561ec843307851e860ab8224868b0d143d048938b4e00523d3c52b09121e9a448c40907d5223e01385438a92150c0e7471f87f20fdc05b871e8f03090c3c0412388fe048c23c48898f222224446c58b0b1210f41b4466f8a5619bc342488b8b1a1624444c51f06d106860d080328e8b16ac3a248878a6e221629c8032910713a427781e9110314dc01946bd897e131c35e487f83760a0226dc39909b6159a43ec481097e126243dc42d0852009a43bc151001d2066122807110ed12a62418818867f057419f84a906b61e0243cc5cb0c1d21de1ce822510eb072407482928e8f169c2b186910cc21a1c35086890eae11241cc84110c5215b440884690e8e0d542ce80f103ba1f0a439c51509d521c61e183c707ae0b7a219c433086e009a437c4ef09d207a40d3473f8e7e1622040c4bf08060e6c040482d820e20b2436c141039d0c0e26482bf060521ae0fc818c90d3135418b48678a561b1a432c4d50aa9218e241870e822f0dbc08b40838106003a09bc13703250f5622c859d01f20f5242bc6d102921aca416c04b017d13e63c983ff07ee03741ac844080b7082402d4015841200520a5c4f90295016e0bb805a8ba715cc2e947d78aea20b23d3c4c50fad197e2b9865e83870dfc0e1465b89121e9a1b8c57310ad050e2bb8142827306d409c413d827a196a18ac31506e20c620b0c16109551e1e20883990f0d218632087ae90bf1a341fb4075801201d242ec44b0ef5216e03888598492089242bc2770b05215609e816290a70a1c2c8485180e20f1a2d4c4bf0b52158a425c5350e72076441e4845801601d2421c4830f5120f624084b4907713d4241860b093620e61388141044120ce1d0844f0f3120c62ce882f81f20f3a415c3990f99))) (q (q (ReplayFast.packedGroup 6 0x1acc42b87e90aca196639986588cf704ec26b830f04520f0c132833505aa221427581a10b9e19460cb80328b9f009c034c069001d0cf6039806b038b0714013426587ee042c1fe422985c61e4c011802507ee0ff4341800910dd07c61fc870900920716427800e835701ac007413b827608ac0e284bd045616242d081aa8217042c32e41ab888606063f886b082c7135c12188d7030208da09dc4bd04ca04ec0d5830f09aa1cf40f7845d120207bc22e845b0d1a0b8c1fe80250046110c341865d0012058c1b781f1047208a43f441f18fe219fa0d5c265027607bc04e82df0046009422d868d08ba110c3f884bd09ae0ff43418033001207dc0b881ab0e7a07c429487d08277099404e84bd067a0c3c18684d50886173c328813b108620643ed46518e021dda09dc8430ca2003c33d8237027608941df80730d0622a23bbc7f1047219fe33f85648b9f1ca4171879307fa0094085846300620dfc45d433d8e02110c3f882b5097a0b7c19e85ce8d63158c33fc3610d0d173e45a85630d121a1c3b286670d4216742cc88c5103612640dc88f90cfe1b4c37f8457019a20a22a0c30f061a11e2132c26503de07161fb81c50f2513e63f486e10aca1a2433386df0cfe1b8a132c4f90e7a12f413281c4877717c416f835907ed099620085630d121d5c08886e2845710ac39441ef88421ca20e2c3f711b600bc34641c38de622b441541118dbe1f8437040a588b60e0204ec22b038604441dd81c5094202940f7861f05120ae42d08431084a0b4c166800b052e0ad425e84d1003a049435883df00f202742e741ef838a12840e1822b02220eec15782b1014a0d642a08427004e24541ff826504c2073c2a581ee8a8307140528359038608ac08882d3001a110401080b701d2144e14f851282230ac427788e70e1a09941ff81111225071611582b1038602940e2887b0e6e02940e2887b04560b2c26b81f9056a070c158842108560eec39c8701052e12f43bb83ff118e0994130886c838b08ac15881c3014a071430f85410e6f06742774541838a070c052861f0ede08ac15782b108020ad4144829f054200cc2c585a1052e12f42c5853d0702110c2b186870d421cdc2ce85590f990716052835905ca070c11582b109aa002c20082b5097a220427c83ff084e099438d81c483df150c0e781ef0a82233e1c08032838b098439c82970e7a238c0e28141116d2206115876f014a044446788e711021c32467c111052e12f439c88dc845702941ac822b103f134426a82de8ddf112437f43bb8222237a115c0a5045610ac0e183bf0dde0b64210870110f610b41dd82b5097a16b4467801d052e0a84092809d103e173a467c031122d1bbe052835905be0c34115887b08560efc21081c3056a12f42d681ef0dde0a5c15088cf103f067440f4899866a00ca40fc033110e0cd427646ef90f61e1448781bf02aa23bc136422b814a074e3c48728838b1fa42b286870d4220ac39b41c3814a074c47381c5001a070c11541c5814a207c21081c487770eec37741c5838a12840528789077e10ac44c84d10e0223b244cc22d04491b0621087888457002c19b822a83a7071444c82d3059a1b0408880a509420ad448287f10016044414b84bd09a223440e9891588b611c4237891491a3100448588d0922f23940f74899814a207c21088990d8124560f780328e6f187437a46c18d820ac439b80a491a31cf44688077048a08843e288a50def20ac37b48d18e7a089411382390aca1a2434387570d422294468490b81ce03a411348d784860892360c0a5103e071425e84d111ad074e38084770c061b4c36a86b30d821b2c295823d0b361d440e948d7884210ac38082d9003a0eec1df842d052e0ad42e788df024a027240fc1c5014a1e26267878c8467180c36688d70f99078e1228224838b071405281e307de242c08882a283c707140528789061a207c1df82cb10f610ac21084d50e02078c084819b046605544764109821a04240f5490784ee1b0a0f5c04d001d071605281eb0842071444cc111120d078e0f182a283df07bc44c45a58b4a1b720e2c1eb122a0c3405284bd0856108443d83bf052e16b40e24915814a1e261ac85f10e6e0b7a0e2c70108ee1e242a981c5038e07e411388428f1314a43c448438e02180c36986d10daa215c27a884283c7078c0f788b891bf00bc084868d07fd07ae05287930e52002c0f588df07fe0444482c2a302221094482491190561bca46fc0a50ede0a5c25e847711be044446ec8dd03c607bc018811108c611c42a948df814a207e39487930e6f002c115c3ff03d7037408480be814b07ac0528911103e1284473822b05a6237c39b885f90be003a39bc71f07f2067413084eb0a82073a115c81f099e08ac05283110e6d08ae40f822b07ed243e3c28226903f245446f8911103e243c42f80a503d6245c165800e922f17c439b481f83d60294488872d103e003a48ac0a50f260fdc39bc73709d1244e1bf8032838704440e18032921b0c4448682dc9223243c46f82a291b70fdc1fc85f10cba236a487c8e701492436012886e921707bc27440a592160292470c8ef1151217e019837710151ac6168822d0f1d173e2b1868f0d0e1864350861d01971bac35f80cb0d610c461a882b105b908ae1a882b111a90296115831109420a5c25e87f10546) (ReplayFast.packedGroup 6 0x32a05ec00905620ff405b804d0e4a1642026c73d00120ac407984bd0e72110c3584009817a0024025809d009a03cc1fa826881e70144441404d817a0024025809d01e60d441fa808b01e60fd4137813f033a043c007802701ca013209fc0f307ea09bc0d1885e81e70ff413184ee817b0024025871f033a0fe405d83f7066a0274133872d0392003c3db81ed0065002600485a10b121cf4004c4bd017a110c00484d50197158c34386a10c4e240c47a8598801302f4004806b097a110c15a88b5019615d438186c7117a1afa065c8b5030a1b7c433881b029214ac35f40bd809605b4004806b013a0ad425e83bb033e13540cc8267051213e2004c04b00d60ad425e84a102da002426884cf003a02f42c487450b221684144828b0f46067c188844307fa098c09f816507be08bc11a88d90ac61a3c30c866f019502f6250816d09a2012c035809d097a03cc42383fd00a202f40cc8267038e05cc1b9837f08b622e205ec0b7056a1e8c013835702c6168405e870082c7110c39c817308b60712079c19f02c6059439e86e10fd203cc2b2419f87ee0fe41a880b7004d06163f487d282db23840254163833204fa05ec45b03c1022e0d2826e80d7012c04e80bd00d60d641df887b0f0a2004487406b809602f4035830f077a05b42f8880b0116135c43b84d710b20f82045c0bd00d60c3c02583bd02da17c4405809d061a022c0b1418387f61b7a0b6c4a105b6243a035c0bd078601ac007804b017a027442987db078601cc035819f03a60b841a883f705aa006c26b805106ae05440b6837f0116060c11081851171060e26b821d1172060c11b43fb89ea1b820e9c4a105b61e8c3c281d2833f02f4025809d07860fec03587db08ea17c426b801b0776014422d800f02db0544019819f02da07dc133821d030d11d61e1806b00e60b5417043fb80d601cc16d82e18f0a009c0e9c2670332003a05ec1d30179070e38386ed08ea158a0cbc4110de902f6273804b0ede0b8404e80bd097a065c26a8853056a202c171800f0f7e0094011853f10a61efc2a085ad056a1c040e1880b03c20fec45b41e1806613b40f681e10aa50fee13887bf0e0200c445d85290dc618cc1fd86a70c521bfa2a0c02f005a14ec45d43fb8c661a7c30541c383861c120cbc4e70096214c04e80bd056a12f41fd8883032e14fe39c88b502821cf436f849d0cca1a841fb8443069d065e025809d017a0fec40583f708b6065a1fdc0bb08ba0fea276c8f10065139e0258853056a12f4273873d0ac61a2432081d489cf012c04e80bd101612841fb845b08ba065e00781738066067c0b9813e81e71a3c3388684817b0d443c987850942099c134890f017a1c240cc89088117065c04540b9805e1972025c04b017203cc215878881e702e402580f30d821c02079c0b90096128425e84cf0f1a0efc20080f310f511de2b6858481e7158c34786710d121d5c37181a701e6089a0d3c56d034d08a641586d8834f069c2c240f384e2070407985850a5213ac34b41a7920e1b22079c5850aae15cc3b586ca817303cc02580b90b12164426785a1097a069c11482db06d213443f486030aca1b4c36584758d1e14ac24486710ed508a626786e104520e6436c42298dba139c36b41a78e3a02e2079c04b017213442c485910b4216ac33e8351045102e602581a701e612f405c84750e0211da273c4490f4d11de2b186870d421b84295833c88eb1cf426884cf056a12f423a83d911f911d62b1868f0c3219c4065865b08e70bc436b430d87b21f6a0e2c5630d121a1c32086a10b3214ac38386ff0bee1bd205cc04b099e0b7418884d1034e03cc25082b5097a02e41888477097a1cf43f483f7088619fa05cc0b90cba0fec39e844308ee0dbc11085630472091434787d30c3214ac06541a781e600bc346805083431b5436784110d99065e087810707f503ce02581a101e612840e2819711ca22142d684e6832f03cc44284eb034e0c341fc84730786065c019447388ea11cc273430d816a19443d141c58096068407982db038a23940e284bd0b5a0c34273c8a709d50c362948710838b11741fc81c501fe14f429f847c8343012c2678311121a13a4277853700a20682079c33501e50b7e22486ce84b3090c11041d58db21b8c2fb86dc8327097412c81d5032507be2b981ee816b02d4007426580b2195a0a6c897029908ae398856483e3090c450419782760cc40d384eb032e173a09dc4e903d213ba05cc36f044d012e04e80b9045604ec40f84d500460d441dd83fd04ca1644341804b02c61fca09dc13b09ae02e411588230b22168429e85ab03e20b54114c36911d907c63c984e883df09dc12e41a7834213aa05cc13b056a12f40d383590e520efc43d81ef05be207c18681f1045202e41f984e70a8213b400780890099150639e86030da21acc42b86d50fd219643a144ed82aa04fc1178224817313b400780b907fe043c02644ed833613ba114c5ad0cc6154a0f8c5ad110e154c0de81f5113213b20d3c13b03e2207c26a8023004a0d4417083bb07fa099402886830012221c27681a7078600c40fb88ff11d5071605980b9038907c609d84d7061e12f411482d5078619ec0f885290a7a150422e87108a8312f42a087118e7a158c34386a1067b1b74474871083e31cf415a84bd03e2117419e86030da2)) (q (ReplayFast.packedGroup 6 0x16c631c85b08caf0afc32b44118a0e20221b1c73b02b6009a066c4110d121a1c34887650c82189c33080cd0f5a0c24426846708d20d8c077808f0f8511d636484750d8515162a281df09d519ee35e8564831b091c00b818c8cef12fc36f43f5802e0bf21b7c3f506dd0d1e1a3834308cd14c60af853086df0dbc1fc466f82c61bf22c3c48b0b0d19ae25f84c50dd119963d2873310f9072e0fc818f0396154228ac4c909961ada0dfc90f050606fc13644f18be213c2137c56d0f7616620d4c1a904dd127e254849f0dd509ae21787270c3e10c428a819d04d5138e37988af0611071e24484e2837b07ec0de81c704cd19760ce83b109dd06360fb81710319079e0f3826c8aab15542a681e503f519662c2880508de13d445646558cde1b8231fc59106be1c9a135c26b0e6d18ce19a83fc8c53146c3fd45f78042057c39d43f38f0a1e3c111815f00da009a052c50f014a00262558009094d09ae1f9826a83530d340d4419585e60652296c5730a5a16022c3c3a305e61ed22a5c3dd072a203219ec701067902062d3808083c3168c0f044c188ca224a0b1c4c102c514861cd854a88db16ac290843911150bd617a846c8afb12fc4254169891205a22a9c5770ea9027e44d809e8a9715c444841ef83fa07ba2a3c5730ef9150e25f85688a830efc3e4453f85621a4a0e6c1cd0ed914de28784a68a27112418344f98a0e01e2276c037032503ae28784a501d6129a273c587102e0da2093c15d04b1040e1ac84a481d70c4406cc13b027a13ba03bc0eb0206049a024c04901b201da250c52b0de912760ae88d683d30d1c0f44495824211ea086c103021a028a0c0c573030111d62be837288e308f432a446f809a1c1a220c15904b1018e031800e87f715e441043f587b60f021dac55f07690fc606f80e104450fbe3f3858887770f6c3ed4389907e20942d741e783ce09a21b9c1fd0bb50dbe3a983c686c3199c3b488410c710c3e34386a106171b84183c5750ffd0c162bc86c88423084432b42e588921b9a171c0f90fed0b8620d827b08ed0b7641e82c983b2166a0e7c50d039d0b06141815904410ae628082791009092e24085da8467038423e422f852e09ba0e7c28303f206740ac81ce845314cc17a84b280cb0194007421d87260d7a0fac3690b2107b62b686e283d30d2c24c41e18eae199c27f887d068e1f720e9c27f104d07160df88548387106c24a8584835b0b0427f8498834f199c3ab883a833f1e041b78258833306640af861f082506660e4850f02ae0da4198886e832f112436e4085810a003a0cac48b0965061622187f682eb16fc31f8174830309dc0fe825682eb0c141838343071105b635f888f0d6d04fe34483990c7102fe35088f70c3a1bba052c85302be187a04ec3990f8d01e619a853709d101ae1e083c700e20f82028c52b0fa9012e2898268801301ac025879300120d64171805102da0ffc005843100f202fc01684250c3e100404e871b0382061204ec2e509aa0b8c00682b5097a22d40d680f30f1608cc1b383690a86050424e891080f301ac025879300120d64028816d07fe02ec30f82890ede0c2c04e858b0a7a04fc133404b80d600240b68425014a012c16683df06b2128400682b1001610c402883ff017e00b407f882d013a134400e8175046e060403c824a83030da445b416d801201ac25e8401056a1cf411440a5894201ac028800906b2133c18882dd00160abc1ff80dd0176009c0b680a505120ae42a3853d027e150a0b6c4a10f0a22da052c73d00d6133c188800906b2014416e83ff01ba009c39b84d10942100415a84bd0dee0294294816d0ce21a3c461416d82da1ee441586e482db20ac37a40a58e7201ac004835900a20ffc06e8441004e02ec1578401097a05b40528033032a06040e740a5871e02920b6c54b03ea233a0b1c4810ed504fe0ca88ce80d70024215813f08421c0443d83bf080212f403582cb09ae058c0e18563032e1a220b1c2b10e361cdc0df88d70e02058a035c009085604fc210870106b2027415a84bd009601ac40f84f910f606740b6413f8012108421587010802027425e82d909a20b4c025806b027e05b439c81c304ce0606138858511961a7a0b6c87b09de0fcc1a6413f85a621ec1ac819911de107a05ec1c109dd01460048051084a187c0b683f1013a03cc22184bd069a0602028c0bd00a205b422187390e020ad425e81c480a300241ac8427004e11bc2388051017a05b420082b5097a07d42a98529027e1cf439c84430dee166435281978eae044209fc051001211c42378359084e009c0fa855303d205b439c80bd0886100415a84bd0942073c39e86f706c21a6445240bd82da002421580bd08420b4c25e8701027d05ce3ad856282db02f4006800907de0d6415a84bd0e1a1c6c09d852900a205b40b9886f0042070422081858cfa162a0b9c4430802067430f87010dee15b43e8416d817a00241f7813b00a210ac380871b10f606fc0ce82cb05a60efc20084bd09ae235c0b1c6e30f8a069a05ec009013a012c1ac80bd11aa0b8a05ec3f1069a21ea028c45b08ba00ca026c1970dfd002600482b107ee0024158800b017a01341fe80510ced04fe15a86df0dc61b8427a88fb0cd6118205ec04d017a1d14079c5a70db9032e2c882cf0e4902f600482b101e612f405e82c90886) (ReplayFast.packedGroup 6 0xa601b875706e206e42b982770b0a0d2c2ec86130baa18242de86010c2e07f40a7860b03260114057802901ee06c2004c0090fdd001e0dc86170eae15cc3058497032618e430983a50746001a02dc1470ae607f401b875704ee16141b8834b026218e40dc84650ed208541d78053083900ee01b87570b460dc40dc857304ee16141a586170ed207f4238805b047a151c10a81470df6029c1d7803a80a700dc3ab8371037215cc13b8585069613ec1e740378b4600da01dc3e5083900de3b481fd04ee08643f186170eae15cc1b885850696034c02984930076017c2de86fb0c0217bc11f863909be095c12e80f7006e0efc05740a78eae0dc430b857303fa18e402d84df0301017e3b481fd04ee08643ab85730b0a034c30b8371036a097401b85d301ee017c20480af0bfa00ec2b982f50b81017e3b481fd04ee08642b986170eae0dc40da825d014e014c279804f0fc6082411f87e90db2134425384a502a60b4c0f580850d5900ee3b481fd04ee08643ab85730b0a034c1b887e30c2e0ebc01d848b036a174c12e80f707ca02bc2ff85ed00bd122e01d83af01a60d2c2de85ef00bd014e3b481fd04ee08643ab85730b0a034c3f18053075e00ec245805f847e017a245c7570ae609dc2c283710696185c0fe85e90bde17ec2de81b50ba6097414d83e5015d014e3b482770fc608fc2b981fd0c721d5c1b8818309b21da413b82190b0a034c1a5861700a61bec0da85d304ba00dc246848b0b76001c30085ef0c2613fc1dfc58f00bd014e3ab857304ee161406983710696185c0fe82c704ea16f42ec86010bde184c1df819308121d5c2b981d304ee16141b8861703fa0ebc0298639015e03dc27644ff85320a6c09c867e89db06042a384ed027113ee3ab857304ee161420683710696185c0fe84fb09fd06c60d8818089ff04c431c44fb87ca1d8409681ee826306e444b813089db00a40574009809e08640a080088263125c09844a3881a017212cc15d04e20962243c28d10a10de624380e98406176a059c0e901ca02cc19b81ea801b00341bc427389f609ca228c1c901ca009a1bbc4ff06ee06b209ec5370a1e0364252853f05ae0b34018813d06f10896038822486f313ac2778379067101fe03f807d0e290fae358830886ef19a43ee42ef85de079c1fc83fd06ee00ca177c0bb0e5d09f613e861505dd08ee26383eb0f550896112815f0476088a1dfc05f000213b20b9c5a502e50a3e147828d8fea0a341df428f88a21d74039828f078e128c11344518e1e1144255821f0b211c3e1e3845185b607d21dfc7f502be089c3fa815f087e1d741df84aa82c300942918160879f10342ea41018742114403f83ce8007102400140a184920402031c017041a0e541ee854b06320abc03180850141076e25b81db09651c36122839c89fb0194050427389fa0c1c30e82730cb51c2e1ca88648e131034407470587421c3a377c2710a051afe1bd837507ed18b622c883086d71dec299836a841f16ac10743878ac61d640e940f981f21672044c145011209d2162c2c50c5a0e1a02bc41b00ae1e5a32cc5670d121d5c20c86ef06921f722a2c1e10afa16e21b0c44d01e211a2001c64100061572044c5590ab6157c1b0400f8112003c0f541a18afe06820f2c7390cb101462448050818715e435f40b183ca1512007c0b1001d0186030800e8017002c061443780de10dc16c83c88a5b005c38541a1834214b436c46ff8ada167420087828def0e642e246ef87321f2c2b343ad8ab615642c083ad0931132e2658862819b1a1c06686a10921078e03881e2818f0fa41f380c7054e1c6236ac6a50b39040603881008da703940e4821f05211b46027849c8c53111c18343ef8ce223321a9c7990d6d07363c8843507de0732044c089001d04d6267862881c7123431c8135096d01b603680e28097012c287873f0e960d9c074835280cf019c00745258a4a1a4a367c37f08c51b36123889c8a5f13ac1bc84ee853f0a7c29746cb888e1b72360c1a504d91afe29a82990b351ace24588368d0301cc21b83c2816702cc1fe467980e6009a2c5c3d70c95148626386b485630f7400b82b08a0b01c41ec81cc89bb090c16087f510a50a962d981d7054a0eda248c59903ba1672028c44f00a110ee2c6843b109103761ad83c080970a1c2c5858d0e961d7429280dd1216055c025448589fa09f44024453883213ec3ee4347868e0eca008c01102e90fae2bd868086830fac1a08580857f0a1c09342b1872a21a2107c4351045073621a83c2817b1d44289405d8eb6159201cc1cd01d212ac1ac82b1017a009a001c7570c8215c41cd858f0b020ecc0dd80d1069217442de801f0bde18bc33c82bf00060174107849108a618e2001c0030072121215fc64107360ecc1a485710c420afc15b85050922017401c80370c72137429044918c820ecc1a4839f092216ba358c8610c91170e2e186e28d2f11243b88749061112a637184090db1123e07080ff0249114e229848f0a09124613a81ff0a0a124431c410f821e118a1d8c2cd062508360a8816f0315052e33384a9028a052c3ab84830fc2182c0f4820d04fe18e42ea876108390d4e1d884ab02be055c4378353004d198e28686630a9d1a4e0af84a684831ad412086ac872f133c1cb4683815e04b412e467f815e097228ac5150dbd)))) (q (q (q (ReplayFast.packedGroup 6 0x18600b833b07b61b640cb87a50dbe08c416682d706c603fc03080a0814708e4017833b07b61b641cc86890d0e1904313830905ce0c4c15a87af076e10041ae804f04161b6c04d85db024a035c24486330dc100b63f4809f02e21b0c01980a3005a1c02051c09f0fd205c401987e9013e05bc361823f0d5a065c36e8239005a1b8c0518689000e029415086c881471e942b186df055e028a052c6e303da1d5c31080070d9202cc36d85c30742161437783e8813f1b0c3f4823f0d5a065c11c818d013e08dc14b80a5006603cc01682a103da1b8c23886c8814b08e43f486c3047e1ab404f8237002e21ac0c58197005e0e3419d83db01ce07540a980a501e6158a052c6d907321a2434386410c4e0f341738313056a0b3416b87af076e009c1ae804f014a1b6a073c6c3047e1ab411c87e9013e005c017833b07b61b641c6818b028221ac36e86df097e120407987470102206c37186db056a187c35f8312813f063400b818b00f6021c019838d013e178c34880e70dbe03cc3d240e7802e054c04282f70761027e0cb884d074e081a03cc3ff0db500b611f86ad010e065c36e80ed005a1fa411c80f300821b5c04583db0db20e6404f86df09021e9404086890d0e1b6c1fd86a10d92123403c86e0808313143de82f10d0e189c35480410a6614d4083409f810e065c1d58399013e1a9c32387650f32158c36b808b055e091c0b78236813f134436e848d0dc214dc08c8153013e040c40a82d105ae0d4429480eb11e61aec36d409f89a214dc0a981190a32021c1b1811d01fe03ac1ef809f0e4e039c2c840ff859a0184401408b89aa063400b808b0dba03cc0518105032e1b7c3d286870d22189c330820707060e342358033022a021c08680ff0225081e00b84d506420c5c01782e70f820cea045c4d5031a005c10383950a9616ac019837d06f6153441a81cb08f2142429340798a1201e401982a10176022c13583fc875315e42ce434b8ff20e8401f86450ac217941f4432189aa0fd218ac4070db90a8e3d987a4815315dc1f6404380860c8418e80a8848f12f426386b5048e005c0ea82af02de054c0c541d5897a131c35a818d002e0a5c1ee83db00660a8c36480f3071a1b740cb86d9097a0d2c17384af0626167c15a86a70c86075428c831486970d2c34b86db09f222fa18ac4bd05ce12bc189859f056a0b5c35387270c86164420087ae854712f40c6824d05450abe25e83dd032e0f6c36c8231059a0b5c1b18061001d08c636e8119094a03cc37088bf0a320c1c3c386e28147005c0c68231062a05bc157833b014600bc08e82fd07260d8a157c087055d0c5600b818b046e1b340a982af80661ff40424231831a005c086803306760e3418a8231062e0abc0c5815301090e9e1ed86d886bb1b6420186dc81bb0d7406e434b8696183a125c567028a1a1c12586870d420e9c1d485b3088e154c2cc85330b821b22022c7f5008913b628384eb0eea13a408b88a689170db4100848a82c3058440a44df8b2209c430244c18b22099e133819d0fe912ae10085b6892f076414e4035806a16ca246c5a70a25087e3c282db0956087c1e343af8bba186c0ba422587b209141124045808a0eba10ac0450429122e1d28638890f0e54267854c82d3131c0b484890b460dac30e85f3060d11c600386d4882f1d7c10a440b89020dac2a2406d87b601b41dd43e58bee15521e7c0d105010efe24685b686df110c37c887b06dd0ebe1e083c305aa173a1c5c4c50f710dc6240877303b605aa1a0c40b06810d9e16d848686cb1684444433f84720cfc12043418ae2194c34f83408033133c16c83d7072a0d8418c815b00310d861eb84330c950d3634886610d0e1a841b0434b8e92201a117c1a3045d081e08f8087014502a6054820680b3016400140df81be04a2192c3650c75040e28d8102852b1434349419b8cde1b9a006c43d0fea10ac0cd800c8143035c0f5406d802e092403680a0820f17d42f040ff81fe041c0514277802e091c13b8027062a0b2c435816f010a13f213bc2d507160c62082c7df021e118c08280a280c713540314031806200b423141e783ce0c92053c4d3087e1d74053425780e6087638b85908433054446b421583560f0a0f7c43d0a3e0b5410e41e78c6a1c4a0c0c2db030106e6121833e836b090c45141b18da612aa0b0c4d102c10686267862283330f6c1e440f782ba090c07b878e8303146c256414f8f0a079a0a3c0d5083904f635e87ce816702ec016834d04d206a40598294811702ec134834d0662022c0598026826306842c0412d886619e443840cd8b4e15b406640f78a36205a057c15d06ce12b2053c62302b61fd2052c0b503d5017e22486c480b7090c269833e80a701c442d81591129011616583c0807714dc01d85250a1e129406c813d06a20c443fa81f4807702940cc4037838210e2014c19d04d9002601384330ecd001e3ab85730b4600240bb800703a600a2004c7570ae609dc2d185850ed2082426087e9002a00ec02d40078eae15cc13b85a30b0a0dc427980370c2e1da40fe81770052105c0648147081a07bc11f86db025a1ab436c86dd07b2001c00486de80531d5c2d183710ae609dc2c2834b006e06e430b81fd0b7a04c43008639008a0a6c029802900021a0a022c7570ae609dc2c280370c2e06042a3812d07ca) (ReplayFast.packedGroup 6 0x1fa00dc43d005e006c1e1402f805e0f0a006c00b00f60a3400687f5088219ec34386a10d1218841188401074215dc22786bb07ce14a418d872a80f71c84006c00d04621004236800b0ace1a1c35080ad01890036059846d001a0a3c005859109e6089c111814104860f1c15a88b50d7a19ec03d87a90d0e11142bb88c50ce5003600680b3051e164410e83c709e60b2c113814101ae02d40a888b50d7a1ea436f40d7855e211c13e40c581821b72059c00b08da02cc2b386870d42010a059c28f04ae100411887f50882002c33d80ad8d121a1c31086a1074215dc307844f052e01ae28183e88087065c083402f817202cc1e0400d8e1a010c035800d0fea145c146843507c20f142f8873701b2089a006c04300d61fd421f84350a2e00340d580ad005e1504118840100161b74222856705f61a24159862106360e842bb83e6815b221c34e887306661942021c06b086a0a343fa8441035e08c4200800b0a2a15ac34886610d0e189c34786710d12188410488b501ba035c22284690742181c370835301de15ec265834b07ce0fa418e8043018a16f41bc80ac81bb07cc0cd40d78c561ba2035c72100d5030622381068047008c343407b8cca1bf2035c00b051e1b7c36b86e10b1a164424184c909e61594344866709320ad42d5806a80c301c40cc405b86d20a1c29182db03620f1a011c6a1020d006e0a580b88017002c030824102b2008c38b84dc801708e4030824108da056421e80c10036016c011812906ca037414b807b046e07c40b781ab03de008c106832700160b14089803280f7008c03d882d01ae02e40b8810f04f903760cb86df0d9215e425f88b281af065c36f82a30ff1006e21e801b07c2105c06e816f02a2035c0c385491119030618183e1078501860ac843d08da008c11c81e300e20184386831702a20f1c1a882cf010a07ac247809b02fe08dc08483b90182118c04f431782b210f4038819903c605041b3806106ca145428f83c7056a0d4436f88ab01b21b820ccc2d50331056611c83690e1a088c1108073004e0564120430384460f1c16a836885fb03f441742f78aee111c3e942f38316027a0c4c1870312135400d42ef829613ba176c0b705da1a8c13b42ed82a613a209dc13b0066081c04f42e783160bbc16441a1818e1fb40d042c982160ac60c581e5013d07560a5809e83a302dc15741cd831a162a0e5c2f30b5d06a626881f70a9d068613b827c82d71dfc1ca84cf07c904862d085890e79046e12283f281d303a41c4410b837e07540134105839a162207dc4d10fd9031e16984a4800b1c4c31a857509061cd427280050556196c25d84c302d502e604f810b055d02ce423868d017209f2045c3db0ecd020e0d4803104f90186143870c8033006405987790ee9006600c83610a3a0682028c0830065005e2648656800300b43f486c3047e1ab4173823900021b5c26a801705620f741ca831905fa0df417b86950116072c15a873d00a20184063810508661252063c6d909520faa030c3dd002e0c6406380f90db2009c18482d700c1014635682b106ea0df41ca83dd002e135418c844f018e1b6407c8399004e014416b867681f304840ea847a818f0f74082818d0929014635683dd05ce158c34786870ce2189c32d83d10dc201ec29681210d39000601686c3047e1ab411e87e905ce03e416484c50e7a00042bb844f00a2201c37086490c9a083c32086210c3219c436c834501c60c5c20084390f5a0ecc1cf81af018d000601686c3047a08fc3f486ad05ce03e439e82c90b42131423281cd01fe1b6418b864d0f321f1c176844301f6165400081d10642047c23e83830236058c336830286430734019838f08fa048438b858880030ebc3f2863100021d040b584b8862f1cf42d086710cb6208c37040ff87b203fa164c3990db20f6407f873c81f3131423285630d1e1a1c30c86710d42189c16485590ab60dac0ed83af08b203e43fb42c9898a1e643e382ed01f60c5c2ab83af0a6a0b2425c4317896e076c0b580010fc90b9e17382b108e50c4e2bc837285ff1b641cc85b0819b112406641318b4a04c2177c0210cb9002e1f1800a85a30f8c19c40c187c60302162c3e308bd0abe1fe86da84fb0fe436d427791de1b6a05ac0b50db509ae21486da848f10b436d423588621b6a05bc0b70db502ee05d86da846310ac36d420d865a1b6a105c42f0db5081e22e86da83cb116c36d41d5884e1b6a0e6c4250db506fe21186da831b108436d418b866a1b6a0b8c3290db5054e19b86da82970cc436d41258afe07b4408411d8ade052a08ac55704f904362bf81e4820f1fc41a7410587b609da081c5a30cb103fe2d581cc80a30e84028400987ae002207bc4d106c503b61a182c481cf133c07b4063848a018a012c025037d035e121820c81670f6c21b40a589aa0632051c2ff0cd500b60798197005a1b5c26285630d0e189c34786710ec614cc0cb86c3005a1b5c26285630d0e189c350868f0ce208fc17887f70f3215642ad83a503b603e43f240a1899a010204fc3f70db500b63f484d5013e08d401640618bc61b7c34887a4805b00b436187e901e6027c0b7838d047e1ab400b8239005e0cec1ed86d90732065c03086890d0e028c32086270af20c2436482e706260ad43d783b708020d7402786db0136049406b80e105dd)) (q (ReplayFast.packedGroup 6 0x1428c803701e60afc4298401046a082c08d80270482057c2b385eb0d12013c32087ac80a30f9c23382a7063e0c040764005800a00dc07986e10dbe1a2c18340178d4212443138641073218b412f83090c722074389829d040a080c00b87e5054a0c94047846a800b00dc365803701e6002c023844b089a22d436c88bf0dc21b7c29584bf0f4a1d3c344868f0d0e177c33886a1096a23240ec824f053a0014129819103ae18e2023c0370db900e610581d4806f00e4022803708da1d1436f86c90d86000424085430d120e641fd40378a1216ac01b8104808b002c36c403980721d142d58519020a002c36c839b0dc2122423684750d0e1b2436181fd000215a411d84c50d6a1b5c38581f903ee0e5424384390a76164c1bf82330fd500e623688b500161d143f886d90dbe1b0c3648001097e07f409f8568806f11b428485ab0e8a1d2c2c480370fe600e421c40378b56208c01b843a8073072429784ef00720b42021c6f509061bca01ac0bb040e09f2018c4d3093a057409380e509ce1d74057401b87220b5c00d402381fa125a010c3990b3618b424b401b82960d7a00bc62707320ba4426801706f200d200ac29f0065002e0058015041e03ca005c00b002a03cc07f80448017002c00a80f3086a1464090400b802a03cc33a800b002a03cc00086d7014622d438b800b0d861d1436481fd0fe210d400a85a10f3e1c1400d4015801602cc01680210d8600c436481fd002a010c36b82d9014e18140cb82710ace104c01140438166002c36e802d0ace1a1c313862b00621b24059800b0d8600b42b386890ed200540fe802104621464268859104e2084c0a084a68063008428c80310eea1b5a018c0b30042146436e800b005a13143de86870d4200c417b85530c5214a414b86e10f6e130439382db02c100c605980210dba1ef434386a10d1e19c4262851900161b0c016823100a2164445f86e111921c9c42e8685060e196c0ec80fd05b6178417584df03fe12aa017c1451035008600580b3005a00842b38689005e15dc36186df0d9207f41d0817a805f0084182800b016600b42b386890ed2008434386a10462065c361802f0b3a1b7c24085090b2209c43bd86c903fa170418987e30b0e0e940a285b2805f02cc02140218062002c059802d005e0b142b386870d42183c35d86dd00be011c03280210a121644393828b05aa0e4c09480a9078d017e2b386870d421a2402f81dd0c4e15dc1d0880705fa12c446282750915017e24686c6806302cc0178051001600b4018856700be0a5c460406587b6022c1e1872700de087202fc0510462002c02f872705160b5404583c70ea601d4041405f8462087405b826880a308c42848591017a1c9a018c2310016110c13e80b7043a0a2439382d506dd00be0288509005e15dc01880b3001600b436185670d121a1c34887690d42189c33086bb0c1e1b5c36f81dd0b2e1b74202805f0496084c10b827101a2164420087f506aa0d340d785b880bf157c3cc4051806202cc005802f005a02e2017c02f046200c4059800b104614242c880ad05221fac0e081c900b60f1c1e083e1012e0264391853d031e23b2017c0b3006208c401783e1001600b42b386870d4201441e385f1013e110c0834051801602cc0168231005e0ef40378717020e08c402f82df03fa137a023c2310fea0a24059800b005a172c307829704cd00c601882310fea0a2420080b3001600b42e5860f052e15dc35d85970ace1a2431083a100d500c6059800b006214242c88727051602f4162802d0ace1a1c35080bd0c1e1aec14b85290f6e02fc02383c3078e0f842f8835709e2068c13182f903d60e0402840478f6e019402340bf865e13a2023c3e101be1d4c42280470782044c2f8835709e2068c17c88ce817b052c157809585da02ec44340318166002c01685670d0e1a84018860f0d76165c05f4031801602cc0168567017a1c5c10e8727012a0f1c15a85f101ae032c1ab809f04c2098c05d827700621b3c06d88b1028219ac45a868f0ce21a2433388d281b706f426b8550812b02cc00580950be2027c22180bf805a0c3c2b3409581b600b42b3868f0ce21a1c1e08095013202fc14b823702ca0374335865481bb0b944578597014620f206dc3e10ea6035c1e040bd816e035c1e383c100de0f82059c0ff008a02cc28c86748173159c34386a1089e041a022c5ab086a0f5c02240b38016000405982b50ace1a24333820f0dae1b7c37084c908c213cc33a40b3886a0f1c21a82ad0fce19d2056c0e501b60f1c2f882ae8153164414587270ea60ef4023829f0c7e0cac01980a18542044a02dc5f109dd01161ca812308fe0384156402187861d4c01080e5051201d4022402182fa1b0401080448037039406d80d7078d003613e80d7113d002e1b2800d06d210f400d8061011a016c143800b0dbe1b2436b84c90ad61a1c35080a90dba065c05040a98a0a006e0068369087a016c143800b08da006c36f86ad0dba1b242bc81970ace21e414d829907421a2434383790b8a188431387130c4a181c03e807f05520aac2ed82550151006e236800d06d2006c16a843d050e002c1e380b902961b8403dc6dd017a159a00dc46d001a0da421e828700160f8420b812b0036159c34386a10c4e1b5c35686dd0d9215e40cb860f05320e8430385c505d2) (ReplayFast.packedGroup 6 0x1d0c072805d0d1e1a1c13d86710d42030c1394021898a171c419400d8d8601a4126800d003e011c01b86d90dc20e640818567091214ac05486890d1e1a1c05987570ce21a8431381ff0402030424280210ba2072c25d40958d1e1a1c33886a100f71b5c03d86e0808f005c0038069003e003401b82e700961b6404c85670d121a3c3438671012a021c35a84c70dae1ab4178839901b60364023409585ce012c268809481330b9c36c804b099e159c04ac095010f0a7c0198207023e021c05040958d12190435684110c1901ee26280238912037c011400d803e005c003801900d2159c347867101ee003404a80bb07160262006c0f70032007c0068567049a01ec03fc4c7098a1ada03dc6870d421a3c338816d01da1b82006c18d003e159c34386a101ee00343bc80b700fe09f2006c4d1031a00d40d080fb018e110c0f28277014600cc0068529035101a600f85670d8601ec01b40178dba005c07986d9006e03342b3401781e601a430180070d92159c34386dd0d4203cc022809701e6005a03fc4430615005e27685290a72028c04f8443088e0a5c00b802f0096107a034c0fd01e6159c34380070d42025c079804509a2141c08c84a700fe1fb406382db02b6221c0138069001d03f607985670d0e1a8400384d105b20464022c0450dc1008e30e830700461a1207bc18d002b00d402582b1002903a622a83a8806300c4074402180620082078c03105fd03be01888b281db00c40b440eb806204f2073c03106f1039601887ce81c700c409840e18062070a06fc03106d50016002887481bb00c40b940db80621bda06cc03101c50176018805c81a3001425440cb8062071a062c00508dd030601881d2817f00140cf40bb800a23e205cc031032502d6002833c816700c426d40af8062115a056c0310d3502a601882f4814f00c431c40a38062166204fc0310b3502660028706812f00142d64095800a1bb2047c03104b5022e018825c809f0014149403b80621382003c0070dbd004e0c6809e800f001c01d86c3000a1c043718031097e159434386a10d1e19c4240836b0d22198434487570cce0eac04481e1009e01ac0788013089a11ac02a879c809f12fc2b286890eae049436e402f84d6142c05e4013890212fc009804f0abe00ba028c18b00f1004e01885650d1207843ab82c70025001e002803700761cf401884bf0aca1a1c350868908ca0eac028818d0d86001c08e86c90dc200d4025827d088607942ce822f0065014601884bf0aca1a1c350868f0ce212041b586890c4e01443614089806214042c181b70935020e01884bf0e861a1c350868f0ce21a242d1808104f6128a040c0310eae168c15c84bf09020dac0f085451052086a00fc0050e79004e2408013003e013a028c03109020e8431c820100a100b6016860e80ff153408b84e880f71a2400386c880eb13ac331854f03be07ea037c0d5093607a40db841c801700c41cd800a80d700c4205406588320dda02fc0310a6a0b72009c031097e168c2b1868f0ce21a1c350857d06d61a243ab82c70c320bc402783a3074a1dcc2af80550a8a17740ba8167005e173411f801280ab00c422c82e3116500ee01d86d880a300c413a857d0b461d5c16381e1000e188422787090c1e17442a2874d0b5e0aac1ea401f87460e9400f402f806209fc02e80d30455007e00f85d10c5e16bc161802e809f00c425f85a30ac61a3c33886870d4215f41b586890eae0b1c31387690b6209d4316820106da15141e883710fca052411e8054809702dc4098094808f00c42b186890c820e6415e86870c4e0274178868f0ce21da43ab8387047e099403e82b70b5e01fc2e8811503b500ee36f86c3000200dc25f80310b461d0c3448089090200c42b186890eae0b1c3338387035a174441f85b104021054108881a8073158c0018688806f00143714031800a07b2016c1010539005e179827d017600ca005c6b3077e18e2002c005001600dc0798017007200b42b384d90dba1b641ae80308073005c002850909b200dc079800b0db21b741ae80310ac6159c25e80810dbe00ec252833f10a60d6408d4031888e0e6c2bb86890d0e1a441a686410c421a84330803107660f9c2488143054e079a00bc005006e03cc0058017009e011c01c8603009500e6027850909a21fb40758537094a04d406c815b059a03dc0c58235016a164401c8451001e118a025c005009e1b22023c509009600ec267867d02960c440fa8531008d005e36f8005009e1b2401b86dd01e6002c3d286870d4212043478671097e15e41b586910cc21a2436c8051032e005a028c03701e6001402786c9097e15e40cb88b2809f142404a804f041602f2027c29f0e4e09a413682a1033a00cc013818b046a074201cc03904fa011e11a80268063103c1a34005809e00c4002803701e6002c36c839b008e111c20180510ac6159c01686e101821a9c3eb84c70c860ed436886b480a31a1c35080c4809f00c40028493006e03cc02780470dc2100c223839b0aee18a435386a50d56190c3b286210cc20ecc0288562809f00c42bb8005006e03cc00586f1088e12843ec8599098e131435386b90dca1d94073802d0acd00c6370803701e600c4016807a808b144c36e4031800a011401b80f3009e065c08383990f4e1a9c36b8765006214842b1404f808a))) (q (q (ReplayFast.packedGroup 6 0x1af406e40498006007c35e8001048a001401285630d12199c3ab8043803a0444026883b115900c606686dc804b000403883db07760f14123826b0596009c487815504ee0092001c037000600c400f86770002014c0234003800619ac00180310086007c023c08d0041010e0008249073a09c4335831501b9000e000803100da007c04686d90072000c32486a500921aea018c031006d00f6379804300dd00d600081cf0096042c15780350296053a018c001000a00c4029846502ee007c031866b008e02640c180070ac61a243ab811101aa1a3c3388667116a233401e80650f5202243cd83ad029a1bac09785c8808f00040e7804b0592021a019c001009600ca018c0010062092400f8005008e19ac02780010ac61a243ab8111115a069c062404f8cd60076002804b053e00740154047800201c438682190f0a00bc13583c701ae0b3c13b4033834a1b043c2850b05dd00c6000806d09aa0294018804f012e007c01980470221013e25f88ac808f007c34c80458d420112019c0050096011c1348297054200cc443838d0316153403c82af09e6110c37f404780020014138878507260014025850b029602f42a68079080214a4221826e8063007c2b186870d420074022802b800a012c1348297054203bc019844300a1007600085630d121d5c00282710f0a0374086850b080202f200dc6410eae0282009c5630eb211da005c001000e20e43d440078ac61d644024005803e002c00280130482006c01b85210016158c34386a1015e189c34786710c321a2430b87570c82090400e808d08ca1b2436c86b50186001c01c839901c200ac2eb87130c26180401886d705e2027415e81750fca03d42da8179040a09e425b88050272022a018c001099e0e541ee8135001e17dc0838027088603e200ec6bd0ac61a2434386a1015e1d5c32086c90dbe1b6415c80c3000e078407085b880370004038870d03c6072444a4013806e007c00582390026015400582390ac61a2434786870ce21a8400886410eae1b2436f86d90572001c070806a802700040da8677000200140da801f0026158c344868f0d0e1d5c33886a10d92020436f40138002002c11c81b500a6063400486d70002158c34386a10d1e19c430c868908ca002c11c86c90dbe1ab40618007034e02bc178816302ea1b842948091030a004a004c00100a60f5c10a868102de054400481f90311001601b8047012e007c00285210016090400d808d0ac61a2434387570d42038c05a84f30a5214ac370802109d213ac03a814b03160e5c453401b8d7a158c36e80cd0db10016000800b048208e4038870d03c60724002804f07e2027c01887a1003a006c04d4047808e00da02ac0110ced012625f84af09c5011e00081b5013d00fe2d185630d0e189c01c88330dc900f631e806e807700042198061004d00c6000807107b613da010c0390db1006e1e382d3010900464518000801b0224140400b806e0034010800b0022000436486e101a2011c263807d0d6900460008021036a002c006801f0dc21ad429584c705ee004400c86dc80170004006801f0042124c26c85e700361b2436c86b501a20e6c263805d01ca1d0c13c827b0d121a1c3b286fb0d420d040a18055018602ac128800b0bc1006e01085070eea004600b800d8022131436b8011098e12f4041803100421ad4000800f02ba018c093849d017e12b41388049001a100406b40118002020c018801f00421d0c344868f0d0e19043ab86170c321a84313801b0bce003c008808d0d92030c36b86d9015e001c178809d068a03843f2802b0bba174401f803d0c2609e4078808b027202b200dc7430d0e1a8434786710d12177c3ab86410062007c3708107015e14ac24486850c3a116436c819503b216fc22980e10c6e09cc191803a801f00041ca84cf0a0e006c08c829502d6129c166802702ae019c164800f006602c402c4083812e00c400f80210002159c34486870eae1a8407180b509e614a429586e10bce13ac2748075114e133c08b407d84b20032018c001006206341868021039a06d400f807f0023159c34386a10d1e186423286c901861ad435686d7015e001c17880108063008404b801f0ace1a1c35080b50a5214ac27686e08043008401b4013800206340098153029604b4438850d109e06aa010c6df003e120425f87430d121a3c34386670eae19c4350808900421b24003806b05c21b62010c001003e12fc3a186870d421204347867101be15f434486670eae022434885f903c2185c3648083004200c427a80070e2601ac308827b00ba100406980c9019e1b7418686ad012601f4047855f079602e404581330ee5023e31386170902029c073813706da023c25985970799028604c858f079e1572018c4bf0aca1a2433384810eae022434380e5100a21f413d8147057617441d68030813f03cc36f86c90dba12fc2d486890d1e1a1c3ab86710d420ae401040998412000204ac1bf0a22052c173813a803706fc288801a80ab0a6c0744035806a0ac4019400788b20a6c1d440018002001a020c05500810206040827b081a11da02cc507110e1542010c7570cbe1334035400d8b461e5423b4007801a001c00bc0210dad001e0068017000e1b0c00f803700320162034c6ad0dae1ad404a87b080b3159c34486d90c8201642ae40478b46) (ReplayFast.packedGroup 5 0x934204839b0b1e00e4072838500ae0d2401f4007800e00da004c0210056012c0148020800f002c00f80090006090436f85690d12199c3ab88b503060024002824d01d6001c04481e901aa0122005c00d0026168c0018005049a158c005868f0d0e1abc379863d0ce21a8431382290059004e002804b00260054085802b0051004e006801f003900360028009003e0144017804b007a09b413481c5045a00ca004c013003e002400686d88027004c00f80508027002400f8005006a0072006c8b5030600141268563000e1a2433387570bbe044420d84190019002e2b186890eae102400587dc801b012404481b30e062314065400b87361024002824d0ac6004c3e6868903760d2400d4009804e22d400f8047000a003402180530012158c00583ef0d1d014e45a856300161a1c38186a1115e0c1a013c01f00a2009a023c01f008e01462b1868f0d0e19c4350862700a10026219800880a3000c002824d0d5a1b7c0a1802d80be00b2023c183004f00140018035008e00bc025803d004e09a401d824700ed00063bf8000809f179c000404d83720002024c0990501011e0e7800080870b040004041921e000201fc09910fd00f63c28000807701cc000403384420002015c283000100960ae8000801b090c0004003806e0034001802500fe0004019802b001a000c0468225007d00ce015800d00060004002808d0236146c01f870d04e2087c20080dc80570034001802b0002007c2b186870d421a3c338800502360254002824d00f500ae006801f011a065c02086d6804b000412480108043042c00a400d8006001400081350235000e01b800d0042000c012801f00561454023402b80021454002807107b2078c38681c5039209c43c28433079217c41ad84ef00990096001800d0a2a008400f80250ac61a243ab866708ca00140158401002a060c40280d5007a106436f8099000a093424f81b7050100ae2b186890eae00ac00240258a2a00ca006c00d0042000c00f8005009e00040f1870d03920a1401d400d800a00940108003003e1af42b186890eae0014006802b80260444138804b053e00aa006c6bd0ac61a243338465000a100400a8183000e035401e84190dbe026435e8183000e22d42b186890cce1d5c002824d00190086001801f011a012428a80430042000c024800100e2145400f81e30e1a071413880dd000e1004279818300b60f1a021c0010006012428a8051003e158c34486670eae091402140518006012428a801f006700040388005048a1c343278271006601360c180068093000c00f8049009a013e04686bd0041013600080050e1a09c43c280610802)) (q (ReplayFast.packedGroup 2 0x19c401186e0800300042b28687000e0024005800f0061000636c8005000e000400680150032004a00ac565008a1a1a009c003000a09340344001804a134400081810ef200ec020400d8db2001c28385650d0e1dd4004c007009e000c00286b50d5a1b5c00b82f10012065c1e9400b8aca1a243ab8641000a) (ReplayFast.packedGroup 1 0x214840018001097a0132001c677000300dc00f8001000e08e40018011048100060008565000a093434386a10d1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434324 : (runProg 6 (evenMask 217) (s2434324,get4 s2434324 0) p2434324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h44 h58 h59 h91 h96 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u60 := (R (R (R Z4099 u32 32) u96 96) u124 124)
  have u63 := (R (R (R Z4101 u32 32) u96 96) u127 127)
  have good : Claims4 f s2434324 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1226 57),Z2329,Z3446⟩,⟨(R (R Z495 u3 3) u27 27),(R Z1502 u32 32),(R u57 (R u51 Z2490 51) 57),Z3835⟩,⟨(R u71 Z717 71),Z1811,Z2771,Z4145⟩,⟨Z981,Z2005,(R Z3179 u58 58),Z981⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1317 u89 89) u122 122),Z2356,Z3591⟩,⟨Z577,(R u91 Z1572 91),Z2583,Z3880⟩,⟨Z778,Z1869,(R u120 Z2794 120),Z778⟩,⟨Z1043,(R u57 (R u43 Z2076 43) 57),Z3264,Z1043⟩⟩,⟨⟨(R u1 Z383 1),(R u60 Z1395 60),Z2381,Z3708⟩,⟨(R Z630 u69 69),Z1710,(R u51 Z2650 51),Z4049⟩,⟨Z845,(R u6 Z1915 6),(R u120 Z2892 120),Z845⟩,⟨(R u70 Z1091 70),(R (R Z2164 u105 105) u122 122),Z3331,(R u70 Z1091 70)⟩⟩,⟨⟨Z448,Z1457,(R (R Z2431 u107 107) u127 127),Z3762⟩,⟨(R u70 Z673 70),(R Z1743 u66 66),Z2721,(R (R Z4097 u32 32) u96 96)⟩,⟨(R Z892 u66 66),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z892 u66 66)⟩,⟨(R u71 Z1142 71),(R (R Z2274 u107 107) u124 124),Z3385,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1269,Z2335,Z3491⟩,⟨(R u91 Z512 91),Z1516,(R u57 (R u51 Z2499 51) 57),Z3859⟩,⟨(R u71 Z726 71),(R Z1825 u44 44),(R u120 Z2781 120),(R u71 Z726 71)⟩,⟨Z999,(R (R Z2035 u8 8) u56 56),(R (R Z3205 u122 122) u125 125),Z999⟩⟩,⟨⟨(R u7 Z295 7),(R Z1321 u122 122),Z2360,Z3613⟩,⟨Z590,(R u1 Z1650 1),(R (R Z2591 u113 113) u122 122),Z3884⟩,⟨(R (R Z791 u72 72) u96 96),Z1880,Z2806,(R (R Z791 u72 72) u96 96)⟩,⟨(R Z1053 u69 69),(R u57 Z2083 57),(R u60 Z3276 60),(R Z1053 u69 69)⟩⟩,⟨⟨(R u65 Z399 65),Z1415,(R u63 (R u43 Z2388 43) 63),Z3718⟩,⟨(R u6 Z642 6),Z1720,(R u60 Z2661 60),(R (R Z4077 u32 32) u96 96)⟩,⟨Z860,(R u6 Z1924 6),(R u120 Z2903 120),Z860⟩,⟨(R u70 Z1100 70),(R Z2169 u122 122),Z3339,(R u70 Z1100 70)⟩⟩,⟨⟨Z454,(R (R Z1477 u89 89) u125 125),(R Z2458 u44 44),Z3778⟩,⟨(R u70 Z679 70),(R u43 Z1748 43),(R (R Z2747 u113 113) u125 125),Z4106⟩,⟨(R u51 Z905 51),(R u7 Z1974 7),(R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60),(R u51 Z905 51)⟩,⟨(R u71 Z1152 71),Z2299,Z3412,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨Z161,Z1277,Z2341,Z3519⟩,⟨Z535,(R Z1528 u96 96),(R u57 Z2506 57),Z3863⟩,⟨(R u71 Z732 71),Z1841,Z2785,(R u71 Z732 71)⟩,⟨Z1022,Z2048,(R (R Z3209 u122 122) u125 125),Z1022⟩⟩,⟨⟨(R u71 Z313 71),(R u91 Z1365 91),Z2365,Z3652⟩,⟨Z607,(R u65 Z1673 65),(R u51 Z2606 51),Z4027⟩,⟨(R u1 Z802 1),Z1886,(R u63 Z2821 63),(R u1 Z802 1)⟩,⟨(R u6 Z1063 6),Z2126,Z3318,(R u6 Z1063 6)⟩⟩,⟨⟨Z425,Z1434,(R u43 Z2395 43),Z3735⟩,⟨(R u6 Z650 6),Z1725,(R u120 Z2686 120),Z4083⟩,⟨Z873,(R u70 Z1938 70),(R u120 Z2908 120),Z873⟩,⟨Z1110,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3372,Z1110⟩⟩,⟨⟨Z463,Z1481,Z2464,Z3789⟩,⟨(R u7 Z694 7),(R u51 (R u43 Z1754 43) 51),(R (R Z2752 u113 113) u125 125),Z4115⟩,⟨(R u91 Z929 91),(R u71 Z1991 71),(R u57 Z3111 57),(R u91 Z929 91)⟩,⟨Z1158,Z2306,Z3422,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1294 u58 58),Z2346,Z3564⟩,⟨Z569,(R u63 Z1549 63),(R Z2562 u58 58),Z3873⟩,⟨(R (R Z760 u8 8) u32 32),Z1851,(R u120 Z2790 120),(R (R Z760 u8 8) u32 32)⟩,⟨Z1035,(R u57 (R u43 Z2067 43) 57),(R u63 (R Z3232 u59 59) 63),Z1035⟩⟩,⟨⟨(R u1 Z376 1),Z1375,Z2369,Z3675⟩,⟨Z619,Z1698,(R (R u51 Z2619 51) u59 59),Z4037⟩,⟨(R u1 Z811 1),(R Z1900 u69 69),(R u120 Z2836 120),(R u1 Z811 1)⟩,⟨(R u6 Z1076 6),(R (R Z2143 u44 44) u58 58),Z3322,(R u6 Z1076 6)⟩⟩,⟨⟨Z437,Z1451,(R u63 (R u43 Z2401 43) 63),Z3746⟩,⟨(R u70 Z664 70),Z1733,Z2700,(R (R Z4091 u32 32) u96 96)⟩,⟨Z882,(R u70 Z1949 70),(R u57 Z2924 57),Z882⟩,⟨(R u7 Z1127 7),Z2262,Z3378,(R u7 Z1127 7)⟩⟩,⟨⟨(R Z472 u66 66),Z1490,Z2482,Z3817⟩,⟨(R u7 Z703 7),(R (R (R Z1796 u67 67) u107 107) u115 115),Z2760,Z4132⟩,⟨Z959,(R u71 Z2000 71),(R u63 (R u57 Z3118 57) 63),Z959⟩,⟨(R u120 Z1202 120),(R (R Z2325 u105 105) u125 125),Z3437,(R u120 Z1202 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1234 57),Z2330,Z3469⟩,⟨Z501,Z1512,(R u57 Z2493 57),Z3840⟩,⟨(R u71 Z720 71),(R Z1820 u44 44),(R Z2775 u56 56),Z4148⟩,⟨Z984,Z2011,(R Z3180 u58 58),Z984⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1318 u89 89) u122 122),Z2357,Z3593⟩,⟨Z578,(R (R Z1584 u96 96) u127 127),Z2586,Z3881⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1874 u5 5),Z2796,(R (R Z786 u72 72) u96 96)⟩,⟨Z1045,(R u57 (R u43 Z2078 43) 57),(R u63 (R u60 Z3265 60) 63),Z1045⟩⟩,⟨⟨(R u1 Z385 1),(R u91 Z1403 91),Z2382,Z3710⟩,⟨(R Z631 u69 69),(R Z1715 u2 2),(R u51 Z2651 51),(R (R Z4050 u32 32) u96 96)⟩,⟨Z847,(R u6 Z1918 6),(R u120 Z2896 120),Z847⟩,⟨(R u70 Z1093 70),(R (R Z2166 u105 105) u122 122),Z3333,(R u70 Z1093 70)⟩⟩,⟨⟨Z450,Z1462,(R (R Z2433 u107 107) u127 127),Z3763⟩,⟨(R u70 Z674 70),(R Z1744 u66 66),Z2722,(R (R Z4100 u32 32) u96 96)⟩,⟨(R Z894 u66 66),(R u7 Z1965 7),(R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60),(R Z894 u66 66)⟩,⟨(R u71 Z1144 71),Z2276,Z3386,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1272,Z2337,Z3501⟩,⟨(R (R Z522 u67 67) u107 107),Z1517,(R u57 (R u51 Z2502 51) 57),Z3860⟩,⟨(R u71 Z727 71),Z1828,(R u120 Z2782 120),(R u71 Z727 71)⟩,⟨Z1001,Z2038,(R (R Z3206 u122 122) u125 125),Z1001⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u91 Z1354 91),Z2361,Z3632⟩,⟨Z599,(R u1 Z1653 1),(R (R Z2592 u113 113) u122 122),Z3885⟩,⟨Z792,Z1881,(R u63 (R u51 Z2817 51) 63),Z792⟩,⟨(R Z1055 u69 69),Z2117,(R u120 Z3304 120),(R Z1055 u69 69)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1427 u96 96) u124 124),(R u63 Z2390 63),Z3719⟩,⟨(R u6 Z644 6),Z1721,(R u60 Z2662 60),Z4078⟩,⟨Z863,(R u6 Z1925 6),(R u120 Z2904 120),Z863⟩,⟨(R u70 Z1102 70),(R u43 Z2185 43),Z3341,(R u70 Z1102 70)⟩⟩,⟨⟨Z457,(R Z1478 u125 125),(R Z2460 u44 44),Z3780⟩,⟨Z682,(R u51 Z1749 51),(R (R Z2748 u113 113) u125 125),Z4108⟩,⟨(R (R Z919 u3 3) u27 27),(R u7 Z1976 7),(R u60 (R (R Z3078 u44 44) u58 58) 60),(R (R Z919 u3 3) u27 27)⟩,⟨(R u71 Z1153 71),Z2301,Z3413,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1291 u58 58),Z2342,Z3524⟩,⟨(R Z550 u44 44),(R Z1531 u96 96),Z2541,Z3864⟩,⟨Z735,Z1848,Z2786,Z735⟩,⟨(R Z1027 u5 5),(R u120 Z2049 120),(R Z3210 u122 122),(R Z1027 u5 5)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u123 (R u91 Z1366 91) 123),Z2366,Z3656⟩,⟨Z610,(R (R Z1687 u105 105) u113 113),(R (R u51 Z2615 51) u59 59),Z4034⟩,⟨(R u1 Z804 1),Z1890,(R u63 (R u51 Z2823 51) 63),(R u1 Z804 1)⟩,⟨(R u6 Z1065 6),(R (R Z2138 u44 44) u58 58),Z3319,(R u6 Z1065 6)⟩⟩,⟨⟨Z431,Z1439,(R u63 Z2396 63),Z3737⟩,⟨(R u6 Z651 6),Z1727,Z2689,Z4085⟩,⟨Z875,(R u70 Z1940 70),(R u120 Z2909 120),Z875⟩,⟨(R u7 Z1120 7),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3373,(R u7 Z1120 7)⟩⟩,⟨⟨Z466,Z1486,Z2466,Z3803⟩,⟨(R u7 Z695 7),(R u51 (R u43 Z1760 43) 51),Z2753,Z4116⟩,⟨(R u91 Z935 91),(R u71 Z1993 71),(R u57 Z3112 57),(R u91 Z935 91)⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),Z2311,Z3424,(R (R (R Z1187 u8 8) u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1295 u58 58),Z2348,Z3566⟩,⟨Z574,(R u63 Z1550 63),(R Z2563 u58 58),Z3874⟩,⟨(R (R Z763 u8 8) u32 32),Z1852,(R u120 Z2791 120),(R (R Z763 u8 8) u32 32)⟩,⟨Z1037,(R u57 Z2070 57),(R u63 (R Z3233 u59 59) 63),Z1037⟩⟩,⟨⟨(R u1 Z377 1),Z1389,Z2371,Z3689⟩,⟨Z622,Z1701,(R (R u51 Z2620 51) u59 59),Z4039⟩,⟨(R u65 Z821 65),(R Z1901 u69 69),(R (R Z2858 u115 115) u127 127),(R u65 Z821 65)⟩,⟨(R u6 Z1077 6),Z2154,Z3323,(R u6 Z1077 6)⟩⟩,⟨⟨Z440,Z1452,Z2410,Z3749⟩,⟨(R u70 Z667 70),Z1736,Z2701,(R (R Z4093 u32 32) u96 96)⟩,⟨Z884,(R u70 Z1950 70),(R u57 Z2926 57),Z884⟩,⟨(R u7 Z1129 7),Z2264,Z3380,(R u7 Z1129 7)⟩⟩,⟨⟨Z474,Z1491,Z2483,Z3823⟩,⟨(R u7 Z704 7),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2761,Z4138⟩,⟨Z972,(R u71 Z2002 71),(R u57 Z3122 57),Z972⟩,⟨(R (R Z1210 u72 72) u96 96),(R Z2326 u125 125),Z3441,(R (R Z1210 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z1235 57),Z2331,Z3470⟩,⟨(R u91 Z503 91),Z1513,(R u57 Z2496 57),Z3854⟩,⟨(R u71 Z721 71),(R Z1823 u44 44),(R Z2776 u56 56),Z4151⟩,⟨Z995,Z2022,(R Z3181 u58 58),Z995⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1319 u89 89) u122 122),Z2358,Z3602⟩,⟨Z579,(R u1 Z1644 1),(R (R Z2588 u113 113) u122 122),Z3882⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1875 u5 5),Z2797,(R (R Z789 u72 72) u96 96)⟩,⟨Z1048,(R u57 (R u43 Z2080 43) 57),(R u63 Z3267 63),Z1048⟩⟩,⟨⟨(R u1 Z386 1),(R u91 Z1404 91),(R u43 Z2383 43),Z3713⟩,⟨(R u6 Z635 6),(R Z1716 u2 2),(R u60 (R u51 Z2655 51) 60),Z4055⟩,⟨Z854,(R u6 Z1920 6),(R u120 Z2900 120),Z854⟩,⟨(R u70 Z1095 70),(R (R Z2167 u105 105) u122 122),Z3335,(R u70 Z1095 70)⟩⟩,⟨⟨Z451,Z1468,Z2435,Z3775⟩,⟨(R u70 Z676 70),(R Z1745 u66 66),Z2726,Z4102⟩,⟨Z898,(R u7 Z1967 7),(R u60 (R (R Z3074 u58 58) u59 59) 60),Z898⟩,⟨(R u71 Z1146 71),Z2283,Z3388,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1274,Z2339,Z3512⟩,⟨Z527,Z1525,(R u57 (R u51 Z2503 51) 57),Z3861⟩,⟨(R u71 Z729 71),Z1837,(R u120 Z2783 120),(R u71 Z729 71)⟩,⟨Z1002,(R u120 Z2043 120),(R (R Z3207 u122 122) u125 125),Z1002⟩⟩,⟨⟨(R u71 Z311 71),(R u123 (R u91 Z1355 91) 123),Z2362,Z3633⟩,⟨(R Z601 u5 5),(R u1 Z1656 1),(R Z2593 u122 122),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u1 Z798 1),Z1883,(R u51 Z2819 51),(R u1 Z798 1)⟩,⟨(R Z1056 u69 69),Z2122,(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z1056 u69 69)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1428,(R u63 Z2392 63),Z3721⟩,⟨(R u6 Z647 6),Z1722,(R u60 Z2667 60),Z4079⟩,⟨(R Z866 u2 2),Z1926,(R u120 Z2906 120),(R Z866 u2 2)⟩,⟨(R u70 Z1103 70),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3351,(R u70 Z1103 70)⟩⟩,⟨⟨Z459,(R (R Z1479 u89 89) u125 125),(R Z2461 u44 44),Z3784⟩,⟨Z686,(R u43 Z1751 43),(R Z2750 u125 125),Z4111⟩,⟨Z925,(R u7 Z1977 7),(R u63 (R u57 Z3106 57) 63),Z925⟩,⟨(R u71 Z1155 71),Z2302,Z3415,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z1292 u58 58),Z2343,Z3545⟩,⟨Z557,(R Z1533 u96 96),Z2547,Z3866⟩,⟨Z739,Z1849,Z2787,Z739⟩,⟨Z1032,(R u120 Z2054 120),(R u63 Z3219 63),Z1032⟩⟩,⟨⟨(R u1 Z370 1),(R u123 (R u91 Z1368 91) 123),Z2367,Z3663⟩,⟨Z613,Z1693,(R (R u51 Z2616 51) u59 59),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u1 Z806 1),Z1892,(R u63 (R u51 Z2824 51) 63),(R u1 Z806 1)⟩,⟨(R u6 Z1067 6),(R (R Z2140 u44 44) u58 58),Z3320,(R u6 Z1067 6)⟩⟩,⟨⟨Z433,Z1440,(R u63 Z2398 63),Z3739⟩,⟨(R u6 Z653 6),Z1730,(R u120 Z2692 120),Z4088⟩,⟨Z876,(R u70 Z1941 70),(R u120 Z2911 120),Z876⟩,⟨(R u7 Z1124 7),(R (R u43 Z2196 43) u59 59),Z3375,(R u7 Z1124 7)⟩⟩,⟨⟨(R Z468 u66 66),Z1487,Z2467,Z3813⟩,⟨(R u7 Z697 7),(R u51 (R u43 Z1763 43) 51),Z2758,Z4118⟩,⟨(R (R Z947 u67 67) u115 115),(R u71 Z1997 71),(R u63 (R u57 Z3116 57) 63),(R (R Z947 u67 67) u115 115)⟩,⟨(R u120 Z1193 120),Z2317,Z3425,(R u120 Z1193 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1307,Z2351,Z3569⟩,⟨Z575,(R (R Z1555 u27 27) u32 32),(R Z2565 u58 58),Z3875⟩,⟨Z766,Z1860,(R u120 Z2792 120),Z766⟩,⟨Z1039,(R u57 Z2072 57),(R u63 (R Z3234 u59 59) 63),Z1039⟩⟩,⟨⟨(R u1 Z379 1),(R u60 Z1390 60),Z2372,Z3690⟩,⟨Z625,Z1704,Z2647,Z4041⟩,⟨(R u65 Z824 65),Z1905,(R u120 Z2890 120),(R u65 Z824 65)⟩,⟨(R u70 Z1086 70),Z2158,Z3325,(R u70 Z1086 70)⟩⟩,⟨⟨(R Z442 u2 2),Z1453,Z2412,Z3756⟩,⟨(R u70 Z668 70),(R Z1741 u66 66),Z2706,(R (R Z4094 u32 32) u96 96)⟩,⟨Z886,(R u70 Z1951 70),(R u57 Z2927 57),Z886⟩,⟨(R u7 Z1130 7),Z2267,Z3382,(R u7 Z1130 7)⟩⟩,⟨⟨(R u43 Z478 43),Z1499,Z2485,Z3830⟩,⟨(R u7 Z706 7),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2762,Z4140⟩,⟨Z973,(R u71 Z2003 71),(R u57 Z3123 57),Z973⟩,⟨(R u57 Z1223 57),(R (R Z2327 u105 105) u125 125),Z3443,(R u57 Z1223 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1237 u27 27),Z2332,Z3472⟩,⟨(R u91 Z506 91),Z1514,(R u57 Z2497 57),Z3858⟩,⟨(R u71 Z723 71),(R Z1824 u44 44),(R u120 Z2780 120),Z4160⟩,⟨Z998,(R (R Z2034 u8 8) u56 56),Z3199,Z998⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1320 u89 89) u122 122),Z2359,Z3610⟩,⟨Z580,(R u1 Z1647 1),(R (R Z2589 u113 113) u122 122),Z3883⟩,⟨(R (R Z790 u72 72) u96 96),Z1879,Z2804,(R (R Z790 u72 72) u96 96)⟩,⟨(R Z1051 u69 69),(R u57 Z2081 57),(R u63 (R u60 Z3270 60) 63),(R Z1051 u69 69)⟩⟩,⟨⟨(R u65 Z396 65),(R u91 Z1409 91),(R u63 Z2385 63),Z3716⟩,⟨(R u6 Z638 6),(R Z1717 u2 2),(R u60 (R u51 Z2656 51) 60),Z4058⟩,⟨Z856,(R u6 Z1923 6),(R u120 Z2902 120),Z856⟩,⟨(R u70 Z1097 70),(R (R Z2168 u105 105) u122 122),Z3337,(R u70 Z1097 70)⟩⟩,⟨⟨Z453,(R (R Z1476 u89 89) u125 125),(R Z2456 u44 44),Z3776⟩,⟨(R u70 Z677 70),Z1746,Z2742,Z4105⟩,⟨(R u51 Z902 51),(R u7 Z1968 7),(R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60),(R u51 Z902 51)⟩,⟨(R u71 Z1150 71),Z2297,Z3390,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1275,Z2340,Z3517⟩,⟨Z528,Z1526,(R u57 Z2505 57),Z3862⟩,⟨(R u71 Z730 71),Z1839,Z2784,(R u71 Z730 71)⟩,⟨Z1003,(R u120 Z2045 120),(R Z3208 u125 125),Z1003⟩⟩,⟨⟨(R u71 Z312 71),(R u123 (R u91 Z1357 91) 123),Z2363,Z3641⟩,⟨(R Z602 u5 5),(R u65 Z1670 65),(R u51 Z2600 51),Z4021⟩,⟨(R u1 Z800 1),Z1884,(R u63 Z2820 63),(R u1 Z800 1)⟩,⟨Z1057,Z2124,Z3317,Z1057⟩⟩,⟨⟨Z421,Z1431,(R u63 (R u43 Z2394 43) 63),Z3722⟩,⟨(R u6 Z648 6),Z1724,(R u120 Z2685 120),Z4082⟩,⟨(R Z868 u2 2),(R u70 Z1935 70),(R u120 Z2907 120),(R Z868 u2 2)⟩,⟨Z1105,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3353,Z1105⟩⟩,⟨⟨Z460,(R (R Z1480 u89 89) u125 125),Z2463,Z3787⟩,⟨(R u7 Z691 7),(R u51 Z1752 51),(R (R Z2751 u113 113) u125 125),Z4114⟩,⟨(R u91 Z926 91),(R u71 Z1988 71),(R u57 Z3110 57),(R u91 Z926 91)⟩,⟨(R u71 Z1156 71),Z2304,Z3417,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨Z187,(R Z1293 u58 58),Z2345,Z3559⟩,⟨Z568,Z1534,Z2548,Z3868⟩,⟨Z752,Z1850,Z2788,Z752⟩,⟨Z1034,(R Z2059 u72 72),(R u63 Z3231 63),Z1034⟩⟩,⟨⟨(R u1 Z373 1),(R u91 (R Z1369 u89 89) 91),Z2368,Z3670⟩,⟨Z616,Z1695,(R (R u51 Z2618 51) u59 59),Z4036⟩,⟨(R u1 Z809 1),Z1895,(R u120 Z2835 120),(R u1 Z809 1)⟩,⟨(R u6 Z1074 6),(R (R Z2141 u44 44) u58 58),Z3321,(R u6 Z1074 6)⟩⟩,⟨⟨Z434,Z1450,(R u63 (R u43 Z2399 43) 63),Z3742⟩,⟨(R u70 Z661 70),Z1731,(R (R Z2697 u115 115) u124 124),(R (R Z4090 u32 32) u96 96)⟩,⟨Z880,(R u70 Z1944 70),(R u57 Z2923 57),Z880⟩,⟨(R u7 Z1126 7),Z2260,Z3376,(R u7 Z1126 7)⟩⟩,⟨⟨(R Z469 u66 66),Z1488,Z2471,Z3816⟩,⟨(R u7 Z700 7),Z1773,Z2759,Z4121⟩,⟨Z951,(R u71 Z1999 71),(R u63 (R u57 Z3117 57) 63),Z951⟩,⟨(R u120 Z1196 120),(R (R Z2323 u105 105) u125 125),Z3427,(R u120 Z1196 120)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1312,Z2352,Z3570⟩,⟨Z576,(R u91 Z1571 91),(R Z2567 u58 58),Z3876⟩,⟨Z772,Z1866,(R u120 Z2793 120),Z772⟩,⟨Z1041,(R u57 Z2074 57),(R u63 (R Z3236 u59 59) 63),Z1041⟩⟩,⟨⟨(R u1 Z382 1),(R u60 Z1391 60),Z2374,Z3696⟩,⟨(R Z627 u69 69),Z1707,(R u60 (R u51 Z2649 51) 60),Z4043⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1914 6),(R u120 Z2891 120),(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1089 70),Z2161,Z3328,(R u70 Z1089 70)⟩⟩,⟨⟨(R Z443 u2 2),Z1454,(R (R Z2429 u107 107) u127 127),Z3760⟩,⟨(R u70 Z670 70),(R Z1742 u66 66),Z2707,(R (R Z4095 u32 32) u96 96)⟩,⟨Z889,Z1952,(R u57 Z2928 57),Z889⟩,⟨(R u71 Z1139 71),(R (R Z2270 u107 107) u124 124),Z3384,(R u71 Z1139 71)⟩⟩,⟨⟨(R u43 Z481 43),Z1500,Z2487,Z3833⟩,⟨(R u71 Z714 71),Z1799,Z2770,Z4142⟩,⟨Z980,(R u71 Z2004 71),Z3158,Z980⟩,⟨(R u57 Z1225 57),(R (R Z2328 u105 105) u125 125),Z3445,(R u57 Z1225 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434324 ok2434324)
