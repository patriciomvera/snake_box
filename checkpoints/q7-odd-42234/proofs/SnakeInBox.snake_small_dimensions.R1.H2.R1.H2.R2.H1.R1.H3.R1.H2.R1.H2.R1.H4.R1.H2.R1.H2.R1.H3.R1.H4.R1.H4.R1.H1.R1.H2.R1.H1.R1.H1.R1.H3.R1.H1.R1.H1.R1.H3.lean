import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1204357) (lf 136902151184565) (lf 57731139051561) (lf 12214517814)) (node (lf 7822122132367603810436) (lf 35738356260913) (lf 1728691) (lf 126459138850916)) (node (lf 12013854883) (lf 14027448525) (lf 3375413) (lf 12013854883)) (node (lf 12819226795) (lf 139103053717661) (lf 14630838362) (lf 12819226795))) (node (node (lf 1122439) (lf 105015911211163) (lf 1071986469458493610) (lf 138550948364346)) (node (lf 828750302635262088) (lf 15235375299) (lf 1040509) (lf 828750302635262088)) (node (lf 8412526040113757855876) (lf 6510272597) (lf 3539301) (lf 8412526040113757855876)) (node (lf 12148170899) (lf 123710025212065) (lf 1187912) (lf 12148170899))) (node (node (lf 1679533) (lf 103916399665325) (lf 16980484269) (lf 15435874376)) (node (lf 14832378013) (lf 126457193447558) (lf 139104060407996) (lf 14832378013)) (node (lf 8560118009301034123400) (lf 6510157849) (lf 3416479) (lf 8560118009301034123400)) (node (lf 1396149973103861798) (lf 15772442787) (lf 10201251864) (lf 1396149973103861798))) (node (node (lf 1450129) (lf 106115691405487) (lf 16040927441) (lf 15301640278)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 70927023808577) (lf 8191210140627843104918)) (node (lf 12684992683) (lf 68725987057749) (lf 15033475168) (lf 12684992683)) (node (lf 35737953558553) (lf 1612349146718330950) (lf 123156577386536) (lf 35737953558553)))) (node (node (node (lf 1335431) (lf 106115288604825) (lf 16712016101) (lf 136351656640566)) (node (lf 47832447049751) (lf 106115557171377) (lf 16712130743) (lf 138553901154406)) (node (lf 55528894308389) (lf 14698586323) (lf 3522869) (lf 55528894308389)) (node (lf 16040583343) (lf 69825498701911) (lf 15704580202) (lf 16040583343))) (node (node (lf 40134926082057) (lf 846779546229620890) (lf 68726792478821) (lf 12885606464)) (node (lf 120407194820755) (lf 117111747289283) (lf 1040491) (lf 120407194820755)) (node (lf 100617059360931) (lf 6510272585) (lf 3457383) (lf 100617059360931)) (node (lf 1482805) (lf 1013431976714698912) (lf 15033573472) (lf 1482805))) (node (node (lf 1433745) (lf 139100906021021) (lf 1957999) (lf 17046683720)) (node (lf 8117414157133615939732) (lf 120410416455883) (lf 140204310388927) (lf 8117414157133615939732)) (node (lf 102815948431523) (lf 122610379350171) (lf 1106053) (lf 102815948431523)) (node (lf 7010591510958326464662) (lf 1603340847951945764) (lf 128653061865496) (lf 7010591510958326464662))) (node (node (lf 10403111059) (lf 140200686117039) (lf 15906513073) (lf 17046683734)) (node (lf 106113677910169) (lf 15906480325) (lf 70926889394241) (lf 106113677910169)) (node (lf 15906250925) (lf 123709890977949) (lf 16644087928) (lf 15906250925)) (node (lf 35737953542185) (lf 128108608413863) (lf 139649252048936) (lf 35737953542185)))) (node (node (node (lf 1597603) (lf 7084382990303170461848) (lf 1117020816129425576) (lf 116560715481146)) (node (lf 819738705199775878) (lf 869299194036617376) (lf 2039929) (lf 139653681234026)) (node (lf 125906229436579) (lf 14698569875) (lf 3522871) (lf 125906229436579)) (node (lf 11879702697) (lf 140202833862863) (lf 17046683655) (lf 11879702697))) (node (node (lf 1286289) (lf 68723839311931) (lf 15906726061) (lf 136352327729216)) (node (lf 981871590655615122) (lf 954875284410613892) (lf 876603) (lf 981871590655615122)) (node (lf 8486322024707362447494) (lf 5839069209) (lf 3408249) (lf 8486322024707362447494)) (node (lf 103916265447603) (lf 123709823778976) (lf 16644186232) (lf 103916265447603))) (node (node (lf 1695879) (lf 139100905971869) (lf 16040943823) (lf 125358553464916)) (node (lf 12819112095) (lf 129207314800843) (lf 140204243271870) (lf 12819112095)) (node (lf 129204361715875) (lf 122610245001371) (lf 12080685108) (lf 129204361715875)) (node (lf 9076653869361651826838) (lf 130307766132933) (lf 98967321215016) (lf 9076653869361651826838))) (node (node (lf 99516071190675) (lf 140200551866551) (lf 130857723101360) (lf 128657491050586)) (node (lf 123708011454617) (lf 14027448523) (lf 3482023) (lf 123708011454617)) (node (lf 8707709976289488486564) (lf 139103053766861) (lf 11275395112) (lf 8707709976289488486564)) (node (lf 66524279119913) (lf 1908841) (lf 12080300084) (lf 66524279119913)))) (node (node (node (lf 1220741) (lf 105016045559963) (lf 131407411962059) (lf 125356808634426)) (node (lf 6789122479188201341064) (lf 14161584323) (lf 136905708339384) (lf 6789122479188201341064)) (node (lf 125906229502117) (lf 120960574963860) (lf 3375461) (lf 125906229502117)) (node (lf 7084346957107568115856) (lf 1008928926708908190) (lf 12080783412) (lf 7084346957107568115856))) (node (node (lf 1417349) (lf 106115557187765) (lf 16980484325) (lf 704584)) (node (lf 12684861595) (lf 1026937276964839556) (lf 139104127525053) (lf 12684861595)) (node (lf 101716705222821) (lf 6510256153) (lf 3539321) (lf 101716705222821)) (node (lf 846777897163571348) (lf 15369789603) (lf 17046839422) (lf 846777897163571348))) (node (node (lf 927837191354318982) (lf 1564735) (lf 17114718383) (lf 138552693194836)) (node (lf 14966579355) (lf 14027432139) (lf 70927023841401) (lf 14966579355)) (node (lf 1053937981860438178) (lf 990912328639266970) (lf 1089608) (lf 1053937981860438178)) (node (lf 31339772813353) (lf 1062977070778040484) (lf 11274879016) (lf 31339772813353))) (node (node (lf 117108525703317) (lf 140200551833759) (lf 2023635) (lf 126458870415456)) (node (lf 11208532131) (lf 14966972619) (lf 3162383) (lf 11208532131)) (node (lf 11879702699) (lf 123709890928797) (lf 12886007872) (lf 11879702699)) (node (lf 106115288719513) (lf 66527500755017) (lf 139650057355316) (lf 106115288719513))))) (node (node (node (node (lf 1335429) (lf 101716973658265) (lf 15638257893) (lf 119858981978166)) (node (lf 7822230220957683957892) (lf 96718788228421268288241696) (lf 135255098540210) (lf 138553766936676)) (node (lf 15235080355) (lf 15101206735) (lf 3391797) (lf 15235080355)) (node (lf 16040452267) (lf 8265136760400524181660) (lf 15033491552) (lf 16040452267))) (node (node (lf 1237127) (lf 855787295844221098) (lf 1062978719843958954) (lf 139650460008506)) (node (lf 120407194837147) (lf 8338874188302428700867) (lf 1024107) (lf 120407194837147)) (node (lf 56628003282983) (lf 5839167561) (lf 3359079) (lf 56628003282983)) (node (lf 12550856883) (lf 123710025113761) (lf 14228267092) (lf 12550856883))) (node (node (lf 918828892453732484) (lf 103916399665309) (lf 139104127590605) (lf 15704342600)) (node (lf 12684861589) (lf 126457663250566) (lf 139104060407996) (lf 12684861589)) (node (lf 8560118009301034107016) (lf 8120967193) (lf 3441021) (lf 8560118009301034107016)) (node (lf 1396149973103861782) (lf 8634112179769926238370) (lf 119856968712216) (lf 1396149973103861782))) (node (node (lf 1712273) (lf 106115691405471) (lf 16040927409) (lf 15435874390)) (node (lf 1318945) (lf 14832771277) (lf 70927023611969) (lf 1318945)) (node (lf 15906218155) (lf 123709890978005) (lf 15301910628) (lf 15906218155)) (node (lf 66524816023607) (lf 1612349146718330918) (lf 125355600674856) (lf 66524816023607)))) (node (node (node (lf 1597575) (lf 136902151184553) (lf 15638241449) (lf 138550679928886)) (node (lf 100615582834835) (lf 869299194305118384) (lf 17114783975) (lf 139653412798566)) (node (lf 99517145063587) (lf 14295916739) (lf 3359031) (lf 99517145063587)) (node (lf 8781505959783715651750) (lf 123710025195727) (lf 16644104312) (lf 8781505959783715651750))) (node (node (lf 79791760533807327459983364) (lf 855786745484361882) (lf 15906726117) (lf 119859653066816)) (node (lf 120409073901723) (lf 125907840311491) (lf 1040475) (lf 120409073901723)) (node (lf 127005338427555) (lf 8120967255) (lf 3539303) (lf 127005338427555)) (node (lf 1387141674337476644) (lf 123709958095008) (lf 15302008932) (lf 1387141674337476644))) (node (node (lf 1695889) (lf 139101174472877) (lf 69826438324327) (lf 14227783764)) (node (lf 4228112407) (lf 120410282221763) (lf 140204310257855) (lf 4228112407)) (node (lf 129204227498147) (lf 121510733439131) (lf 1187973) (lf 129204227498147)) (node (lf 9076653869361651925158) (lf 1603338648727093284) (lf 136349643374616) (lf 9076653869361651925158))) (node (node (lf 7748434236364146507923) (lf 140200686117023) (lf 15638077617) (lf 123159932829786)) (node (lf 123705863954585) (lf 15906611405) (lf 70926620958785) (lf 123705863954585)) (node (lf 12684992677) (lf 121510733455565) (lf 16912523388) (lf 12684992677)) (node (lf 35737953542169) (lf 8781695141208057757862) (lf 100067638165556) (lf 35737953542169)))) (node (node (node (lf 873787397950718084) (lf 9150449853405433594024) (lf 1925227) (lf 12482953274)) (node (lf 819742003734659206) (lf 869298094524989600) (lf 1693423836756508728) (lf 138555109113976)) (node (lf 99517413531813) (lf 1744981) (lf 3178813) (lf 99517413531813)) (node (lf 12953460911) (lf 140202833862815) (lf 17046757502) (lf 12953460911))) (node (node (lf 1417361) (lf 68723570860085) (lf 139104127639781) (lf 138551351017536)) (node (lf 4093878293) (lf 1026932878448541828) (lf 745531) (lf 4093878293)) (node (lf 8486322024707295297670) (lf 8120885273) (lf 3424633) (lf 8486322024707295297670)) (node (lf 103916265447589) (lf 15504023779) (lf 16912449553) (lf 103916265447589))) (node (node (lf 1433759) (lf 7084401006900703232156) (lf 16040943791) (lf 126458065109076)) (node (lf 14966595743) (lf 129207314768067) (lf 140204243140798) (lf 14966595743)) (node (lf 129205167055019) (lf 999920078253867210) (lf 12214902838) (lf 129205167055019)) (node (lf 9076653868811560468630) (lf 130307766132901) (lf 100066832859176) (lf 9076653868811560468630))) (node (node (lf 117108257235091) (lf 140200551866543) (lf 130857454665904) (lf 136354072559706)) (node (lf 7084274890716363292816) (lf 14027448519) (lf 3547567) (lf 7084274890716363292816)) (node (lf 7449485359) (lf 139103053766813) (lf 12080701492) (lf 7449485359)) (node (lf 66524816023593) (lf 66527500755045) (lf 119858847760436) (lf 66524816023593)))) (node (node (node (lf 1351813) (lf 103916399648923) (lf 131407411765419) (lf 126456320278586)) (node (lf 720660063086346376) (lf 15235326147) (lf 16712122552) (lf 720660063086346376)) (node (lf 6641602578041397330052) (lf 117112082825364) (lf 3391845) (lf 6641602578041397330052)) (node (lf 12282405043) (lf 1144037465621381278) (lf 12215001142) (lf 12282405043))) (node (node (lf 1679493) (lf 106115557187757) (lf 15906676941) (lf 14630469704)) (node (lf 14832345243) (lf 56630687899719) (lf 16980476124) (lf 14832345243)) (node (lf 6789194545579406164104) (lf 8120868937) (lf 3187075) (lf 6789194545579406164104)) (node (lf 828761849185206420) (lf 15772475619) (lf 102264782405656) (lf 828761849185206420))) (node (node (lf 139273) (lf 35738356244535) (lf 140203773485231) (lf 139652204838996)) (node (lf 12819095703) (lf 13758980293) (lf 70927023841377) (lf 12819095703)) (node (lf 4094042157) (lf 999919527894007962) (lf 14228168788) (lf 4094042157)) (node (lf 31339772813337) (lf 1044961022799544484) (lf 116559507521576) (lf 31339772813337))) (node (node (lf 117110136316053) (lf 7084410014100092207262) (lf 2023603) (lf 136354475212896)) (node (lf 11476967587) (lf 16040714443) (lf 3375401) (lf 11476967587)) (node (lf 11879702695) (lf 139103322218701) (lf 1105992) (lf 11879702695)) (node (lf 136902151184567) (lf 66527500754985) (lf 102266795671606) (lf 136902151184567))))) (node (node (node (node (lf 1597573) (lf 136901614280873) (lf 16712016103) (lf 123157516910646)) (node (lf 1237015) (lf 106115691421881) (lf 17114800375) (lf 139653278580836)) (node (lf 8338730055520019054755) (lf 15101206733) (lf 3424565) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 9298167940976811278492) (lf 15301927012) (lf 12819226791))) (node (node (lf 1368199) (lf 855787295844221082) (lf 1071985919098699946) (lf 12885491776)) (node (lf 120407060603027) (lf 1613893) (lf 1024091) (lf 120407060603027)) (node (lf 56628540153895) (lf 8120885333) (lf 3408231) (lf 56628540153895)) (node (lf 12550824099) (lf 123709890896033) (lf 1187926) (lf 12550824099))) (node (node (lf 9961593105864873607174) (lf 139100906021045) (lf 139104127590573) (lf 16643981384)) (node (lf 14832345237) (lf 40136939708425) (lf 2089087) (lf 14832345237)) (node (lf 102816082665643) (lf 8120770585) (lf 3383707) (lf 102816082665643)) (node (lf 1396146674501730326) (lf 1876069) (lf 123155503644696) (lf 1396146674501730326))) (node (node (lf 10134659219) (lf 140200686117051) (lf 15906709713) (lf 16643981398)) (node (lf 53330676293657) (lf 15906513101) (lf 70926889590881) (lf 53330676293657)) (node (lf 11879686309) (lf 123709890977997) (lf 15436128358) (lf 11879686309)) (node (lf 31339772715033) (lf 1612345848116068390) (lf 136350717116456) (lf 31339772715033)))) (node (node (node (lf 1335443) (lf 136902151184537) (lf 136904835899561) (lf 139650191573046)) (node (lf 100615985504407) (lf 869299194305118368) (lf 17114783927) (lf 136355146301546)) (node (lf 125905424130211) (lf 14295916691) (lf 3408183) (lf 125905424130211)) (node (lf 1450033) (lf 140202833862875) (lf 16912449543) (lf 1450033))) (node (node (lf 684626317392527492) (lf 1548349) (lf 16980484331) (lf 123158187999296)) (node (lf 120409073868947) (lf 125908377182403) (lf 1040443) (lf 120409073868947)) (node (lf 8486285992611741450374) (lf 6510272537) (lf 3482023) (lf 8486285992611741450374)) (node (lf 1387141674337476628) (lf 1013431976714698912) (lf 15436226662) (lf 1387141674337476628))) (node (node (lf 1302663) (lf 139101174472861) (lf 16040943847) (lf 119860995244116)) (node (lf 10805829787) (lf 129207314784459) (lf 140203773386943) (lf 10805829787)) (node (lf 129205167038635) (lf 121510733373595) (lf 10201636888) (lf 129205167038635)) (node (lf 9076653869361651925142) (lf 128108474425541) (lf 138548666662936) (lf 9076653869361651925142))) (node (node (lf 1220629) (lf 105015911309487) (lf 130857723298000) (lf 125358956118106)) (node (lf 123708011454623) (lf 8707854109071898132676) (lf 3416479) (lf 123708011454623)) (node (lf 15906218149) (lf 139103053766869) (lf 17046741118) (lf 15906218149)) (node (lf 66524816023605) (lf 9076870068535266164902) (lf 105565196386356) (lf 66524816023605)))) (node (node (node (lf 73733) (lf 1531963) (lf 131407546245323) (lf 119859250413626)) (node (lf 1253401) (lf 13356277955) (lf 136905775456441) (lf 139654620758136)) (node (lf 125905692598437) (lf 121510330671253) (lf 3440961) (lf 125905692598437)) (node (lf 11879686313) (lf 140202699612367) (lf 10201735192) (lf 11879686313))) (node (node (lf 1679505) (lf 68723839311925) (lf 139104127639757) (lf 139650862661696)) (node (lf 10805813403) (lf 1026937276495052932) (lf 2072701) (lf 10805813403)) (node (lf 89464347826477860678582308) (lf 6510256201) (lf 3449251) (lf 89464347826477860678582308)) (node (lf 103916265447573) (lf 15772459235) (lf 16912621692) (lf 103916265447573))) (node (node (lf 1695903) (lf 9298023808194401632412) (lf 17114718439) (lf 128657088397396)) (node (lf 10671579287) (lf 981897982156300482) (lf 140203706269886) (lf 10671579287)) (node (lf 129205167022243) (lf 999920078253867162) (lf 12483338298) (lf 129205167022243)) (node (lf 1515577) (lf 128108474179749) (lf 102265856147496) (lf 1515577))) (node (node (lf 117108525670547) (lf 140200551866527) (lf 129757943038128) (lf 138553095848026)) (node (lf 8264866511433774596240) (lf 14966989007) (lf 3383707) (lf 8264866511433774596240)) (node (lf 7449468967) (lf 123709890928845) (lf 12214919222) (lf 7449468967)) (node (lf 66524816023577) (lf 57731273498697) (lf 136351522422836) (lf 66524816023577)))) (node (node (node (lf 1613957) (lf 103916399583387) (lf 1071986469458690250) (lf 128655343566906)) (node (lf 828746454143238280) (lf 15235342531) (lf 136905708339384) (lf 828746454143238280)) (node (lf 8412490009117514285188) (lf 990909030104334484) (lf 3424613) (lf 8412490009117514285188)) (node (lf 12550840499) (lf 1144036915530023070) (lf 12483436602) (lf 12550840499))) (node (node (lf 1417373) (lf 106115557187741) (lf 15906676909) (lf 15033172040)) (node (lf 10805813397) (lf 56630687948871) (lf 16980476092) (lf 10805813397)) (node (lf 8560081976655523119240) (lf 5704851481) (lf 3375485) (lf 8560081976655523119240)) (node (lf 846776247694688404) (lf 15504007331) (lf 10201137176) (lf 846776247694688404))) (node (node (lf 1187977) (lf 69823350956087) (lf 9372022478413690945710) (lf 14630469718)) (node (lf 14966579351) (lf 14832738507) (lf 70927023841345) (lf 14966579351)) (node (lf 11879686315) (lf 1810525) (lf 1089622) (lf 11879686315)) (node (lf 66524279136309) (lf 1062975421309026468) (lf 11274993704) (lf 66524279136309))) (node (node (lf 117110136348821) (lf 9371810785588751483038) (lf 1859795) (lf 138553498501216)) (node (lf 15235063971) (lf 16040845519) (lf 3457321) (lf 15235063971)) (node (lf 12819243183) (lf 139103322218653) (lf 14228185172) (lf 12819243183)) (node (lf 136901614297257) (lf 57731273269289) (lf 12214403126) (lf 136901614297257))))) (node (node (node (node (lf 1204359) (lf 136901614280857) (lf 15638257833) (lf 125356540198966)) (node (lf 47832447000599) (lf 106115691323553) (lf 16712130791) (lf 136354877866086)) (node (lf 1351717) (lf 1008921229322190992) (lf 3473717) (lf 1351717)) (node (lf 16040452263) (lf 9298167940976408625308) (lf 15436144742) (lf 16040452263))) (node (node (lf 1630343) (lf 855787295844155546) (lf 1941613) (lf 116561118134336)) (node (lf 120409073885339) (lf 55531042054213) (lf 1024059) (lf 120409073885339)) (node (lf 96218610196643) (lf 5839167513) (lf 3424615) (lf 96218610196643)) (node (lf 12550824083) (lf 123709958095056) (lf 14630920282) (lf 12550824083))) (node (node (lf 1302673) (lf 139100906021037) (lf 9298226494919463764140) (lf 16912449608)) (node (lf 14832607389) (lf 4899512329) (lf 14093889002892771967038) (lf 14832607389)) (node (lf 129204361732267) (lf 122610379350219) (lf 3441023) (lf 129204361732267)) (node (lf 135802505322663) (lf 1603340847951945796) (lf 126454038577176) (lf 135802505322663))) (node (node (lf 10403094675) (lf 140200686117047) (lf 15906709681) (lf 16912449622)) (node (lf 123705863954589) (lf 14832738501) (lf 70926889590849) (lf 123705863954589)) (node (lf 12685025453) (lf 139103322218715) (lf 15704563818) (lf 12685025453)) (node (lf 66524279136297) (lf 135805726957799) (lf 138549740404776) (lf 66524279136297)))) (node (node (node (lf 1597587) (lf 136901614182553) (lf 16712016041) (lf 12482838586)) (node (lf 711652314142883974) (lf 869299194305052832) (lf 1144050661371723958) (lf 138554169589866)) (node (lf 125905692565667) (lf 14698569923) (lf 3473719) (lf 125905692565667)) (node (lf 11879702701) (lf 123710025195679) (lf 16912539772) (lf 11879702701))) (node (node (lf 756683911430455428) (lf 35738222026805) (lf 15906726093) (lf 125357211287616)) (node (lf 837756402579759250) (lf 125908377247941) (lf 876635) (lf 837756402579759250)) (node (lf 8486322021408760414342) (lf 8120885321) (lf 3375481) (lf 8486322021408760414342)) (node (lf 1387139475112755220) (lf 123709957996704) (lf 15704662122) (lf 1387139475112755220))) (node (node (lf 1433735) (lf 139100905971885) (lf 17114718443) (lf 123159530176596)) (node (lf 10805829783) (lf 120410416439491) (lf 140204243271902) (lf 10805829783)) (node (lf 102816082649251) (lf 122610245066907) (lf 11275378728) (lf 102816082649251)) (node (lf 9076626847213796245654) (lf 130307497681093) (lf 139648178307096) (lf 9076626847213796245654))) (node (node (lf 46732801155093) (lf 105015911309471) (lf 130857723297968) (lf 126458467762266)) (node (lf 123708011454621) (lf 7449731143) (lf 3449251) (lf 123708011454621)) (node (lf 15906349229) (lf 121510733455517) (lf 10201653272) (lf 15906349229)) (node (lf 31339638497305) (lf 9076870067985174806694) (lf 116560312827956) (lf 31339638497305)))) (node (node (node (lf 1122437) (lf 105016045559979) (lf 130307900137643) (lf 123157785346106)) (node (lf 2214797335) (lf 13624713411) (lf 16712122600) (lf 139654889193596)) (node (lf 125906229469349) (lf 120960574963908) (lf 3547567) (lf 125906229469349)) (node (lf 12953460909) (lf 140202699612319) (lf 11275477032) (lf 12953460909))) (node (node (lf 1286277) (lf 95509714830349899919622172) (lf 139104127639725) (lf 14227767368)) (node (lf 10537361557) (lf 8412670172895966150788) (lf 14020102025498287898684) (lf 10537361557)) (node (lf 89464347826474012186542088) (lf 8120967253) (lf 3473785) (lf 89464347826474012186542088)) (node (lf 846777897163571364) (lf 15369789635) (lf 17046683665) (lf 846777897163571364))) (node (node (lf 1695919) (lf 9298023808193998979228) (lf 17114718415) (lf 136353669906516)) (node (lf 12819095707) (lf 1053955576194228418) (lf 1148553160883421374) (lf 12819095707)) (node (lf 837765199746654370) (lf 999920078253801626) (lf 12885991488) (lf 837765199746654370)) (node (lf 35737953558581) (lf 1062977070778040516) (lf 105564391079976) (lf 35737953558581))) (node (node (lf 117110136283283) (lf 140200551833775) (lf 2023651) (lf 139652607492186)) (node (lf 8265006124671624773776) (lf 16040730831) (lf 3178761) (lf 8265006124671624773776)) (node (lf 7449600047) (lf 139103322218709) (lf 12483354682) (lf 7449600047)) (node (lf 136901614297269) (lf 57731273498665) (lf 138550545711156) (lf 136901614297269)))) (node (node (node (lf 73735) (lf 105015911276699) (lf 1071986469458690218) (lf 136351925076026)) (node (lf 828750302635278472) (lf 14161633475) (lf 16712007864) (lf 828750302635278472)) (node (lf 8412526037914533249156) (lf 120960574849172) (lf 3457381) (lf 8412526037914533249156)) (node (lf 12148170915) (lf 123710025212113) (lf 12886089792) (lf 12148170915))) (node (node (lf 1679517) (lf 139101174472891) (lf 16980484301) (lf 15301640264)) (node (lf 12684894365) (lf 113263053914246) (lf 16980345020) (lf 12684894365)) (node (lf 8560118005452542083208) (lf 8120967241) (lf 3391869) (lf 8560118005452542083208)) (node (lf 846777897163456660) (lf 15772442819) (lf 116558433779736) (lf 846777897163456660))) (node (node (lf 1319057) (lf 106115691405495) (lf 16040960233) (lf 15033172054)) (node (lf 14966841503) (lf 15906480331) (lf 70927023808609) (lf 14966841503)) (node (lf 11611234469) (lf 68725987057755) (lf 14630821978) (lf 11611234469)) (node (lf 35737953558569) (lf 1062977070777794724) (lf 119858042454056) (lf 35737953558569))) (node (node (lf 6641530511650192507012) (lf 9371810785588483047582) (lf 1859763) (lf 139653010145376)) (node (lf 11476983971) (lf 8781650092566125297862) (lf 3522857) (lf 11476983971)) (node (lf 16040468655) (lf 139103053717709) (lf 1106006) (lf 16040468655)) (node (lf 136901614297241) (lf 66527500738601) (lf 116560447045686) (lf 136901614297241))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47a08dc01b023503d602f80f48b4f00642d343e185b60f82398c01d0e611cde06383870082095a389c2d106a51a9e21684bc852708fc35382928a6b11bc17b84748a0b06ac29a85048e1b12142684707828a062a353c4bd0d4e12fa278c42f0862010a022c4f100891bde31b832f0c951bb60b1815882ef05dc0ba81c08b6b120411245b1881e082c24f45af88de0b9423945ad8e1a088a2d5c23f0979169e03380b70105168e08080ff0445167e0af82228b3b055411140f5819a02d407a459781da02ac07045458456088c05c86b289ff10f427f454186120db425f86f903a30d4c0b780b90da6010a0e4c1d108f6072229ec18302b114ee1c0837f008514a61bd837d0085148e01f804104a5147624284968a2f077c12d81c08a23009438344fb88b209cc26844f98032007418d43df88120f7a225c10908961d2a27ac58b00b10a7e1aa8357053e0b5a278c53b09f1112e37681aa87c30a5c16b439d87c21c4c1e343838032030c38442858032007418e403381860c62018c03300620db42d185a506ce1d02018c0330b4a00c41b185a906521682018c0470061099e031805f075d00d60d184828063018c02f8031006a0ebc1c3404b8896151a024c5170a2100ce023806300be00c401a8033075e0e0a019c0330b620e741bb804a80670e7413385ab008e00cc01884f10b721214269849b092e133c0ea83f108aa103c22f85ad0b2e12f411682850092094c2cc82710212166c09281ab0a8a1d32278c4ab0b4d13be24386f6873b011c031805f006200d41ce43c5876a120a133c04700c6017c018803504ce0e761d7838484cf011c031805f04ce16c41d7804a84cf10e40318061081211d20fcc00f015a1ce2025c7490b51011e02580470b6a0e742d2835d00c60184019803103f2167c278859b091a13ec2d8852907e2102420785ab0b2e1504133853d0a8613d427785230a3a0f1422784d108e209c421382550e960f242cc81070e6d150602385b5046a144c2cc4529891a125a278c35d0b4a0e74023804b03f2167c39f85b509e2113c25185ae8a17103c24b44f1890a018c030847307e2101420785ad0b2e168409281df057613441f282590a5213c428781c083f316d40fc8265094e16720fcc1f90b3616d4030805f05220a3c0ea822d04ce14f427d84f50b62142c242820b041a13442cb859508aa021c2d681250389099e0318061096e128c21385af089e11c20fcc06100be099c14881fb03f215042d8404b8b4a012c39fc4fb0b611506199859489f70cbc2d0404b873a121424d839d090a011c27d85b4808f1cfc025804706da0ddc1cc44fb892e0fc40ea839d0ea616a4274859f03f6082c2a0820d080a10242cd85970b3216542d685a10b560494014810909f604da3a9c73f06c612942d3439d8e7e012c023839b06c60e723a8c19d04491d3e03d80a089f713ec3a6c50b0a4607041f18259089213423a5c10907911d2619f85a08e8f01bc0d74547824a0f8a293c5470a6a149a36fc10903561bb436f4745877610723a1c00d001e0f0a3a0c3210b511cfe2d1873f0b49144e24485128e7f0c8c2d0404989360a140248047048a144c13d43c5878a168238fc311015d15162a28500878b00d401983c5088e018c030871f08e2101422487110b591cf636583c88e770d9c25f473985ae0d6a39bc1f7033606da39ac44b07c51cce09283e48e630a5c16d82b68df30c241aa46ef8e5e1bbc21f86f88e5f12fc25e83810e111c2e182870a8ddf0934377472d85ca0b841eb472b85d6010c1be84468e530b9c158472785ce0ada38fc033006a018c22384748e3b1c7422184450e3d1c961f8801b003a15641fe84010aca158c391c3b307b51c8638e8441087e1c7e35b8043049a12fa38ec4bb097a092c35bc3730d6d1a9e06082eb0d4d1c6e0bf846c8e3305ac0214717840e126a38ac44f0dad1c4e37085188e230aec1f0470f833a08e40db470d88fe107a24ec1f7093913fe21d804289e713cc27f470b887611d2384c43f0d4d1c1612f87048e0f061402c451383ee126a11bc513046d1506100849a8a071504281451b8a82146a299c4ef0a651c160d181cc8e07115c18184708e03102424b46ff8a0e04dc27ec4f109f91bf622280428df7115426846f986fe12ea29fc5410a7d1bde20284968deb1aa428046f186121bc2379c2d306b51bc61b183548a1313cc28446ef8496010a376c51f0a0d1bae0fd84988dd307ec24d46e784021262364c6c90a051b9611981aa8dc7136424946e18a8a148a36fc2a707951b76242849a8da70b7436946db87b60f64174843d00851b660aa84248daf121426746d585be058c02144fb8a8a13ea369c2df0975086e240821b06a91b4612386cf888212f2366c457099d1b2e28d86c98a8214c2363c1c107c61b16287852d8a5a14a2361c22501be0d52360c0ad06a9147e278851e8d7f021c0e146bd824a070235dc2eb08391ae6112847b09a113b6276850303591ade1b880428d6b092421a46b3883e10940b782df00851ac621a84bc8d5f061408246ad877e0b4c21146ab838214bc354c5450a151a9e2208042886b10dc21a80428d4b0b441ca83528d47067411c82248d430a6c14b841c8d3f1a7432f833f0c711a76195832f0c791a6634c869b8d36192c195864e8d370cdc192865e8d33195c33283210cf5) (ReplayFast.packedGroup 6 0x125423b81d500fe17a409280630c46082c21384390d0a112c015822f0a3218d4354820d038a021c2e7420b8bd206b434584bd07ae08b434281ab07ee141c29687cf0e65018e33485b90ada018c25e84bb048e14a429d87830cfd018e03f85e9090e1a2c0ea85b90ada109c105822d0492112c0318684841719a42dc856d0f921cbc32d407f89121834334847b08f20754105820f00fe18d23e4c3230c9106b608381090fa901fe0d485b90ada173c04387c90fae188c03f850d038609643e687d880ff173c3e481a90b7215b428181ad045a12f425f807f0fb30c9c32d407f863614ec03f816304511f5e12d822f038613b6276850c8fab0f6c34247d188f2173c3e486690912183404381a9090e1a2c0ea86970fa2140419386a90cb607140e1831b0e96049412c807f0bd2082c3e9863504b6188a3e9c47b044a08ac0b082568fa3125423b81d5035e06b4083823507b618d4342820b021217a23e7c2bb0c911f3618d831700fe14ec3e5c22502c208aa3e4c06d00de0c6c32d45898612110c1b1807f06aa16241ac47c781a603ca3e2c27104451f0e2d48009000e15fa3e0c1f70395141611a81eb0a090f4e1e983d505d91efe004800b00451ef607880a08f77006400e831e8f730d1419886648f6f0ccc31c47b588120f5a3d9c43909751bf619d83250c711b2618283a68cab065c23846438d9206b2221c30906c60c62126c24d06fa1eca133c64306761952031c4430df9011e023826680bf006400e855b06ee0c7a023c05f00c6011c1d847b3849a1ac4125852889ef0ddc25f4015808a13dc00a40ed81da0a3a3b8c4870ee11ec618b87af852e1eb616d82b28f371e6c33f47ab85b60d623abc75706b11e8e3d183528f5310ac1eb47a78b02108a3d2c3c109051e8e06c835880ff02dc033807e8d570fec09286ab09251e8622084c2886710cc261423185b20662072c23101ca0a0a2ccc599000e002c00485708f3f1224380479d8ee6170a3cdc3290cd11e661fb83ca8f2f00242a44795801215ea3c9c2cd03311e4618483188bd70ab418b417582ea085439f4445897e12f422286b682eb05d4256867e82eb17ac25683210cd105ce0b9817502691e3e27785648f1310e42b1414b8782052c20f45eb8bd6085425685b90f121a5a012c00b000e00923c6c42b07b90ece1d9840307b11e2e0d6806d06311e262a0865a83a312fc25d81d106a91b4e17c83e08a830db425f84bb02de0c2414285410f0e030c02186d306b2019c3ab478786120db418c478587b60f5c0b6811a8f070c8432d463d8f06193c191863c8f070c8419486368eeb19f43ba86668f030ed421983d9097612f40b5853a8eff10241ec477d890e125a3bdc20d093d1bae24486ea8d3b1a7434f86648d3b1dec34e867a8ef70cac19486448ef30c2c15682a28eef19f4349832b0ccd1ba624486e88eeb0ca43234773891207fc24d4771880a12623b7c42d09751db63b6865f066a18e23b6c323064218f23b5c20d093517b624284d28bd712b42598676849b12ec25f824d0869175e2eb81f303da17422ebc5d703e217b22e9c5d303ce07c42f545d38ba207742e94587845e161a3b4c4ad095618523b3c14708411d960aa85448ec7036405847618306061c08243ef82560fba3afc4f108391d7602b82f9084a160c0ab475b894e128c30e4759894a128c338475781b202ba1e3c429078d1cce2f4868b0e6618323aac01b003206ea3a9c3c1033e120a3a6c051009a0e6a39fc4a70942188a1a1c3430e7d017606e8092805b017401643438686197c19985c48e970c6c06283168b27011c1b585928e931294253861486870cac1a185c08e8315fc195801286bf01641af857e8b1f00340d0858e8e7f19ec332832d0b951ca601f80ae837f006c00c81be8b0303ec2c04593868e0dbc2c180428b1f01dc2c5c1bb037205ac08e458986120b4c166834705660c5a2c3c1e9021206aa2c2c2d30545160e20e8163084916060af811a88970fdc22540138aba004a2bec55b0af915e62ab85788aeb154c2ba456b8ad6163a2bfc5610b0515ee2b4858a8aef15b42c945678ace16222b9c5590af515c62a885728adf15342b7455f8aca161a2a5c5630b0915262a7857080b715542bb40598abe1602017c54b00b1008600b8020805b005c017401f802e00b200ac05b003e005202cc54900b1002e00580588013002402c4007800e0162009c57f002515f62be80128af315e400945758aea004a2c7c58f0025160e2c180128b17162c00945938b26004a2c4c589002515ee2bd80128ae715cc009456f8ade004a2c3c587002516162c280128ae315c400945778aee004a2c0c5810025013e0278012809b01340094027804e004a012c02500250086010801280a3014400940238046004a36cc3c10db11b7e20086de83f30c440fc46fb89161bea015c3f70e95005600a802a8e1f08043874727803a1ca2183c01d0e4d0afe01382be8583009c16042c3804e0b0a15ac01d056900be010802e8333018c183407f803201fa040c0190101020e00c808280c301840cc40f380be03ca016c0210059023e011808e8123008c0484131804a04c2049c02301250ac600e82b08243006c09040f780be03da097c025025d04ce0128132825b009409642b7803a0ada159c01d05650ae600e82b8823b006c08e411f8036)) (q (ReplayFast.packedGroup 6 0x776002800300020774009435f831209fa0eec01d0a9a154c0028003000215641af820f0a921b8c2b68485012a1cf42a9801d0a9a156400086e30ada121424b853f0ab603a42ab81d70032005c02e809b074207742c8409581d2155c2a981b1006e0014001800104b2096c26984d100b60e441c9838d01291d8e0a9827304551cf6242849707e2133c22486c70f1d1b8e002800300021b8c39ac4a10ad51b8e002800300021b8c25580588dc7156407485570aa609740028003000200742a6835f041e15240eb86e303821c8e092878e8dc70d9c25d81dd0a1a140c0d581090f11159604d809300ba036c26945598a7e156c002800300020c942bd453f800a000c000831300be15ac3dd84b586c6129402c435f8032005c000809d01420cfe0678092803b00140018001003a1f942bd42858666004a0d4c561000a000c000828506bd02563b1802f030608aa00ec001000600140d4855d012a007400c83270afa0c6c23c80e90936125c207821083bb00140018001045a08d425f856a81d30014001800103ba15a419f856b01d2017c3de856f064e004a074c001000600140ee80e90ad10d86196855c867f000c000800503ba15a425a833f0afa0d841c2c037003a006401d831b0f760c241c24361800a000c00087bd0ade15741988558867f07742b480050002000c2b98335067a15843de854c841311dc24b41dd86c206c400c801b03ba154411c81bc83bb0d842a9853f0ada001400180010412152419f85630e7a15ac00e801b03ba1594201872283bb07741fd86e30a6e14b400e80050006000400d81250e6a159c1da878c87f7007400d83f107f61f6239ec005000600042a4833f047e1e2425e433f800a000c00084a10ad608fc0ee8781067e1cf23c0c001000600142b584df0ac213dc3c0433f8002000c002856b084e12f2104c55904120cfc2b042098ab20014001800104120d142b747e7803a00641b6855586120c72104c2090aa903a62b080e9065a004a074c54d0032005c000820d0142027407480928f7b08342aac019002e1ef21b0c53f0ada12b42aa4285800a000c0008361050a0c242be47d588f21f523f2c3330ab91f8e02481c48a7f14fc3f18001000a000c3f3857b0faa11e43f247e78aba1214268826904d600bc1c88561065a1dac2a647e589a209a4135802f07221d023f1c53f0006000400287dd099e12142bd87d58faa15723f0c20d0db91f7623c84ce8f9f088c20f822d084e12da29fc00500060004009853f0fba1f3a3ecc7230ac91f3e001800500021f643e747df872e0d4a3eec53f000a000c00087d90af609ac1c984d308f21f5600e8019000a000c00083250fa91f6e1c984d28fb309ac002800300021214269839301ba034c2b0855d0fb20cb42b747d98032005c10680988d8f049436381b103aa07643aa85508faf0e3426947d5863615f21aec153083d0a16002800300020d741b082850af91f3e3a0857a8b6f139c275856b0ac216dc02f40e38ade025e0438012810b038c0428019002e025c04d854c89f309740e041b1800a000c0008481036213e239ec3ff02121cf424947cd81be03641134507872600ba128c2510a0e03da0d8c005000600040d8857b0f070c9400944f989f215f23c0c55b0b6f0c942ae453f88b21e020dfc20f093506c600280030002157429f855b0f9e000c0008005037e15c429f855b0f9a06c42b5847b0b6e08342ab8235092e164620485910ac506fe0d887830032005c3ea854d037e081c3de47d58a7e156c3e8c3270ab91f360ea85b788f6126a0d8c47b093607540018001000a1f3425f81b10ae208b424082850ab615742db85630fa2152425d842708961e3a3e8c0050006000410787cf864e15ba3e6c005000600042b9878306ee156c3e4c3230ab91e2e050809d019e03da3c1c55d090213e42dc85608f03115c017471981ae0d6a2dcc3210ab516de23f801d003610241ed4591800a000c000840f0a921b7c2ac41bf807200dc0ce820704aa06fa2a0c2f906b114fe24084f88a0f0344269425181a603da044c07b0371018e01f803d088d00ae12782510085005624384890cd212540ea802b00c602242e7820f002a141c324418d897a12ec1ec80c70e31005615285b90ada01fc33b80150d0a1e042578690811302243344177848e092429d804305d212ea03fc54106da12fc25d824704920ba402140638cd205dc23b818d0d0a125403f842707b2041c34b84890c1a06a4243868b08f60754107820d0bd2160431a8125046a06ac28086a90382096412d86230456088c0b58062857b029c1ac407f8d2e122430684870d1619a423c81d50c920aec15e86350416083c2f4812507fa0f94292807f0a0f0c8c32d407f846a14fc281807f0f150af6334820d04170cc42e741ad864e173a0c6c1d50912121c334802b054a005410781778b9e0226198864880ff0d7425b84a509d219dc1b1867e802b1a2c30685b70b2217a4092810907ee1e6428c85210dc21aa4279873307c6071409b82bb057a05dc0448087002900ae244860d0352121c345849508f611dc0ea802b0d2e1f44107820d0bd218d409281ad046a06ac283850109fa14b435481c104b2096c311807f0d0a112c1fb8427026a0f8c0c6844908dd01fe1ed8785021e1604111822b00c702e412b402b89121834243868b0cd2) (ReplayFast.packedGroup 6 0x1c92065c04707b502ce02381b1083d0116023800b0f2d00160ec812507ee04241e585190a421b8435484f30a120f8c1f281c1038a001409a81ab035e0bbc065815b050202cc022823686eb011c1ba83790085097612e84c68cef1d3434b84a50ced1d3625084ab0ce91d1e211841d0306055a39ec0470012001c005805a8e5710743958420899311dc264841c8e5f011c22784b708421344395c3c10302055a270c4e10d251c9609283fd07c91c8e02382cd00860da405183548e43029c114471d84f209dc2cc470981e20eba37fc2f104611bbe237815d00c10e76153839c8a9f011c16982cd014e02b4021854f009d0e761fa839c8dcf0b7416b46e3807a0e1a294c047000e14a236dc73106b60d4c05d82e7070d1b56061825683fb07f4363c22b01fe04b235fc27708b61342276c4ed0d7d1b0602380090016001c2b54187830e009219cc3390b810096023802487db011c05b804287d70fb41f540e589d2039235bc2fd0eb90fbe1de83ee8aa70f042a9455b83461f1200ac48500290f3e1db877881f70f3c2ad409781f6025a2d0c0470012001c005855e8af3011c0048007001615e200cc069003114460238510804b0024012423f847e12fa023c0470b411ad611a81d703551ace2c08222805300a437f87468d63102437346af8812147221ac25d086916e63f1852a8203040409945b781f604722d4c245098516960aa841e8b37103c28e4595889e05ce13284d0808f011c0b985a8893b122424e459383361f022b6c52b009213e20f0c1e100de08d4276856c8b230c44360456d84ba1afa2b4c2d306a515960568228879310a41e4456385360ada2b0c0ad06b1157614d82b28ab70a6c07445598142027c032809287db11dc1f6455780f60c620e7c6a10f5900e60e780390399154e0aa84228aa306740db83db8482090c021419f833e0ee40dd81b707b20f6c06182e902de010a2a7c3c1082a05b435783fa8a9b09cc0a9845b09af135c23b841e8a8b11ec112822b018e0584021454385d6031c021437d8a820df41ff8285048e12f22a0c4bf09760924142453f8b360024003800b0ae9138629d863309c21a5a29dc4d909ce18d229cc3090a821be2299c5950012002c003856e886b075c0e04031806210d203fc6bd0cc50006000807e82ef00040bb402b800200aa294c0010f7d141e00086b0831b00040c641d180020742222c00108890096000802489ff00043b2404f8002013a278c0010e9912de000875e896b00042c9404d80020132011c001004501460008050804f0004013429380020a4a21ac0010a75109e00084fe87ff000429443fb800215121d0c00109e10e16000872e86c30004395428580021c22141c0010ddd096e000871c84a30004390424d80021ada101c0010da9077600086da8087000402141c380021aca0d8c001086906a600086b482e70ca42d24123818e02ec11340e985d20aca071c0b9015d025e0af8156812b02f414740858002093200bc0f307590016091817307c5000e04b857a8003005c002800300021f242b9401b8646004a00bc005000600042be87bb002e15ac25a801a806f1224285401b870a005e3dd8005000600041bb87410aba006c00b85688037001400180010e8202142b4401780361584196854d03fe005a00cc0d5011d005e01b8019002e1e2a042c6e90035017e1a9805985fa107201dc0f3075d00e60c2812c805f0cbc2b9401d8722133a00dc01d0aa203a42ab8553036200dc00c8005000600ec000801b0072096412d825d00b615b402f8561037a09142b58385070e13a40d4802f00be00742a88001000a000c2a980e90aae00e412d805b0362006400d81bd048a0e142ad856b0ac213a40dd81c30a8614cc0718569040e0ce42b7402f845a06c40028003000212dc25184a5084e159c02c844f010a0e5c1ca802f0ec6054c1a88420810b135c23b84790f9e08741aa405f800a000c000803900be15ec2a980e90aae09742b687d50129017e2a980e90aae09742b68485012900e60e1801d0aa203a42ab8553036200e401b8019000a000c000801b010a06ec0de81dd0ad208142a4805f0ad6095427484dd0ac215b42778725090a13ec2af86c708921b5c1c8850680bf001400080030362006400d801d0aa206ec0ee8569040e15bc02f83610ac1017e0ee856900be00742a881b10032006c0028001000606ec10387d10add07760e1808501d2155c0028003000216da0e1c01d0aa206c40ea8754810b00742a881b10032001400180010036021428780490a5a14e40718569037608142a481dd0e4a13bc2af83e5000a000400184ef0abe157415d857281c706c400c801b003a15440dd80050006000424982510a9e080c04bc2850add02162a98005000600040e180850a2a14cc071857b003a15440d88019000a000c000801b0376025c2a682030a92124c128c3ff07f6158a04bc553000a000c000809681c7154c0e1801d0aa206c400c80050006000400d81bb040e038a042c553038600742a880e90aae06c400c801b037a08b404241dd803a15442a981b1003200140018001003606ec10287230a9100762ae81dd0ac200742b6800500060004250856b095601643f385b8803b000400280030aba07742b0801d065615ea00ec1dd003a153407480370032005c000848504a21592042c0850505))) (q (q (ReplayFast.packedGroup 6 0x1f163e28805101215861888560805f00bc00948158b221ffc1a9830f102715ec3c1c7830af91fbe32f8273099616443ff87e700161fba408c4bb0eb5203e253861a901b195c32283230cc91fc61e3838b0d9e002c00387f10d81202e003828b064a15f2404c013005e15ea3e2c7c500151bde37e86f6900f0d4c402c2db052e0ac203fc60100fe17722ebc5d70925200e0b8804290031bf431347c98f921a523f4c6130c1e16ee19885ba8cbf0e3434c44cb80aa0f843bb42a9873613c417e82f505521954021421f8cbe1fa40c2878d015a1ffc10c84c3043e16cc2e2830906a609cc3f3838d0996002c24183c30e8210140d747ff87c20a5c02847fd833606ea3fdc6450f72172a3fcc6690c920cbc34a47f78b1a0c623fac6670b9a0cc432347f38b1a110a15fc295057d1fb617081988fd3197c3c680d70b1a1e4232fc4bb0fd10cd619a865e806b122401a47e9830a1fa43f685c48fe313642bd47ef8afa15ec192828a8fdb1cc43bb87e70fd7002c15a47e9831205f40e384708fcf0e541a98729861e0c4402846918016001c39482b6896312c425684a90c3912c631184b10d211636033858c8eb71d6c31084b10d1d1f961878311009d144632d8649064619a219bc659066e19f227fc659064a199a0e3c2e1057106160e384ff0b66002428887e507720f540c247e5838e13fc2d9800902fa0624008847105c20aca3f1c6930c8e0cbc3334511838e13fc2d98511001116ce06f80d70df1144628884ff00a616ca3edc0f10ab116ce184800d0b661e32288c3c10fa113fe0e380110a2213fc1dc83d5030a002405580df06ae0f8416682b0830b06940c287d9829e04123e0c27304ea00222e2c5c50f8114460e385108fab1cfc25686208fa306240c0841e8f9f17a434a85f903e217a434586950d5618323e0c53b0d2d1d8e3b1865a8a23004415a82b107720f5401f82db0a221dde06f80d706ad144600680090a2202bc0c08359090204122c6c0b7015d137e204869c878f137c34a858d0d2d071e1e38309038e015400685390b6702bc05b83188263120c082848d02610f1e00883c705920ac21e3c4ff081201540e38011001a0ac401f80af078d1636272867e89ff004415a43e9872a0d5a1e3c7c506ad071e02b81a507d214e41848221078e0ee41ea840b0806041424181c702610f1e1f485390432130c18481a500220a941f884ff081e1014159804105b60b842a987c70b1a03f42418489026b14ec32485e90d221a5c34286690d16183415d83c7026a14622c6c30906a6101417e8553081e14e410c84c3042a163412f870f0b8a00122c6c40f00ae163227fc3e90a72086426184ff05f2154c3e0838b0eed14ee25084a90d1d137e26f85b30d25137e26c84df0cf913fe1f48309002213fc1a944e18a7613823e4c4a90d191f0600887c709ff0b2415943e980220fa420482b487d31f143e083e900220ac416d855305c213fc1d3877687d30e5422b83e88f831f1400887310f811dde2e287768657199c195867c8f8f0e543e047c587161a622d9c4db0cf516360308470800b1a0c2c685b30d12179c30580050bed0e2634b8667071219f22e2c4a109461a4219cc48f09050c8619c83210b7e0cb4327432186420c9c2e243398cbe0ce432544ff8f8a0b2427f47c586ae086426143e987aa0ee40d2801105620b6c170835705fe088416083e902091f061a987bf86120ad23dec0a7018608a23ddc043059a0f6a3d6c19d083e10bc1b5872181961c823cbc0db01aa08aa3cac18504fd01a606a8069012504de08481e9026d1e3e0d3822a8ec70c943344569861e15a2367c0090ec5093e12786ce8f1b0c2429c83e106b11e2e238846d02f2057420580608f1311dc1ed836b039d14ee29d863109ba1a523c0c45909a11d9639187648ef305f4238476581be0bf40c48763800e002c2bb472385fa037c0c4800885d7117c25d416988e611b40b480608517002c00380090025048e02182af062d03d6016809e81830e3c39140b185d6048c147828b018208340218163044e088c07a80cd034e0d9c058412385d605a402180bb024608940bc81a5085a05623afc4fb09a2115c29447558eaa0d523aec3090df21d561a980a7059a010a3a6c3b10f8e0e9a30ac4b1095e18522a2c2ef0a8a12f425d837f0055154625f84bb0a8b10fc015454188f2150422c8457001209ac3ed454388ae00220a8c1510011150623c87dd09a2037c1c882690011141e11e823b008513fe26184f58492091c02144c787fe0bbc25bc2470061011e0238542888b011c2a24427808e15421bec04706f90ffe0238540833f011c0cf4085808e0212000c047000105de02381768057011c01543fb808e141a0c6c0470319074602381d087d7011c22243e3808e13fa1edc047096d00260238008800f011c003400b808e002a149c04705250e860238426870b011c1ff4383808e0fea1b5c04707410d86023838285df011c1c24285808e0d82141c04705090a06023828284b7011c12d4251808e0942126c0470499080e023820283bb011c0ee401f808e007a021c0470085070e02381c28363011c0d841a9808e06a2013c047004a001c0058009004e0faa11bc04706de0dac02141c580f602fc060808909020c620e0c04700161e520d7c047072a0e5c27a415b89a2061c0e941358dc2) (ReplayFast.packedGroup 6 0x51c31e833509ba0b9c3d783090785162e18484cd0f1a0f8402a858c81fb066c0fb87fd090603f42c5463d856a0cd62048146837b18f431c83350c9506de0de81b7040e0202321c4850fad145e30883250c250c1e24981f30521051e0a3869c856f049428b41479032051a148c5dd064a176a0a3c4bb028d0886235829083930c1c3dc87b6828f051c3ad402f800e00ba012c0250a5207220a8c4790f45035606e80d506ad051e11083cd02a2190c15b830900be201c3898319028e14e600385390ae5201e229873d095a1b3a15bc22102a20abc15b869c8fe71e2c20f47df895a128431042b7871e1be40a580cd08c20eb20a8c221079a201415882b7083a108c170845102a21a641c78357019a0eb202fc2d100bd016616880588f0f0d541ac839507c11d161cb805500b6134c23c87df06aa0b6c1f0844f0295190e02d874506121a741c6864306a50cce00380a50666010a321c38d0c86113c26a4213857614dc29687248133084c04c474580b61a641c6874508f2134a3a2c699071a201a04ac0c30129190e1f08745072a13522c7c643092501960328022828f1d941668713083e051c2c74765883a060c211433388b6051c20f40a9815201320e7c1cf0f1a0ccc18c474585f60f82110c7bf04411d060ae84708e270f040a8841e84431d94110881d05b60ad41e1c4cd0631052e05180a90296010a110c3c304411b2e36587988b1f010c0ab8075009d13361a9833306b10f0e3d78411089a1d120a5c14b009908863df8220867f1e343c3833381b2163217bc66706661732110c2ab0d3a088417b82b4860f170419785bc85ef0e2c1f0838f0fe60d62156c0a10b1e0cfc04e42ab8f5e0acc17383528553064c23841af872a0e5c0d74295800e02ba110c363060d073e1a982ab00aa0f820b8c3c30f02002208fc38d0d39016e1108409039e0884389830f0536016c1568035046e0c541b184cd0e820a5414b8011081e0bdc408827f047605c4271811f040206e20b8c05b055a08dc0e782210e260c3c14d8035099a1d0414b829505ee0d8c408827f06de004400782a902e10bde139881f104a1b5c17b800a8f570e2c17f47138442016c17384dc89c7067438944dd88120aca110c7ab07aa073c271830f099a1d0414a829700b60b9c34e83690086204c0b8c30f06b6088410c817108d61372266c29b052e0c3c21187d10d4208841ad80df0999209613983950015208e0a6842290430d9c34c44dd82e2137423182ff0015207e139827500160e5422b82fe903b102c159474181be1d02271c05b0ac6138a408c05710211c4e0d2811e8cf7108c16884a10d9d13ae33d867d0d2613ac319467b8e2618c4274867a8e271394273862c89bf067438943eb849a09f612383ea839f016c13e83cd039e1f4426f8011030a1adc06f800a903705d439f862090330d8c3934185861e061240ac1e70d55061600782d30309073e0e784b090270e2c1cf84dd00151fde1b48042839f1fdc0e780df071a0e5400588118fda13723fbc05b09c60db43ad41cf89be0c3c14b81cf00b51fae19186448ef3184430783230c251dde32c86470646199a062c0c5018e06f226fc05b04fa138c1b184de89c71c9c02d44cd85fa002a13ec05b055a0d8c11b84cd0eee037c1cd805705ea0bf432a827c89bb06243bc44db89b619f4271863289b7137426d862c8f57016c156856386c61a72266c05b055a0d8c173877701be13341ca87ed0ef2002c15941af835e002c00485628eef0ab4184805b0eee003c14b81848eef016c3b2c2e705651d0602a80d707c20d6a156c05b04930b9c15c421f8cb2199c1928692839f003c0c2c35b0176035c057405b830a087c02d8249079a0f543e881cf055a16cc3a0881710251d063ae86f9029a086420f872988c605c20e7c1cf01be016c10f8249079a1f4440b8185100a1d0417e800b0e51073e02d821f100a073a389c0cb0379092602d871306121d942618247049208643d580428ecb1fac389805b0eee1fdc10f85b30f5e1d0417e87651007128436047eb80b61ddc10f84cd0fd51fde02d821f03121fae3d787408eef1c4c18487af06a51d9e0f184928e27016c10f81850e621ddc2b081cf0e261d0417e87ea8e831074210847d04420d62389c1890d42013a0e7c35306ae11f4110842280b7073c38982ad030a16cc10f83cd0fa2016c35b80070e5315cc2048539800e1f1202dc7d10df214e4057805b0172130c253856a8e27087c0e783cd0fa2061438980df0d6e002c15b4713843e073c1e681850ad20ada29cc3110e26001a265c0d7009a0c441aa42b7900a132c15841cf839e061410f82b70b660c2439480070fee14e2394c185043e0adc2d983090f5e0d64057803f007a15743a34691871a1d022b1c0070e810aae18487f706a9073e10f8189039e0aaa15bc7310eee0aac15b872906a61adc17e856300821caa15bc7310d22002c1ac82b708fa132e0208746855706243b3872a843f061410f83d51022200c26582ab055a1e3405688138ae610243e2c0510af60cbc14542ab843e10240c2821f07aa204440184cb0f8a205440b87ff10260c3c1558359044208640538043032e05c23f7c5910ffe0d4a3e2c7ef09961f1413f480380ae06040be87e507c215841ac804f0432029c15588028f8b2054265826d0f89205e00382f90ac1)) (q (ReplayFast.packedGroup 6 0x73e0a384090f5e0004173855d06c60db411b8823103505263ef8696826b199c32387110d11034e22b84d480b3102415c401b80360004173805b09ba04d4000801b08120b9c15c836d0b8a000400d840905ce0ae41b18237062a103c016855d09ba1ab402c814d07360374069809b029106be30785d90c8217f415b8624829305d43f4401b8002006c1b381470d31006e0a3869900360e342e241478ac6000200dc01b00020d1c14d8765039e1a7200dc00100b6051c17382b1069208dc1b181490f96069c00d4149834a0524115401b809e06bc27840018002006c14b830f06a5086e2448592839f0e2c1c7800a826b1214152401b80020a5c09a801b08120c3c00781cf04350a961ca839709a2116400541cf80020c3c14b829b000604d40e7421b857200fc3ab4135897604d20dac4db0d2e19fc2748634826b000414b830f0536006c01a87a3036a000c202840f08120a941f88134836b0e54090800a823b0474098c32302570c9c2de411d8c720cf42e0410588f6088a00dc001052e0c3c00d835281c70c1c400401b80020a5c187800f020a006c1ac87a301c6130a082c3ff0037047c00d40338196088a00dc001052e0a6c2e28003861e1e8c02f876500150006001801b006612ec0a3801b00021b4c3d18003020a04741ca80090243121427d411d80021712082c6d30ac20f9a000c00300360004019c35305b61372000c05b028e0aa408280030036051c20487af056a0d6410e8421089e0004019410580b6051c0828003098600cc242810b889e1342019c0030812051c3d7821a8007000c095801b028e016c019810b06aa1d54090821d047604c4270410b80b6051c00d812b000600cc154810b023a15841ac87a3009e087421084bb089e1fc208ec2db0e6205dc28384e1071a13aa085c05b028e006c095800300660f3425d810b036a138416d85068067041426080330b221d542bd856b029a136409885768067041401985610f4615ec2b5804f09ca1fc41c6857e806704141a88225044e069c0a9841b009a1ae43f8400380b6051c09580030552006c08e8033103a0b6c2b08359043a1084227857709761cd2154c55306a201da08ec0030256051c02d81050066207416d8561098615ac250811f0aed04160d2859c8067047420883d5079a000c095814700b600cc21982a9034a05542d181048553047c10d8351044a089c0d38153009a1f142b9421b8ac2086a019c3cd000604ac00d814700b6042c0da82db06a2201403b84f5006608f60d3821b8e6a15da019c1b506a208ac0a68033008506d61ac821d0845042e00d83cd00be051c227838d083e1fb40a687bb047a1fca03bc1a500ed000e00d835305b6207408580030256051c00d8755029a0d54055835305a2047402d82a507e206d411185ad09c61ca20dac591043608ec0b581b507820f8c3b08008836b15ec2b8854b0abe15242eb81090d9504c622784d68217051c095801b0eaa05341e6841f07aa1ca4095814700360d4c168835501561d540a683cd083e061c1ea81210b22086c085856b009e0f3420f844f0cf504ae0a3813b0b8a04ac098801b028e016c3c380ab036a1ebc3e3800908b2053c0938191031506d6098811d082105ee22c82a882e31a3425186928263051c098813b86fa1a72098c11d079a0f54095840b0b8a051c00d81a50e8a04c41ca838d0fda05ea098c1a506a604ec1f0814900ae04c209dc35306aa0b6c05380428257006c0a387ef0da615842b3812b095215da095c6910af504a6055822a8243006c0a38755048e130a08ec01b0806051c15587af0f460fc40018407056a158402d812902560acc0208121034a04741c5869c82570a942bd8571009e152c2a4810903e20f2c28f853709261fc40bb84c082531ebc2b0848b07861f1c22a82bf035e0fbc027411d877a0ce4095800882170524082401b86120ad420487bf07aa0c44184810b023a15f400d8572823b051c184880507660ac4170848108fa0e9c1c5817a82170c2434c407782aa08aa001c14700b60674094800305ce0c5411b80cb0b3e137a001c003080a04a4184831900ee04740a380030216016c3d782ab027613c40018147025216a4184810b023a016c15587af0276154c2e2413b86121e8c18c80770aae06742428395090604ec2b9857f068215ba09dc4850aa605c208ec1290006110c03e805b0612155c0a3810b0f5e0acc15587a300820b841c5813b081e0474387874c82770674004814f044608e43a6410b833a0f341ea82af09061254213400382520c242ab834302520c2418c807700fa155c0a385a900b61ee408587af05660aac3d182e100060e2c1a7800903261d32085c30906321ee403b85570f5e104400f82ab0f460e2c404819d021600240a781270322088c0da813a8f7301dc03e819d055e032c0218223029a05241f3c56b0946159a094c72702510f0e1c684d308f20d4a094c12905690d3e0ce83bd001204ac0a7818b04560f9c1a7848282f7002419c876102f611c21d9c0ab071e0d5a094c40907aa0ecc09443398fb20022094c699028e067402d83c30ac20f5415887b905c20f341d3838b071e2024004814f045604141a7812906711ee615882e10d321ede1c683a68c7b113c3dd43c3833a0b6c39880cb07aa088c3a884df015a0fb40a681490ffd035606a808e828f) (ReplayFast.packedGroup 6 0x88a177c36d05de1dbc25d828306c202e43c68554857b03bc1d8428f80161f0a014c50704c20a3a00dc01b057a0fac1b6802907da0cfc19c43ef8e86069c241402980360fac1b6830900520d121f6c36d07fd0d163d88352857b006c1a2869c803717143ea869d07d600a418483630672006c3d782bd06d50a8e28382a287d71bdc4064301860a0c0213ec46504f90fa61df82d30b050f9e053834703820f8e05f83ac87ab0b342a943d3877e0b4c1a1834f015d0f3e053835a879b06743908042852f0c1414b43c9878206941f1405b834e016a1e3c2370eb90f160ce80cb05450f0e1f68318808b001c022434586ce1dba151c2250446029c1514301885e000414b42e1877e1612151c14d00850a5e21782cd06ca0bb213ec3a708620d1a11ec15f0b6d08ce066821d816a03ca109c109079107c602a838f053d00a6014869d035710e4045c3670975008e0458022820f02ec1ad40298052086410983b5085608f434a810707ba04640888747059a010c10e8762820f1a5c3118649081610ac1da82190bf205d411983dd0d2a17a42fc81f106860fc408385810356107c281846108a614c43678493071e0d1427087090b9d08f601487d4843b0c2403e823c84330f4400d421380521d6a0e7c7df0c46129c34b41c18eaa0d5c2408417045100a6014842b0b8906ce11b86f8826b11dc20580d305e609d41388273000e0ef2069c47701a503e616b856081a7047c26940258546013a006c135081600a400083f107ba0034088802504e609c4132827501a6205c2c840d385c2004a012c00107ba00340888119033a04d401480d3019608e40d98029004a08ac0ac827d0fca0b641ac4025815a02ac10e82e101f2123427d802481f3102c1f8812f00261164027818b059611ac1e9401380161b0429f85a1038201142bc857309ce1d9c109801281a706740ec8223015a029c0ac82e100861f9402782cb052d003600083dd026a102c01485810602046c0e7811b001a1604069827304e2099410c83bd00c20fa422b82f108e1034e07c81a50456029c0558249078600241ca80d2878711640c9818a8603102c2c0802902d6043c16e855b05c20c041dec25904e6099413a83bc85c30b843f343bd8a7e16840e080450d8215e40f383c28603160408f83bc85e70e5436642cf866214ca14bc2c3054504d609a81708523128c346413580020f7409a8119052104d620580290b020f1409a811b046e06940e780c70e6e010c13282e3045605ec1a480ab0a8613520e7c1a50452088c053827304ca1f04021806108ae0c04238413588161604014816502d6043c14b82dd0ab604d412c827304ca09d416784eb039d0b3e0058457059e11c417983ce826b160409a834907790f162058581071a0d1c0b2816b05ba156c2e983bd04b209cc13282750e061b0402285a10af214fc1e1c4e70d550ef6111847b09a50e1e1f584ba8677091c126413b84de09b40044029827600a2025c1250ada012a16ec1a70ac908f611b831c828f0c3c1aa8353014e0b2c021405b815a16443e5822506b608dc1a380c705ba0e1a014c001081617141da8343069e00a4367823d076a0d0c1a786cf00b60ed41a1834f0d9e02ac0a38077026a0f720a3c25904de098c27087ce826b16040a3811a805300a42e283b5026a08f61c7869c826b0d0c1a7813502aa002c29c41358d5a108c1a8880301be01dc11e822a805317141da834f0686102c00083f1026a0d74014805b833a0f7408c8111067500a61da8343069e0d741ee80ab076a041c2c086ad08460ef4166811b00860f0c0d280770f7a1d743cb826f04c6034402d8028878716041de811b008606940638228877b05ac0878229034e15ea1aec007038104d62e283b5000204d41ee8119022206741da834f068600bc19dc33b061e0c44026433b81560f143aa835b091e0b341378444852308dc1a3869a826b17141da834f068604d41e384d90c8e1b0405586f10676196209ac5c5081600041f88134805f0024005802e826b0ed41ee83150522160420f84490a6e14b42508134869f114c1ae434786ca1fda1a1c2d108a210721a0c36306730c2418b431586120c5434f42918522124c37e81f10bdd0cd63e58236862b0d8c18b42e1859e014216dc2cf00150a5e02086e284fb14f43c541d98ea208a40c0815880531a1c32b85e50c8a17d430485cb03b2049401441f38d12179c34986330c1607cc355424982d6095a0e7c5750abe15ec40a8548828f05ac11340018036101400040af861e002c055835a8003051c0578249000102be201801a8133116426a401b80020b9c0e782b90036000417381cf00b1006e0e780011042006a02dc02d0131006e13e8335052e006c16d830f06b6003c00080bb015e03340e782e7070e016c17084d4860f177433185470c010b6e13e8335052e0c3c00d835b001e000405d80af019a073c173838705b61a84170c461075d0b6e10f87c9094e145a15fc48106961f2a159c0cb033a06da13ec1cf00360004173805b081609f415884d30022123422280d3025e02ec055800b008611640c7870684fb073c00d800105ce2014158830f06b602ec021827d039e0f34402800105ce006c158830f06b602ec02188230b890aa63f58656854b0c0c3d541cf8036016c0a385ed00020db40e785c48067137c0ce815f0065)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c0cc40b9816e094413380b906ce1cec25d852304f20a0a05cc0b701160c840cc82510976074425f8283087e11e418780b909320d5c14f820f02f6015c178816883330dc41b9824d050612f40b3814988ea14d40cc413f8c0a0adc2f0406f80de076c276413380160a2c00480070a660c9c2be40b7816e022c28e8148822f045c102819f028604fc0c88132852b081c24f421d875a08741ab4291876a10ac1eb83d9100a1e9a05bc0b70e7d09f6107849e836311e423b835506b60d1c402843d07ad02de045851c816705ac021406780ce02dc040408b8166022c184836d06321be418b80b7000206c42c54279817202fc14f835705e20eb2045c0b3037a022c39d4267849e09342a841ad8cb606b43344255807e0104166836502c20cfa110c00709b902ce3ad80b30e2a0884324826704aa1e6a133c0b30eb61c54110851084b701ec10382ac844302cc3ad87150fa907de31f8651064619820cdc5dd0c5217c40f486de81fb103c016820d01e2027c1d7855901b60882032c0f1013e156406d828c807307dc3a9819b01fa120c01c83bf00c9095618483630de20eac1f183188433188432385e70c6606ac30541af85160024003800b0ae60c8c2be417181a20eba066c2bb08520e72059c01b04aa02cc12a800d0036113c26784d50fba11dc2468107002606bc066821902e106be00d800d04aa113c3ee84cf08ee041c00984d504b609f400082a90821004e26a84eb035e109c0098009000e002c2bf84e506b9096e406801b001a095422787dd099e11dc08382c30816135412d84eb0db606bc213801305c213943e1425b8036003412a844f0fba133c23b81070586102c26a830104fa0ae43e882e104b6099c192866709ce18a2133c65909ce189a12dc44f084e1c4c405425585d61d6a0f3c30906da0742066c30906c60d4c3d781e709ae07cc22c8461019907ce0b884d483cf0d8c18481af09be118422b80cc82f70bec16b417186c60d120b0c34701820d4a09ac7130666013a076c1c302c20952069c2cd0d75004e134826b0d81003600d811f003605c407680d30026102c260817b001a034c1da844f085604d20bdc1710026006c07680d30d26115c17987dd08ee041c14841358a9a0f4c20f835d02aa05ea076c01b023e004c30f81710c8a102c2f286870036079c12d84d90c62199409a82bb01d9079e009861f02e2191420585e50d0e086400d86930cca0aec0f3813503e618c40d7835d09d2109a0f9c60900fe1a1a0f3c45709aa136c14841af88b209a426a41ab857601fa09ac48d026a134c13c835c826b123413b84d281db182403fc2b70d8a1c92009c171003601fc06980ed0025034e21c8386802705c403f801b0982102c0d58135001b004c006843b08be07e41de84d48027006c260840b07e211dc1db83b901a613ec0bd8265000e004a09ac01b02e2102c03f84c1026a06ac22b84d504b2099413384a303e506ae1da844f085615341e9841f02ae0554017817b84ea013402dc31100b504d60d58387003606ac0bd8135001906ae21e83a1014e06ca0bdc3b5089e10ac20f814d078d055e1da834280ff006c03f80ed871a1a7a071c3b5089e10ac203846b083e1c4c3f9865502f6055a03fc1710432006c03f8439035602cc12d84bb097a1364126837106e6059c0b5819907ba11c423b847d076e116426984cd05ae1c6203fc1710816086400d83f100fe134c23b84d508be118423183dd062a13fc26a8457089e1164224848d08f21a7c066834701c6079c0b580ec81c7038c29b852f0a5a1aa418384c9035d03361aa83ad016b033405a829489931c4440743e3819a163203fc01b02e2086426d83e30d3e01fc135826909920c3c18885410f0513260f383a706a60c1418184c883cf0d1c1b48365087a065c38184cc80ff096420583f101c614dc297852d0d52079c0d7832f00fd079e246827904ee138a03fc07f0bba079c30044e385e6133c14580070b42002400584490e2215ca26dc44f08560aa21f1c17104320c521a2c6f90aaa035c2c642a9876a1f4420f809707b905c627184db0036047c1a2801b0d2613c41a2801b09c609cc13a835d08ae0bcc332847702e20aa2083c2d10a2e041c3524171803609cc13a835d02e20b441f144e38036138c177865f05d7006c177882105d502ce227842d0166133a28bc36b068513c626a84e9889e0a42271c3450c3e129c349415b8346056a26fc4270925056e138848d0ebe056a26ec0090016152a260c2710981136e1ff86d104990d1637b801b06121a741c6836306890cd61a4833489b31b3424684d780aa015c22b827b09a9133614a800b0e710bae175847903a10bae17584ce89930b6c16b44c384ee1342260c48d09a5125624686be89270c241aa858d06390a7614e82c088d711ac1ca8198880f00fc020840688d7113c26784d508ee13241a18792816702cc2354003877e0b4c001446b849a12ea219c41f08fe08aa059c03d089e11dc05981610979101e31e84070085109e135839709a90b8618782e0884309d43e0800b000e15f2203c477059a1cba201c0790f210fb6266855487d7053416e43e38b060f1a118c4710462108200dc01b0ff10f5621783d487630694114408b86ce022c23283e305050bfe0c0822485db0b2417f82ec867f0d4c38f835685ff117c17f4339828a) (ReplayFast.packedGroup 6 0x16c040846100960e9c1a382bf000a12240d18773006a023c0e98103025902060de837d002e007c03782150102001600284a101cd00de01b859881cf196c32486350d0a18342fc85e9046a075c36f4037808a15e400585a1006e14fa070c6ed0406004400480bf85820a92046c1d106d502060de837d00b612240d18773007e01a4099808f0606074c05f8471025a011c2d1406f87160e3c0d74033803e005c0de837d00de1274019827f00aa02ac040845d015e0dcc15a8199009a0a5c1a380cb07d502060ce8169060a032c11486ef02c60d1c0e08446806706f40378295033a007c00b837d00b601a4046804b059e0c0c29a8451017e018c1a38081006502360ce85af08de032c1e2844700c605b40db406f803e0bc400f81bd06fa005c10a8773093e125c00284a1002901a6030815d02ce088a025c05501aa117201bc04b0acd007e207808d037a0df401b840f04fa01a41c5838f0266064400f801701c209641af8795030209342d7813d02da125c021847b014e08a4116806f03590386207837d092e0644207847b01c209342d7810108f61f4c115815300c501a60de840f04fa007c01b837d00d2014c0c880e7040a05040a18795024e044c02d804f068e051a073c0690322014c0de840f04fa007c01b801706fa039c1af8795049a16bc09e816d068e111c3aa8479092d039e03481bd081e09f400f837d092e0644207847b01c209342d780e70203029c02183870671039e23c844506a9038602980570306061c1158223027a029c1244069881e01a4046c205093d01a60de840f04fa007c01b837d00d209fc0f08303017e0da41a381950a6a058c0b68387027a04041114069837a015403480d101c21174055840f06fa023424b8369068e11ec0ca846f02c60e1c11440e1837a01a412c80ab081e09f401b837d0a1611e423d8161029a08a4116849f00de005600a85f880df0384250806e81c3180409885fe80df199c32c85f700de1732034c0ab081e09f401b837d00b6024407080e70fa6125a00bc1bd08121e7c00b838b071e01a408b82cf0362053c1af817d03021c2c237843d0799053e0a780a700ce0e840198043060a1c6c385414f833a1d4411580cb02f21c2a08bc069037a005c1c7838b0f3e102414a8497052211dc23c81af022e0d7c0be84730e1611bc1cf83a1014e0d6440282d700221e1208bc47b08ee0df408b80a703ba0924359411788f611e423b87d304560da40a78359100a1e1207fc47b092d01a60de837d0f3e005c204827d003e045c1c7838b03c201a429d81ac80d310ac1da834e802f1e7c20481bd06fa0ccc00b8057060609fc02d823300d202fc1b28369068e0e8407f8535042205740b38105093108ce181840904fa02fc1b483470742065429a40bf875a08cc0798355017e16d200bc1bd06660ac43cf837d049e01a414f82cf002e0d941b4834703f203fa00bc591002e0bfc088811907290e762c8814f028a0e560a3804e802f032c1218305002d0b3e14582cf04cd0a7e03481b188120bc2034c02d08120df414a849708ee11e423d81b1014e01a42d383a103ba026c1eb82490b022014111835306be09fc0be83a508e5093e0de82b1081209f400f811703c20644385824f06d2029c14f424f832210241d08043049a04540c3813c83c315e4360828b049e1b3c29f853303c21662158c30708560f4c39386c905610cce20481bd015606c424b429b85360ac216cc77b041a03c42ac840d0059086e10687da80cb083403240ff82320aca046c0ab011a0eca06ac0af0156016c03b804c815f014c02a80ae811b0ea416c81f0807f02ac02981a304de07f411587cb00b608940468347028e0354026831501fe07c410d803f04ad0b961b3873b066613d417283a6827f185c09f862c85ff06740db80a7054f0bfc114417f88ea11b40bf8060800b19643418647054e00121c4c1a50f49045e206811683bf0d6c373835483af075c0ef85d0870f05bc12b423f847a088a058c265016208fa1b9c19d0782055412e87ad08a20024055822907aa032a0dac4a10369097622981530f5906d60da863304ba182a1b8c3dd00020f621b7c48502420bcc19d828a864f121409082f3064e15e41cb84d2868b1f2c0ac425d8d2e0e2412e4343890a0484179833b0a650cfe242833e860f1024183433f82420bcc2cc833b872e09d42694325890a04841798325049e0e5c2f6433389760cec25e432784e609d42bc40af85a602ba192c273084107f624481a3039a07f40e9432185a20f3c28b431585a605540264307876a1ea2175c395072e1cf4154c4850551086610c8666845f103c13e41db8ef2076c0de838d05d608ba15bc2b7092d0bc624b849f09120842175c367097610b4258422f83b606f41c6822e856f005424f422f894e08ba126c19104990ab624282690f01093e003800b049d0aa613b878084f3161c37a82b684cf001c00580090ae5094629984950b91093e004857c845f12b434b419b8c7208bc0cd424d881e11ba0edc0b7101902c605885aa83b30fd438840e3849e0e142a840b98172038a0e8c03d07cd03f607e877a809707a402541c9833a0762058c4b90161067e20b854e820f0e540834033808200ca0ccc0df099506161b7840282f706142b4415789220722023c16f008d02e62158156816f02dc04580b90ede)) (q (ReplayFast.packedGroup 6 0x199a014c19d07fe091425e8283018a02ec01440878f961b541124083895212ac338403d861a00f2040c4bf086e0e12034c4bd0976091c1c2406781ba01961cc800d0735006e006801a809701f410381c5014100fe1988668801b0034025838d007e0194006880c80cb003437b406384ca1bea01fc03f0009016e05581de80b304fc33c404b801a00640068698806712342614013833617c2006c04b00c601640198309001a079c22784d5099e11dc083806f0026022c12a81f302f60d8c37882ab0b660192006c04b00c60164019830900b60d8c37886a50ad20d4c166844f001a01a4267847700de019c032c42b026a0192037c017078d01a62b4835306aa0b34051836b0295019e18485690556124a032c3d9012e107a031c0650612012c02d836306a61bc4031830307c207cc22c80b507550196025805b0de202ac184836306a6018c182830305ae0b6c139809880c70d8c3db40618772043c1ec405d87e60fe431f405b80661a72000c3d1000101662458455099e012e08f803389de00ca01fc4550dad00f6039831a8067166c242803d0e2a0e341cb82f3006604841b7803984ce0ca41474033890a00f422784d104b21c541c6839705e60bbc2098033061202e401f827700721dcc17582510d8215e4147804504421c740f580e50212141428a403f807a1c541c683970172121422784d105e600cc184803f030205f41188431046e0c5c3d780fb084900f624282f3007a00cc242830905de01640df87170a3a126c20481d500960cec193833f07de168400580090d82011411082350ace10a42254059807a1214025833b06de0d0c02bc33104cd012e177875a807f121436b84d1072e09ea01ec48505de13ec3ad403b84321a22019c0330fc2121417982ad059d00d615d812503ca021c2dc8724804f10140134033872e09ac2f6402788aa009a014c23d045100961a2822a803f04ac31c401989de001200bc14d0862107a002c1bd000a0e3405b82e5090a133c224864304ea09cc00b832505e61c541b782670f82002c11080070b421b040668566802f1abc002400f840e1b72002c49103b606f4002800f033a1c3c11c82010372005c12f8019003e019c11485b10479007e3bd8065081e00b200cc201002e097c13182390e1e1ac416c8111023211e4033834703920d644028306802f08e4351828d01e2019a007c005037a0df4007826304be09842d8802d007604cc00f83030b8a1144046803d06060e2c2398197050e0d1c1d6400f837a0df400c800f000a006400b81bd00ae0df41618035032616bc239850700520e8c1d28497073a041200bc193037a102400b870b0306141c0194019837a0df400280250b6200b400c803b003e012c09984510b8900ce07f8222804b06f41be80050b62009400c80330b8900f6181865500020d1c0a383ad058203bc1768042807703f41c7821a806716c401683010a0e0a8c032847f0902007c19080d50265006624481a303f61dcc38281cb00321b1a012c1bd002e0df43bd86eb003e016c01280910b2e04cc181847308da065c1a38447028e0b2405f4025803e03540998303011a11b200fc38b071e04ca00bc1bd081216c400b83050a0e0094237801f032e160408d81a5044500961828507087a0e84234834701de029c04a80c8803f10241ef829b07b1005e239846d032e0e841a382bc800b06f41be8033001e06f400b801f000a00cc1be802502fa060401d85c504ba0dcc18083bf01960b74027403b8b5e11bc06583cd05ba00f401f402580ae0b0c0de8035037a00ec0658305052a009201dc19d0ea2088c05380ad047a06da012c057058606f4239846d02f2063c0308063068e1d32002c033037a0df4002800f88a61712002c033003e06f41be8017042a001401d803300ae0b0c00f802d037a0df400b802507460c141cf803500ae0bc424b877308f6016402e800f01f1017602e809b0b4e020c06182a680b311ec23b8153070500960198057058606f41be8017004a00d62e281530602018402c8433015a00d2012c47308da05e40c7806100c6111c1c382df05d2088c16e847f090206940124061885e0dac15c80a70f1e00d201dc033003e06f41be8017042a00ec002c26d000900ee01980570586007c0de837d002e016c01d81c7006a171201dc3a7068e05140c784710316011c2d18223034604ba01ac3c905c2013a019c01f002e06f41be806f006600d40ce851300761184030827f00b60e9c1b28369019608fc159406188be0004230805500960b0c22e80d106e60c0417083a9019601341f58346807706f400b801f006a144c037803300760c14181846500c209fc003800b00121b3c1e284a90acd0186065819d015601841148369068e08f40a681f9036d00ee0ce837d007609fc02d8069074e11c41b28369068e00fe0b682b2807705c4055819d00d21d443e5822b08e2090c1a38203076500d60de806f0066020401a8461007605c413f403b837a0df40378033006a11843b9803f02660bec10e8369007500d610a801f002e06f41be806f006a0012030c0ab0b220ecc0f88355062a11f420f4035837a0df40d18773007e04cc181808f08e201840b3803d02ba00d2047c30306fa00fc3b981a3011a018c0708387006b03cc11483a9069a0d2c152829d006902060de837d002e007c0378033042a) (ReplayFast.packedGroup 6 0xdc18b807902ee094a058c1c302aa03b204fc04f009601aa03dc05300aa01ec04f4029803a00a2054c0a9071e0d52056c0150ff1021611b808480e7098c094402d87ae0f64157810d022a01cc0214015805a103c24b8015093d02961da837080770eec01d4015805a081400a40a3810608a2044c04f01121b4c1ac403d876a00f41b840658f4601941a9402b814612dc01540a3897606a425f404d809e031c061804d05a601aa01fc36301560e3c37c403d821a0454021804b036500b6324879b0c9214440168513006a00fc2e7402d8c9217a4277868b07fa003c34b802d0bf20adc2048685021219a415d803f0b9e1dcc306803d0e6618d429285030d6900f6324803d0ed6082a04ec41f08460bec16a407b844609bc136800680e301c4035403b889a107a019c033054e0d541ac82f9000d00ce05586c2803b007428e80330bda062422b846102e2001a019c01d08b202ea00ec01d014601ec00f401d8a3a103c242801d09de0274006800f0e9200ea00ec485003a03440198006814709a4135800701761214366409d89f602ec267409382ea0232048c479062d01a61ec806902320444039408d801e18840e7800d0e9101fe26281b480631004018402f861200ba039c07300fd022602787ee810b00343b14081861617aa039c30b01010086039802080e301c40104083815a0082040c30d004101fe1bc808080f712142f684d108b602ea02cc3470145012e0528020809301dc39186d8808b069405b403d841a03c410d808d012100d603d8207005a012c3a7809d019e00d4049825b03420abc04480b3037500d604e82070e9e033c01e8092805712fc1c083fa804f1e3418b401f803e003400785c4803f003c009c7590d1e12bc33a400f801e0df426381bc801f003c009801f0c261dcc2dd401f8026003c06b87730966020c32e401381ae0122007c027001e004c015400f804e007c007802b081e18dc2ed85ff0c4e192c15d807f0c220df405c4027801e035c14086370c960ca4327837d0109007e007802b080a194c140800f005610143298013803e103c016802704b6004a00fc02b080a007c32085c70662198a00fc0590a8a003c015840f0c6e176c2ff85bf006a192a007c11d0eda007c007802b081e00b4106821b01fa0374060401f8dd2003e007801f06260c8c022402989a61b3413a80cc801f003c3b98012801f003c058401f8162035c31d801f005212cc30740298056121420780270052004c26081ff034609c40e680dd0ebd02c606b80b10c7612ac32440b18162038c3b640b180260c4c06b80b109561442058c33d0f39020e19885c280b3004c14080590026035c04181bd010b0214064408381ae00ac2d5842d08ce0a4c106808280b3004c06b848501620324042842d089e1c5435384d101a2019417c824b0e5500c6287852d09fa143428d81250e4a042409b82c50f31004e06b8013098e00c4024c0e70c1d00c600984c70056101420780270062178c30c86610c0e18bc0d586808063004c263802b080a103c01886130be218a430085dd04f2198a018c013098e00ac20280d70062038430d40318026131c06b80310bf612cc30140318056103c20280d70026131c01882bb0e4a177c25985d4806314ac024832900b20ddc3b780c8802700c406b802b081e009c3bc80e50026039e259863a81cb12cc326401383ee0c8c009862881c312cc33740d780561014177800480630df40de402b805610b401883ff092e121425840d588f20c62035c06b0041034626880df099d0336003806508b21b5a041c0830359032630a861d096619c2018c02b088200c4013842d050a06f2015c4bb00560dec1bf81bc8057125c24284bb097a031c021802b09ea059c0a48367093e1da400a4027881210e4064802708ee126425d84bd018e059c144804305ce0b8c1ef813902fd009e21c8409004d032620482090872102423a872d031903162428172818303c407a40bf81be019205dc391017502f61da842b0efd02ee1c9800681730ca432740b7834e008205ac45108a6001a051c0c10f45028626784d109f6037c003407980f2031c18c409d840e01ec04e409f8452088c06b827e8103020418c85eb00eb01d4010409b861e1bca04bc155076102560ab87fa81030dd4091406987b20f5c08c82af0085015e03e8379063101461318006809f0c441878020809b028c1ac40458b8218e419e864a80731a4c2508694806f01ec04b402f846e0fb2013c4bb07ae0b9c0c6402180a2013c0268006801301a40d48080800f00bc02b85330ee6015c29980070012002c017828b012a14fc0108579006e1b3c24280270a3a06fc38b85a104ce10240228599024a0aec2a583e502121494295851b09e60f2c16381368043015c29980070012002c017828b0042086c01c4037851600e4017809b00ae14cc103820f000e002400581af012a13bc01b84a10ad60ddc3b7409b80ae14cc01781af012a002c0048007004214a43b8809f013a01ec25080bd0ad603dc1bb822f0ede00da02bc0570515026627b837702de12ea04bc377063100be017835c812b025c2d08099012a0d7204cc267012e16840058009000e0ff42a4828b066208bc299409787e200240058007005e1df42bd409587f2099a045c08b0cf9024624480fc811f00041a0408d81ba027a045c5cd065a))) (q (q (ReplayFast.packedGroup 5 0x6c3368109001e19d4013803b0426146429086e10a121b94046802900c60314016866f0892151c301403f8fc2009a01ec63b000a197419887170b85009e01380090cd500ee01785df003619b41fb84ef0cdd002600a801f0cee00243b44027804e18ea017c0050a1500a60028029011900b6138870d05fa0aa40ad80dd01b207f2013c3290cb9009609280050d7a13e412c810b0029006e002870080230f0421140018612014c055803f0002004400d8027033a009406f835b0542120c002869c804f006c000801101560c24013836d0f461be404482cb005a13d43d040278036008600685c48037000418480af05a60efc3d18237029a208c0b787cc8003009c055802f0366053437c800d008a1f2c131807b008e006c1378001001a00ec247401b815600bc37c804503661f2c131800d0002009c0a6807b02ce011c184835b09060eec20c801b08dd0006055802f0df20db40d9800d008a1f2c013803f01b60c240008015071201ac01084a1011500be01380450612037c06e8335005e1e8a013c309008a015402d80df066a02ac013402f815608943e582cd00ee0134021402d8022014c184823702b21e8c18e87cd059613d4061850704ad005e027808306b100162428001001e19da000c01f0002121c0028341013211dc00b842b011e020415780bd005a01a42c08058802f121c0028341002e061403c8788802f121c0028341013211e423b85890f5e015c0a880b507b5000600b802f087a005c23b87b5005e005c23b837102ca01040008148805f00bc00b8487000a11e411b80910f1a0abc1e1402f802e121c002847b08f211dc21580a5005e08dc001805f00ca0b34021803d00fa044404f804b00ce06ca01ec487000a005c23c842b08ee00bc11b805f00ca0b3400180a5007a010c242811b01260f1c05380bf00ed00be00b842b014a121423d815f021e05ac35680a30125005e2428477003e00bc21880171046024a00bc01f002e02d4224800f090a0054244848708f6106c030807309421a2433386830c8e01fc29381d880c3121400a84ad011900be00f8017016a003c2438005090a11ec11b8151059a106c06a80430f7a073a00bc01f090e001423c8477002e01bc11b807500ca0d4c20e802f00c21ada03ac477003e01bc3dd8487000a11e43d7874a80df11dc2188583083e1bfc3a04017890e001423d847908ee01bc00b84b50f76029c01980c301a9018600880e8807b11ec23c803d022a04340338351008601d40354059890e11e423b809d083e026405a80a900c2016203cc487016a003c00e80eb00f20eac33b809986c6001203cc38f0ced00de04c837709ee) (ReplayFast.packedGroup 4 0x340e7823b0a0e0b3436c800f801e005a00cc005001a073c00080110d26008c17b40118db201dc168813a800f000400681cf008a001c002869309fe110c1954007800a17dc349822d00da030c043858f070e085c20f83bb076a01743444001801a073c022801105a2106420d841504561f440038001000a003410f84a10a21004600681cf00320d6c1ab804f02aa004402380968033001400681cf008a00640248017068e1a7c01c4019829a1f2c114818902de108c23e802906b5005600681cf05a60c3c04d8359001e002e00583e8801f00143498347046e0cda005c2fd077e0534411816f044e1f340c4800a801302ac05a4005803600b400f800f000a007400c8008801f06f4002c00f000a00542528024802b003400a802b0942001201ac0150d2900c61e085a48053037c17e8006804b18ec01280290ce500be130805080530cbc32e401b801e00163bb87f5045e1dcc002876b09de00d431985e70c161a2409280290d2e006c34185f7086a00c43234029803a1dd2013c3c10161009600f802f0bbe00f42f980290c5607a400d866d0212003c33a8027000a113c38a84d1094e023427d80a104e20bd430181690d6a1014280866f0d520092014c00f0cea009c00280290ce21654016c4a7011900a601e85f3005e177c01f85c303de)) (q (ReplayFast.packedGroup 3 0x140008025094a1f8a000c00d039e00040558003008a020c0aa83c1000e10941c18031033e0b44017813b04fd001e00681cf00120002001c00d039e00040558003016a0fa2001c30f05a60efc00681cf000202ac053804300060d4c05a80d2800700340e78001014e0d241b58002800300340e7800105a60c3c00a8359094200d4042809b05a6002a000c005001a073c02280010452025c0a6804f00660d1c11b86988003003400084a1015900060028001001a073c0228693002e18cc00381f503da078c2e685f70c16004400c804f00e1001e002800d002e138400081cf000e09040658243059a009c00740178002) (q (ReplayFast.packedGroup 1 0xc00340058dee000e0018377097613dc1b087b3000a0ddc25d8037063e0a640744005800a0252003c0051019000e002869c8003000401080128003) (ReplayFast.packedGroup 0 0x80030dee001a001c281000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h61 h100 h107 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1414,Z2663,(R Z4067 u107 107)⟩,⟨Z469,Z1589,(R u121 Z2944 121),Z4147⟩,⟨(R u65 Z832 65),(R u120 Z2040 120),Z3563,(R u65 Z832 65)⟩,⟨(R u71 Z1150 71),Z2374,Z3962,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1468,(R Z2750 u125 125),Z4088⟩,⟨(R Z579 u108 108),(R u65 Z1685 65),(R u61 (R u57 Z3106 57) 61),(R Z579 u108 108)⟩,⟨Z897,(R u44 Z2224 44),Z3783,Z897⟩,⟨(R u121 Z1252 121),Z2465,(R Z3992 u100 100),(R u121 Z1252 121)⟩⟩,⟨⟨(R u70 Z279 70),Z1512,(R u120 Z2794 120),(R Z4107 u100 100)⟩,⟨(R u70 Z674 70),(R (R Z1796 u100 100) u107 107),(R (R Z3208 u125 125) u128 128),(R u70 Z674 70)⟩,⟨Z1002,(R u44 Z2241 44),Z3875,Z1002⟩,⟨(R (R Z1344 u25 25) u59 59),(R u121 Z2532 121),(R Z4022 u107 107),(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1562,(R u120 Z2891 120),(R Z4125 u107 107)⟩,⟨Z735,(R u70 Z1944 70),Z3271,Z735⟩,⟨(R u70 Z1091 70),Z2341,Z3924,(R u70 Z1091 70)⟩,⟨Z1381,(R (R Z2615 u49 49) u59 59),Z4040,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1418,(R u120 Z2684 120),Z4074⟩,⟨Z493,Z1624,(R u121 Z3029 121),Z4156⟩,⟨Z860,(R u121 Z2096 121),Z3570,Z860⟩,⟨(R u71 Z1156 71),Z2388,Z3970,(R u71 Z1156 71)⟩⟩,⟨⟨Z161,(R Z1479 u125 125),Z2758,(R Z4092 u107 107)⟩,⟨Z619,Z1724,(R u61 (R u57 Z3116 57) 61),Z619⟩,⟨Z935,(R u44 Z2228 44),Z3789,Z935⟩,⟨Z1269,(R Z2483 u108 108),Z4000,Z1269⟩⟩,⟨⟨(R u71 Z302 71),Z1517,Z2806,(R Z4112 u100 100)⟩,⟨Z682,Z1880,Z3255,Z682⟩,⟨Z1035,Z2306,Z3898,Z1035⟩,⟨Z1369,(R (R Z2563 u49 49) u58 58),Z4027,Z1369⟩⟩,⟨⟨(R u65 Z405 65),Z1569,(R u120 Z2901 120),(R Z4131 u107 107)⟩,⟨Z771,(R u70 Z1950 70),Z3280,Z771⟩,⟨(R u70 Z1099 70),Z2359,Z3934,(R u70 Z1099 70)⟩,⟨Z1386,Z2630,Z4047,Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1422,(R Z2697 u100 100),Z4079⟩,⟨(R Z524 u107 107),(R Z1638 u128 128),Z3052,Z4161⟩,⟨Z880,(R u121 Z2109 121),Z3579,Z880⟩,⟨(R u120 Z1196 120),Z2416,Z3977,(R u120 Z1196 120)⟩⟩,⟨⟨(R u70 Z271 70),Z1485,(R u120 Z2783 120),Z4099⟩,⟨(R Z628 u69 69),(R Z1741 u100 100),(R u61 (R u57 Z3123 57) 61),(R Z628 u69 69)⟩,⟨Z949,(R u44 Z2232 44),Z3859,Z949⟩,⟨Z1296,(R (R Z2487 u108 108) u128 128),Z4010,Z1296⟩⟩,⟨⟨(R u71 Z310 71),Z1526,(R u120 Z2835 120),Z4116⟩,⟨(R u71 Z720 71),Z1892,(R (R Z3259 u125 125) u128 128),(R u71 Z720 71)⟩,⟨Z1043,Z2317,Z3908,Z1043⟩,⟨Z1373,Z2579,Z4032,Z1373⟩⟩,⟨⟨Z450,Z1573,(R (R u120 Z2909 120) u128 128),Z4135⟩,⟨Z784,(R u71 Z1988 71),Z3335,Z784⟩,⟨Z1105,Z2363,Z3946,Z1105⟩,⟨Z1390,Z2647,(R Z4053 u107 107),Z1390⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1457,Z2738,Z4083⟩,⟨Z574,(R u65 Z1675 65),(R (R Z3100 u122 122) u128 128),Z574⟩,⟨Z889,(R (R Z2166 u108 108) u122 122),Z3775,Z889⟩,⟨Z1210,(R Z2430 u107 107),Z3984,Z1210⟩⟩,⟨⟨(R u70 Z275 70),Z1508,(R u120 Z2790 120),(R (R Z4103 u100 100) u107 107)⟩,⟨(R u70 Z667 70),(R Z1745 u100 100),Z3204,(R u70 Z667 70)⟩,⟨Z988,(R u44 Z2236 44),Z3864,Z988⟩,⟨(R Z1318 u122 122),(R u121 Z2523 121),Z4014,(R Z1318 u122 122)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1534,(R u120 Z2841 120),Z4121⟩,⟨(R u71 Z727 71),(R u70 Z1935 70),Z3265,(R u71 Z727 71)⟩,⟨(R Z1053 u69 69),(R Z2327 u125 125),(R Z3916 u100 100),(R Z1053 u69 69)⟩,⟨Z1377,(R Z2589 u122 122),(R Z4036 u100 100),Z1377⟩⟩,⟨⟨Z460,Z1579,(R u121 Z2937 121),Z4141⟩,⟨(R u65 Z821 65),(R u71 Z1999 71),Z3382,(R u65 Z821 65)⟩,⟨(R u71 Z1139 71),Z2368,Z3954,(R u71 Z1139 71)⟩,⟨Z1407,Z2655,Z4062,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1415,(R u120 Z2674 120),Z4068⟩,⟨Z472,Z1610,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4151⟩,⟨(R u65 Z834 65),(R u120 Z2045 120),Z3564,(R u65 Z834 65)⟩,⟨(R u71 Z1152 71),Z2377,Z3964,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1476 u125 125),(R Z2751 u125 125),Z4089⟩,⟨Z610,Z1687,(R u61 (R u57 Z3110 57) 61),Z610⟩,⟨Z905,(R u44 Z2225 44),Z3784,Z905⟩,⟨(R u121 Z1255 121),Z2470,Z3994,(R u121 Z1255 121)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1513,Z2796,(R Z4108 u100 100)⟩,⟨(R u70 Z676 70),(R (R Z1797 u100 100) u107 107),(R (R Z3209 u122 122) u125 125),(R u70 Z676 70)⟩,⟨Z1003,(R u44 Z2242 44),Z3876,Z1003⟩,⟨(R (R Z1345 u25 25) u59 59),Z2537,Z4023,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1563,(R u120 Z2892 120),(R Z4126 u107 107)⟩,⟨Z739,(R u70 Z1946 70),Z3274,Z739⟩,⟨(R u70 Z1093 70),Z2356,Z3926,(R u70 Z1093 70)⟩,⟨Z1382,(R (R Z2616 u49 49) u59 59),Z4041,Z1382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1419,(R u120 Z2686 120),Z4075⟩,⟨Z503,(R Z1635 u128 128),(R u121 Z3036 121),Z4157⟩,⟨Z873,(R u121 Z2098 121),Z3572,Z873⟩,⟨Z1158,Z2410,Z3974,Z1158⟩⟩,⟨⟨Z163,(R Z1480 u125 125),(R u120 Z2780 120),Z4093⟩,⟨Z622,Z1725,(R u61 (R u57 Z3117 57) 61),Z622⟩,⟨Z937,(R u44 Z2229 44),Z3792,Z937⟩,⟨(R (R Z1291 u25 25) u58 58),(R (R Z2484 u108 108) u128 128),Z4002,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z303 71),Z1522,Z2817,(R Z4113 u107 107)⟩,⟨(R u7 Z703 7),Z1883,Z3256,(R u7 Z703 7)⟩,⟨Z1037,Z2309,Z3902,Z1037⟩,⟨Z1370,(R (R Z2565 u49 49) u58 58),Z4029,Z1370⟩⟩,⟨⟨Z417,Z1570,(R u120 Z2904 120),Z4132⟩,⟨Z772,(R u70 Z1951 70),Z3283,Z772⟩,⟨(R u70 Z1100 70),Z2360,Z3936,(R u70 Z1100 70)⟩,⟨Z1387,Z2643,Z4048,Z1387⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1423,Z2700,(R Z4080 u107 107)⟩,⟨(R Z526 u107 107),(R Z1639 u128 128),(R (R Z3074 u58 58) u59 59),Z4165⟩,⟨Z882,Z2117,Z3598,Z882⟩,⟨(R u120 Z1198 120),Z2418,Z3978,(R u120 Z1198 120)⟩⟩,⟨⟨(R u70 Z272 70),Z1488,Z2784,Z4100⟩,⟨(R u6 Z650 6),(R Z1742 u100 100),(R u61 (R u57 Z3124 57) 61),(R u6 Z650 6)⟩,⟨Z950,(R u44 Z2233 44),Z3860,Z950⟩,⟨Z1306,(R u121 Z2516 121),Z4011,Z1306⟩⟩,⟨⟨(R u71 Z311 71),Z1528,(R u120 Z2836 120),Z4117⟩,⟨(R u71 Z721 71),Z1895,(R (R Z3260 u125 125) u128 128),(R u71 Z721 71)⟩,⟨Z1045,(R Z2323 u125 125),Z3910,Z1045⟩,⟨Z1374,Z2580,Z4033,Z1374⟩⟩,⟨⟨Z451,Z1575,(R (R u120 Z2910 120) u128 128),Z4137⟩,⟨Z786,(R u71 Z1991 71),Z3339,Z786⟩,⟨(R u7 Z1120 7),Z2365,Z3948,(R u7 Z1120 7)⟩,⟨Z1393,Z2649,Z4054,Z1393⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1460,Z2742,Z4084⟩,⟨(R Z575 u108 108),(R u65 Z1676 65),(R (R (R Z3101 u108 108) u122 122) u128 128),(R Z575 u108 108)⟩,⟨Z892,(R (R Z2167 u108 108) u122 122),Z3776,Z892⟩,⟨(R u121 Z1246 121),(R Z2433 u107 107),Z3986,(R u121 Z1246 121)⟩⟩,⟨⟨(R u70 Z276 70),Z1509,(R u120 Z2791 120),(R Z4104 u100 100)⟩,⟨(R u70 Z668 70),Z1754,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z668 70)⟩,⟨Z998,(R u44 Z2237 44),Z3866,Z998⟩,⟨(R Z1319 u122 122),(R u121 Z2525 121),Z4018,(R Z1319 u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1535,Z2847,Z4122⟩,⟨(R u71 Z729 71),(R u70 Z1938 70),Z3267,(R u71 Z729 71)⟩,⟨(R u6 Z1071 6),(R Z2328 u125 125),Z3918,(R u6 Z1071 6)⟩,⟨Z1378,(R Z2591 u122 122),Z4037,Z1378⟩⟩,⟨⟨Z463,Z1581,(R u121 Z2938 121),Z4144⟩,⟨(R u65 Z824 65),(R u71 Z2000 71),Z3508,(R u65 Z824 65)⟩,⟨(R u71 Z1142 71),Z2369,(R Z3956 u100 100),(R u71 Z1142 71)⟩,⟨Z1408,Z2656,Z4063,Z1408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1416,(R u120 Z2678 120),Z4069⟩,⟨Z474,Z1614,(R u121 Z3026 121),Z4152⟩,⟨Z840,(R u120 Z2051 120),Z3566,Z840⟩,⟨(R u71 Z1153 71),Z2379,Z3966,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1477 u125 125),(R Z2752 u125 125),(R Z4090 u100 100)⟩,⟨Z613,Z1693,(R u61 (R u57 Z3111 57) 61),Z613⟩,⟨Z907,(R u44 Z2226 44),Z3786,Z907⟩,⟨(R u121 Z1260 121),Z2476,(R Z3996 u107 107),(R u121 Z1260 121)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1514,Z2797,(R Z4110 u100 100)⟩,⟨(R u70 Z677 70),Z1803,Z3211,(R u70 Z677 70)⟩,⟨Z1032,(R u44 Z2243 44),Z3881,Z1032⟩,⟨(R (R Z1346 u25 25) u59 59),Z2541,Z4024,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z396 65),Z1564,(R u120 Z2897 120),(R Z4129 u107 107)⟩,⟨Z758,(R u70 Z1947 70),Z3276,Z758⟩,⟨(R u70 Z1095 70),Z2357,Z3928,(R u70 Z1095 70)⟩,⟨Z1383,(R (R Z2618 u49 49) u59 59),Z4045,Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1420,Z2688,Z4076⟩,⟨Z506,(R Z1636 u128 128),(R u121 Z3038 121),Z4159⟩,⟨Z875,(R u121 Z2100 121),Z3574,Z875⟩,⟨Z1163,Z2411,Z3975,Z1163⟩⟩,⟨⟨(R Z189 u100 100),Z1481,(R u120 Z2781 120),Z4094⟩,⟨Z625,Z1727,(R u61 (R u57 Z3118 57) 61),Z625⟩,⟨Z947,(R u44 Z2230 44),Z3830,Z947⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2485 u128 128),Z4004,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z308 71),Z1523,(R u120 Z2833 120),Z4114⟩,⟨(R u71 Z714 71),Z1886,Z3257,(R u71 Z714 71)⟩,⟨Z1039,Z2311,Z3904,Z1039⟩,⟨Z1371,Z2570,Z4030,Z1371⟩⟩,⟨⟨Z421,Z1571,(R (R u120 Z2906 120) u128 128),Z4133⟩,⟨Z775,Z1952,Z3331,Z775⟩,⟨(R u70 Z1102 70),Z2361,Z3938,(R u70 Z1102 70)⟩,⟨Z1388,Z2645,Z4050,Z1388⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1428,Z2729,Z4081⟩,⟨Z527,(R u65 Z1670 65),Z3087,Z4166⟩,⟨Z884,Z2161,Z3616,Z884⟩,⟨(R u120 Z1202 120),Z2422,Z3980,(R u120 Z1202 120)⟩⟩,⟨⟨(R u70 Z273 70),Z1494,Z2787,Z4101⟩,⟨(R u70 Z661 70),(R Z1743 u100 100),Z3158,(R u70 Z661 70)⟩,⟨Z973,(R u44 Z2234 44),Z3861,Z973⟩,⟨Z1307,(R u121 Z2519 121),Z4012,Z1307⟩⟩,⟨⟨(R u71 Z312 71),Z1531,(R u120 Z2837 120),Z4118⟩,⟨(R u71 Z723 71),(R Z1900 u69 69),(R (R Z3261 u125 125) u128 128),(R u71 Z723 71)⟩,⟨Z1048,(R Z2325 u125 125),Z3912,Z1048⟩,⟨Z1375,Z2583,Z4034,Z1375⟩⟩,⟨⟨Z454,Z1576,(R (R u120 Z2911 120) u128 128),Z4138⟩,⟨Z787,(R u71 Z1993 71),Z3341,Z787⟩,⟨(R u7 Z1129 7),Z2366,Z3950,(R u7 Z1129 7)⟩,⟨Z1394,Z2650,Z4060,Z1394⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1462,(R Z2747 u125 125),Z4085⟩,⟨(R Z577 u108 108),(R u65 Z1682 65),(R (R Z3102 u108 108) u122 122),(R Z577 u108 108)⟩,⟨Z894,(R Z2168 u122 122),Z3778,Z894⟩,⟨(R u121 Z1249 121),(R Z2434 u107 107),Z3988,(R u121 Z1249 121)⟩⟩,⟨⟨(R u70 Z277 70),Z1510,(R u120 Z2792 120),(R Z4105 u100 100)⟩,⟨(R u70 Z670 70),Z1763,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z670 70)⟩,⟨Z1000,(R u44 Z2238 44),Z3873,Z1000⟩,⟨(R Z1320 u122 122),(R u121 Z2529 121),(R Z4020 u100 100),(R Z1320 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1541,Z2858,(R Z4123 u107 107)⟩,⟨(R u71 Z730 71),(R u70 Z1940 70),Z3268,(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),Z2329,(R Z3920 u107 107),(R u70 Z1086 70)⟩,⟨Z1379,(R Z2592 u122 122),(R Z4038 u107 107),Z1379⟩⟩,⟨⟨Z466,Z1584,(R u121 Z2942 121),Z4145⟩,⟨(R u65 Z828 65),(R u71 Z2004 71),Z3512,(R u65 Z828 65)⟩,⟨(R u71 Z1144 71),Z2371,Z3958,(R u71 Z1144 71)⟩,⟨Z1410,Z2657,(R Z4065 u100 100),Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1417,(R u120 Z2680 120),Z4070⟩,⟨Z484,Z1621,(R u121 Z3027 121),Z4155⟩,⟨Z845,(R Z2059 u100 100),Z3568,Z845⟩,⟨(R u71 Z1155 71),Z2381,Z3968,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1478 u125 125),Z2753,Z4091⟩,⟨Z616,Z1707,(R u61 (R u57 Z3112 57) 61),Z616⟩,⟨Z925,(R u44 Z2227 44),Z3787,Z925⟩,⟨(R u121 Z1261 121),(R (R Z2482 u108 108) u128 128),Z3998,(R u121 Z1261 121)⟩⟩,⟨⟨(R u71 Z301 71),Z1516,Z2804,(R Z4111 u100 100)⟩,⟨(R u70 Z679 70),(R u44 Z1814 44),(R Z3236 u59 59),(R u70 Z679 70)⟩,⟨Z1034,Z2304,Z3883,Z1034⟩,⟨Z1366,(R (R Z2562 u49 49) u58 58),Z4026,Z1366⟩⟩,⟨⟨(R u65 Z399 65),Z1567,(R u120 Z2898 120),(R Z4130 u107 107)⟩,⟨Z769,(R u70 Z1949 70),Z3277,Z769⟩,⟨(R u70 Z1097 70),Z2358,Z3930,(R u70 Z1097 70)⟩,⟨Z1384,Z2625,Z4046,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1421,(R u120 Z2691 120),(R Z4078 u100 100)⟩,⟨(R Z522 u107 107),(R Z1637 u128 128),(R Z3050 u107 107),Z4160⟩,⟨Z878,(R u121 Z2107 121),Z3577,Z878⟩,⟨(R u120 Z1193 120),Z2412,Z3976,(R u120 Z1193 120)⟩⟩,⟨⟨(R Z190 u100 100),Z1482,(R u120 Z2782 120),Z4095⟩,⟨(R Z627 u69 69),Z1736,(R u61 (R u57 Z3122 57) 61),(R Z627 u69 69)⟩,⟨Z948,(R u44 Z2231 44),Z3858,Z948⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z2486 u108 108) u128 128),Z4006,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u71 Z309 71),Z1525,(R u120 Z2834 120),Z4115⟩,⟨(R u71 Z717 71),Z1889,(R (R Z3258 u125 125) u128 128),(R u71 Z717 71)⟩,⟨Z1041,Z2315,Z3906,Z1041⟩,⟨Z1372,Z2573,Z4031,Z1372⟩⟩,⟨⟨Z437,Z1572,(R (R u120 Z2907 120) u128 128),Z4134⟩,⟨Z781,(R u7 Z1977 7),Z3333,Z781⟩,⟨(R u70 Z1103 70),Z2362,Z3944,(R u70 Z1103 70)⟩,⟨Z1389,Z2646,Z4052,Z1389⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1456,Z2736,Z4082⟩,⟨(R u44 Z534 44),(R u65 Z1673 65),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4167⟩,⟨Z886,(R (R Z2164 u108 108) u122 122),Z3620,Z886⟩,⟨(R u120 Z1204 120),Z2424,Z3982,(R u120 Z1204 120)⟩⟩,⟨⟨(R u70 Z274 70),Z1505,Z2788,(R Z4102 u100 100)⟩,⟨(R u70 Z664 70),Z1744,(R Z3184 u58 58),(R u70 Z664 70)⟩,⟨Z975,(R u44 Z2235 44),Z3862,Z975⟩,⟨(R Z1317 u122 122),(R u121 Z2522 121),Z4013,(R Z1317 u122 122)⟩⟩,⟨⟨(R u71 Z313 71),Z1533,(R u120 Z2840 120),Z4120⟩,⟨(R u71 Z726 71),(R Z1901 u69 69),(R Z3263 u125 125),(R u71 Z726 71)⟩,⟨(R Z1051 u69 69),(R Z2326 u125 125),Z3914,(R Z1051 u69 69)⟩,⟨Z1376,(R Z2588 u122 122),Z4035,Z1376⟩⟩,⟨⟨Z457,Z1578,(R u121 Z2936 121),Z4139⟩,⟨Z789,(R u71 Z1994 71),Z3351,Z789⟩,⟨(R u7 Z1130 7),Z2367,Z3952,(R u7 Z1130 7)⟩,⟨Z1405,Z2651,Z4061,Z1405⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1466,(R Z2748 u125 125),Z4087⟩,⟨(R Z578 u108 108),(R u65 Z1684 65),(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z578 u108 108)⟩,⟨Z895,(R (R Z2169 u108 108) u122 122),Z3780,Z895⟩,⟨(R u121 Z1251 121),Z2463,Z3990,(R u121 Z1251 121)⟩⟩,⟨⟨(R u70 Z278 70),Z1511,(R u120 Z2793 120),(R Z4106 u100 100)⟩,⟨(R u70 Z673 70),(R (R Z1794 u100 100) u107 107),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z673 70)⟩,⟨Z1001,(R u44 Z2240 44),Z3874,Z1001⟩,⟨(R Z1321 u122 122),(R u121 Z2531 121),Z4021,(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1561,(R u120 Z2886 120),(R Z4124 u107 107)⟩,⟨(R u71 Z732 71),(R u70 Z1941 70),Z3270,(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),Z2332,Z3922,(R u70 Z1089 70)⟩,⟨Z1380,(R Z2593 u122 122),Z4039,Z1380⟩⟩,⟨⟨Z468,Z1585,(R u121 Z2943 121),Z4146⟩,⟨(R u65 Z830 65),Z2005,Z3515,(R u65 Z830 65)⟩,⟨(R u71 Z1146 71),Z2372,(R Z3960 u107 107),(R u71 Z1146 71)⟩,⟨Z1411,Z2662,Z4066,Z1411⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
