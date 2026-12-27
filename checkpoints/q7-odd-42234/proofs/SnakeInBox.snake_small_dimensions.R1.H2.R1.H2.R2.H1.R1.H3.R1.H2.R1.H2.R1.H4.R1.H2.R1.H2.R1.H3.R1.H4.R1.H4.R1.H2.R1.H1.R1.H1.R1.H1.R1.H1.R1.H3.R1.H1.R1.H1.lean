import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1852785 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16712130791) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 1105925) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665325) (lf 104576584825607806998102042)) (node (node (lf 1695879) (lf 141304358969537) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 15436144742) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 53332689952801)) (node (node (lf 819742003801809030) (lf 3457321) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8855301943827497287824) (lf 136350717116456) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 43435877294147) (lf 57731273498665)) (node (node (lf 6375858207) (lf 3440987) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 119860995244116) (lf 35737953443865) (lf 35737953443865)) (lf 6107603027) (lf 1957999))) (node (node (node (lf 73733) (lf 8523849851) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 12885991488) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 53332555816989)) (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 12885426193) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 15504007363)) (node (node (lf 50031738740763) (lf 3506485) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 139650057355316) (lf 12550824099) (lf 12550824099)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 53330676293657) (lf 3424613) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280873) (lf 14630518874) (lf 136901614280873) (lf 136901614280873)) (lf 5704933397) (lf 17114718439))) (node (node (node (lf 1630343) (lf 141304224653501) (lf 1630343) (lf 1630343)) (node (lf 31339370061863) (lf 16107217008) (lf 31339370061863) (lf 31339370061863)) (lf 96114251527134608856825886) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3211535) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 16643981329) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 130307766132901)) (node (node (lf 981886983818403986) (lf 3408193) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 16040681643)) (node (node (lf 6644097059) (lf 3482023) (lf 6644097059) (lf 6644097059)) (node (lf 105016045559963) (lf 138553766936676) (lf 105016045559963) (lf 105016045559963)) (lf 5839052823) (lf 13577312604388730732592))) (node (node (node (lf 1286277) (lf 141304358953151) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 12483354682) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833759) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 3195163) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 131951596797976) (lf 35737416605737) (lf 35737416605737)) (lf 56630687883331) (lf 13208364209916567371814)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 126456722931776) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 13429788191944442740780)) (node (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 6510256153) (lf 9445818463007429755056)))) (node (node (node (node (lf 9518817198302440767492) (lf 16577781943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 1187973) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021021) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 141304224686273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 16644104312) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 1859683)) (node (node (lf 13745439023113) (lf 3244331) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 102266661453876) (lf 3557187619) (lf 3557187619)) (lf 1486230763086635074) (lf 66527500754985)) (node (node (lf 14966595743) (lf 3342685) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 131955623329876) (lf 106115288719541) (lf 106115288719541)) (lf 5839151171) (lf 69826572574799))) (node (node (node (lf 1122437) (lf 8523833403) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 14228168788) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 53332555767885)) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 14227767313) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 1876069)) (node (node (lf 87421711769747) (lf 3424567) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 116560447045686) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 3408231) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (lf 51132995510293) (lf 17114718383))) (node (node (node (lf 684626317392527492) (lf 140754468831420) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678582308) (lf 17046683653) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405471) (lf 995415378645057692)) (node (node (lf 46732801155093) (lf 3326223) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 92369177608216) (lf 16040468655) (lf 16040468655)) (lf 125908377247941) (lf 1062977070778040484)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 125356808634426) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 130857723052202)) (node (node (lf 11476967587) (lf 3473779) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276715) (lf 138553901154406) (lf 105015911276715) (lf 105015911276715)) (lf 6510272597) (lf 141303419363561))) (node (node (node (lf 1679533) (lf 140204310388927) (lf 1679533) (lf 1679533)) (node (lf 32438747504683) (lf 1105992) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751483038) (lf 69825364418591)) (node (node (lf 30238247673875) (lf 3211553) (lf 30238247673875) (lf 30238247673875)) (node (lf 91880723694654925561987088) (lf 98967321215016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007486173379) (lf 128108608643239)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 139650862661696) (lf 66524279136309) (lf 66524279136309)) (lf 62127843434569) (lf 16175177901)) (node (node (lf 88255274378863047984037892) (lf 3441021) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221977645) (lf 8120967241) (lf 811091)))) (node (node (node (node (lf 1204359) (lf 141303956299961) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 11275378728) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 999920078253867162)) (node (node (lf 663569) (lf 1157564758855909568) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 10200743953) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 101715094446217) (lf 3178801) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405331) (lf 12080300084) (lf 3691405331) (lf 3691405331)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 14630469718) (lf 106115288719513) (lf 106115288719513)) (lf 102157552558725185994768402) (lf 13503584176538181550126))) (node (node (node (lf 1105927) (lf 68726792364093) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 14630821978) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956087) (lf 68725987057693)) (node (node (lf 14161191059) (lf 3227913) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 120407060603027) (lf 3359035) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 125356540198966) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 1080992019110461608)) (node (node (lf 864779649745617040) (lf 3309933) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9150449853405433594008) (lf 15435874400) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 121510330671253) (lf 1974385))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 10200743943) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117039) (lf 53332690034775)) (node (node (lf 86321931657363) (lf 3195157) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 105563317338136) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 4093911069) (lf 3195205) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091751) (lf 138550948364346) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 12013854883) (lf 3375481) (lf 12013854883) (lf 12013854883)) (node (lf 855787295844221098) (lf 139654083887216) (lf 855787295844221098) (lf 855787295844221098)) (lf 6510272585) (lf 132507057856689))) (node (node (node (lf 647185) (lf 1153061708850118846) (lf 647185) (lf 647185)) (node (lf 11745468587) (lf 1106006) (lf 11745468587) (lf 11745468587)) (lf 35738356260921) (lf 139652943790286)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 11274879016) (lf 132504104607919) (lf 132504104607919)) (lf 126457663250566) (lf 9076870068535266394310)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 786504) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192777) (lf 16980484301)) (node (node (lf 125905424130211) (lf 3359103) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311901) (lf 1794139) (lf 2023651)))) (node (node (node (node (lf 1597587) (lf 1153058410315186360) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 12214902838) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808194401697964) (lf 1810525)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 1876195)) (node (node (lf 828750302635278472) (lf 3375413) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 1318945) (lf 3228003) (lf 1318945) (lf 1318945)) (node (lf 106115288703145) (lf 16107044950) (lf 106115288703145) (lf 106115288703145)) (lf 14698569923) (lf 16175194287))) (node (node (node (lf 581639) (lf 14020088513050138345532) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 15301910628) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 105181121531399715324264476)) (node (node (lf 12013756563) (lf 3260685) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 15301640209) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 128108474425541)) (node (node (lf 120409073901723) (lf 3309885) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 138550679928886) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 15906660523)) (node (node (lf 2885984291) (lf 3375473) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550600218) (lf 17046683744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 990909030104334484) (lf 13577312605488510992464))) (node (node (node (lf 630829) (lf 14093884496544365527102) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 12080701492) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866551) (lf 69825498701911)) (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3227975) (lf 10805813403) (lf 10805813403)) (node (lf 9076653869361651925142) (lf 12885606464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 5839069209) (lf 9445818464107210014896))) (node (node (node (lf 1302673) (lf 141304359002361) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 1106016) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 6510338141)) (node (node (lf 100615985504407) (lf 3227943) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607913) (lf 11275075624) (lf 132504104607913) (lf 132504104607913)) (lf 5436416069) (lf 1908841)) (node (node (lf 2080595991) (lf 3178841) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542169) (lf 16643981384) (lf 35737953542169) (lf 35737953542169)) (lf 114912791199888) (lf 139104396091565)) (node (node (lf 99517413531813) (lf 3473791) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 104576584825608357357961290) (lf 1859763))))) (node (node (node (node (node (lf 286739) (lf 16712130743) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 1089543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665309) (lf 122610379350227)) (node (node (lf 1433759) (lf 141304358904001) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 16107044871) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 6510321745)) (node (node (lf 819742003734659206) (lf 3522857) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 138549740404776) (lf 1466419) (lf 1466419)) (lf 50033081294923) (lf 66528037642343)) (node (node (lf 10805829787) (lf 3490139) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023593) (lf 14227865684) (lf 66524816023593) (lf 66524816023593)) (lf 5704933443) (lf 69826572574823))) (node (node (node (lf 172037) (lf 8389615707) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 589829) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 68725718605909)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 12886089792) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 15504007331)) (node (node (lf 50031738707987) (lf 3522869) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 87045020344130017658339344) (lf 3457381) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280857) (lf 125358956118106) (lf 136901614280857) (lf 136901614280857)) (lf 51132995624981) (lf 16040911055))) (node (node (node (lf 1122313) (lf 141304224522429) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 16643981317) (lf 31339370061861) (lf 31339370061861)) (lf 96114251522628260181950494) (lf 139103053766813)) (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 16644186232) (lf 11879702699) (lf 11879702699)) (lf 97926681115943859833552900) (lf 128108474179749)) (node (node (lf 981886983952621714) (lf 3440961) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93694038668630720082395158) (lf 12482953274) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5436465227) (lf 15235375275)) (node (node (lf 3422904355) (lf 3359091) (lf 3422904355) (lf 3422904355)) (node (lf 103916399648939) (lf 139653278580836) (lf 103916399648939) (lf 103916399648939)) (lf 52232641470535) (lf 132507192107241))) (node (node (node (lf 1679493) (lf 141304358887647) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 12885426183) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 52232909938719)) (node (node (lf 6641530511650192507012) (lf 3244315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 136349643374616) (lf 62125695672361) (lf 62125695672361)) (lf 56630687948871) (lf 108202919607636519910162470)) (node (node (lf 12684894365) (lf 3342667) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558581) (lf 131954281152576) (lf 35737953558581) (lf 35737953558581)) (lf 16040714439) (lf 16175177957)) (node (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 8120868937) (lf 1007715)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 10200743941) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 122610245066955)) (node (node (lf 139273) (lf 141303956250817) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 6913040483)) (node (node (lf 1677910037) (lf 3260715) (lf 1677910037) (lf 1677910037)) (node (lf 3557187603) (lf 105565196386356) (lf 3557187603) (lf 3557187603)) (lf 13893214411) (lf 57731273269289)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 136353669906516) (lf 101717107974313) (lf 101717107974313)) (lf 5839151123) (lf 69826572574767))) (node (node (node (lf 1220741) (lf 8255135803) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 704517) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 68725987057749)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 14228267092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161600707) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3473719) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 12214517814) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 132506789388457)) (node (node (lf 106113677893785) (lf 3424615) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614182553) (lf 138553095848026) (lf 136901614182553) (lf 136901614182553)) (lf 12544200348022960848916) (lf 140203773452495))) (node (node (node (lf 756683911430455428) (lf 140754468700348) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89464347790445215167578120) (lf 17046741118) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117051) (lf 1135028616763637916)) (node (node (lf 46732801187861) (lf 3358995) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 98966247473176) (lf 11745452199) (lf 11745452199)) (lf 954875284410613892) (lf 1044961022799544484)) (node (node (lf 4093878299) (lf 3359043) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 126456320278586) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731147) (lf 129757540335786)) (node (node (lf 12013838499) (lf 3506547) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (lf 5839167561) (lf 132507192074417))) (node (node (node (lf 918828892453732484) (lf 140204310257855) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 14227767303) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588483047582) (lf 105784551419033653416149022)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494582086001678942224) (lf 100066832859176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113263053914246) (lf 135805726957799)) (node (node (lf 14832607389) (lf 3211601) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 14227767368) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192783) (lf 16980484325)) (node (node (lf 88255274414894044026257412) (lf 3473789) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738221977629) (lf 6510157849) (lf 811059)))) (node (node (node (node (lf 1335431) (lf 136905775456441) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 12080021509) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 999920078253801626)) (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 10201735192) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 6913024035)) (node (node (lf 720660063086346376) (lf 3211569) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (lf 13893198019) (lf 66527500738601)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 786518) (lf 136902151184567) (lf 136902151184567)) (lf 14698586323) (lf 16175194343))) (node (node (node (lf 73735) (lf 1711436586065690716) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 786437) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956063) (lf 68725718556749)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 55530236715075) (lf 13134550210374361710628)) (node (node (lf 120409073885339) (lf 3391803) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 126456051843126) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 16040960203)) (node (node (lf 864779649611399312) (lf 3342701) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1531963) (lf 16107044960) (lf 1531963) (lf 1531963)) (lf 120960574963908) (lf 62129856946257))) (node (node (node (lf 237573) (lf 1720444884832075870) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 10201653272) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117023) (lf 53332690034767)) (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 10201137176) (lf 16040452263) (lf 16040452263)) (lf 1026937276964839556) (lf 61029942616163)) (node (node (lf 6241394717) (lf 3227973) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (lf 100949364644900102929465414) (lf 62129722662989)) (node (node (lf 15235080355) (lf 3408249) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844221082) (lf 138555109113976) (lf 855787295844221082) (lf 855787295844221082)) (lf 8120967255) (lf 141303419347153))) (node (node (node (lf 385055) (lf 1153061708849987774) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 14630469639) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568176) (lf 122610177917086)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 116559507521576) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 9076870068535266394278)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 15301640264) (lf 66524279136297) (lf 66524279136297)) (lf 101553310987325458780586000) (lf 16980484269)) (node (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 52233044189211) (lf 2023635)))) (node (node (node (node (lf 1597603) (lf 140754200477880) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 12482723845) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697948) (lf 53332555817045)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 12214255633) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 15369789635)) (node (node (lf 828750302635262088) (lf 3391797) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550856883) (lf 131953475846196) (lf 12550856883) (lf 12550856883)) (lf 1679437) (lf 62129453998121)) (node (node (lf 53330676293663) (lf 3260771) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703129) (lf 16643981398) (lf 106115288703129) (lf 106115288703129)) (lf 14698569875) (lf 132507192058031))) (node (node (node (lf 1122439) (lf 14020088513050138345532) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 15435874309) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 121510733455565)) (node (node (lf 14161240211) (lf 3293453) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 15302008932) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 128108474425509)) (node (node (lf 120409073868947) (lf 3277119) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 139650191573046) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 15906463915)) (node (node (lf 3422855203) (lf 3408241) (lf 3422855203) (lf 3422855203)) (node (lf 94905178115550791936065562) (lf 126459138850916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 120960574849172) (lf 13577312605488510992432))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 12214255623) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 10201333784) (lf 35737416622121) (lf 35737416622121)) (lf 47834058006599) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3342663) (lf 10537361557) (lf 10537361557)) (node (lf 9076626847213796245654) (lf 119859653066816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13893198023) (lf 68726792429645)) (node (node (lf 29139809902627) (lf 3506553) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 8120885273) (lf 8892402629997261095088))) (node (node (node (lf 1695889) (lf 141304359002353) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 15301640199) (lf 11745452195) (lf 11745452195)) (lf 11806208974138999439392) (lf 53332690051153)) (node (node (lf 100615985488019) (lf 3375401) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084346957107568115856) (lf 125355600674856) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120437257) (lf 62129454243941)) (node (node (lf 4228112411) (lf 3277145) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023605) (lf 16912449608) (lf 66524816023605) (lf 66524816023605)) (lf 131955422757008) (lf 139104127590605)) (node (node (lf 125905692598437) (lf 3506559) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 104575551798932480008470554) (lf 1728691))))) (node (node (node (node (node (lf 548883) (lf 17114783975) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 1106053) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021045) (lf 122610379350219)) (node (node (lf 1695903) (lf 141304224751857) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 16107233392) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 53332555735073)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 139649252048936) (lf 3691421747) (lf 3691421747)) (lf 50032947060803) (lf 62129454243913)) (node (node (lf 10805829783) (lf 3178845) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023577) (lf 125358553464916) (lf 66524816023577) (lf 66524816023577)) (lf 5704933395) (lf 62129856897103))) (node (node (node (lf 303109) (lf 8389615675) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 1089608) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 68725718605901)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 589841) (lf 12684992677) (lf 12684992677)) (lf 14161584323) (lf 1859779)) (node (node (lf 10404224882845128286226) (lf 3359031) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 105565330604086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 87046200935750735069642768) (lf 3539301) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288604825) (lf 126458467762266) (lf 106115288604825) (lf 106115288604825)) (lf 6241820741) (lf 16040911023))) (node (node (node (lf 40134926082057) (lf 139104127525053) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 16644087928) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405495) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 17046683665) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 130307497435301)) (node (node (lf 1286173) (lf 3473729) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 119859250413626) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 130857723248842)) (node (node (lf 6644129827) (lf 3391859) (lf 6644129827) (lf 6644129827)) (node (lf 103916399648923) (lf 131956831289446) (lf 103916399648923) (lf 103916399648923)) (lf 52232641372183) (lf 141303419363565))) (node (node (node (lf 1417373) (lf 141304358887615) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 12886007872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751548590) (lf 69825364451407)) (node (node (lf 7822122132367603810436) (lf 3277083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 138548666662936) (lf 62126769446957) (lf 62126769446957)) (lf 98530627489893313900199942) (lf 13208337187768711561254)) (node (node (lf 14832378013) (lf 3391821) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813353) (lf 136352327729216) (lf 31339772813353) (lf 31339772813353)) (lf 16040845519) (lf 16980517101)) (node (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 5704851481) (lf 1007699)))) (node (node (node (node (lf 1335429) (lf 206716307046456) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 10201636888) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138589) (lf 122610245001371)) (node (node (lf 270353) (lf 1157564759124410608) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 17046683655) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 6778806339)) (node (node (lf 2214797335) (lf 3309867) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 12080185396) (lf 3959873587) (lf 3959873587)) (lf 13758980291) (lf 66528037642341)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 138552693194836) (lf 101717107974297) (lf 101717107974297)) (lf 6107586627) (lf 69826438291535))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 1089622) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211759) (lf 53332555767837)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 704529) (lf 1433647) (lf 1433647)) (lf 14161633475) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3522871) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 119858981978166) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 136904835899561)) (node (node (lf 725166411895472272) (lf 3457383) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 7084382990303170461848) (lf 139652607492186) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510330785989) (lf 140203773452463))) (node (node (node (lf 237585) (lf 139104060407996) (lf 237585) (lf 237585)) (node (lf 89464347826474012186542088) (lf 139271) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691372703) (lf 1135028616360984732)) (node (node (lf 83417800140907063963435012) (lf 3490067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 100065759117336) (lf 12819226795) (lf 12819226795)) (lf 1026932878448541828) (lf 1062975421309026468)) (node (node (lf 6241361947) (lf 3391811) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579116744491030) (lf 131953878499386) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989319) (lf 130857051963562)) (node (node (lf 15235063971) (lf 3539315) (lf 15235063971) (lf 15235063971)) (node (lf 105015911211163) (lf 136355548954736) (lf 105015911211163) (lf 105015911211163)) (lf 8120885333) (lf 141303419347177))) (node (node (node (lf 253969) (lf 140203773386943) (lf 253969) (lf 253969)) (node (lf 1342097980676988962) (lf 14228185172) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371806279240076607646) (lf 140202699612367)) (node (node (lf 30238650343447) (lf 3178789) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526761) (lf 102265856147496) (lf 97318524526761) (lf 97318524526761)) (lf 1035941177349128326) (lf 131407277777095)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 704584) (lf 35737953558553) (lf 35737953558553)) (lf 62127843418185) (lf 15906676941)) (node (node (lf 95119098552483) (lf 3506557) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311925) (lf 8120967193) (lf 679987)))) (node (node (node (node (lf 1597575) (lf 141303956185273) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 12080685108) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971869) (lf 990912328639266970)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 11274616849) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4765294659) (lf 13060754226330580041762)) (node (node (lf 828750302635278484) (lf 3260721) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550840499) (lf 12080382004) (lf 12550840499) (lf 12550840499)) (lf 14698537163) (lf 57731139051561)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 15301640278) (lf 136901614297257) (lf 136901614297257)) (lf 14295916739) (lf 17114734831))) (node (node (node (lf 188423) (lf 1711436586065690684) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 1089632) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 68725718556701)) (node (node (lf 12013723795) (lf 3195149) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 786449) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 13134568226422339960868)) (node (node (lf 102815008776339) (lf 3440955) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 131953610063926) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 16040960171)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (node (lf 94905178124558541550665770) (lf 16643981408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 120960574963860) (lf 62129856946225))) (node (node (node (lf 368669) (lf 1720444884832075838) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 11274616839) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309487) (lf 69825498701915)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 57731273482279)) (node (node (lf 6241361941) (lf 3342661) (lf 6241361941) (lf 6241361941)) (node (lf 7010591510958326464662) (lf 12885491776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 12013887651) (lf 3424633) (lf 12013887651) (lf 12013887651)) (node (lf 855787295844155546) (lf 139654620758136) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510272537) (lf 141303419314353))) (node (node (node (lf 647215) (lf 1153061708313116862) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 14630838362) (lf 11611234467) (lf 11611234467)) (lf 11806208975238779568160) (lf 139652943790238)) (node (node (lf 84022336846697872777953286) (lf 3162407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 11274993704) (lf 132503030833321) (lf 132503030833321)) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 15435874376) (lf 66524279136281) (lf 66524279136281)) (lf 101553901283135817486237712) (lf 139104396091621)) (node (node (lf 125905692565667) (lf 3408255) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 51133398278171) (lf 2023603)))) (node (node (node (node (lf 873787397950718084) (lf 136905708339384) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 12483338298) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401632412) (lf 53332555817037)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 12215001142) (lf 15906218155) (lf 15906218155)) (lf 6644392003) (lf 15369789603)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 136351522422836) (lf 12282388643) (lf 12282388643)) (lf 5436448843) (lf 66527500509225)) (node (node (lf 35736342732825) (lf 3375461) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184565) (lf 16912449622) (lf 136902151184565) (lf 136902151184565)) (lf 981901281160872082) (lf 140203907735759))) (node (node (node (lf 1237127) (lf 1711436585126035516) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 15436128358) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 139103053766869)) (node (node (lf 7748434236364146507923) (lf 3326221) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 15435874321) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 130307497681093)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 105565599039546) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 16040878283)) (node (node (lf 6644080675) (lf 3441009) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559987) (lf 131956697071716) (lf 105016045559987) (lf 105016045559987)) (lf 5839151127) (lf 13577312605488510795824))) (node (node (node (lf 1286289) (lf 14093884496544365527102) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 12214919222) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 125354526933016) (lf 62125695688745) (lf 62125695688745)) (lf 56630151028807) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3424585) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361651826838) (lf 12885688384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966972619) (lf 68726792429613)) (node (node (lf 55528894275619) (lf 3539321) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 6510256201) (lf 9445818464107209818288))) (node (node (node (lf 1302663) (lf 141304359002305) (lf 1302663) (lf 1302663)) (node (lf 12550791339) (lf 15301927012) (lf 12550791339) (lf 12550791339)) (lf 106115691421881) (lf 6510338129)) (node (node (lf 711652314142883974) (lf 3408169) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855234388183685070992) (lf 126455112319016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754491495030974873608) (lf 66527500755045)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 17046683720) (lf 31339638497305) (lf 31339638497305)) (lf 1728595) (lf 139104127590573)) (node (node (lf 125906229469349) (lf 3539327) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 104576584825608357357961242) (lf 135255098540210))))) (node (node (node (node (node (lf 548899) (lf 17114783927) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1089553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021037) (lf 122610379350171)) (node (node (lf 1695919) (lf 141304224751809) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 16643981319) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 12986944728738600452128)) (node (node (lf 18143619768341) (lf 3195179) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (lf 50033081278531) (lf 62129454243881)) (node (node (lf 12819112095) (lf 3277149) (lf 12819112095) (lf 12819112095)) (node (lf 94300641436780481776779288) (lf 126458065109076) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6107619411) (lf 62129856897071))) (node (node (node (lf 565253) (lf 8523833435) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 14227767301) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 68725718605853)) (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 1187912) (lf 15906218149) (lf 15906218149)) (lf 15235326147) (lf 1859747)) (node (node (lf 10404368998033204142098) (lf 3408183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 12214403126) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 88521357631641) (lf 3359079) (lf 88521357631641) (lf 88521357631641)) (node (lf 136902151184553) (lf 131956025983066) (lf 136902151184553) (lf 136902151184553)) (lf 5704818709) (lf 17114718415))) (node (node (node (lf 79791760533807327459983364) (lf 140754468831452) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 16912523388) (lf 57728185999397) (lf 57728185999397)) (lf 106115691405487) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 17046839422) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 1062977070778040516)) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 12483035194) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 130857723248810)) (node (node (lf 11208532131) (lf 3424627) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 136354877866086) (lf 103916399583387) (lf 103916399583387)) (lf 12617996332616565440534) (lf 132507192107185))) (node (node (node (lf 1679517) (lf 141304358756543) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 589831) (lf 1400875) (lf 1400875)) (lf 9371810785588751548574) (lf 69825364418639)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 139648178307096) (lf 62126769446953) (lf 62126769446953)) (lf 98531217785703672605851654) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3457359) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813337) (lf 138551351017536) (lf 31339772813337) (lf 31339772813337)) (lf 8781650092566125297862) (lf 16175177933)) (node (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860077) (lf 8120868889) (lf 1007667)))) (node (node (node (node (lf 1597573) (lf 141303956300009) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 11274616837) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472877) (lf 999920078253867210)) (node (node (lf 401425) (lf 1157564759124345024) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 17046757502) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 6778806307)) (node (node (lf 2214797333) (lf 3457325) (lf 2214797333) (lf 2214797333)) (node (lf 3691405347) (lf 116560312827956) (lf 3691405347) (lf 3691405347)) (lf 14698520779) (lf 62129454227529)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297269) (lf 139652204838996) (lf 136901614297269) (lf 136901614297269)) (lf 6107586579) (lf 69826438291503))) (node (node (node (lf 1613957) (lf 68727732019261) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 14630469637) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 68725987057741)) (node (node (lf 12013707411) (lf 3178761) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 1187926) (lf 3288719403) (lf 3288719403)) (lf 8338874188302428700867) (lf 13134568226422340206660)) (node (node (lf 102814874558611) (lf 3178809) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 12214599734) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 864779649745649808) (lf 3539303) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9150449853405433594024) (lf 15301640288) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 117112149942421) (lf 9372026984762097385646))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 1105937) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117047) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3178773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 102264782405656) (lf 16040452267) (lf 16040452267)) (lf 1026937276495052932) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3178821) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091763) (lf 136351925076026) (lf 105015777091763) (lf 105015777091763)) (lf 7449731143) (lf 1941613)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (lf 5839167513) (lf 132507057856721))) (node (node (node (lf 385041) (lf 1153061708850118878) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 704519) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3195173) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 105564391079976) (lf 132503030849705) (lf 132503030849705)) (lf 126457193447558) (lf 131407277777063)) (node (node (lf 1302559) (lf 3342675) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 14630469704) (lf 66524816023607) (lf 66524816023607)) (lf 62128917192781) (lf 15906676909)) (node (node (lf 99517145063587) (lf 3539325) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311917) (lf 12691900401952093700120) (lf 1666398938913718322)))) (node (node (node (node (lf 1335443) (lf 140754200477928) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 12214255621) (lf 56628540203047) (lf 56628540203047)) (lf 7084401006900703232156) (lf 999919527894007962)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 15504023779)) (node (node (lf 828746454143238280) (lf 3309873) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170915) (lf 125356405981236) (lf 12148170915) (lf 12148170915)) (lf 14698504387) (lf 66528037642313)) (node (node (lf 8191210140627843104918) (lf 3195235) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 15435874390) (lf 136901614297241) (lf 136901614297241)) (lf 14295916691) (lf 16175194319))) (node (node (node (lf 319495) (lf 1711436586065559612) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 15301640197) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 105180088500219139439820828)) (node (node (lf 14161207443) (lf 3244301) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 1187936) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 130307766132963)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 136351656640566) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 15906660555)) (node (node (lf 2617548835) (lf 3342703) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550665754) (lf 16912449632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 117112082825364) (lf 62129856913489))) (node (node (node (lf 630813) (lf 1720444884831944766) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 11275395112) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309471) (lf 53332690034719)) (node (node (lf 117108525670547) (lf 3162391) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 10201251864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 43435608825923) (lf 61029808365639)) (node (node (lf 6241624093) (lf 3211591) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361651925158) (lf 116561118134336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966989007) (lf 68727060930637)) (node (node (lf 8338730055520019054755) (lf 3449251) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 846779546229620890) (lf 139654889193596) (lf 846779546229620890) (lf 846779546229620890)) (lf 8120885321) (lf 9445818464107210014928))) (node (node (node (lf 9961593105864873607174) (lf 1148553160883421374) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12550774955) (lf 786439) (lf 12550774955) (lf 12550774955)) (lf 11806208975238779502624) (lf 139652943691934)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 119858042454056) (lf 132504104607917) (lf 132504104607917)) (lf 5436416071) (lf 9076870067985174806694)) (node (node (lf 6375612447) (lf 3424599) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 16107044936) (lf 35737953542185) (lf 35737953542185)) (lf 132505178595533) (lf 139104396091597)) (node (node (lf 125906229436579) (lf 3441023) (lf 125906229436579) (lf 125906229436579)) (lf 95509714830349899919622172) (lf 51133398212635) (lf 1859795)))) (node (node (node (node (lf 1089541) (lf 140754200363192) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 12885426181) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 68725987057755)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 97322144410151951708749891) (lf 1892579)) (node (node (lf 50031738724379) (lf 3473717) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (lf 6241755211) (lf 136904835916005)) (node (node (lf 53330676293661) (lf 3391845) (lf 53330676293661) (lf 53330676293661)) (node (lf 101716973658265) (lf 17046683734) (lf 101716973658265) (lf 101716973658265)) (lf 1744981) (lf 140203907735727))) (node (node (node (lf 1368199) (lf 141304224653533) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 16107044869) (lf 57727112241189) (lf 57727112241189)) (lf 96111964126363120197550110) (lf 121510733455517)) (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 3375425) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 12482838586) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 16040878251)) (node (node (lf 3422871587) (lf 3457393) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559979) (lf 136354743648356) (lf 105016045559979) (lf 105016045559979)) (lf 6376054855) (lf 13577312605488242360368))) (node (node (node (lf 1417361) (lf 141304358953183) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 12482723847) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833775) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3162395) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 126454038577176) (lf 62126769446959) (lf 62126769446959)) (lf 56630687899719) (lf 13208364209916567371846)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (node (lf 9076653868811560468630) (lf 125357211287616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714443) (lf 13429734148748914294828)) (node (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 8120967253) (lf 9445818464106941382832))) (node (node (node (lf 1433735) (lf 141304358969585) (lf 1433735) (lf 1433735)) (node (lf 12550758563) (lf 15435874311) (lf 12550758563) (lf 12550758563)) (lf 141300197744829) (lf 6510338081)) (node (node (lf 819738705199775878) (lf 3424553) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8855301943827497320592) (lf 131952670539816) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1663051) (lf 57731273498697)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 14227783764) (lf 66524279119913) (lf 66524279119913)) (lf 5839167571) (lf 9298240007367613317292)) (node (node (lf 125906229502117) (lf 57349) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472891) (lf 104576584825608357357895706) (lf 17114800375))))))
set_option maxRecDepth 524288 in
private def p1852785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ed438b870306f627444e988ad114a269c48d86e10dbe0ca4195820b09c613840db8c13003a026c05b800906be225c5978899042e2fea609c1d90fee2ad453b8a330b2a12945c186cd019603145d7800903ca304a4a5c227078e09fc13b8ab714f228d44108827176e2e84204806b116b190430a85c58b36166400e4227956e28d411385c50fee1fe41eb88b512962ee44108827176e2e8420484070c2a309e320806a929722d411385c50ff20f5c1ec87f7156e29e451a845d08b623a40448749183e2edc4118ba10cda185a45ac2270b8a1fe41eb83d9156e29e451a86491772117422d80890a1614544a545c5844e2adc53c8a350b8a2ee461388e90e9a22d41eb83d506420c8c619801c916b29e455b85c51772309c474874d0e8e089c51a8c1f183a2edc4118ba10a2a022422d88b507b1309e2e28bb9044e2adc53c8a3508ba0f541ec87fb06420c8c00e8c1d0e96307c5db8823174219bc30b4c1f8812302a60ecab7146a145c286894b9742208c5db8409080e01aa2e2c227156e29e451a8821104e2edc5d085c50a2e19241eb88b586420c8c00e464990422edc2048c268b8b1d2c60584090c860f5c3fd8614844f2adc53c8a350b8a057411381390276305c2fd88e9177220846138bb71816307a2fdc7470e9a0aa4299806a844f17140ae8ab7146a2e8411388231839171608e87e70fca1f8c55b8a79146a2ad453b8a33116a026c09d8323017604bc056813517420f444138823084630ac5dc8bb708b2116c2258c0b165e02245ae8c1f0e8e150428584ff0d3e21344248bb117261864324887b10f22ecc5da836f0e2e27444568925129625f41a283470bf6085410b80f30b8a01dc4608899112e002424f88cb896216da45acab714f228d460b88cb027204cc45a801d06420f4461587470e9a302c28a8bb70112208461848cb985a2ed451a8a79182e1f9c3f18ba1104e208c5dc8bb71196007419083d1084630ac22c844b0e8e2cbc5ae874f0eca1dac1b78bb3175e1c345f989d113a622b44528925133e0d1461486b0919730dc09f815f02b605145d08823176e30b45da8a3514f2305c08e88cb07a230ac619874c9197124c3f387e50fc62ad453b8a330ff60c6c18a884d165e2c543a787650ed60da45d98baf0e1a2fcc4e889d3115a2294465899f0d621abc0ee81e5096216e45c184bd00b622cc44a88930012031405480f1172530de5d08823176e209c5dc8c2d176a28d453c8c17023a1f9c3f287e3156e2ad453b8a3302de04ac22e8c0b07a2307c3a387fb06360c8418a84ff0f021e543d0884d165e007458a8bb317621864298849309460da43818649101a2e4c4e888ad119625f44d385fb0dc21b7c32f85c5042a085c03b88c11132225c00480a9186b02fc2db4c2d946a29e460b8c370fea0c841e5801d116a2e8461a88271046063c5dc8c2d176d22d655b8a79146a04e40998c190a2e302c3a68bb7104222d261bca3514f2305c55b83d1031a30ac3a3874d0a6630cc00e8c35026614540358089054e0b440eb4c35974204fc413882302be2ee45db8879109530ce55b8a790a2e144c5d08089104e30c622d8bb89857063455b8a79146a0b5404487a70abe2ee460f8821104e2edc5d081331815089e5d08823176e209c5dc8c1f156e29e451a83db078205741e283ff080e10145ae806b162a1434298850b044e04d40c7801d0d4e1d1c3c087950f422ecc5d88c2b176a30be3ff8c2d90f221ca615c7e70fc60dec381880d13a2274c45688a5134e246c37083291853082c0ec81d6844f2e844118bb7104e2ee43f38ab714f2022409f87a901761d1c34c869f108e2ebc43d887917662f845da837b17e627444e989d5115a22944538925134e246c4a183290656078c0f2822715f1309e55b8a351042209c5db8ba1080e143c0354c1f956e29e451a874b0e921a94353801d027604d45d08827116b23a45dc4227946a2adc5d08823176e302c4138bb914f204fc0598227116a1d24474c7a90f4e022245ac0bf0a362adc53c8ab5146614c4285852f01121ea43a382d70fe20b642dc835f08e611ec5c18b2f085e053c064805b034a22d44f088e8844f02fc28d87e70fc62adc53c8ab514ee28cc1058c1f0a62142c2978089055a089c1128bb1165e1b841a285b90f0a10bc5c18077019630964608c2380b6308644c88b4983f1f8c3a587490d3e1e043708bb0983b302c5db4c1b9126002260cc6a50a2e1d2a60bc6a50d4e007260ac0091827016c44989df116530464f98924981f1c343584c0d934e1b7a605c7730ee201aa604c31507f20f4a603c43510a930163a88c0387da20d2600c4bb16e12ffe10a821717fb002403b889713c223025fdc8c100ed2fe645389e897ef129c251874497eb1c0c4064bf38e1a20325f7c4c70b6d1c5e5f7871714f228d41b08383070a0dec57c8adb162a2f6c3fd85950b2e037c00e8bf183de0cea5f7c71706c20dbc1c2837b165e2b6c58a831317b6037c2da884306711c5e406871716e12fb606f85b697d72f9c5c98be98bd22db25f3c5d317cb175c5b84be397c62c941bd8b0697c70da41b78b0a97c32f845df8bc70df62f325f0cbe117761c0c5de4be18dfa1c345e24bdf972a174c5d74bdb97b62f745bf85d317052f762ef85cd17252f6e5c58b9b0b922ed25ecc02b015a056c09e807900d5) (ReplayFast.packedGroup 6 0x2fe448e4cc78f06331634586de99871a2c3c186fb0dc132662228c98998308a43794cbf863611641e94cbd8cb2215a65dc5d9144532e63d5886e931f214c632898e996f0b440444cb58e52205a659c723102d32c61c7881a995f246c4a04cad8b56289a655c54710a532a61ce881a9237279c48d499f93ce267a653c77900d5329660888fa994724944f9893e93ab229c4ea48df93be237a650c8570aa22152460c077024e2304470c9e111c1327e3a886fb1881327648c88ad13e2215a64dc40507a5326618d8358992f1e9c4374c958b8a1b82649c4c900d532464018313071e0d62480c3df106d22a64548900991f1fbc48c89f31385323628a861699171df40354c898e4e321e1d38818990b19144234c8393a632064f389e4914b22944f2883698ff21fc40b4c7d914a26a263dc65510ad31e6189838906b131de17c849098eb145c30b4c739156248a638c40f00d531be4e989e712360cb2636c887103531ae1d0881c98d323a448f4c6793a231964f989f098c7227c0934c618c3e20da62fc4dd0dbd317634586b298b72254482826c91f3273c47c4c598726206262bc7930de531561da8931915a24c2629c30718a30094011832c989f0e4c40d4c4d8e3e205a625c76b109125661ce888b1031242e4e78958913301dc4608899120e09b2430c8611235227e472889f121609b2624c31310060e3c1ad4c47936a242a622c30707ca0ca2621c9f3134d310634586b0987f05ac32585310a7a1d2a61ec40b00d52fd62988bf4820f0c144f889f7115a229c48c893f12520cac23a8107068d30ee36586c90a76132a60ec563183930e613f874c986f088c39386f4986720043fe4c1d85aa022260bc7ff10fe21ba600c9f311f52fd62998846935b1fec1e2861092e71a743fe487b933e21864f389d290bf2b6c0648b148c9324ac2e2c9c11359089e2e28bb9044e1924619470d83b21b32113c5c517722adc53c822704fa217c044845d0e1a1d04324897310c22eda42fc973176e19242e28bb9044e1c3439d8277156e28d4285806b081221ea05ac0b50ff919264b98bb70e1a089c13b8ab7146a1924298864700d519264b98bb70b8a2ee4113870d0e861cec13e827f04ee2adc53c8a35109a211c60e83c3078e0efc1ff8409003a01ac2cb850b0a5e1ff404485b910be02ac06981b3032d17164b98bb70e1a089c13e827f04ee2adc53c8a35104e19245d085170a2a143c2e2801d011201ac09d83230c86268a430c86110e125ce386822704fa09fc13b8ab714f228d4410882317722e8428b85150a1e171400e808900d625cc09d832308ba2f860b583d293470f4c0ca861092e71c34113827d04fe2adc53c8a351042208c5dc8ba10a2e25cc00e88b582761842386c22704fe29e451a870d172622d400e8597185123a645489a2916b2e4c2ca8c2890fb03bc1a3471784260d12386c22704fa09dc55b8a79146a1c3438b8bb91042209c5db8ba1027204ec0998089182e302c03587450c82159430747178e1a089c13e8277156e29e451a8717176e208c5d08139027604cc4b988e9182e01ac307853d0e891c5e113870d079e1c5c3f18ab7146a22d4426884b18621d3c60587390ed61d9443e88791762056c3fe8baf17662d745da8be1100e2cbc1b78bf513a622944cf86af096216e46008b82916b1c341138277156e28d40af806b0c8a302c38b887b9092218643c8bda8e1b22d455b82270e2e1c3430b8ba1104e2ee44118bb710c228d443d8c0b107e191c4378c338ffe2f6a43dc8b514f22adc11387170e1a185c5d088271772208c5db886104ee1f9c51a874510921fc43fc869f182e21f443d887910ee2ec45ae8bb3176a108c22c8b2f06de2fd44e888ad124a0d1c07380bd02d201ac3228bda916b29e455b82270e2e1c3430b8ba1104e2ee44118bb710c209fc13b87e3146a1e0439f873511d21e543d0845d17662ec41e9831b062a0c8c4248b2f162a007443e887916ba2ed41b1870317ea274445689a70dbe1354257853900d6191c5ed486190c20f4c3fa884d0e6a21da430c3c91096218442687390ff91c3638b822704fa09fc13b88b51742209c4118bb9176e30dc61c8c330e1a219c425470d844e09dc13f827d116a2e844118bb70e2e209c5dc8c3718721d143b28bb30ed62ebc3a78c330fc60f4c4a5831b062a21f443c8b2f162a2d745da83630e1a2fcc4e988a5133e1abc25885b317b530e639a8863109130de3fc87391092219c1e94c338e8a20fc4a583c910d61ff24a5c3d30fea21c245acab714f228d430a8973177220845db88b50c8601aa38bc22704fa09fc55b8a79146a0f1c4a58bb90e2e2edc4118ba10b8a185c4b9c66f0cda022238bc94b1772089c1df83c707860f6c13f8277156e28d420483ff080a307c0358b5d162a1c5c4b94c2b914a246c195497398562ecc6188bb112e61ffc43c87fd0e7e21c2618c805185b1a7c3fe4c2b90f61e5443887f10e8925ce5da837b07b61f9c3f28a79146a1c0c40689d113a622b44528973134e246c19580bf185a1e043a287f1182e30ac43b80bd0c9e039c2e38b92985b1f8c36f8c2b9726137c5b847178a362c5455b8a790fee1d145c9878111d21e543d0816f17662ec438b88470c8a30a65c185cb16e1304e36686c70e5a080238bca3514f22e4c3f987e70fc62ad453b8a3310f2)) (q (ReplayFast.packedGroup 6 0x32f45bf4e518a2a159a727c65916fd3936396881c9c970d9c43e4e498e761852723c329123b275c48e4e4583f61b22721c159091532264008c889c831ffc4384e3f8eda1d1429786c69c7b1d9c3b4806a9c77302c4244e3984ee0f4245fc8bf00ed38de31883f5106d38d616082bf068938ce21e8e318cba215a717c0c707ea0caa716c155065522ee02d898b117538ae30f8b809b0715c46c18dc89c5306242474e2796fe2dac2e88b829bff37fc3dc4e25904220d244bc89700113086174805b1842244a66accd507a1254e4e7895292a327844a84e2387fe2122710c1d1039e0f4270fc6990d913876411861f1065386e0778ad49c33200440e49e593ce279441a4e1785320f4270ac7a110ed384e3c0887699eb1e0467a4ce3842a1a4c37044418f0a1e1c03b8ce30881384613f83d09c1f060c0ac81ac9c1b2dfc2ed8ad49c171cbc40c4e098e5a2062703c7511c0136063dc89a79b02269a702c5d916d5380e2c38b809c031eec6ffc8351bfb32044dd4dfb87b20f440ae85fa9bf31dac3a34df78f422e1a6fac6b10d6a1a3425f4df384520d5a4d5c9d713561b826f8c7111a9d37be1868435076d37b660388551bd710ac5924de9845e0d7a233c5930c7a212c68c84658c1e0aa40ae8bf500d50d76233808308c90d561ae87f506a933064048cc09bcf2be45d98bb9168e0b9c215847281770c6c3fe83d107ae115c05d4de58c8e19140354de380ce01a420b4de1889a03e41ac4c3b987600bc3654ddf86d637761868425068927164e287ee9bb721fc6594cb7807e32da6ecc79f08b621c26ebc02b005e16da6eac7290d9d374e1838305164531a60f18c6919d522fe4ef88be98d331a41944ce58dbe33943574dd1805600bc2dc40f580ee03d446289b511b9373e18383289b9b11641af4dcb90f2370263fc7ff18fd37264108d409b8f20844194dc585ce1f026e1c6fb0d5d37063ff886e92e3275c4b84dbf879e1ff24d0c9d7134136be6d789f89b7b220440d4dbb911632ca6dcc3ad103936de4458ca89b6b1d0c30b4db3860a34741b18db09b0f1ca440e4cc790421d446638d87106525764eb895c9b6327a44948346925b25244964daf8b8a1b7a6d6c74307b136ae05c813c9a930c4c3fe4c6798ce214a54fc097012a108c54f8d49091d32ce4008cb2953f025c04a8a9e9907320c4064da988460d5a6d3c31519b9369638f86f29b47319c40649bf938226fa6d0c3190ff9367e21588548b3b005c00d859c92bf1fac1a248c3918601da459c05b1166277c4af85089b3b20143d0886e932726544c948a793d2229c48e8c350655366e3fd851718320f3c30b4d9984fe0f626cbcaaf154e174455b4d958e9e1b226c9c393091d364641283e5106d240641289009b1f084c1a44d8d8f2a21c2600c7ef049a30044e1407b80f601e433b4d8b8f06214a6c4cd5d0dcd34ae3458d2a9b0f310c4f14d858ae21e0c4298d838f7227c64f88d8193e626e26bfc7af0e8935f618a83d29af7037c08d4d7999e220da6bbc83319e2214a6bac305065135ce08e85fc919702fc4654d7188461eec3c088709adf036419e4ceb83c63102492cceb124935b639f83d89ad708ec3dd4d698e3e1eba6b3c74f0d5d359610986e098fb084c3f786e118fa27126b1c43119d235861a28d5f93ee24a64eb89289abb27dc6adc9d71355356634f87449aaf0f6c41b4d5583c60cc26a9c2e7049d35463d088709963200c65840bb817604fa6a7c2e70f7535361ca8d149a971e044374d4987262a726a3c39506b535161ed884c9a870e8440c487b90f61ac263dc22f0ded251e2158c7a915722ac4a34d418cb2214a69fc30d068d2fe65fc89a09a7b0e3c18983369a7715c43dc4d398ae21f0254fc423086a12341ff8a9e9a6f0d1411d84729a6b12e43574d338b122252698c0ef1a5f10941a34d2d8e9e2132695c2130dc9225e4f08896984b309403b4c0d89be15c43dc89b913e63032694c305068d349e0cd842f08f13496063832a9a470f7423a4d2184161b8268fc37b060e0f741944c1b9166016a44ac895183534761f688369a37032419548598856216220dc4a30a5e134220cc41b00ca106268cc5930c2132164448d1718e21ddc6424d17909621243238ca69a2b08a41314c71882231c2689c79b045a1bca688cbf50a31343e29c84ca9a1714e426847158e2a342c578871116e5342e38d870f15f51c5638a8bbc9a0f341c3bd877d1a15343634b86ca8ef3341c3bc87771a17309c0358d098822212a683c8471092103c613471596ee1c5457f4d059a0a2dd438a8afc9a0b1bfc3808af0984f190c6134d03889e21ca680c7930de1336e4ec880c9247248c66d880c99ff209c6744cfd894216ca67dc435197933e6152806a99ef0e8c40d4cf58d3e1bc2679c83319e331944f14cef8f2a305a456c8ad13e232f2676c65919d133ae4f9899c99d310c442b497793ae25da673ca2b146617445114ce59886267221fc077087e338e46289b5127533863b2884699bf137c36f4cdd8d321ff2655c7630d9131de2a28caa87330e6463b4cdb91562772464c98d114701dc45188c899b3200c40d4cd787ca0eda66ac7f90e8d334e1c7881c997732ec5154cd1880a2132481c8ab1205333e3c6885291ff275c47f4ccd999220da665c65b10b53176013802518b9329e3bb8ca69993) (q (ReplayFast.packedGroup 6 0x157475dc74d143a0a0275cc5610aba12ba75bc1a10d0d3ac65708dc5159137ae6f58eb09d6b10ac21a8b249bd7215c7558dea9d67063c09e4eb1967a33a45914eaf801e1a645368e8c9d5b2b342f58b269d5710d442b4ea9968e3a9e59f85eb159d3a962f58b7c9a572f0c5828bcb1a562cea751c5650f5e3a8604186769d3f00b4015833a9d3b1a9c33ac3170ff919c633a80850ce13a6e040807d0ced1f363e487cd0e893a66412882116a53a5e2ca86a50ff93a560c980fc9c7f39cc71f4e938326040a748c3170ffa073419b409386720cfc18b82028097024c0254e8f9d1e2bac1b68ac89d1f0e041b58acc9d1b164c34c84c70a2e16e43a28a1d0c2a1db45ec4e799cd239e43a88e8b975e187c5d14e89966229e45834e8795b203bc5964e859722187c5c94e739ce62e4c2ed8ada9d07006c0ea85190e9939de35286a70039279e73a89e71cee20ca740ce7d0c9616ca73fc02f098e30da73ec5b702d216ca73dc3190b2e1ff2536cd970c7629b273cce691cef20d41f28b150c3e2c4a73ac823104a2d12739c5d30bda2b5a738c9c51cdf174c4e74e6d92fe187c4e24e6b894613145424a69802e0c645344e69904a36444198751162d38fe5da8b9b0baa2b8a6f4cb151622174c58e4c6987ca20943a88a79199220d261bc325007a00fc1aa4a8f8c2a2a14545c06702792a26020803f0ded2a163a28a1d0efd2a0659b89c3039e0d5a53ec6cd140b07245024a7983c6311253ac6fb15f929c6598839715b929b6302863f143a01aa534c0d914cb0cec19c82a5040529862c985170a1e181426685b293cf279c5a2882310652976183837703c60ca252cc42506d611ca52bcb27063a0c7c4da4a538d32164c2638a4f8a2e12ba50ec745053a1d32504c1a1070211ea502c29904012806186842506d6084c1a289f3994611ca4f3cb470c3e2d124f0c3051cd1277e3808c68803b290400e49cf945a273a4e6ca291399272e51089ca939328644e449c7948e271a4e2ca351389270e52289c29383292c4e049b5944a26d24cdca15133526665068998932f28f44cb4995947226524c5ca111315260e50e898292ff28c44bf49d7901237a24bec801186d02265048088927b281c4be403b805200ea018ca030061022e00f893c809700a4025404980520122023c08b0066011a044ca050111005600a80888027004c04440118022022200eca850039273e538801c939b29b400e49cb94ca00724e4ca5d0039271e545801c938b29e400e49c3951200724e0ca8f003926d6534801c9337296400e499994a600724cbca810039265653e801c9317295c00e498394c200724bfca75003925f6527801c80ff01fc00e407d80fa0072020c041003900fe01f801c807700ec00e40318062007249eca0100390206040801c807b00f400e405b927a016a004c93d001101de4c58076918b26d446248b9936a22e2450c9b5114122764da889c922b26d448a48bd939e22f244dc9cf113523c64e788f091b7273c46d48d3939e234a458c9cf11611a564f0869492c327844b0490793c2241a477c9e111dd23464f088d0920b277c48248f593be23d246bc9df11ad243e4eb890e92df279c4e2452b93ce14aa24fc9e7093d259e4f3897e9267279c49948cd93e623324a4c9f312f924de4a48936815326540544965932a260a2a9c9c10aa50a564e082948fdf27343f7494d93961fba487c9c70fdd23364e187ee918f27243f74695932e1a52462c99b0d2922f64cc86948b2325bc2c8455392ce154a295c9650a55127e4a6849e852b243c14a40a9919a02a203bc8c700ed22e6462807680b722f402d48b7916e016a450c8b900b500264508008913b2274004489b9136002261cc6a71871331e37d8cc6820f0d9c08344418f061102672c68b19c92ffe01b8bfe8ef322243bc4893804a224a711c6991c7d2166414885899f720a467d4c878e5a321a6f4c31d1bd137ce4048df29bc30e446f04c9b862a326a675c70119d5344e3518d1281ef00d407b42eb811e0baa0d1c08d0345069604681a4819f008c0674c079052301a174c08f05d107ae01281ea83cf00940f341e9804a07a210dc0370435086601b8218843b00dc10e44e580721392273c03909cd130601384c0897f009c25f44c3804e130a2b9c0910ae530de3518c36808f00840234575812215d2066c0230199343e4108c029a17208442a457b910e388a2bcc02f1a1d13c60178d0a89d7010427544ef808213ba276c04109e1133e02084ec860300bc267404b8076012a04cc0990af50bf604c857881c700ac07140e58056039204bc09705f90bee04b82fa8363025c1804095812a06c20d9c0950365012601d8048835b02540d64c1d8082307207ec03d01f9040601e810081ff00f407f4235807e08d2118c03f0461040e01e8102899700bc26542ff812e0bfa104c02d041106be04a81ae846f00fc11b4233807e08ca268c02f09a1133601784cc89a700bc2694207805a081a101c02d040508160168204840300b41004e0f812a383a20dc02f0835224e34586910d2600240f4889313be23b2734c7eb061e079c3584e678d321db43644e6583420de423a4e6380d21082730c5150e95397e4458e5d8e5e207a72dcb7f1cb317445b54e578a2a1d123efc5650aae1f7a2acc7d90ab21f82279c4f30f713956393881c9ca7) (ReplayFast.packedGroup 6 0x2c9a688c77d0d322124152829b0d9a1d1c3a584c70abe3442459c90f0bf217f4348851d0a86047c4594285850a30a278bcb8d176e39662e48b9c9a6f17245c74c29915a3c5c5bf4a7186c20c1c1d9839707522cb45ad8ee11d6a0f744fb89fd123a24a44558d371b9d22b661485c91cb10a164568a71050a3d9e5db8f659e522e727b1ccbd1cca3d8645589fc977f3aac21a836504262efa142c2851ebf2ee45cf85d116f93d7634c876b0d92211c42482a51bc90a161428f5b962a3d4e78d8b10977f357c76c42859db63bec1d98307050a2be45d08b930b0e2efc5ae842b07ba0ddc42b89f713fa247448788ab1b9e1a246f381d91ea31dd439486c8977f2adc51a8ef8850b0c1c76d8efb050a2bd45df89f713fa247449488ab1ea22d6421583dd06ee11cc6e782e704763d4a7a0cf2716550a162e885d516de0c1c2cf8efb0b0e3d045aa842b07ba32f44fb89f513fa2474487893311560ed41db81c5023e048c7ad881f06c211cc19582af050a3cf27adc72916ee2bc47acc2e706ee11ca7abc71f16e93d561d4881e9ea72e641a287291656200c40b4f51955e28b477c4f4f86ca1c5a62cc80318b13d364fb89f513fa247449988ab1e970cac1db8e6508ea051c04f81711e93049c06788d311c53d1e21a83469e8b158c2754f4387262d8a7a0ca25154e3be279fc7291c3d37a634b871f10021bc2538cf391bd229c4785cbd5177237de2e98b9e97cf0b9c69c4a7194e22f7e5f58b9a977f2abc516885708563c2a538cdf71db63bec5388be7177e2f7a5f3cbe717692efe2e989fd11562efc499891b060e167c782842b06ee0f74732832b076e0ed46e78473023e048c0dc81df05b63cf60678c5b119d3cce2ca84c7095d29c677d8a709bef3ccc57c4bdf8ba62ea25dfc9f514e3215c2158be71e0928c634b86c6915b3b6c3388efb076637dc4568bc115f62ebc58b8bc3060e2f7c5df8a3113ee27f448e892911563cf45af842b06ee0f747328dcf08e608ec1a28b3114e2336279eca391e772aec77c4a3194722aec5184bdf94722bec55d8bdf13a23194518c85708563be45af48ad8ce20ecc6fb8a31115a3ce65db8f3797a63cc62e98b9c915b3b6c77d88ad145a3cc45cf48ad915a37a279ac439086e3092799c5d316013c165618b6497bf0dfc5ef48ad9e0a3b6c77d88ad0ba62f52456cf33152e28445808ef91dca2bbc5ef842b115a2742799cc9d1e66174c5b24f338ba62b0e5228ac31df13c1676d8efb1e0928c676d8efb146228b45cf8b9d1e632bd45578b11193a3c2e77c8b5895672e6440183931e5a2e5a518cefb1e162eb45188af715662c4c5d58c9d1df22d6a797c0cf113a2352796c72310313c2e7858f2b976e3ca62e88b7a9e173c2c78ecb151e3717445864f0b8b0e3bec1838f050ba2175478d8b051e3a25bc4fa88571e1610ac7934f1b96fa3bec64e8b551e363c3c6cb87f31bae3be2785cefb1e16215a793c80310360e4c1cb8ad09e0b2ee451a8ab71e0a2be2792c89b121209b2791c803072e206a790c12318293c7e42b842b1df22bba78eca551422283c54b83070b3e1a2c346868f15fa200477c8aef08560f7465e89f713ea27f448e893311560edc732811f02462254467881b019e0d841954f1b9526283477c4f0b886a3c2c75a4f19884a2da2785ca19153a3be2782cc9d16ba3be678386470c8a3bde6058c71109137de77b84231df237dc7854eef975e2e543288ba29bef37dc4158eef170137de5ed8df71e0a2e126fbc7ff1e262bcc5c18b8116fe2c3c5c685d50b0e0c1c6e58ad5103637dc1d488cd16ae246452e4f139e263c5e5c985dd16d93c561738a009e27172c2e48b709bef1a2c6fb4ef99e163be45ed4f11860e25ba77ccedb1df63be45c78b8515e62e0c5c08b7f161e215c64e8587060e27dc5ab890f0d162e1c40085d510360ea456a4ef99df63b6c77c8b95173e2bd45c88b111726215c64e8581060e27dc5ac890f0d1617845cb8ad710023c3e1d4881a9df33bec77c85c9175d3be62bf85c915f23be458a4ef797b63bdc786c7ff10e53bde77b8f0b968e2d042e48b429def3bec77b8b0f1e132c542e48b109df720a44158bac9def0c1c76d8efb171e2e145798b8317022dfc64e858716ae175456a83a9103620044018b871dee2ca2783c847109610446054efb9df63c165d785c917293c0e34984e681eb10dc07a4f0191b6230a77dceef1df62be477fc5c915e93bf618e82329df716041838edb1df22e7c5c98c9d0bc22d6456b83a9103620044018b971dee2caa77cc3070b9e172456d8bb9193a2d741d4881b1002200c5d88b2f1def1a2c77aceab1de725bc4fa4ef1834622844754eef974217245c84c9584263252776cb130ca22c42775c7a1172d32762158c9d14b93ba64708bfa9dcf25842844ee59dca0e0c1bd8ae89dcb2bbc1bf8b0a9dc73b8c1b9837f160d3b8e574836915d53b867708dea94bb0f7452e4ee19052209c5a24edf905237aa76dcedb1dba2e843308b929dbb195432c8b909db72ee45cf865117593b6618683449daf09c43a44ed5976a187c5d44ed395de1c445b14ed184fe37ea5efc80d17be1c4c7644ecf8ade15ac6124ecd81c2103419c4ecb8fe616c425186149d932be4763c5e915e13b165938eab167d3b0e5dc861f17593b0611686f69d7f38f43a24ebd810e)))) (q (q (ReplayFast.packedGroup 6 0x309a53dc3a907262b323bcc849108e103c53d45a793ee24746e783db07ba212c4248d971f4a1de44fb891d1b9e0f6c424874f07ba212c6cb89a11f4a0c1c2d3832c9a0f0bac0f18d0710aa301c7d68a9f1f573eac7ddc803189d3ede51c86990d993eb642a842b1bda3ea62f08f269a0f0bac0f1823f0cb2196c32e8245145a2abc6834d098c863422683cd0717292a0e4248847081e365c53dca2d184d0916122846588562d62122c9f7123a3c1c0f185f1048a2d644fe88ab07ba11d4239808d05ce119453d8775150509164fb891d1e0e27d4499892903be076c18385f110920f6c19583b7076a0314064812711c6239446d8c4701ee0d1c1228a259e4e2c92122c9fd115611cc16d826c847f0bac183885313ee27f44d0891d1156130411f84390a5609146e7832d07b6212c4248d970e9e3e942d385c90ef32e545168d068b4f1de42d342458872214c4fe88ab0a5627dc48e830713ea24cc49481e31f4e0914512884b07b60cac1db80c902f20d1c7938a9d1f55316e62d8c1a944b078c6cb86431f5228946834fa99472302a122c43913fa22ac29589f5126627dc494830710920f6c6cb83b7048a3eda7d3c1e313fa22ac2958b5f0ed627f4455852b13ea24cc4fb8929060e21247d983db164a0edc122c179068d08fe2f882eb10a627dc4fa893313fa22ac7d0891d1e0e0c1c628823f086a091454f8fa71b9e0cb41ed884b1092190c7d686f90ef231647d54fa790a627dc48e8c5113f226fc0f18fb71f56316437c8fa9109610447d38fb98ed628e27d4c6431f513ede4fb891d1092211c1ed840f0656309c0648fb59e4e2862122c4370be2214c4fb89f5126627f44558fa1123a3c1c1838aa31d6a09146e783db10963e94424424594c62a844fb891d18a227e44df81e316be3ecc3a7877516c63b3c3dc82450f793ece4fb891d10920f6c19580c91e4d08fe2f882eb10a627dc4fa893313fa22ac7d0891d1e0e0c1c7d983db1b9e0cac1db80c50192049c4718f87081e10446cb823e9f631dac423423f83c627dc48e8f07060e31444fc89bf047e3ec47da423f83b6078c0ec89f7123a0c1c628802f140628e444d8583121e08fc34486cc9f6b3e9c61388469f6717c4175885313ee27d449989fd11563e8448e8f07060e314442588491b2e190c7d2823f065a03247d686f918b21de47d8802d005e28e450c8d0d177e28f27d8c6f91a0e3d5456e47798d521c0438a87791f5f32cc51e4fad8e9e27dc4d08fa90b4f169c35a423f93ee2474783830718a224a40f18fa90df208fc62c8ed91f572cc450c8d069f5327e44df8fa7144b17745124fa78e9e329c6838a7b15722ef416ec7bb0f720b747674fa58c863e8e5108c0a9f432474783830708560f742398dcf06560edc1da82db05c2076c0628c6285d70bac48ac65915e918a660585018d4e09d43a342eb8c522bbc21588571f4227f445589f5126627dc48e83dd085629545078a950be2373c295850105d518a65088a9700f514ae1ee819b08e914061f08a11152e0c1c0f2828715f60ed4683842b15dd0bae4fb891d1e0e27f445589f512660c1c21583dd08ca11cc1db83b51b9e0cac03a809f0372049c47188e511e2226c48a88a103d212dc17586290a021d4c2b7852a9f430d841b18f3799b22baa783c30707c63ba6065832a88cb27f445589f5126627dc48e830708560f741db83b5065611cc04f8127055e3ba202ec285076601744148ac71e0e2f5a02ec28500ba119479b4f9f802a004401f4f9d865605241db4f9b808a093a7b9c6cb0d8e071c7b94f3b91c2241c13683bb013e049a320c6990ede1b32232c465160a2e3c5ea863d06fe212c42383db12461dac5e1446588ca1902782c7530ade1ee2561c1a30d0d11962328ac306fe0ddc7824abb8ed62aea561c4650c7a212c1ed884707663e6c56189230ed6164c31e8dd11e75248e0f187131246373a7cdc63d1096211c1548593082e3c7e0b385b49d67078c35a4bf59f3227da232c63d10960f6c42385931ba20c1c1d98a971602119478f89f71f323b942088c7117ea14ec30a8eb30b713c7e31e85931ba22a5c232864f1e3d3e6648e8f4d86563d2e05f85b480bb0a1402e8f649e9327f445589f5126627dc48e830708560f747a5405d876601745638f0788ce2e3a02ec05d0c832bcc727864095570aec46044659096211c23286108c8328a455583070be219045c28d0716ae10ac1ee83771e9a215a77bc09f1e9119065148aab193a2d5c03dcf070c82190c77b405d860e0ecc233863d1096211c15483db07660174557807b082e346454f811d197a3e541db44678c7a212c42382a90b2637442338f9702ce01ac5fa86151d6702b47594f978b2618f42da4f95926e27f27c9c71f0e523e465d8878317653e3e2f08ae68c5b18b43148c229edf0dfc260c3071edd126624c84c09f1b205c40d8f271f160ea456e8acd0e3e2efc56f4f8b9f122efc5924f8996be1c7c5b04f878bba2d527c2c58f11353e0e424884b0c8e302a7c0cabd14fe30927bfc1e31efb267c48d86b311960cb268fc6c91a3e2d727bdc58d12dd3de6108820d17f9347e0ec8d1e98cf319c4064f779a3e09142394f758d961b1c7b9c2a704013dc617384729edf0f847b6c1df06513dae1738a089a231dac6888de5108d3d0e7b485711e862cd27b4cb550726) (ReplayFast.packedGroup 6 0x10e46c88e370c5e0ab445088b71836235448288bf019e0014051890f04da0eec49b89fd199e22f250bc435085619647a046958be224d44f489f718b6364448f89190cf222a450b85d5197629bc429842b086a17c434a8ccf0f122ace5598fac942f10ac21a8a17086a10ac7d388530be21a5466787891e4e3eb659a8cb316653eae0ed826c9f53143c17e4ab395662d6234ac437087222e45fd88e50d293e9e5318a5b0da6294250bca0b143e285c369c8031e1d1a566c8862f07ca20d471b8439060e308c0ef82890eba0a341dd8127014e000c00288cd0d2a1b4c36c824898b727a41838c5118b52de65bc85d117353e8621b8439060e0f9432d8f2d9e762fea784c5930b693c062f48aa49da7041471f4c5b926a36443178e37086e10e418383e51b9e130415681db11763e9c1dd4bdf98b62f7a6f0c5d3150d316e2e985d116f128966e784c103b630523c7c4c70b650ab618384c10656228404f88e5024d09161228269944a2ee2122c30700ba0f941d98e991da63c245198ab5048a01cc5c9857f0cd2316c42b4245848a2be455b8ab5146617c418383e51f420ab4780836106ca0ddc1be8b2f16ba2b6c4018b930afe1e3c42a89f713ea243c64089330d12364441a83b7076a18cc31a874f04ce09a44508c1911ca1d1c093874b0136157c4e2831d1bc2004a3c7c8030f161e3c5d98f2d17613c0655a8a33060e0f946ca8f0110a9365618383e50f161e3c15d8bb317620ed434f8723126a24dc48e89ef1b9e29e441a81d91b2a2eba7d0c24515f22ad451985f1060e0f945c9857f1f42316e4fb89f5121e32044998d91106a0ed43198635038a0a2462d4fa7921a09b27d0ca7714662ad47d0837716ba0d9459783e510aa328445c8077117e23944868fa51b2220d4319863518361d745d78f9318b13e9618389e913c624744878931076e0ed40e2826d00aa077c09380c5065d3e8618383e51f163284780c9f713ea247464089331e0e13046c883b70c663c0446f8c1a9f170c1c1f288b9117e23947c58d91106a18cc31a8c1b18ab13041448c5512313e2e18389e913c624744988f01076d3c2618383e50c5636444f1893118ca0edc1da885510ae32f432e82450bc22bd44f485f107ca3c241b283771e813c2615d891d1e113d46065832e9e13373c260889f9e02076c44f4f01860e3c1c19580c5024d3b4e02e8435085609147698f01165d231e2e288c69e033eec5ae4ed3885610d47698fa915d53b4e780837d085610d47694f018c5636444f4891d085610d418383e506560324769c5c91e81378e7938acc850b09b41dd405d87660a1402e8a99163e3c242338b0e9bab200437b4d0996361e0c58c423f8d1e1a3444b405d850a0ecc02e8bb7156e08fc2338b82847f2ee44148af9156a29dc18385f1076608fc5ae842b07ba0ddc122898d14ba373c5d781d9172615fc684885513ee27f448788ab0d123d446f34d099f262aee34c8aba931b0ddc1ee842b10520c1c48c891b126231944a083b7076a215442b847502fa0aec2a88147117e228c473898d034a173c335423f956e28d403d405d80ba08fc72c45838b06161444b4bbf839e0a0207ac43901e908fe02e8285047e20a4512423f847e289255dc76b0d912a0e2bf8b9e944b17245cf477996d2109459d46cf863a0c7c4e045a7823a184225dc2670e8d103e15a82bf049108fe11f824485d70d1c71a8f0101ed09162cf8bda847f0bac11f836506ee0df451282eb06fa0ddc1b282451e4e2a72122c2eb06fa0ddc1b282451092211c2078fbc848b34247da8c0a847f0bac11f82450976169c32c8a83155e1b3a2d3cd970b4e1724367ca2d1f81169e424884707b6103c6cb8dcf184e24646328eab1f76286225dc2eb047e09146cb84bb0cb221442d386cf12861de442583db16b219fc23a477995761d3c18386431f460f744ef87791f5e329a2d3c3b30f02212442383db1bc6190c6e7841712360a8414d89410b4e1e043bc8b630f062d8454fc69f0e8d1de623982e71731169e3ee82fd0aaa1d2225dcd9705d609142d386cf13ee215c2158fa30c8612ec3b58b5e8977212c1ed8dcf123e23a436789f710ae10ac3a787651da61ad425d8b548d9f24746e783db07ba3e9442545a7876621241ed8dcf123231946f5885708563ea2122c1d903c609143bc8849108e103c6cb8c27005e28e43678dd50e3e29043c18a3c848b09140f18a9f0cb219742d38abb8ed62e522d3c1e303b21e041d98849108e190c20b82a1177e2d7c2d38abb0d922d8c34b8d078f062d825dfc84905420f6c428865903c61e045df891b128211cc5ca82e715762e625dfc84905420f6c0ef81db03c61e0418385f11e0e0cac0628b9515762e64173878b08e6250449983b718c60ed255dc7290fb12a7e1d98deb10ae200c21585a710320e5c2f08ad08b4f2d7c7c487290f062d8a122c1e30b4e091421c8fa68b4f169c3bccfb915763f022d3c5c9150509162f885a70cb6196412245a793fa22ac4fa893313ee078c7d08b5f0ed6078c5af81d9060e3ecc5928f8b177e1b2434b8b60847f0bac11f86591a0e169c42a8c07084610ac7d68a9f1f561de43a78fbf123e23a44df8ceb1f86002c006800f143228f462c87230df2290469d89b49f871de47e0cd0918153efe1838dcf065a0f6c064884b14f612241518fbd9f6a)) (q (ReplayFast.packedGroup 6 0xc1c19580bf1b9e07641d989e71b221d3c30c88b3101a1be4462c5b50fee1b22459c9d313a224cc38ecc65076e17cc42b451d87663a6421a842b165e2d747dd8391976a23145da871d07ca13045da8923174210dc21c8ab5146629dc1d989e71b2214a43138c2311762fec4d886650ebe1c643c48c66821f09141d9805d1d32043c7ce8ecb145e29cc5588f3717520e4448c8c7318ca27bc7df885687233b2c5588a73145e3e7428e830707ca0ecc6e784c103b60e4456c8fc110ae27d4640893313ce36441db83b50a523f221c8cecb0722278c6328cbd17210e467658ab114e628bc7ce8bf51f7e1fcc538881a821f10d42158391021e31cc4f78d910c3e2a02087c51d072210ac21b843508720c1c1f28c511b9e130419581db166e187c32a8d9113d2278c4f6894918ca264c5b28fc3018217542f5810f14ce1a1c0488c771d9e2fec55988970b1a22ca5b2cd9113c6319405f8a79105a0ecc6f18f271f1a3b843f98a7b1f8d2cde215843515032cb47dd8b5a872310ac21a84230a3a0c1c1f2882d1f32187c6c889e913c624744a48c65065602fc5f48ed316ca2cdc32a88530f022b8c1c88fc70fee15f43f987fb0b2e16542fc8a8109fe1d327e3c5b50b6e14e4325804b02ca046a5f4c5d317d13e665d48f378ba62e4228ec30707ca14747658a2f14e62ac45c0862b1b22278c4988c65076a215442b8ca1057619747c54ecb8c3e19546c88cf110ad147621a842b17b614745c08b2916ae187c32a8d9113d2278c48e8c6514f2214c5c28c590e3e1ca45c3878317111476215843708720c1c1f2862b1b2227a44f189ed123a2524632899318a2373c78384c1065629e40ed80c501923b2c32a858110a617e4487854b093a1474284896300b62934004451d80a2147434385c90346239c53788be9d9703243158d9113c624c4215843514e62ac45968fa110063e32752c36506fe0df459d8bd51e462b9a6c7c179014a049a62ac32b017e36444c3c6190b6909161228f5e930b26145828f231676012c2128b691e1e0ea440081171796039c6c749859d4a2b9a369c68b0e021aca34ac17b05590ae615c826c848b09142f883b300ba3a6434a8af91706164c4c288c106ca0dfc1bb837d165e2ed43698b5c91832ad45198a77060e0f944c38bb5155627a44f1891d1262319419583b710aa215c6508149013e36540be88c095570c1c1f28d91106a14a462a8637029a05541db832b123a24d24c3cb83156a28cc18383e5117a261c4f1893118ca0edc0be8856930f0c1c1f28d91106a18642948c551f3218dc49a814d076d261621a842b165e2d744c2837f06fa2ed4369c6d315b526162158b5d086a2cbc21c88bd1f762ed231bc6371142261a45ec8bd0e3b27a44ea871c917b2e0c1f28923156a28cc1838d91106a18647cc8935117a055419588c598e6277438ec80d0e3a2dc245ec529060e0f9431b89851312261c46f805b09820a2448c8c7307762774093880d000600140538709118a233234ac2450be20c1c02e83e507663a6434a88bd15e62aac1b0891510ae27dc4fa891d190224cc6c883b7076a186408e82671d8e2c047658ac906ce3cda765c593103616d42d987f10fea20044018ecb017e034c68c861513163f341974fc58026262a555ca0f152a0c1c1f28f9d1556215c4fb89f5123a32044998dcf065636441db83b5050e06e404f862f1176228448688e51f8a049a555cf9d14aa2a5418383e50cba196c62789e913c624744988c6506560edc1da8855013e2aaa45ec30707ca0ecc74c88bd1f8e0d841b2837f06ee0df450b885713ee27d448e8933076e0ed46408267023a164c18383e51b2218645bc881b1e4e16d42d987f10fea20047658acd017e034c68c8615065e27247e6c55d03b219dc0eb808304693f2e197809f019d3d0600989c2942f19647a08a169f8f22f42c985f1060e0f947ce8fc717eb0c1c1f28d910c32313c5fa88569f9322ec7e44f9d860e0f947ce4fc9855a24347e24fc793d2278c48e893118ca373c260832b076e0ed442a885703b6027c15d865d18c53f16039826c989f19e46c848bd97b6313c1b2837706fa22f2627c30707ca313c5948fc51f3b38dc4f489e3123a24c47ce4fc59552289c2f8830707ca393c42b89f713ea24744948c8112660d1c6c883b702f218bc1564c4f8be2394c4018f49189e2d5a7e1ce37199238ba7e0c65b0cba0c1c1f28fbf13d2278c48e893118ca0cac1db83b510aa03045554fbf8cb6197418383e51b2220d43178c55184622ec5fd89b11f7e21544fb89f5123a24cc15683b69f7f0c1c1f282bb0f160ed43af8935123a29e262ac30718a91a5621a842b0d2a2bac5778ec71f7b3eec5804ec583720a1c1364695885610d412283b300ba3a6434a837d1d8a3ee67938fb596563ece2e88b2697f32fe441a4faf8e523162762c05d07663a641228ec50d293eb63a88df49f4f07643204ec586fe2de265dcf4b065d316e0ef832e942f19645cd4695885610d45ef869515423eec54d469597be10dc21c85f1060e0f9434a891d1b9e130419581db017e285c71785d50bd6043c5bf85930b6a18646c889e313da24c4632899314ce3e843438c771e59285e21584350be20ecc7d38a170146278c6328f271e82174476248bd9e4e2ca2051c3e5123a373c0ed8a79060e0cac2608c51086e) (q (ReplayFast.packedGroup 6 0x17e31e805d00f2221444385930be2167c414830707661e0445e850500be27dc715891d15462b4459283650b6a02fc06e832b1f46351202fc5930c7a374442b864f0c1e34642da85b30a5e128c6f180dd01a62f6409e805f0c5201f2282c5f10b3e20a41d985051c562242282c8030c7a164c42b8cbd0c9e183c68c85b50b66378c06e80d309460e5c09e89cf031a062c28248bd80ba01e444388bd148f17ac5aa48bd8c7a17c42cf88291c5632d442b811d0c9e3462448c89116c50f8e03c805d117a27dc4fc891d137e2acc7b2842b0872164c18383b3110e221431e8a1f1d6a2a845318b63151e16d405f8a4707c22d9419783db07c621343a782dc96cb090c3df857116a90f8618383e118b5291e5108781148d2ace02e8079117a27e44df89f7123a3d9421584390b260c1c44388850c7a3ad45b1880315662b441cb85b50b66207405f8ac386560cb41ed81e3109a1afc5af4ab38b2618f45478a63154213041838c510766290c44882dd0e9e21341ed8f4c951f1c6c5aa48919006288431e85930f022242523c78317362d8245ec42b086a20a41d988bd0cb22d644438b9c917b164c4298781117a18ec6cb863f0c7a291c5b38b3900d6222c4018bcf0f062f2434f87fd143a0c7c18e8517138d22f642987810b26374445e8b671bd622144018b6311231e0c5b0869f15861ff418f831d1122272a45ec7810b26222c4438bcf16721e0c4018bc90d3e1ff418f831d138e22267468517151e17a62f4860e8e3b1d8c363407980f20e465ef8bb480f301e45f48af906fe0e444448ab2872320a41c8871c9113167c1bf88290be2164c460843911791dd665e8af480f3017403c89f7123a27545b28bb715f22ed41bf880d0df21c4c3848719175e2ec45d986970eea222468f4ec7940a1b225bcc59b063e1ff25b2cb6516f13a960ed8f3c8a3f188428f45079846306c5fd88950f12141c2a94e2d88562f761ee8e6496cb3cc4763807913ee27544fe88ab123a01741bf880d0ba61c641bf8b6517ba0f747bb4e2b90520ddc7a4407980f22fac5da4df79bc616d26f0c31d12e5147e08f85fc89cf17f428f860080f301e45bc4005819e001404e84e70b8d3496183891b12ce0cbc0678005024614243004c5392ce18025cdc8090d3e164c31e8ac30ffa0c7c18e889115112b0e404869f0b2618f43fe860f063e0c7428b8a8880f33cc403c8ec691233af428b86770bd3063c30a407997b6017403c8b9b0f6222442f48670954f3b3c56145e986fe1c6440689d312360c1c2c9863d1ba2174c2f485b30b6a02fc195832d07b6078c4268b950a762a9a5cdc05d173634920d1c1a3175322e44754aaf863a276e35387fc80f320a45cd885717b6017403c85ed17520dfc6f08719101a274c4ed891b12ce264c7b78f0118a620a442987830f121e0442b842b086e10e450b88b911d6174c5578b97172228b434f8df7028a188408f8c0b0bfe13fc3a24df79d9e308c0d1861d0d0d31c61158356954f2a9c6388a989bc7056c05680e280f30dfc18383b300f234926f0cde114dd349641488571753174c5ee40798e3220344e9891b00f12e6e32c8ba9173533660ad85b8996b0c1c1ee8e65076e24cc4a04ba98cb22f6c5ce865900ba2bd4327882906fe2ea4406871917ba3b6c18383b30b2618f403c8dd11a32183c2d985b512320474297815b12620edc5ec83db00be21346538b9897bb10ac5b24ba98c9e0c1c1d989d312363b6c03cc5930c7a37442da8d19017e056c056813d065601e41ed8c0b10992d965cc888916b12a1e1838a86966f3eac1dd4ab3976a2f745c14a998ed62132543c3e31c592a062948c2294870c1c1f18d2480bb01747ad43e787ce20d414483b4942f10e421b8bfa930b17545884923861a3d1a296c42b021d141618e8358848b14b417e410f87be042e0d0847481eb2a6400880150026266a02ec05d048a03d45828ea5160a0f947618d9113c624c41d98e99060e248c5d683b7023e048c13489ef115625244f48929123a2ee46e784c1065629e40ed8bc31bee2f5476d8505021e2cec08583468a0b2b145468a49019e233c46a8b9f112a22842c385050bf1248e5828ea51d8636444f48929123a2ee418383e5065602fc6fb898517a9043e4018fbb16d228241738cb517a103d612283b300ba3a64087836101ea2be457b8ecb086a2bac7648cd9160103d6087824500ba0d941bf837d01ea285c1d98e991d96248c5d440f5821e0df41bf836501ea285e5978bb51e462b6a07ac10f06fa0ddc1b28fb901e9248e5968f2315b103d6087837706ca0dfc1be805d048a285c21b8439060e0ecc74c8ba91daa290c5438ac11b2227a44f18977129231944298b9b0b0e174448785f90bfa152c24e812317f6230c07a889712163c0c2e3451d8c5638aa087c24500ba0ecc74c810f15f22bdc765843508562bac5778ec91f79043e122830700ba0f941d98e99021e2e8428e8923123231cc4988c6513de0edc42b85f31b21248e28e871d07ca0ecc74c8dcf098229e40ec81db175e2a04459cba1156a28cc53b830707ca0ecc74c89e71b221d3c2948627116e3b6c5c988570b0e27dc4fa890f12661a241db86c902461c7c44d869117611c765d0830707ca0ecc74c8bb512462ebc5ed8a811b2222cc48c89310e392a064f18c6514e33b6c42b48b387ca) (ReplayFast.packedGroup 6 0x19e46c889e913c624744988c65076e0ed442a878b00ee22e448688e514fa049c02a814904da076c1974a7d8006027c1f0826c92bb19642c983b3084610d44288a7b173229bc4ae8d9113d626fc54f874f0ea2164c5958b9510061a643fe831f063a273c73f8a7d18312a7e32c8a3f0f7215c45b64a7385c61d643dd4a4d804600941974a3f8df21c1c62a881c92bb1964515867b0c6218bc55688510cb6285c79a895d196925ee32e865511160f94414830706fa3f0c029897b189e27a44f1891d12620cac62284c1076e0ed406081db024e23946238c6510aa1e2c136497b86fa20a41838fc307ca19e46c889e913c62474498832b188a13040ed897b0bd6299a4bdc6590caa20a45568fa092bb0b8c3ac891f137e1ef2462c1db1f41014e32c8b988003017c000805313ea32044ae8d9089fb17445b7405380be00040298039006a29cc30f8a6f1b22161c4f489770b8d014e27e882910a61e2442b8437087201e402f800100ba014c237859f07ca202c18388c513d2278c4f6891d126225244c9895d12f227fc2f7c8b9142e25ec48389610bde39640d145ef8d0e15c42b785ef0b0e243c2fc849d0a1127fe048808d0d0d25e65b785d11721257630f8b6f12a7174474248c590520ecc6c88e3713ce18bc30f8759145e2ac479a44fd80ba01e44458bd880a7222c1be8aa300a613f44fa8c811b22175474244fd86fa31a44148eab10a61e0c62a8aa68987187c6c8405388de0f9441483070766205402989f713ea2474640832b188a36444f38e79017e076430c874f1189014e4148eab0bd63da2000c07900ba222c2cf805f07ca20a42c98b6512f227dc4fa89f9134224744ae8977190224cc4df8d911c6e20d430c862f147e1d643a88be900a600e44ff8a4d000200cc45b895314ce130c2b8871b09f9014e41483e5106a1d643a78d910c5e186471b8593060e014c5fa83b50b6a02fc197824704862a7c3c18c5a953f164c30c85b5017e0cbc0ed8025153e316e34187be953f099c3c0878b04da243445d8a9f1579014e41483e5106a1d642c98d910c3238dc1838439086a10dc0298a2b0b6a347c05f832b065e091c12187bf0f121e0c62d4053886e10d421c859307ca0c1c2da80bf06560cbc01282431a3e091c3df87890f0631540294d1f81223b3a5f4c82906c229ec21a8bf4947f0c1c51f8abf0b6a02fc1f0832f1176078c3afc9b10ebd25e64bc8a670ba229ba4bcc8291d5629ec42b84370872214c2c9888b08de202c5ec87890f0631545f48c5b13d2278c4f6891d1262264c55684370872167c1f28829142e22fc48389791c5a18c468f8e5980aa0c1c0a78147166e0cba716c8bf12f2167c0d18cb51a3f1a1c2b885ee996b186431785b5145602fc1f08c2298b7315440e83e51b2238dc41a862f0eb21d445158f810e3e2e5262ac80110062cca5f4c8291d5629ec4458bd910ae214c3c4878317d225dc48e89a100a7167c40e86f918b6285c62a895100a6015c2e88f5716e6078c7d64c5b8ba22a9262ac81d0df210dc21c859f07ca0c1c50b88a311a2256c2e88f5716e6078c3a8832f0d621fa40024be99052214c3c1878910ae10dc21c83e513d2364471b88350c5e1d643a88be90ba220744008b7497d32fa451b871f14752fa67c0871f17bf17445b94bd9973217445bb4b9b87ca364471b88350c5e1d7460d4b658b26017c1f2830706fa2d944fb89f5123a320462a4987817e261a5b2c07900be017444585d510523aac595882910a62a8c3c1837d18d2200c1c98aa78bd620747ab8b72954717ac5bb4a719dfe2bca02fc05f15e222462e88af480bf01e402e805f112239645c6489f8ae21e0c3dc489190520c1c4438885113e2244547842b07ba0ddc17384731286250449f891d126631941958dcf09820edc42b8855194205240ed817d0caa1e2c5398ab11e592246414830717122e9c5b188910caa160430d842b07ba27d464e896f1266259c5de8689076a17e413384ff0ed61d2a44fc5f114e227dc4fa89fd126622ac44f8ac3151d18b65fd88b90c5a23ac553489f923a20a41838b8916c610ac1ee83770a5611cc6e783b7076a130416d889e94e317c4414830714e22a8c32e865916b210ac1ee837705ce2154239878b1286250448e893309820cac6e783b7076a027c0a481db18c52a8e414885708562a3e7c38b5694e320a45b1842b197a2e62282c31f063a272a02fc05f0a0a3d92521c37d1486130461145058b3e01e402e8887110a141453889f713ea27f448e88ab15462a3c561c42b15670f747ac4aa3926620a41838b6308560f741bb847508e60cac6e783b7076a13040cf82db013e3a92538c829154610ac5384aa380ba01e4547c887128f2d6445ec5d116a922464148ba7128e2d8a314c42b10ad141602e8079110e14144fe88ab1c5a291a282c37d110a221c2828829060e215c42a8ca10caa19745398ab116b62e9c1ee8e2d196a1e2c4a188b9123a2394521832b0182049a282c88707c710ac523405f9eca0f8c2c985f100f2167c414830700ba221c442863d00be21544fb89f91c56268448e8929137e2d8c547850515a216d42d980bf0c522c941b28345065a0cac11d83db1a5a1eea314c4b110060e5c40e8ac316ca0cbc1ed884d0e9e1afc7598b5e8a0b0c1c1be863d0b2616d405f832d0656078c1ed8a9916bd))))) (q (q (q (ReplayFast.packedGroup 6 0x136c2b483e3120a154c34985f7050909ae34c85930b6a16cc3fe80d3063a39fa02fc43708720f94183837d148638bc622832b142e18dc45b81db018215a444d84d70a0d014e21a8b2f10060f9457c8ab514ee20a418388530f12285c4b08b710e3620747c98baf03c61d4441a89e913c6268448e89491d661ac419784b1096612e43f480bf0b7616dc28486190b2617e45d0400595f22ad453b8829060e0ecc443888516ba10ac1ee83771bce250c4a0893f123a24cc63284c11b9e0edc1da8857194221540ed817d05762262000c00114e2000402f882d00f220a402e83b3000a3b2c0298aff111610643ba888b15de2bdc2c9859f14222a5c1f28829060e27dc4fa8f49123a3204499836106f20d8c6c88835076e0ed45648aeb0c321d3c08e8267100616d42d9881d017e03743ea832f03b20aac035824b8a5e1852029c8291d961dd457b8593141e2a541f2830713ee27d448e8c811266364471b8835076e0ed41f386190c5e1d3c3a8811d04ce22dc4508afb11e2239434c87471a3218542af8053024e000c04f81e9065d014e0b78676800b01e40008a55152a017c1f2880b1052017421c8435086e10ac5758aef10060e4c4458aff00a6245440e80050df236444f489eb13c624744df8c6510a61e243c188bf15fa2444497871f070e2bc457d8c450ae21d440f282e90f81014e00085eb15e1001657f843515d610ac21b8439084629545078a95105a20a41d986190c5e18c430f8af70b2600144fa89f9190226fc41a87590ea23cd468f88bb15f61e2448b869905d21ff43df831f063a39fc37c8f74800b164c57f8a1110a61e043c18afd0d3e1ff418f831d111230da000c05f07ca01e4414830700ba00040028ecb00a6222c125862b1b22278c4988c65076e215c65e8ca110aa05f4232424b90523b2c5ab83771e92394a029c8291d960f94029824b0cba196c32c826b0c5636444f18c6510aa11965378aad07c30c1c4f18931076a0aec1db89e9123a293403b88b917f624344728fa50b0a160c09381db1ea109ae0298e4f04970f94414830710ae27dc4fa89fb123a32044998993149a364471b8835076e0ed41f386950c5e18ac28e874f04ce22dc5c488d30ea22e1434c8c190e96143c12081d91f95090626586cc80a720a476583e5060e090442b80530c56028c123ccc91b21014e1be805310520c1c7e18ecb144e29ac7e0424186fa014c1838fc307ca27dc4fa891d190224cc5268c45098236441db83b503b618bc7e440058856001454740a386fa346a002c88b000a19640518b7f155a29bc32c8b99060e0f946c889e9123a278c49889eb137e2144120824704961d64171867d0f79092e1838d9113c624c441483e50872032c32d8a1711c219540628127077627a47d081c50b42243a123c32f048e090c33e85dd0f7e2dda120c30707ca19544148c450656130478388c4814718ac5bf405999920caa029c5e11551001621a83e500a629ec05189ed13261a54002861f12f620a44f18c6510a60c1c4f4891d149a27b44c98949126210ac21b8439101609042c085dd0a3e243c2fc862d08ca127402c8ee7142d09064148853123a10ac21b8439060e2e243c485ee800b25ec05189ed13261a5441489e318ca214c49889e912ee247447f842b086e10d421c83e5060e090402a805903be0f8424c8005018a17242ee85ab142e228c46181a311c225b445888f90d0e049c023857507761e0c17187b704d6087412545ab8f122e62002c42b086e10e45c487890f06285c45181a311a2256c34380cf0ae22dfc2c58004893310dc21c862b17121e243c18a17114623444ad80cf16fe162c2e880048483028c4f689930d2a20a44f18c6510a60c1c1f289e9123a29341208e5b13fe015c065832f03b6078c2ee849908ca285a24cc97112a2160c48784990b5527fe4148853060e0f9448e8a4d085610dc21c85dd0c5b11943168b76848318c4120497b94d617745334695955218ac4ff46799e76285a232c78916ed0906317862b1e6a1e245c440a3886e10d421c83e51052364471b88350c5e18ac30f8a27155229ac5948b8910061d643a88d1f1e6a2e143c4885313ee27e46ad80a3137e28fc40e87bf0e3e2dac1208b8709ba1b9a029c43507ca20a4183837d00a627a44f1891d18ca29e4195885301922ca45c48b8510060e4c3c18b870e3e2072029c829060e0df47e1843707ca364441a862f0c56187c5138aa914d62e243ac8f3511761e24486885313ee27d448e8933188a1a5459b400180be0f94416807910520c1c02e859f0002223c02986550cba1964232895d0cf225ec7ce8bf513d2278c48e893106563bdc1db497b86ee2d6233cc82906fa19e45fa495d8b263b6a33cc829060e0df47e1865507ca27a44f7891d115629340878aa114c63f02029c59f07ca20a418380530cf23b2c42b89f713ea38ac48e8c8116b636442c9861917ea16d41b08365017e2c94197880303c620743948b5e8cf30f944148307087210dc2158eb5143e2a845318ad110060e5c40e86f90e521c8c5af8b6116aa078c34583e3117e2e6c4f489a1123a243c359832f096202fc2be85b687c71e3426e8daf199d014e2cf882906fa0f8c765885713ea38ac6408b5b0b262fd2000c07900be01740008edb111625ec4ae80530cb2196c32e865507ca20a41838aad14de) (ReplayFast.packedGroup 6 0x2e3c1a483470b6e39f410984231bc62c141d3895116d210945a949518fea0f4c1ec829b084124be4018b3b060a204c3f88361065a0cac0ec83ed0d962da45e183a703c62c1248bc4df16f924562db85b31bc63794489c3d305360f62488c0bf019216dc5c749058b9e2e3a220c3050df61a2c67589df042626741f68c4318221b841a4817f868a05fc22048d187be3c52465c1fd0d9123261f6837703c622ca462c431060a36c468748c1933e26ea051c573014625aa430c34710c210bc45f48b39342247435888998fd60ca23aec45907a11696113882b168d148e41284f9844e2d1a27bcab7002600444e244f38d1e0c2448742e98d3e3402159c3f30eba20d2147c8210ea21a2c37d878305d2214c15986df19ca331c4d48d5b004e149c4cf8c81137a310441a85a10f72055c147805b18ee19ec4b684f90ae50ace3c1882105d2214c37d868b0ea213cc2a682b3137a26ec4d08c810d5e20cc24a84f712ae16fc27244f78a4e25442d284be89330e3c1ab42b390421e0c17488530a9a13cc01c88550566060437d868b0ea216843dc88bf114625a44ad84990d5e23a44f588330a4a19ec2b944998a9a125429184e50cb215ca174c7830df61a2c410875113ee27d44fc89a11ab632044df8c410d5e31746618499106620d42d087bb051e06dc29382b102ae308c45d891311e60ba468781e689e71e0c37d868b10421d4427b885313ee27e44d089bf09e61aba27bc4df155a1e0c37d8751113213dc3dc489980721e0c37d868b10421d444de89bb137226846408c6518821abc62e8833106a215414784b902ae0acc611889885671e0c37d8751057a0acc66189a70f7522662a6888983022fea430c347057a0d223eac229072a09823dbc0c106160caa063c3ed06f224744d083310652031c06087eb06121ac4359875b0eba12cc60a477b91163eba3bac5b50b6e05ac649475f9d9a30f234ac7f91d7519e6389880c8cd7004c00a803c8ccb19946674669805600bc2dd466785ee1f7231bc861065506f60de81e88c6b1d443dc463191761d7a316c9e3129217e22fbc93713dd17be464866a8bbf200462645ab83c609322d0c091011e1efa2c2c77b1915160e45f88af008d15d65c485cd1731154e52e8ba28a5b176c5ce450990021c8c40e4507870214b226dc7571065135e18e8c7089831d6441a449999861d446b58c4088cb0a4441a405d80ba3d6a21bc5d116210f8630c8d44870f0e040d08478855b177c587428584263b62106c693041a1b82135cec70e8d090e251810b8a5e1332051c951184607846fa40799bc616e203ac42b021501760008f5e80a718f42d94005813a03da000c30700ba20a403c800114ee28cc55a8af9000a2edc1f2805311162d74215837700ea2e0c1218857194221546ca80a304d627a44f189ef123a24c44558f07076e11d40be8ba9034909ae4148ab506ee0f9453b8d91106a188c3a7898d14ba31145d781d91e7d090e1bb83e5060e27dc4fa89fd123a320449988ab1e0e36441db84750c4618cc0b882ac80eb0ddc21588290b3e01d44ae838680eb167c1bb842b156a28cc4148857193a27dc4fa8baf123a320462284c1155607640ed85f11165014e000805d00f200145db83e515f22ad453b8829060e223c5d9805300ea2e0c12188571942215413589e312620edc0be828507c109ae3c18bb10d3e1e041f28829106a1d3c3a88baf0e8e3e4c76340a387ca0c1c1be80a3123231cc49889ef076e36440be86231f15090e5c183e5156a28cc18389f713ea247464089331b2220d41db83b507ce188c31986350e9e1d441338ba1114222ec5d788e5121a1a6460c874b0a1e09040ec832f018a168c093890f00e607160e2826c80eb0f9455a8a3314ee20a418380750c9e257421b836106fa0d9456d8b2f0486200c40e8a3f1db62e4c334826b13d2278c4d0891d126231941db83b510aa1e2c7c98bfb175e241c0f1875114fa08fc358426b87ca0ecc6c888350c3209ac2da844d01a6037409e8d18886f01d44ae859f10520e1e46082858be23b6a11ec91d065501d62cf83e5156a28cc53b8829060e215c4fb89f5123a32044998d91106a0f9c1db83b50e9e1d5c3a8814d0c6e22dc45d805b175e306c09185f511a624344b18699121e0714136889500ea1a445d8871f0d920764622837d1a49014e029823c8487199c5c9423d8002030e4568b9280a7017403c8001000a223c21a8b2f0726200c21b8bb3176e0f9457c8ab514ee20a4183805310a225741218d9113d227ac4f189a1123a356c4df8931147e207476d8b9314e617c43338a17018608f45d781e30ea23acc465832e847b241c5198a77060e1c7c5b88bb109be1b7c37386910d2608f444b826d065e027c1dd40c394e610e41f28ab5146629dc1838c69065631145d781db0e3e2dc45d8828509be1b7c37380c30d223de2142c437087220a433c424392ba214421a8b2f1006108c1f28829060e0ecc30c828515b628fc2da8edb017e09ac41a8e0113d224741958243065d09ae3a8826b175d0a165b8805f8bb22e4a029c0790b3e01740008005111e10d45978393100610dc2118bb3176e0f9457c8ab5146629dc41483070766014c4fb89f513f2247464089331b2220d430c87570eb21d445d78b710e36017c56d881d1f261c7c5d8826b1742189c5c98f351836)) (q (ReplayFast.packedGroup 6 0x283455b8061005600a400587ff0cd221e448b8c76940f2adc5108a1906c624bc007800d001611d462a83db189d280e4a08c811a39007e41083ed140e280c00f89271252320448d894313ee343c52a8329191611d442b885519420a442948153056a05dc6124cc385961d1a65ac2d508d5327613e845b07b1324e1f68431060a0d8c4fb89fd123a24a44558329068a08ee11d8c8b87da11ca63bc11302063a4c0c8887298e30c141b1842f01e60d1a62dc3eb1dd131561b184251a45313e1e98982989b06140814c4784fa0f6261ec00b001e00344e785d5146930de39783ac9857206c40b872d07592e6e3a8883c956f003c006800b17362adc5224bf58cd227325f4c83707b62b1a334c061005e00ac03185b70cd2164c3254a3d945a172451a494f80b220d2457c2310ded1c26017802d0df21c2451e40c9929e22bc02380c9097d13061f984c0975310f407683468bb7176c4e74a7b801e00340058a3514f639b25cdca35001e00340058e6e96cb00bc015863d166f164c2dc4ac78caa209c42b85fd084604741e94ab7946a2adc2ea89ce956f2834015802900160ea408d81170352040a53dc00f001a002c3158a7b0b262732555c33b08fa0cf2553c92d06912a8e1e8874707b61d3c41e4a3d9a1a28f254fcd5706792a5e1fc83d08a5710a42954a8f8f12332a086c10d08e9054623c815108e529f613e874694f7003c006800b0c3218ac6e889cc94f32664538c0ef139d04360cc80e7005600a40868113141929ae218834494c720a46cf4a598b520cb252ac8211a3921ee38981e310f62032526c195031e0f5248bc911122e06ba3cdc6f10dea1e6c1184a498d1a1a3c44a4a438756206a51fc8210f063802513c2e714b1287e0f1871105ce22cc4a18472942f046c08b8a05830a06ba497ca2d146a24bc4bd49ff8fea2636225888110e525ee2e48a28897b1d4400e44b7897a12dc60a496d919a278a4b1c7fb035e060c488861092c3157430a495b8f5221c2497c7fb1bad245e0c38872922306240d749058fea206a3f2c76f0eda01aa3ecc2130d220d24078889a8b070e8c208c0df067109ae27084e317f9032e209841500d5010e4008803173e204c40883610822010c0658ae7075609ac4ad449f9092211c364816b19f109ae2588ac71496160c7ae8bc28197010c20888011796200c59d8b9f102620441b0849f16d203bc18280cb120a2f0c3458ac7149603445d685870fb22d4c7c18407081209aa3ecc4251df60d1c319c92d0fdd09ae6f2806b0a76211a068c4670c7a212c4238407081214ec03540cb958e292c2e78f5d171d010e5cf89170fe224bc5e1881300861d3c36481d917ae200c59d8305064e20045e587f506c20eac1d48b05140a2da410983ed065224646088345084610945a983d907a20a944884043925e2f0c5eb880316760c144008bcb173e204c3fa87f106c22b1c5628a8d149629241358bd1019623f449389411376077c1d583a9160a2da4109870707da0b9c1a48345140209243dd824f08f6039c07880f3084610b45a981d903b61e043c28043033237ec3648e671da22fec089829d112e01ac24980d11381077e48b8b9e81972f5c4018b3b060a2e7c3f9836101962b9c0ef8b69093f25845be41df8fb22412065c91b190209ac5e8892f17862f5c20884b110062cec182880117962e7c40987f30fe20d845638ac5151a292c52483ab07522c145b483ed05ce1f64194832b140220f441a8b8f03b2077c0ed80c501962d4c30c86230c661f8c3f286c9175a22dc29d889b0ede138424f806b09fe255e099861484d724bc5e18bd710062cec182832710022f2c5cf88130fe61fc41b08b7d09be25845b4895707562c14109870b04d626a43ec85cb171d09ae37387810ec609aa3ecc3ed1902246c3ec8f4c92c32e7c1d489578bb22b9a497c361100620045cf84110962160c1d5891795ce17645be49158b0e243a3ecc6191079160e5e5868b0d522cec1828ac5151a2c1410981e30e021b4c4ce89a5188630444818d2b0dc20d2412684df09c638d407980ef0b0510464018b3b060a0c9c4008bcb102620443fa87f106c210445eb892f07560ea45828b69042624541f68329123e246445485c518220d14211842516a6245c5e1868b13be1c043a7875104921b845e882d90f021f6248bc6cb1eea07d450283d107b224460ae84208823200c59d830510022f2c5cf881310221fc41b08911160a084c48a895716a6245c3a7841118962f0c4ef8ceb07ba26745b48c1107520d240778ae688231d3c1098305158e292c1ed832913be24645e18c110b0a0d142088f18922f2c1448a8bcb16760c1442486c707b62f0c1948701123e171448b8d2a92af2e7c4088ac71496255c4248847080e37944adcd371771255e4888b0510062cec182880117960d845638a4b0e9e255c1ed840913be16145e149578fe62e7c4088ac71496255c5c78e7d1c7524464018b3b173e20443fa87f306c20e9c1d5891116d1255e2e58b7c922b07640f1895692230c141938ac714962b9c077891112b62d4c4b08927068e108c48a890492c32b9c4888327158e292c48d832b07b6212442589050b6e37946f1829d07ad256e182842507ba0d1c615892692af1b2c5e1492f8fe62b9c4888b9f10062cec0778305064e20045e5836117ae24bc48c85cf1822) (q (ReplayFast.packedGroup 6 0x3c0e34586e09e0308240eb44998626126277fc38f0a1119e61c186789dfb1d5460d49ab842626aa67fc65519fd133e25484ce8e1b1d3c3864ef9862a1ff277bc305065539ae2638e6a9dd31ebc3a34c93992633a2773c3971039034616f80d09dc31d6417287ba9da70d6477e83549da31d3c3a24d03900e340a767c71f10313b26624846a9d8f16643fe48b58b3622d275fc82110a53aee41283df10693a962a285510f7121f6218887c9d3f145c3074d719ae211ca74dc2e708f5129625287fc8f6b1d3c3da884d07b611ca749c13b07ad3a361f6832a9cdb1d4473686ae9d0b356c36f4e7f8e1211d273cc4a709a139c63828d3a9cdf04ec30a4e6d91d227ac4194e67894e133272ec4a71965292e4b7892710f902de2c38ef3149502d605b80b49cb7164c3fe478f8b2a1e3a72cc11b023202ac0814e5390121ff2727c0df0b6938f625487449c77111471d815b181138ee1c483388e4b0c541898b2507be2c8a390c7210e4935464028d5082172fdc0854a1186b628441ac4e2f82d215e400c80e49c5b09fc3a549b786760cdc0b389b69c570c5419b8dfb8802100c0354de7862e1a7419d83370d921b2c0b3853b136f0aa403548a3914626da6f2c321064627226ebc72718d537464b289fa9b631a743664daf8b3616644e44d9f8a7a05ac035458d8b1a3e1269ac3150821329e42588470812329a650c5b90d8a0cf23adc75b1a692a764408c88856b2a740098011002a27220bbc855194205dc15a8bfa8e4b1c943bf46b5804e009435a4d958d5622624b0c59312c23462549ca930026005400889989ad70c141b183449aaf1fec3f9835706b6064407e4d37850a0d141a3821301de2b7a692cae916322c1c58d8b0b1e2a2c22142cb97050a2d0a068c2e51849002e00580d08ebf002c3af40cb8016032a335c00b0cd5161600585848fcb002c3f24d23801638ea68dc00b1df1127e005849e8eeb002c3ba407b801601ea68bc00b1f3d34460058d109a1b002c768407f801601fa680c00b1d7d29b60058a6c80fb002c03e403d801600f2040c00b010100fe005803e8083002c0204a8980162a2267cc00b1bc9332e0058dfa9993002c71e4cc78016345a653c00b194d32160058c84984f002c6134c138016304a035c00b00d517ee00585fa9817002c6054c1f8016307a661c16b02be0f52220c365088132ce29d84cc982b209c330885297eb27144e785d113692d962978518956f002c74d4a4585361d2a51ec299050128d60b0848c945b05940d64a0d82be04fa444c5451111270e34f88050ded080e19c833d0742080a334c5e11399176e1f6883c80530774184832c803f0e5472e400f8bb6270a005ca3d001500362e589ce8017003c006800b139a003c006800b1ce228b4014801f1489091e1238c448053003c006800b1ce219a4522401f803e28d42ea8a0d072e00a253ec69f0f4a29f2551c8350fc61ac254fc18b01f929ee1f481e5066129e61ee830713bd0186147801c80570b64239402980c200ac0148a1694e31f9c4294a4b904e198442b4669803e3eec44386689483220440c47d58e4e1f5251cc60f145315943a24a218f4e19b443b417782ea05dc42b4a1984660b4c6614a1590ee1f244394a1185a208ca4bfc9a70f7d25ee17383ed1c0124be23988350e1332044a042bd904a20d20dfc5d7139d018e15e8062821b06fc0db832880c70ac4239402f813a3052016c64f19dd007e005800d001e007c50a8a19005e0c344c1802d138e29ec031402d925e00ac0168089880a0cf2031c00f001a002c4168bf5146a002c007800d12f6007c50a892f005600b403189e913aa1c24522897f0675018e01787e7003e2854497802b005a2a7a017c01f142a2adc5108a19125e0184017802b001e0034031800b005a043421184250862260c525833d07b610144e386690c9a29ec508883d01121d3c7db4a11803e2854005800f001a286455b8a21021a10944c1892f005600b419e84050cd228a451a833b12f627a44ea8709148a25fe1d185e1133102261ed892f001e00340058837107a2e6c411874f148225fc3ca8a110cde19b40448c9d04fa18343a44a1190ee1fc43f98aa3078e1842086c10d12f7007c50a892f06c23a7a086c01f142a2adc510892f0056003c006800b005a0434494892d128627743848a4506760cf41d183db133211d40d08a348e1324bc015802d003e285419d800f001a002c406870914220e7c2edc5db1331043650c800f001a002c1a3810d128627544bd89c3003e2854497802b001e0034005802d067629c4506839f13162034384c7130e1228e2538ca19001e00340058a7092f728641a3801f142a24bc015800f001a002c016833b074629e248bc623104620da2e9c8851965043650c8347003e285455b8a21125e00ac016833d07b6043200fcab7144228642e98a4b0862007c4bd89fd1156245a4bdca19145a2adc51085d3149628d4007800d001633b4410882712f6271a00fca2d146a174c5258ab714422864218830506c6003c006800b1252007c4fb89c719da209c4bdc97f16ca25ea63bc2e7187b15c43df4917943230f45068305156e28841b18061005600a41a380e7122e044a627c3e91ed9281e1f48329051611ca48bc199035e061c0c18a068ba7002c007800d147a27345168a35122e174c4e14917987a) (ReplayFast.packedGroup 6 0x41ce18e807ca0e3117c23080148bcf16dc73e80e28bc7179c2f18ad2a0df0fb423a5069a0ca41a2836c44507a541ae27f85f8a0d306542b282d520cf004400a89c0a0cb15940ca82d50025418e28b9010a0c30b9c700505f802a004400989cea0bb24041db86190b4d41361ef810f209a250282dc26304c20a7c17f50598f4e21da82bcc811c390ade0fb833a850f07fc4db86cc8437116443b41b7836e0adc143821a931f263c343505583a2072c12f4e0f8a7a221c82a848d091205941d4806b053a383c1ea50558a7a0a8c0358cc305861d9404b4ff9874e122424582f302ca01aa657c0db0671102e206840b00d52a0654086109917164c68c8a818c1e04cc287806a8437086c7fc81e8805f208421886d90d2200ba0bbc3ed1042250c4f489f7191611d46878d1d051a05dc0a98a80977f1fdc3a68a1d177d0e162398caf06510dd62038e3886df0dd4568836f15990dd61c2837516491dde663877720a721244238645019500be1f68363060a21544fb89f513fa24744948c8111560d141a38d1d1806281c195810d02aa14a401750519a7237f475d504f8eda1c7c6f486f32002073c3a6504d99023182825c2e7070d41260f783368eef1ddc0654c8f94ba1a2c6474f458de63d1437a5047910e346a822c7a90025410e13d8012a0831fec070833ca07f0ff41fd806aa07b102481dc40700d537e63fb8df8a07302fc2dd503784fe075a81ac44506ad40ce09f806b031a101c13983d0a063302c426502f879a401a630c5f11cea31826cfc0d30b69365e6cb8d9e936f365c4db4e2b9b2e38aa653cd97194d379e6cb8de68017365c00540cb9b2e032a2c2cd970b091f966cb87e49a47365c6914d1b9b2e346a24fcd97093d1dd66cb877488cf365c2334d119b2e3442686cd971a1934066cb8d008027365c00940119b2e004200acd97002933e66cb8cf89997365c6654cc99b2e3322663cd97198d32166cb8c84984f365c61340499b2e012260ecd97183901ae6cb806a8bf7365c2fd4c0b9b2e302a60fcd97183d28361eb83d1031a2832816cd970c7e18ec035502b81be058c0b284110ff616d23afc0df0ebd3d066cb80151e8140a63fb853b0a7a16e2813cd9703fa232c365853b136d40965e8843116c5408e5978213176137ee6cb8dfa8ebf365c208833b0ebe0a940b5841ca0430aa4153833ea03f1c2475d501d9b2e302c3a34fc59b2e00547e24fbf9b2e20241ad86f51f7e1bca80dcdfd0f71406622d83d1059e21da80bc63b0c29216e218885aa02b40545eb88231759405641088271755404e5e7882117a140463a58745059e0a02807cd970026004400a8982a0131d148048748a01b1fc44348744a017365c3ca8d010e9221c4804c6a7200f0b34140407b9b2e221c03d4e5590023952802c5d1162936f63ff8dbca007084c38586e49cbf0e9c72f50018ab612a428c4fd983163f627ffc3cd0e953ff616a82cd0e8d3fee09983d69ff323d44764ff788c2117c07a4ff5842608540f34ff387de0b942394ff18f3a21ba2aac55504893fbe21a830d069935de4108d769fdb20846e38cf119d13fae1478b1a8387070c1364fe999e218a2672c4df0dfe33927f3cb09061a2c1a697c3631a5d3f965a481e315d93a267448aea9fc70d8c1bb8aea9fc32c2c58483df1a493f7e0c884629fbb185c307815f02793f6e5a6875116913f66059813c9faf2c2c5838acb16123f561b68425021d3f4e37f86fb16ed19ae6cb80110cd53f463458fd09b871a2c6e14fd18dbe1c0437d8afe8a3b14745c1862317413f3e11283569f9b059c2104fcb83263ee27e4c45f12b53f1e229845d16ce0f745a84fc39b2e004c00a8011138d3f0616382629f7f064460e4fbd972a2d645cc8af507da1d441bb89de9f730b4c68b4fb78bc22b5a68bcd971a2d3ebe11c8faa80030c9c000487d86da21f27d6cd9702b601aa051c0910145287e1bb8a1e9f57213c02e426b807209aa7c0c32700b90f9e41283e69d9720947654001909e0002462c363118921ee1bf887a834702340d14e6b894e39aa741c7f91d053db651d8f809dbf0ecc76f4ded905237b2314c8290c5129e61bb8a78989f0ddc627451f9056147a75ec5651d793cce4128f6c911302444444665904e1992760c6a31d813aae4148eaa9bdf20a46f74e2d8d4e38b24e1c7a113851d7618d875c80871ffc02141c58512071272ec69b1e652efe1658bbe899f156c26746bd8d7a397251ec1c914793e966cb8013002200544cb4fa39b2e004c008801513952a7e0598a9e9f43365c008801500262a2265bcd97196d345e0098d169f3f0ffc4254f9d8712113c1ab4f99886a3b627c9c3ed1aeb0d8c6ba4f8d8862084c6b54f8b86421ff27c3c887108d3d1e4408f469f0b01141c08250895b12b428c4f83904233b236bc6d71b913de641283e5129d3dde1ef8a269edf037c1cf833a9edb0f9441a4f69886235aa7aec1d104613d6655389ae9c331c7c70c4f5591163d527abc7ff11023c3a66dc27f0e8d2a8e1f681e3119227a455188e919b53d4611083569a7f109469f44418ea211027a6c44b10e13d263ff83a110353d1e3ff8ca89e7f0c141a44f3d90f2205a451c68f036e1ac23c8c8a30f213cee2dd85b50b2a133279ac349194a0932725c3051c953cc600c80e29e5b35e442a4f1991ee0872783c80319a5)))) (q (q (ReplayFast.packedGroup 6 0x11b6085853921d61ae43618ffd1b564424852872d0482164c2d8902d0d9e0d742368aab221b0174730cb4710d32cfc375c5d116851b3e2c9872d0e523ff440186eb1a921ff473086cf10d20c7c4c1800101e9442600d824b1d7a065400a50e78b9a436c5cf4aaba20e1fd45554fc79b922d0a6d5d0eb0d723ff4361810b0a721864884824b214a1ca438f872d04821ffc02585930c7e16c431e902d0ffa0c0c886910f1f8e114c7308daa9f8f108c2318fdf083206c40c382ab0226099c7f0911121ce3f1c4355111968e2c8c5a68aed167a2b3c1b28d371946412a873c82521ca439c6c84fe19fc22c7a887c7ff220e118c4408ca8a21b108c230844f1a9221a418e831f0a0a403c7e190e5133600744c58ab3104a442e3848836a213181443687449b570c946d58c8d0021092e2cc824aa20f1ff474e831900f944164038d488497006428b824aa20717ac56a510180ba2d4a7c7cf8f171d43fe03f8462a1fb2d045c78001161d43ee0b4816b067943e61c590d4a1ef2d0c0778acea1eb0b5443750f383ae01fa875c10b21d6065430290e321de2fdc878c565002943be0858539099943b64128e6ca1d706fc08546eb810a020c875831d0d4e140437587fc9cc309d400986a71cc143ae0c8818d00fa0c7c05e50e987ba21aa873c5f7076943961f283df16153ffe05e807c9e832d244808b5e837f14e42698243099a164c31f8617003206fa6b4c40b067d21ae5a88b3916ce2f245e78f15160521a618e831f0101092e12586168c17221c7dd424b82be06fe0c6813c82173d04085824b0d721b0c7fe81bf098e42f4305886921c2020433b48698c16164c7fe88b519163464040827707820f2c3a382ab19ba1f2c375c6eb0f5d182e2c9860b10da21ac3a383c90ff9182e2c98c8b1a3209dc1e5874710d233720dfcfff032a042c12586b91ffa43843058f4121ba439c2b28015136a35a40df460b84961ae40858fff10da21ac87387470c160f2466e4fff8216092c35c86c31d3e3ffc2878240a0d337ec19e424b821643942c99069109a101c20483c1049601aa834d0eb21ca042c87490ed1e821be485e90e10c9e164c211824321ce18543c0856520d20f3400a8fc310421d2c4da86890d3e3e9442e89f71ab6337c82f50eb821643a443690eaa1db042c16a90eb8486439a649c821192543a687285930486183a872c10b1e82106c8568e6f1ffe43948738565002a0c02873c7450e921fdc1e68614a1cb0b545fb807e9fff183c30987f71ffd06fe00881be8217439485e810b0d723ff47a084c720123af400889b5139e174427b4d698e5235a2872c10b0d723ff47a090e5032a3af400a8a8aa1cb042c35c8f411d3e2a2a808c18d00fa166c3084a8ba1ba4394265410b82163d0454590bd0b26404400890cf12c140467a08a8b217a164c1218615027a019c0328e67202140262c990cf0c21042e16a810b21c52a2e20d90ad21c62a2c861860f1d7a159473c806920112a2e20d8a8b002a185426887f721cb01a480850e385aa3b5c80450e180221574737c59b1cdd43465ea90d11019437e2058d6f863235ba7d7c0990acd2c065a78bd51f5e2c02134c269171d437629784a309950a16595828515e9436e5a180011621035606a80bca1b30c1c1ee83b6a1af021c23150d586260cea869cfe51611434659d83691641433e85385b4a19b222c7dd50cb96922d7c5e18afb175e2b74855d0ab0c51432625084eaa18f0e7c19c50c5840a0aaa457c727100222ba407c80f0ff9430e2cc859b01012a2e00a801115161342853c0ad214d43065c685cd173942fe0338069083942ee5af83ed162d41963ee853509993d068328f41217a42ec00950bd832a063468c50bb8d4e3ff285cc2e716bd42ae7b085069e83419400d90ab1e821a7436190b7002604e40ca86130a1e132a85bc32105a209e613c81d6a16b116c22e80129e833d04855436f86de2032859cb050cf22da2855d065215542c674c882916a142be42b8855212a1e0c84b4ee39dc620327d8cfb1171d42ae00d830109961a7436180670a5e42ac856c195031a184a855c017002632dc09e82cd0c2a1fec0eb508f88c2117c0095065a11e164c35385150e8a419430750a980ba2d42853c15b027928a62ae8a28a14b2fac1c84cd7860e335a851c8050dee07443fe508f8a2a423a850cbb116962d8458c8bdd15bd427e8118af8a11f423c84f869d1452021400d80170c2604f403384caa13f423c042841b002e006c2688067027a01a43098565201142761cd8410a0930e84824509b87420cda84ccbd7173a19645db4fb79f6e2e5284bcbb10cb22e5a84acbd1173219645d950938d4630ca848cbc509be2dda847c5151c593ede32c8bae9c0b3edc8478e0515a9423e2e485cf15b53ede5c98fb716fd42362978e2c9e83106c7164cb9900a32e20dfc081037e3d02845c13302ce0f5a030c06113294226035850f1a01421e18a87470ece33247fdcdfb1ff542160c8818b07b1420e0c580b3020542065e48623174941fe08d8e4d0095419e0f1837704993ec62e68b9e9d3f166474f47d78026419a044c31501111cae31e8fb085f71f743eb82c3052e1cac17d507d80d6102c6574f7183f20cfa790c11f1e410e0e1c18f70a0f70b4411849b380b626cc3b05079863e0c745fa5077807e0d7a83ac5f7076d) (q (ReplayFast.packedGroup 6 0x16d4070908d062a37ec71c806a883715e420d45cd970e17345cb427984f2004a20dc5010216106c737800d9c5a273400689b49f671e548444f898e8a44e43d74f87878e1d2a20dc3150a5e106c6fd86c307a235f483482771f593a860438ea08a031404065916a80c301fc040807d00c135a63fa8813230a0a9419c4a8ba2fe2f5a309d13d14211406065830082333a8c3a240cb89e2429435486b90e521c7c396804b1ad2184c2c9863d0e562134264880f1f0e20541ed80cb060616d40b380af147201ac4b18bf501c62a2c08c831d0a0218440738d251f661e043278f8915da2d2c59e8b230426216c2188d5f1ad53e2675a8ded13ee27f449488ab230e3fbc69791891f11461e8c38b34a313084c6978aeea30f2bac5598b249f672d4c5e58bd1160a2da478a8b3a9ad34294396871f0e521b0c35c84f10c2613247d985b11ad244328b4cdd316a22f245e78b03163e2ce462682130f06301c1b28d609ad346148b4839d1ad145a64478cb10b2645a28c2c7f510260cea7d9d0a50e5a13c47d9910c95c72ddc5718b98a3072ba46b28b06a1bf17645674fb38c26132485286c31f660e7486f840b067e0cdc06f83172303273c4cc917d8baa27127d9c6130b26429438f87290d7213c47d98d7fa27228e46bf4fb3a14a13c435c86c30e521c7c3098fb309921cb48be517f96a62f2c5e88b0516d2234459d517d8b2614548b487f5102616d419b80e11516107468c829b1d461d1a8b4ce7b1d3a45a27d9c59310063522309d0a50e3e1ca435c84f10af2184a278d0a509e23ecc38f8243099a0c0429c90ef8b2643ba278d0a510f2119c42388490a7213c461382a50d7209027d9cc291f6645aa8bdcbb722f32e742ea8ae4a2ef1cf43fe516b8b26090c266853921dd459e5dd8afd16c2297458c4a6595f62d7c4688b30839b0c4c1c790d50ffa07345324fb3a14a30a42c9810b0ffe1ae43fe8fb3110221cc438866f0cda32a47dd9167205a18148b5516f96ee2ecc2e88b98a2d744e487880110649459e2c985b5015e41141924fb3a14a30a43ff85930d721ff439687290d86042c8b584191f6640b48bb8e6122ce45bc87883250172185c337866d225600428b7c341063a0c7c8b751778c0a21dc3d4874103620aaa7d9d0a50ffe30a42c986b90e521cb43fe916b1f6545d65b0842516653ece2c985b51f663982375c6eb168d3ece0578fb3163e271c18e90e89f6702bc05f830321ca3ecc5e28aff16c6007458d8377063a0cac59a9173923230446ef4fb3a1ca02bc05f83031f662bf45b0899716320ddc18e832b1666246c4a08a26a2e3004400983249f6743948b391711f662bd45ac8f1516553ece7d985d115e13ece45e8f151f6545c60578341063a45be52b916d8ba2273a8b3cbb11766459c18e831f138945ae8828e7b062e45a64c58983003a27244e5899711a2271a874d0e916cd459e5db8af916ba2cbc8728f14a27744ec5e450fd867a0cdc1d180e4a1cf439c87e4fe99fd224028b2ce99106d458e4808cf114c545863c18a62a2bf3a6441b90e516a62c2452a8b3c9bbf084c6ef515d906e43945848d1d1679452687291491611456e7b08a62a2b3202483c87fca2af20a43148d0710a5455659f842b16a9454e68b866b06a945467998b18a29f2d340008b1a816702cc01e47798ef22d4a8a6c7f30bd144d65a88b470c562d02541ca83171d43ce89a885285f70bec3a34fc79a82298c5a88fc7168d3f9e0b6806a9473145451c4e0da08638321bdcb2106f62da2683cd0716c52a2e7f390a687170c4c1c583368c2743742658a8b0e8a1d2c89c8067002e184c04287ae9c1b1d1c7dc90f30f5d2b8e2ec8ae0944b1a44512428d8f7e0a343dc45e395c6178c7064e9b96c23a6c57e42b987760ae41db514b825a01aa88ec825223945261f68b3c942731445094e4382ba390a8a3cb4316562d642128284a28b1fec3f9822b06bd450e0778ada946b059c51a514196c6109459a513f8f7642e685c8afa8c6f18dc406513d815600f289dc62b1761184e09e90430aca184a89cc745059e1d2a89bcb49180e2cc289ad1330f062cd47558b4ca2672d2c7558b3280c300447e18fa5002601843eb421f84e2087c03f4b1d9e662c72898c7a91dad087e10f81d69fcf020c3d78fe6a25f020c3d7512d907a20dc4128fdaa2571ea41388746a25304dc03e5073863e41ca893c7511e6538564028e14a24b07e419b5123851e2d8a890cf331629447e59e8431164544761f283baa2371a9c8218746a1e31a9c13a874aa1df2ed42da4fe7825a04dc7f3806a9a832da45ac8b5d216235025dac60f176a18527f3c50100f9374e6e98fe69faf10d45944bb5831e429a5c5cd5d10b92b8e5da8ae30bc22e2a626cb51086a2ce2534c11b14d2313408b4dab8486133429c860e85e30bc43ee446d9fae2c52085c46d21e2042a367c39d0671042e852846d021614e488a90ef0d721b0c38f872d0482164c81686cf1b55446618d911790061ff2367c45b08961ffc0d886cf0ff9445639484cca2270b3416382aaa223185c0af864ca1e3129c25185990e963ff45fb83cd0c2e06548784e538636394a884c2770e9530b64048c2c9fff1fe43538ffea1d72e7458f8b391c962b92728c66d0f4e3942834c31520d136ae7fe82770e8e1d2c555c5150f5d1b3e1e483bd0555) (ReplayFast.packedGroup 6 0x16c42668019027a060c08988011cce1ff4181811d0c7a40b4391861902162fdc60c878104ce0a6c14b848d12c6425484c8e9912a2180c4fa8c8110661d447a043c7801e4294400800b0a7213442c9871f1cce090c07185008197166400a81390c2d003e00780cb001614e426940cb81c6042c3eb84f1185e032a120c3c70465032e005853901c6003c26580cb0b32128c3eb824100321ae430b815f0ded1f5e0078bda8c133ad43bc44f18996032c2518599001e038c00585392221132e007800b0a72437407184cb0b32185c0af86b9221201aa253caf304262ca2007c0e30016186408584b10df2164c31f85b1205a18f485286090ffe3c3450a8877102a22043c0800f0fae13c400c84a3094e185c3fe8731023a3f6409e83030306045460c804904ce0a6c14b8299067e096c1058f67138220bc5e28b6116322d2c1f689ad173520be3458f031352267c64086af225a20bc8ae49c1962e2d247a089ad8bee44723ebd0a501c6002c29c800f0c121ffc2c982431cce14064e08616801f182485287ff0b26131c00785010f9b0c843e5c32317e91c960fc833a8c13038c00587250c7e164c30485010032128c25386170def04f40428f888c13002c37b8725021640b4304827718311bde00587250ded0c06834831505320c02392d0a50e52090c2c980e30c2e047400585390e5e012c73391150c7a40b42d8863f0c32042c37c8bf7183244e488487cd0f021e5c3e5826705360a6400a8fd90306123408987d719620cf419f83610e4a2edc5ce8bd70cb226b2392c3030fae2544392860313ee27d44948d5b228e265c5148c8113fe3d02514cafd1796106c69b49ff8d16337a301cfc70c0635024a8ce9922ca278c63289311f8e0eec5a947d7a152440474c915d19e23f1a304c63d205a18243fc86a7122604ec03046f7a05a042c35c84c70a02182688482770c1214543eb89131dd20f52301c3df16a5134638f84d284831ca4269411995fe2f3c5de8b4d16362b840f1837d048d038e08c866f0cda002c30285390c06090473c80e309a1090600585390232180c337866d0c0a1ae436180e30481180e08c800b205a19bc336810b0c0e181430184f122620052301c9130ff2442208cc00b0a72180c31e811909a5180e00585390232134c005902d0dee42944a887270096129c2d881190c06193c30c810b17ee3064514878104ee0a6c14b867703260624089848d12c73d7c7e389f5190242c44b18f65219620cc7ed87511fd22d8a246c48d102a121a4a8c00b205a180c75189508def002c303810b0ded2546005860517ee1d2413b85008233180c852800b0c0a1ae438f81188def14043eb891306462ada301d0a5001614e408591150c0621fc37b460380164294394853909a618f481685b10e5e012c73391150e461814301864f0c32042c5fb8c1914521f343c087cb04ee0a6c14c867703260624089848d12a246140e6833f06c23d7c4d6cfc713ee24a48a389970ba2258a4cbcb3f15e22dd45938ddf16a9258e5db8b471fd22d724a8c05d1d510f1e16583c6910723244f447d7864209cc1ec44999006126237bc7ff0cda19bc438879f0029002e00584a7094608b2334cb0f03c62bca204c84d098a40ea1e3c2c505550c066fd83d0845b16642f48a3901c744e400a400f8d721ff2006c7ff10fe3762005d0a5001a140408580e3001622d430786111502324c4d68139078e0a9400787ff10e621dc39e880e801f14bc88a85150a02003c353822d1c19003e29791150a2a01fc6c687470d7219a2005c0e3214a14040858ebf00161024203884700d621e42978e6f156d002e08585011d7e002c07188830216140475f800d001e0c047378e390cd31a7c03043018486003e08585011d7e4294006800f0d721c7c51c8e3921ba3ba4297860d07b2337481f827712a2059c3ba400b81c6429400685010e52090c1808615078e1d243ca87c900161bda071d0a5001a1404007810b1c221f5c4268997116a183c3088a8100fe01f401d8081026609dc1e88cd50fea0c6c6c689ff10e627144b188151cb2038c4cc85b50cd136363d7871f0485265e08585011c22265c441c88317e9265e3eb810b0a023844852800d132e090c737861500c2200434f89c19b7e1d2a4cbc7d70216140470890a5001a1ae438f8a391afe18341e9832300fa19da3ebc10b0a023844852884d0dee1ffc43f8d8c8def42943948501048639bc4ca872f13161c8c4cb84b1001e266c0f186d3134a240c4ce8c65138e020403f803d007e00346d5864f0bd24454034806702161be44e088210fae214c3f887f90f020d7c4e486f704260d94445824905b2419275fce2d0c1a36626d6c7f90c1a36b23ebcfb321121f5c3c08ebe9c230c847084ee986460f0c03f8ee89e3f3c7c0354e399f0e18526ccc3211b31220e33783230276327487042f18f3e220c1784e1782720f62649c00d0a022a044e6c40710991bde32790e101ea1f5c15a8fc31f8a324c7d142798ac2159437b422d8d4609e41168012801b164c2cd850121ba0032409d0251669106e5b084311665003e280810b062a106c00785390b6240b46fd8e1720d1003e20d85930a02003c40982430b2616d406c8e4f1c5a4602409c3150d721b0c26487fd102638aa2bcc31507f24272007c41b0b2616d406c8e4f001e140420d85930216))) (q (ReplayFast.packedGroup 6 0x9a437c860302f204f403e89c7010201fc00e8983007e26d44e2803b1f6612f441285710c3240b46b4825b0f02449443b87f9221d018669b8c29214a0e842c9826900c2087e1218dab0016183c262877f0b624082030d0a50742164c1348603027a05e403086a7062e07bc82485b30c7640b420589b7043e43c4555850082f305e418c80d90e4a40b209eca4f027a13b2309ca65169113c689b8bc2850f30a42c990a5071e0c4c8468a810e5a184c14384f08c271aec35b8612a11b429461483131006164c74e8e971b5616dc06c913d007e312278bc01120be45f4549497f8ae20b9c4bf86e69d6b2be459788d116b9269e4d38d649ad3406c4194d3784d21cc2695cffd08d1340e008908c954f2db42ee8b7e8dd71ffc4408f0d10de114422987a7201d141e4408d0284d34294394872f009633bc1348b4b15fa2f2c2838593212e01748b28b3314d244cc21a830d15be27dc1b889291a6d141e13484d196ea2e1c2e58b9684d34294677872f00961ca437c84d116fa2d4c1348593173e137c8808b9f160a459459d8a691a560c341098ae7135e0dc40778aa684d34294677826909a34294677872f0e5213445a88b7b0a0e164c5ce84df176e2f043458b0300ba45948b08b388a0f3c5c268d0a519de1cbc02587291852164c37584d116923edc02e90cb22ca29a2268c5930e5e1ca4730804b00ba4594534850709a22bc45aa8b711d6a42ac569450797262bd45ac8b2b15ae141c6518dde89a3134456485d515f1134626f868b0bb21342534c0df074629a2375d0a5185233bc397872911161bac5a48baf172a01746b4916b8baa2b72375d0a5111630a42c98cef0e5e1ca43758af116e22cfc5b6805d22ca35a45938ad3086a084c077837119f6357c1a546eba2d61baa7becf7d135145ae852888b1852164c677872f0e5201748b28d6922d646165c991818bd62b5a8b5d16b22ff1764564516b8d16176426f8adb22c22b326b4c5931e1e037c7278d6920594596401913089a32b442688acca2c333ec6ae9002a2630e3c74e8313039a1ff450886a522793f5e7eb8b40a1af435c2db511586e20d2283ac30d104a0f7c75d842520e9444616f87871c0d1df63be81f50d9943865a68aed1a9e2cf286bd0a70c2d318e5e28b63166a377c57f42af810a435a09ec0850032144409e861682e311cc23a82af02e2318a86ecb170d162c62854c61721e244a272bc7a71cad363e2c98d8f0ede19047d4c2991831363e28b8e9f1b1e39ba43ac63f205a1f9432082990e8d199e28a8a1c8c93145454245018bf60a6c20e44bd8022004c25e899489a3377c324900285f7117403e859b0a010bc634c84d085031a643ca87631f5221d43a3911b05f6199c1788280956f209455b4fb39f663462742ce8513d13fee28a8ffaa13b06fc80444bb87be209464089331d760ed43a784baa11b004c00a89948c0f1e0410d43c78c0e0f1a10dc8070435403622d8dbf00fd3f264038fc8857b439415e4fb3a14e2cda43ac8750cda0bf27d4c06700d23eca43ac79510de21d43f8900d09a23ea2116c6a50a2e08b26dac7f7027636d437b460380ca180a805c80710e225448474fb39f66402c0354a4f8b32293a706ce0d16f541f65c98b9d1686043c5ac500b8fe2143c805506d96ba24045a3502f90ce40bc30b4f0981ba3c22158c5c5137e1e1c78182b10f7541965da8b368c87302c3219063983e212a830c2770ded40ee16581cf046d409609d80809e2320a478850138a2e01fa12dc2a50542096a724c50f207937660998e491bb13fee50e8c8a9fe340848164fef851e2eca7eccbcf16ce45845a84fc7959e2b444808ae49f8b2e641478b9c80a7164c02942458fba09143a44de58ece37927c3c32107ad3d9616683d284df09bc1e84f518c7a338227bc01509ed3d06203827722121fe41eb4ee996860c1c5884ebf968e0c1c58a4eb596da19645b845ef956a17ba749c31d1ea12ffe18d8445207e2ffa73cc40103f20c5419b4e6f80361a9483141ed83da09d41554e398d4a145c50e4e0d967e24045aa4de58a1e38b26ecc3151ff601aa6dfc6a706423432280c3230a01322e8168c8a9b5f164c07085b49acf011c1284d2f80223f125ffc3d307a204cc5ff44f9905213e2527c6a5149d2ffe13b806a807300e401b86e4801f1be42588d67001d126e2a685c309361392143c069050d05e606c8b36814b0c3486c8d2f02f202945ff4da1969a301c59a4d8f8c2e057c3f24d8d87be4182309c3130d9a0cec3f8869b0d3a184a6a0c6c10eda26da649c0db067d2fb634886de8b23164c5f6400980121642386c91b19023ccc3868c4480f3258c81680788c07164c3014c2f9b5e36844e4460381c2180a5edc8e11b1d2ade1f2830707691f6634987d8833b06746124a818d7e003a514d03f135928564e0901310422f2459c8b670f06216a4e0c85710a6204c3c1841a87f70fec14e83d0935b0c6c8364963a05a34624a8c66d1fe120be2038c268faf115c22a80128def0c8c749464d99e62152301d02d0b71140609d88b512260f4c30b902d02d614c432644f1a05a16ca1cdc39b20f9134e18d8de489a314543cb874489970fcc41b43c7922640b2085c2a52059038e34d869d0079002e00780e30216385400790a50e4e012c005853909a218fc2c9871f0486038c30b83c71fb2) (q (ReplayFast.packedGroup 6 0x30f26e6cc711442443c7d244d39a2e005433582b509a63732899c3e91a3d40be61c874d218640ba897cc711442443c7d1512587da3daa88ec42d05be11e270fc74f03b2387a5f6c57101a21efa42dcbd72132216a270c4e117d91c7640183951c991906394871c805f0c141b1802f0c814446337845d10e5351e182890e8c5f1d5c2b7862f0f7232766fe85da905f200c18d8d468c87190c41747bb85be1eea417c847105e2122280c501221e340c638cc71064604ec64e510f82723664874450188b642d422e80150a0143a6041866f21ae0bea871c45b08ba3e8a86bc517019531c63d4827d1fde1a9436fc5170e99162e6ad8929060a31c448785890b1609ac44d86df0f0a230a865c35906be0e5411950bd90ae214c21187811b7d1906410830508620d8c3204ec78d4a3b1a7e2cfc5172942c6412882917ad3bd68918b5e9b0320a41868ef484c307f46c0826504c20b1411b471d8d321c72857c39d103942ae394881ea15326a480150a787423932851c4bb124d4276336866f1c52403a846cd4922c941ce7ea8ad69c531ffc22f9072934f0b4c43847df8df6269c6f8402f805e29aa021c8170086207a17cc88b074e0be43ef8677032a38a24adca3d0e8d1146228895aa0e721fc3cf8870a09f45cc52e504d964e3c54578504990f23c8a819c011002a004c4da50219f922a4a80bc37915993cbe1b18d75065607747974fff85421f723dec013063a423c8a287fc8a8b15442a287bc9e831d540f28c409c77213c8574df587664132688c8011be92a8e1bb8aa2839b200c0e64141802e050205bc827016d2116422857a93ff1dcc7a046ff8dfe27fa63dc6a51ffd1cae4048c7a8b43100c71d42f18e563442051c6b501450b762d082dc85030bc41404dd99bb201aa017c037005d37d6351904e95471c4c551438b8d6a37d21c4c38907150bce60c82f284b70d8c12d4d8d904a36320a0d0330281278635a89e09b8320a46e050118df64442158c6fb056117be53b85ee9c1f1a8c8514845908a383a25ec015097921d634c8874860301a4180500d8b2e16d2804c19520213ffe3fb8ffe9ef30c1c7bc4f098c7e3c227f7c7a920193e9e183911c8497092c74f4cd7904a335a63dc6a318f53e562c990169c770c4c71d46098766182266fc46f19bd1df634e877c856f0c5c15b4e2f8b6238ba792c84f21612d962518b649b2f0aa46cb4e91811a023c23d4e698f0a2fea178c76305e1386e04f82b89bcf25b48ae4dc18856298c7ca90d88ab31f842ac82fc8b9f173c5a04d8f97ba328c72544839c362dfa1c5c1fd0716120c132470b9b1e1c2c3828afe9b1f2ddc3838af09a67162c6994d498d3235226c0c1f71bcd34de36d834c94831ffc5204d3190060e4c40e4d2196f61764572495f84260dac4af8d6499bf1bac1b68aca987707dc61d4505a27214125cdc2af10ed2aae34d86c694cb2b442128acc945b072c36449f39946229a4e3c803103923de401838f1031231e3c08dc0914f0c341b68d308e4b002440b45cf9686173c56746eb86c60d9c56846b78ffe2072357cbb7175e2ec47f78bb88c83243c0bb423d847a05da2a7c2a500d5141e1d5881c8a0b28f43a544e396aa179456844978e162bea004c0091852164c31e85b51a3216cc0ad8c0b00150e160f1838485e742a43fb874a80130024134cbb1037f2dd4030c5d1172d00268528009037e09a40308a811852164c3ff86990ffa164c2d985b7205a02bc32081f5064909a67b390a500122a0461481bf0a0e1ffc39680610b261a646c787fd063a0c7c83985051316260c4cd8fb306ee18648168fa7048d096e4f98d6a837f4294004872d00c24432052c8c719bd00260048f66807313bc2b340098e4a271c8528c290d6e09a4398859f00c21be42f8868b0ea2153c6e98039168628ac5378b11165620941f2883504b627a45ac89a1121e41d464f86af092e029c0ee80088073374c3a886f900722c8c59f8b09168e15c43758b3d06c602943c088f6814b0fb43ff859310ee029430c81bf114e2e6a052d0bd201100e64128dd30ea21a2c37c825b057a27a44f589e3134224a46ad890f137e0ac449886b5007216242c582f313fe1b7c37085a1164e2c345aa84e3084a0292179c9e91342327c3a886f90d6a278c49887ff0f0221dc2118f1d156e07740f28f2484b71ffc37c88811eae0e9c786886f0092114c3c09009145a18648168e6905e627a42488d5b1a42096a2a7c9c70ea21a2c8528c290d6e1ffc13487310b26018437c85070a9e2d0c5b68b93057a15c44f489eb134226fc00787b90f0221dc22f84610b6e417c8538c8c8a9f141c1a087510df210a459f8b470ae2153c47bcd8113fd153e3ff85930f0221dc22f8461201e427428a90d688531d443458239104a0af44f489eb13c626846ad82b112621ad464f80391e3a0c1c0ee81e5121e16242c5889b112e242447b82190dca1b8426f854f04da2a945aa88c308522ada4e3c26922dd1ade7b382690e4a1adc8b7472596e61aee5ca85d1175d1ade1478f5e8ceb43a45a8450180222652143cbcf0f062f5a120c085225d05e612090e306bd0186614859300c22a042d98061150230a481681ff0c8104f634e867480c309a461482871a6e018485283a102f204f210fc3171d221ff40e9825a82f3164c10f413da14a1ffc2c98e9d0742) (ReplayFast.packedGroup 6 0xb3416386990ffa29b43a3874d0a221f9430680af02d924f65a88b67176e2ce45728b1f1b1e2e7243acad10fbf291c5ae44f790da02e433784630ffe0b3425d84670b26206c53083610e921d3c35e85b30b6e186405f8f6709ee190e59e8f79161513de8ed8dd313d227bc48e88ab1d1a11b225dcf4905010d3e3458c0c85031ffc14083411f920d3c88884591442134a1a7c5930ffe0a047e48f23001a02e4233834f10e6288424bc66f23310d3e3ff908d1f92118424b886f00121e9c40c8011069e45dc7ee449788c2108c336886d201e3f0c7d1801109ee34bc00a80f5211e2a4c5ee801d07020c1c4a08c6909761a6468142818ffe0a04888864318e2125c51084f7226e17448194497892e0a0432187ff001a02e43ef886f0f4e46a23efc66d2351125e3ff85930502178463886432222003405c83150ffa3a5c66e868919ee125c4388a21225e37343c084d31f8600446978501097a1f7c00e449798e2444443a849710dd21d63c091b0892f108c33690e309a62a4c82f8fa5002213dc6978e8f034203bc00e82e70426457423c428188ce003405c87ff102e002433784970cda21c48228280892f1ffc40b8009001a21b42c988170e622a0443a85b2850321cc4388a210cde1ea47e18fa31f4a00446978015201e0ad4468801c848b441c87f403184861af43a4400d801a1cbc63f400d8ffe33bc337895100620034764810fa066031e2e884f681170c5466e8a69232d00c63ff879510e2108c677866f12a23d4405c85930502125c122845f22623c8c805909d20e240847e190331f46004427b8d2f1a063fdc1bc810f011600c449e81e3018e250a122ccef0cde0a043ff879510e2254405c859323ae0b3416382450ed240b435e85b2a3b70af42ed8b088d7b090c35e874c9cf30e8473c51d9868e328c83751d78ffe305c438866f08c546de5b08ad116b22d545778f59164941568b38b4a992f1af40054c8d898e179a4e7c3ed06511446396826120aa0c9205cc8810ffe144405c91b711021ffc2288010817302e48db8f5711021ffc35386a508a2271404089990baa417a05cc7ff110246dc05c8451002614463368c9681731ffc2c987fd236e220428880b908a200444c6c66d191914468db87ff0b26273c33680810a2226347ee49cf8ffe46dc44084511eae2a4c00a89cf0bb240ca78bc0151e2d3d6626f821306e203bc7ac9002a36f220433784531e1930ce18c8c329f7f13ac8db4df384520e547df8df2a3ab166428b8fdc89c7138c5ab51d38f4a1d32760c01b002613ac3d68ec0a3a31eac27486f0a39f222c62c4d79904235e442951cd96ce10c459c51cb8ac215943784dd585960b3c6ea42c9906e1d4485d42c585920b1437951c9962e471e5ca8b311c962b728e2cb9f16422cec7258ae6a38709dc3b487469cc7019c73151c196ba2cbc6b58b14a37f157c2ad872a84e709cc1eb4c1da36e32dc60e86f2807f00fc02086f4a37b0c546194c89910e32227cfc8871f3d46ee58b8305166146e63b9884ca36f1bd47dc86f0a36b157c2ad86f0a3671bcc2b186f4a3631e9c22e845b216a438c26980151a0600447d28fc31a5e007434587510fbd405e66f9016a353117422d842301ea42d487184d3002a00447d28fc31a5e46a400e51959f9e19ac8ca5123a24642ea7e7c3951f9d46be8c88ae4a35b1c1c6a751ab97962f445b48b3b16422c148d4c3ed05ce084c12d45e597922f5c5e78b6716722c7c2f28b03050e45f4182892b0e0e084c2e286e10fc6358237bc9db0dee0c8403f51a78e0e25ea891d12316c13bce1828ef29a0b1e0c6b044979a0a2dcc24b8bbaa34b208442b91a399e238928d0c7f50fe209f4665519f953e0f62796c8211e5946761538206a337006c7ba5199a0be40cc8cbc5d91525465618d8803072a20bc65b8358a32720843264fc59f8a2e5a8c8cadf15c20a3c56e50778836204c21890769deb3bd45b05077851e2d7a071cf650636446434d80e320ed463e182836300b14636041808521ad462e1d58e4ca20702148744feb96322c8458f8feb162d1dfe03380650efd382e1d3888b1c1521161d38e4c85df221c4228f9e84c70bbc11282629f1b2d1c5ae8b2f1bbe2be27c5cb5116ce2c0c6ef8b389ecb1a747c549db9eca0f5a2f2cbc9163e2d9c5818f8d167117764ed85dd0bca2b6a4edc5dd16e1178619089da8bbb17745b585e115a517762ee9102a31343843dc85711d6a2eda631cc631699098639683a104c1461e68b905a8e171c2c5e28afd0e362dd2704c3951c113f3e18d84551f9d45f61b1836b15d134a61b18d28a2e70a9410451658592098a861c2a9084142ae01e803f06b535866b0885480b3016441b5087911642aa830c51521861852764c7ff001a21fc4a8911120bd3a4e1b680f69bcb11647494dd98622226a613c3150d4e09fc61390870f2e004c09c83d71bca37ea6dac13b0fee36d48b2861690b7214c410885a984f1e6413e908690b72d9c42d8b3880fb0c542028c2720c20dd401f807f00fa00f47644c27984e33443b88dd8a2cb143c6fd42fb8cde0bea8b0c699062a07dc81b515d99460d2a8a2c3a32289409e39683a1204d451618a8dfb1c560ce40ff80db00d540be366800b0d91395e34c8c71226e117482f866d1cae14543d3886f0ede40ba89bcc711442443c82f4c3d8e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b43d38ffa8343164c05c800d10f2003c3ff85e1220605c4638859110fe2f1459a8b9916ee42445de8b1b06c63f4c0458aff0756396401d866d0f4e14547fd8617027639da01dc011002a00ea0b8c1af02c205942da408b8d160c1480181e31ef90206007800d10fe21e405c87ff0b2601240408c710bc208dc045824f03422c6456f8bb1172e2ccc6e6901702e106860d08a3314ee2ad41138b93165e2dc45d78b15180a337c382868b0ea20fb44f4901113e506866388ead19be0bec5698b6d161a0684077830523b2108c510910f20650bee2f582ed8ba22b5a163cc7105f6266c07a813b1319095e87484d2849f31c45708b3517662e6458d81a106da03bc18291d9084628848878011002a0072045c593062a39e41d087fd205a416c64b85b28103003c006887f10f21ffc747870b15c6020409b808b15be2ec45cb8b191b9a05c60d080ef060a108c8ec408b801a21fc38583b310f21ffc2c9808b191601a404c817114ee2ad45d78b1508822be20b8c08b02e22b2457a8afb15e22ba40d080ef0d161d4418291d9181a108c70941718bc20ecc17381710ffa0c0c12b824f14ce2a94586844116e5095e5488a511596110456e424f8426011412788fb18220d142ea8423226d05c663886a505f613bc7289198826f2cbc5938b0716622bac2b88751119226f46e2408b98e219b424b40818092003c00688790ffe164c18a87fd18e2178474b82fb011619b46da808081171ffc82f808b2065003e05c82d7026e095c00487ff103a0eac006887f017221e42c88fe10cea1c2c00783ed02e22d0c5a58b4d16462cfc57684df05ce084c12d842310ee1e044bf4171826e095c00487ff103a0eac00680b910fe21e42c88fe10cea003c1b08dd30be205c416381be85c317445ba42c787da41344368f15112105c61f68bc5166a450457f8c631402249c49482e1123624cc4a1832906560fb48378ab719ae067c0dc809f02e10ac637d8e6c826f003443c813722f50a062c98963205a37da09bc0b910ea04dc122cb9315b6087e2ec8b70826f012412b800901721ffc2c9821f048a0a041588877058e1a643fe81370c2e258c3998e44858f095c3ff80b90012012410f8281056221dc12285930d3228843d491710ff90ac6158818d12c607ec34c876f0d910ac6157859308c632dc163825f03f6258c81690ce8503091412b800901721ffc6dc41378d3204b409b87e5145a0c92122c00d10fe19ac02480b90ffe164c130813d05021a6473d8245144213b45298c2f131623444c142458d3239ec2c9813d055e13b45298244843f003443f866b0092095c05c87ff0b2612ec309821f10ee1e0415882b51b560bb45a18b4b167e2d24382834e85db374c41283df057a27bc455846d202e30d44a742b58032006c1928e9685631ffc00483a10562020c82d8e9d046d0ac643b80091442461c7dc9164843f12ec33580090b26108c10f8dd3056a0634308861923b627a44f589ef123a24a4455846d21420fb480b8e65065231448e38e91159a2b5c5288acf03ba1a2c37d82b1104a162a15acdd3055e108c2318cb7056a0b1c1b0825f03b213dc75d8b4316462b3c58480ef0342476210fc0090b260e8415a8083031a416c4b1821f046d0ad61578463196e3f0212bc00d10fe21e405c87ff0cda19bc4338863056a095c25e82d7928e2d7212bc591163e3f0c33a83ab2316207453090ef0c7e40b4488827104ae3962138c27105da0b5a25ec4bd001f16442c98bb117662cbc5a38523162a3ad41b183ab231620745d7868b0ea230147bc89e9017e268400785b6897b16442c984bd0d321ff453685b501a6037419287e5223512f64348a611f6a16446e98593104a0f7c5ec84bd20ea26d408e8b110c2a3e541b1894f14da399c61a44bd8b261d3c25e87511da2446c76b86a5132a40b46cf49b594c2164c83a811d0c2a3e5453685d10d4e1a9473389b51393034c2db45918b26393c06f83a31fe20e8c2c8800b103921b62e88b2a856b02e443a800d10f245ec2c987ff0172003443c887f10c621b434c87fd06060ad45c98b2f168e2b6c453842521450ad6753800d10fe164c3ff80b910f219b4337886310da1a6453687fd06063abc04a882507be273c3a7911b0e8e1d14133850f0c1a0ad421283b5126224fc7ea8999015e403215ac66f0cda0ad461789c9225610640578fe6939f01244e787251faa0db44a18941125232044538f33228e0984588486d90ea45ec43684bb8cd63f6c3a88baf15ba2e5425d8b3090db21b44f249f3916607742c549e597262cbc5a3852315b6229c1ef89e5124d21b6753886d139f2b5c4a8c5d115a521b6392901f1fa91c9659385d91655184e3358e8f05021c2c30987511d523aec1ef8eb513d227ac8268929137e15c48a38dc51d62229c575466b95c22cd45d98b99169a12ee4f98fd485032b7c57e8b9716962ccc4f98f76801b02e43ff800d05021c9423384bb06823f24704839510321be4004866d0cde3f0c7d280111a2e0054335905f201e004c681801d189210a2392c7ff0b26178463891110502290c392886f0f4e3c5a392c66d233112ee3ff84bb0e4914463a88dfe89ef374c4f489ef123a22ac4e7846c89771ffc1408a430cda19bc25d88710f52466225dc0b90ffe0a04521866f012a119c25d84190092164c436846309ee) (ReplayFast.packedGroup 6 0x46922a8c4a10f350106391880105d21a7c74e8c3300811406597830d16ba0db427c85011fd2458c4f4855112522ea471a85ee8a0341b4419874f0d3e1e4c53e86f30a021d1a4e6ca83001a15fa4e2c74f1c491de61eb83d1031a32d22bfc9c50afe2dfa304c7790c12447a4e5ced921ee0d2a4e4cb2d08622d6a4e2c57f1c0504a61ef883881ab0c6409480d49387200440e83a30489137610984dd0f0a1b9a4dac9131f9a0f4a4d2cb2f0caa2cb24cdc9db08d5266658a8b5d165e10c46944273864209ca4cacf6117b926362cb89c8922b2eb480a891493172124425877319f1261608d81170b76059450247538ea63bf20bfcbcb0e0e2cec1098365060a2b1454688331ad227a4494817f16762f2c1098f3e9307061404a497f838e3d12488c1e30e221d4445944d989b213745fe4109860a26744d28c11120631cc79f824d02120cb22d2cbb317622e842d28d8b1771186e28e8bab176e186c5c6423d87da08f2484c4111c9e365c82948fb8d3e22be3938df288eb353c4f88dec833b11cc23a82db033919de0c985808ce71fe43fd84ae8b0319cc00686768aff16042bf8b9091233f145cf48838032040a43ec75117f2327a434c86910da077a361c0e1071e334c86a83390d8605ac2dd48698fe21fd4813886890eb0e74766486990d2077a436d18b10d3012c431c0e1074640ac08d4805875639523d6cf8f17711eae18a83391c560384153806a8e7b07543fc8e830e8e14cc3a6473787da0b9c501847284770fb42188a5502ee27bc48e892911560ca411d8a6a83a30de4218887d125205da009c1d10fea1fec3fc91b30de61e9439985e900251af64318865032d19be298806a82eb3ea4737417382ea05cc1a3466d900e1164439466b900a1eb443746438e1220e231bc7271a85184e87d90fc8c0b12a42754343884a0d8c1a145e786ce01622edd175214114467c68bb089af1e1c26b4501839e08c227bc6810f7d0046403846120e2004485544d7842e3c0a125c31301f2092a269c3df20b912f65a38b2f084a2d72127c7a9049d123e1738d6689130f6c1c1400d801a30a220fc489091e40fc20582a902c6107a07ac0f5168d12ee0418087100a385434f8c1c8457201c22f822b063a0d7a24bc751163511b6581875115fd118e5de8baf15ba2bec85c8a0916bd11068a58962871b1d443458e8510650d56637880c869f470c645424f900e093a17dcb930dfe2eba179cd3312dd095e31e87731399003600690a484970e341ac41f985ea07e4132422985ea099415387da844b3b9431b411996aa2c9c5138af081eb2cbc6ee8b5c817344845a3407f962a2c6c69c8b0c802b201435091d0801b003405c87ff0b2601fc34f87a1002a0464336866f01ea3e848648dd51bd21af43a341198f421a7c3ff8e150232092c27589c30de2383c16888ae81eb0054006859318621e8434f87ff0cda19bc5368ec11f4216e45da80af20250056006859318621e8434f87ff0bc231c419180f51512005486b41a1833e11d20bcc31520d2100414c83d6826f1c3c69d41198f562e6a055cbcf0cd62d8a03fc00d0ffe164c01d869f0f4230c45bc91191512145c34a8a1d1f9238a481688791cd6419201dc31d2125003e114905a801b003443c8f67001e0d043ff8593155e00ec6a4869900fe1ff45bc8c8d14ae45b44e2403b8b261ffc0078aaf001a21e409b887f0172068401d8361072a0e3c385820508320464336866f10c629848778619205a18ec53687f90d4a399c11285b7002202fc05581790e9e190c12b82c7962a09c64c28aca84af3de42ed8b4911062bb208cc00d10f2003c1c785930ffe2abc1ca820510fe1c2c1b081a1026e0d0405c828104ae12c46d5824300323a5c7358e9f0c2e475418187810c32047408c82c704e22cf45ae8f4316be20948728510858f2c2486e90ed162d09c614183ed225a27a44f189a1123a24c419490d3104a459c86c8fa7084e099c0dc8ec505e624243a788f112f6370c0f44257850202e42c987ff001a21e40078137083221fc2db85e71bc62de430b873d0e6e1d0c43b82ab08be06c201dc1a10b261ffc007800d10f204dc43f803b1039093e22f8876844b00744c589951332266c4c189cb070231a201dc731007600220d0c5930ffe003443c800f026e21fc1cb881d0e620024336866f10ce218c530915321de0894138902c826f0d0422c8c710bc2288412b40e386ee2b2203cc59300f101fe007800d0ffe164c1cb881d150216cc2db80d301c60024336866f10ce181427691531cba135c03f40e38ffe1164071403b8cda19bc4339153044a0d541ab831f1d290056336866f0029003e0068879001e00ec3ff859318e2178488180f51f85043e1f6918e8077164c3ff800f00763d94006887918e2395c881810f01eb164c0d040819342327a01dc00f001a21e405c87ff0b2600ec2f0912f10ce219409b90e28077003c006887901721ffc2c9808118e21784881817101ea0eac72c803b034319b43d381378a2a3fec30b86a5204903d60068879001e1ffc040859110fe164c2f080f507da0684398870b103a04dc1b0824f1776373457e87510846287a127c30507da21e43ff887f01723ef41278751058e277c57842c78b26137c045825b8ba22be2127c50121722bec51082130846096a07ad10318e2164c16380f50d4a)) (q (ReplayFast.packedGroup 6 0x20843c0874f084611343264679861a18cc76c444d830e063430c816d215a038430d437b830e06343e387c50f021d3c2118bbb06f611242488361081a11341cc839d15fa2f1c38985ef9b46342a226cb4b0e9e4542206c9e318ca342a1bdc82108460d745b083d7062a21541bd8b18857b108c3a787810f861f143e3844d08ae17bc206879b17960af45e1440d88ae3a6422687810e9e108c59e8b530cf22154584837b93ea320468742bd8d16115c211874f0f021f0c3e287c7089a17bc3cd8b69057a23dc5ea8ebb0dfa27a44d08d5b13aa3104370880d21660764105840c857b2da45908a79160a007c5ea82bd0dfa0dec641479b88ae3a6422687810e9e108c33c885519e20af233cc4571d32061c0c687810e9e108c326861902da42b4070851c8bdf2f5c5e08bc916a23c945b384f111ee2c7c53c801f160513c63458b6717ae2f4c42a86fd13ee26846ad89d518821b8433c880d03b2082c581840d86c209721b4c7c50f861e043a7842307b6365c856901506d2113422b841911ee103441a8f38881b278c63288551e150da61ed8369081a17bc23e881e881b100c206835c86d340541ed8423107a102c81f84f1106a2f5c5d58bd3176e2f045e48b39163e19541b4879a89e327a44f189d518ca215448a84f0907b40541ed842306ba100c41e883513d2278c4ea8c6510aa2f0c48acbd517961bf4868483da02a2f5c5d58bd3176e2f045e4865517c61e6e37e8c668bdf108c76d85ef1ece1e6c796883d173e2f0c5908bcb167627a434583051229329e3fb87470abe1d2a299c7470e9a14cc28c455b8ab61d32650c5390b6d311e22a8c46993703740b585b499270b9c3888248991f40f44428645194d32361d180df022d31b61d48c6c96ef2ddc5bd8b73051e2dd263ac3d707a206342354c718f063052637c45d08b6031a2bdc6551aed0ffe31f8c2887f70f4c1fd815f00d50bbe1ff8f9f0af6221c17787711ff131ae06b8bf4916b3a7c45a8bf498af0fb48914a1190060c4c1c78a110106064411984988b33166463a4c4b84fe3e1a61ac61f0c5a3872619c6911ef52a7e54f80fd030a05b213cc0c7046209e2617c50b018d30466d08bd0981b19545c14bfd97862ebc32a8ba2973f2e7c6bc8b9c97f339d441a4bd98892031a2cdc59b0b322fd25dac7fb0b6504b60968614973703842dc4b8d8d3e315a555c82910562e7c549c00d17212a365a58b611666229c56f4a8991023162384cb9d1722174c56b8b1115ea208c68e870922492a0e7278a818b6e14e40b5864a94b72da40068b5a806f40b48324035806a00dc79f8a5a94af214c160885694a71c9c00047798ae2187c6b4449f8d321dac42386c70a72127a2a9c461018d10165ad855315ed0c0615788710aca21ca14ec143012a05b20bcc39d18d90396043846a81130e3c19c407d80fa039404484050b2e03646b781ff19f216d203ec29d10f201f4044888714ae10140bc830080fb022400c8017053a21e44438c290b2601f2180c089002e0c542028c9b015a0c0410141799c0a006400b831501b235bc19c8203071e01a4153829902f21de409a846b010e283628c874881130224072ca571c0902260728cd1141a161407080890d8a16ea506c0e519a2302c3b880e11e75184e7e986e08a7716cc2da853b1f59039614e8a57062a101441f8a83141a0394252c27719f1039630981c905322fd4072816915020ce434d88151022129436340e597ea03940358339040614e440a8aaa853b10144258a53053a2a0e31e8c2894a710144258a53062a005c6918a8180ca05a4101429d880a2124425853d14a60c54506829d19f201ac30981690392080a52bc3a3080a34d46144a53880a312a4d5cf4509561bd2490c6c119251ede3a88e1c86e7195431440eb86e6084c7cc40c1842621546b089f70fd626aa054c3070b0e048c07580c10f6e02a44904a51860e323a0e8c30503a129163948caa847b10c41b183050479031e81980c720bd28b6032827720392886693911d226611ea50fc81b103a1cbc4474a098fea1fcc0708ca0940b365c0b586a50a72128c522806a9403165426385b91b2e1b324f9cab1001a2b122a8c6590ca22cec0068b2c8a0314e4325403f8e4600fc2808c7f1771140601f85011bb62e7a280c03f0a120e8c39185d518fe2b9a020c0650c9500fe391880112b21544284838f185201045008501007e344c351801b062a213c40091bd12ba3d140e789f3010a13ac37887810ef20f6c6bc49f3839e0c542358e2107b2100c09f45018b2e27ca01fc723100230a434f803f0b2a27cc020c50907420e3c614882107460d842a887231002256450285f10b26140450485510e462004419874f05d21a7c3c98e3d0081282642786091042278c4f78c65115632f456b884f0c1220b483e4501a0da2d1c56d89e90a0224a44f24a058a120e3c391880112b20e8c1b08551109e1824410882d1db637ac4fa89fd190222ac7e38e0d0bb241f2501cbd70caa2eaa500c59313e71a7c8de49e596ba2cbc56d88a7168d270e7618bd68ba72e4c5ce861f1721154677f8723100231ac2e985090746270c8bc86191852270c30f89c30a120e8c3918801139e164c2d989e500821a842a849e58b260c5c84949cf9722175456c49c38e46270a3cdc61f175a27248d245ef96ba2cbc5dc8bb70862) (q (ReplayFast.packedGroup 6 0x8fc16d8f188907127c150872f0e46022c415824d04b623dc442802d1e46176456e8ac91e4e2944565425b910a1dda126cf13011620f415087230e5e127c4428b6f16d62cfc4158777118900b6045883d05421cbc0258723093e09342418c29103229a40168b6f12422cfa016c48318520a84397849f00960934534825b107a3bbc2418c2905421cbc24f804b049a29a412d864f0e462064016808b107a1be444287ed0cd21bfc3c08dcb122a198427a466998520a84397849f009609342418a69103220f44d489af123624b44ca848318520a84397849f00960934534825b0e462064328851089073c4c6428e26805b3c4c1508723170e321478982a10e462e1c24f824d0e5e012c5348483005a2f2a241cf1305421c8c5c3824d107a1cbc025849f14d21f1412d424d89060a843918885049a3c4c3bb8b86890709344428777049a01f478982a10e5e127c5c28b6b15e62ca456a8b410d160c347ac8b7e849b3c4c15087230e5e1be4522824d10322dac5798b8716522b545878669094e0df4022830509063cd2126cf13107a0a84391824d170e1aec3e28bcb190a00b2126cdd3148a3c4c045883d05421cbc37c868b049a2dac5c08af315aa2c3c5a08669094e0df4022882b180109361268b2716561764566424d85421cbc126863395e245fc57a424d948a1a2c6e9808b107a084c1268b6f16da2cfc5868ad301de20ac1b2863306910936522868b1ba609345658f59162109361508723148a1a2c6e9808b107a1cbc37c81e306ca093456c8acf1056294464291b6849b084c0228f59049a2d0c55589030fdd291624f8a2d96e62b742ec8b9493e30d641ab8e95002e08ca008d08f002100b6016825a8cf3109433c44f597462bdc5968ba5175a2d6c5898305042613d2045c83d011615fa27ac36b09ea29aa4efc8851f7524966068b80811722140458f23107a1d942c3891996de1fa62ec8ad88ecb46145b645c38bd62e4a045c8190afa20f4150872f00961c8c37c849f110a1d943f487ed14d2161c12d8ba316de2bdc5898b2d174a170c1b2808a8fd322141508723093e1be439788190eca20f43f487ed96b22e545b68b2b15ea2e5c5a18ddf09ea1ddc58847e98fda1fa42c38b6f15ee2b645968f5917491d964428d1a8d77096c4428d1b185117167eb8b8e89eb24ac2e288a9124e267c34582132006078c83384f50da5096e41e82a10e461cbc24f8c291032374c12d8b7316da2cfc5b78b75132e161c415868b0c65096e24f86bb1852206415087230e5e096c5a18b1116b22cac57a904f172d096e61488191ba60a84391883d0e5e127c442825b16322d2c5d28b6120aa45d42c3882b07ba24644988949119a0ed4344826719c21d943a5861920d5096e6148819054220f4397825b164a2c1c5758b23165a161c4158a5084b70a8439787231852206449284df0d16400c12d4995962610145a24925935e24b42e88510924320ac462491596422f0c5a98b69160a2f2c77d8a5091ef2e545a18b1116b22bd45288b96918b2dcc5868b3f15e22d545288b7490932e145a08af3170e2c3c5288b56907b22147a88c28903322146478cc68f9718245a18b9315ae2c445ac8b2b132a33a2150c765054102f605e8bf48f8f21c40ca886e8f3f031c2c0879f182d03ee0ca8870807b03ec01e455987420ce2150c885108e0a843228c2885432214423884902d601ac15085588f8b2e5c3308ba48ab322142ac449f8e52221424f407f85ce1ec4586871b00fd0fee3ff88811e990e1e22980c6858714f46cb83fa812f0c6c04b82c307a10dce21583731ec20e1a3e1c3710f37084c6b04733a21228b42af8b648dfb2c447768659001a2c8237bc9210fc918b65ae8bb914c62d1a2f7c01b0d3a30ea296cf1515f104f62ce813c89e306542c044b78e5a350a248c31706322fd2226c71b18ed10362b2858087631fc43fa9026875f0e8c65743998d3229121bdc9f110a50dbe37b89db03aa1f2a0bfc57102fd0c8e34c85e119ba3dd41918369898e2fd21aed1b30dea3d14864919a857b1e5c3cc80c6805329ec196802906620c2c1f584b6846f18b441940e5810a0392084ce8716b6231459640eb8ec61d9c66487650e9e108c3c087990e6a1e5c3c987c30f8a1f1c3998795018e06340ca818706d20af40848bc1179203ac11b835d07ae1fec3fa8617202a205c2784237963e2ce45e48bc1030e108c2488361046e2c0c1b783a717a50dbe2118bc117922ce458f8361046e2c0c1d2852d15c908de1828ceb124a1c5a075c68b16722f5c088835d16a20e6458187011aca1714248839d125603ac5e94111862a0f5a084c1090f2a3d7a084c7950f261d9466487630e661e643cb80c70ece0da415e8187032a06343e387c50f861cd43c0874f084620841bd810906ba312c1eb82370ff61fd418a8617233a044440c88550c9a27dc4fa861913aa32040b688350c363b5485d80dd0dfa0dba088c7f5102e20841d783b10c9a097c30c811102d904260c387c70f8a1e043a78423089212442268dd3021210343a785ef1e662c5a2f7c3610f021d3c2f7879b074e2c723cdc7810e9e20f4380879a907b1d3c7998ae88f371a2c3cd918307ca277a3cdc9a9135e246c49687171d1104261b08b4916462c242f78b4f074e0ea47f28aed159e1c046758213021117be37e85ee889b) (ReplayFast.packedGroup 6 0x24a428889970ba2451a1cdc6990f521cd411a832506e70a14702432583ee075a16dc6b701550abe1579058850b39ec74b8bf481ab02ac3ff83a3074902ae055831501aa0a061c78d411e0d077e3308b2b08622d6206bc7071b89035634c80ab0eda37ec06b8281228a03543f98e051cf6248206ac76d015645146fd83150fca337406a8d7d02be282470240d581560c5466e80d70eda45143b58dfb050245ec3b18013202a1f943a7842301ca0a1413e873b08d6064406a8bf505b641a407081de85b71a6436284ed095d0a16211876d015645143b58dfb22f61d8c18a8013202a1f943a783d702be28240efc2db03bd0a0618a869904fe07dc70890b718e9035e05583150fca21d461440ab8fca1db414080e1015621d41ce840b0ff60cfc3628e7c81570a0406b80130fca1dac3b180ab06261b0a055c869202a1d3c304888f096e21b438582851c7602ac4fb89f90f0624a44df9189132d0a165e28b4b174a2bf456f8b6117620b9c1b9428181ae1dac00990150ec61d3c1d7831307361824192872d15160a0430d8284864b429c192881c87370ebc18980d7073a107c40e876d08160e743b58013202a1d8c39686f70735107e3b6840b073a0ebc18980d70ed6004c3b1874f215e1bdc3d690150c3620cc4f18c6521e6177449243b195f2195457b43af81ae1dac00987630e9e1a648138325074b350440e439b97ae2d445e48b0315ca313459c830d050e1f0a192d01506c20e741c7860915160a041428325074a188c5d38af70e0e0e6a1d2c4a70b890e6e5d38af7168a2d6c3c18474864b42045c34285906619344f489ef1a0e24a44558c630f062d2c5998f7715f9035e3b58013202a1f943b1874f0fe61fd440183b101ae18646cb816921f60ce4362839d0c122a2c73e916f05020a1432682ad8f061f1206bc7f50fe6004c3b787e50eda1dac3b1874f01ae26dc3628b9b0fea0ec4156839b1c090b6e71d861b19e50ab640190150c122a2c1408edb050b200c3fa90f3234a27d41ed8c81075e173c75d84e281af0ec44018361073a035a140cbc91f16357c27a40d78ed61d8c54586090026405471d89f712520a1400ec5110ba2265a009c7e5002630a41ff8dae80270a0434c801d1852164c3b7899513be06ac81687e510021c7c3fe801301ae0c92140c995001a0ab45a3828100b90ab661485930fca18fc00689950502440416d85ed16010a063b78c29205a00744ca876d0ed61a643908281002607c411181d70e7643ba140c76f132a30a44ef902d0b261f945fa80d781ae16d20d5c80916f22abc5fa413186c2386200ec00d0ed61d8c4ca87e50eda007409885751016178c2e68fb121821c0c405888d148a1d3c14082ad084606ac1d290e6855b1e0c42a864d13ea44d46408f33055a02e2140c7830e06452441a8dff13c63194429867d0c5906ae3a781ab083e122c16c83db147d04c67848e72803b00343b58763132a29143b7874f0d3204c45e78bd1179a2d3458d8c291e66164c4ef89e318ca42548798803135e2de400e41318fca04c47848c28826300343b58763132a29143b787e50e9e30a42c9902d13be16d414080d70c9e38fc5fa8f5f135e43cc4fb89f512523204754813114f331348754131a2a21e0c09889f513f232044df8f33017239c458641318b26214c603864f1a3204c414f89af17e929460988bf4948b42c474c8b508b8b2d045c48b8f0b8a2ca45c390b1061a341216dc2db1595277e2c98517098e00da4d7c8031bc1265661487e502661dbc2c9902d0c2a145c39d87cd07ae422c3ba492d8ca224b484a463f81ba18fc2da492d801a2e9a2a7c0df0746012c4318d7b191a0614496810314d20c6426484110a9e0cea496cc8d074635ec0c2898d020524862ca8bf4922b090c48a457b8c3e15ea48ace6b19661d12488c3050d160d943808f7e8b57084c1b287010b55240e0068ba70c3e2eca41ec36b060a20f220ac98b080e307c67c88468127105404948c58c7a3e5c06e9030907b078c41e427990021a7c3d08d511b3a022c3e3845b04f216042ae8c38915f20047674885999a0ca241ec17707da391a2c8c1951839042e1d085930b22037c72787f5218e042c19d4819a0ee315c8d247d595b60d9c59742078e4e0e5410340a981522b34583837916491546585843116410a7e59785511655081e3ea8d15053e081a3f7cb6917722c145f38b7c8fdb20046eb47e9872a39523bcc3a117e1105e0b382a5066a105a335cf0d197219ac22e80c685a30b4411a40c18da22c2c5748b211a1210c4060423b860a0ddc11d477786ee30141f6891113d11cae1d38e548dd7382c02e46bb886a3b2a334c1911b3113d67ec8bc8893f1fec3fb88ae890746bc57340e389062b440718aca8907120c1be837915dd120e585838115d10b6e0008ace8543205c61b881a84b7208c3bc424d8f4e1ea406340a999be1bac585408b8d3e35443d08d9d032a16041808ebd0ac21caa016c02d13be022c40c8c28811700b4442824d01162d0c79190de811700b4789808b107a0a84391872f093e22140548b81105632c442440a9849a00b441e88851e4602a43f48b90815320ac126825b110a00b4791834101160a84391872f0df2127c47b848314762eec53f8afd15be2d848b38b19008a078c1be891f18e60f7418388a90fde02a48338f850d1e)))) (q (q (ReplayFast.packedGroup 6 0x3d7c03f8b1116562e645ac8431028501fe03f866102122c4a03fc9c113ea320403f85d9161a300c5aa407f9596300c568401d812e1d8c3b5801d0182200c61480d700264054055874f0d32223c791910d22f61c2c5718edb08ea0c6c88c8e970b2e2fd485e89f513f232044df807f1a0e2d546c18b5c812f1d8c3b687e5003a0304055876f221a0e4c2228a29207e056404b848681af00747af40c1820600743b58013202a02ac3b180c117ae2c7c5e48b3916060a1c0c440c1803a1dac3b1870b020603042378013202a02ac3a7805d01ae04ac42b89f713ea27e44948c81137e051458a8bb1165e2be41828f4e828b38745d38ba5113e2dba095c0131db5035e06b8bd6820700743b58013202a02ac3f281450ec61d3c3858103220245a44f389eb13c626fc63290f3134a060442883b1086a30445398a1b14be0b745a341038ec61f94060846f003a02ac00981450ed61d3c385901502062f3c5eb8bc917560a1c5bd812b176d040e1d9870b202a035c0818b1b162634245868b15025719541bd8d3a82071c2c0958af915fe040c578412b8e1645bc0958ba114ee28cc55a8bb1165e2dc43c1843b087a05fc31281a318462fec3328d5d09b9068e17183f3147d05fe21d88331ad235dc4f5856d111226fc5398c228257040c5ba8b6f0f0615ea081c9530ae220cc6b489e313da1e0c3c5878910a231944c98a7f16661a1c71985eb0345035e80a8bd116422c145be89c302fe2ee2060c76b0026007480a80ab0ec61d3c38580c11026040c09580d716d2300c4f589bf0fdd035e3b5801d0e9e1d8c00980ab0e16030409581031026405420d89c90f06035c5778b2516aa084c5ac8c1509be3622060d0150bca46ac0608d0716c22c2c5778b2503130c141b2879a818345bc8d580c1160e2bac599878312f503068be814301822c620a1cd0f07da278c8d28c65055a2152095d1cd17ad040e2a88b0681af1e0c21891a715d502665cb870715e902565b38b591046194411b4091802e006c7f780c7216a04aa022c8810ffe114443788730f4e0e1a00ecc29003a1ffc3f28699008a1ff45578e7d063e0da2022c7630ed6007405c87ff0156004c3f2874f0d321fec2cb859517ea011435f85ad0b5e20741cb847515c63484048809508b2343204ac419153e0254230829c812b1fec43b835f177e15745b24045803a02e402587e5008a03741cb8984808b16542cb87fb003a02e43b68763013202ac00987e50ed61d3c34c80950d82011205cc8811f7501162ca84ef0b2e2fd43fd87ff01c611d46908ae30122035c07e822b0f7a040c21184591cea4524022881b06a2075c13380b917f2278c49885d106e502e658a8b471d7e0e6a022c4590846038c2be870b102a219c6ab8567041613fc0a18af916e22b6c5ae80b9008a27a447f8d528287452473a8bf913de22ac0a1865115ee2b648258b5a828730d427e41038ffe21c440a8ed281af1ffc041846110e221dc40a89f081231c2c0a287810f521e9c84780c702de04ac73a80d7229239d4071870b028637fc0818e01012215c42b7856b004a299c0688b54825704ac6cc41639a76353c5aa409597ea1d8c38587ff0156004c3f2876d0ed61d3c34c8a89102e1b2c071847503b2071c0e48d21012a1e043d487a710ca031c1af90851cea452406b810302871754565410397f227a44f5891d137e373c87040d797662c5457c897b16b902563a68519010a157404a821b0832050c06b861902da02fc081861f162a3de45a3410396263de45a240d7a2f60b1c1238ea8803b09ec44080ab00261dac3b1874f22de00745ce8b93172e2c4457a85d316da2d642b88c9d01ad007634c87630ed61f9400980ab0ffe09ec440818901ba012c3a781630226046c84188150206106400e816d13d23f8430c86751cea452441c4103a1060c8c2cb859517ea19a408141638d321d8c3b587e5002602ac3ff827b1102062406e874f02ca058c0ac85bb0b6a131c2cb8bf518963f8433a914917f227a400ec929003906263a780e308ea45ec05a8319012a058c0ac8187031221dc39a83d5074a452420540b5816a03fa23acb9917261c245ac44538bb22b6a03fcc0300fe2ba213dc7ff00261f943b587630e9e012c385827b1e1a21c43c087a7081a19dc0c48f6702262b8c18c8b931722096c5b6431980960c645b8841f8baa2b4a18cc5d10bb22b6c089c0dd022509ee3ff804b0156004c3b5869908460b4413d83190896114422980c70f4e21bc2ae874d04ce45ec6e987ff0e9e39d47548dbd102e0d8435f82c707372adc1f28935126e24744f7832b107602fc30c85ba86e72c3455b8b3e86331ffc02582d104f602ac615427b8ffe1f9434c80dd1eae205c36086bf1cfa26342dd87fb0b2a2fd46cb815f02ca075c625811304f63f7a16dc0d5173102ae055831706322fd43fd87e5185203845f74281884a37d206acb2b173a2e5c5a18af511a22d62055c0ab0ffe1db434c90270502035416d8dfb07360dcc34c81f722c236fc85b823487371ea43d38735018e11741e842db81aa0a0434c902701561ffc16d8d41102a0e743b680130d321ff418084ad07360dcc438886f0e9a065482142db81aa0a0434c80ab0ffe1ff481380130fca1dac3b1874f05b60d841ce837303ee17bc82083db10d60e94205c9e917f10ebe08c8b3e874b) (q (ReplayFast.packedGroup 6 0x2aa46408abf0d962a6c55f862b1552175c560891b190220941f283b31e6620dc3a787510c322ae434c8051188a07648178ab118c22ad2028c36506ce2a54548918b009f1fcc2da404d8c562aa42eb8ac100e201bc0368051009a013c48d8c8107ca0c1c195832f06c207643628abf0d962a6c1b28367152a2a444028f571eda2b141478ab91e661cb4726874f0fe21b22365c82507ca0ecc55a8c611e6620dc558874f0ea218642c98ab90d3208b434d46c58d8a2b1472f80008d8b1ffc7ab8e0b15220df454a45f58d1617d44b746c38b6a1b0605f832f03b21afe34c902e8baf2a942eb8aac8c5732046c8862b156906f635581bc8d6f1cbc085804903f11ab609d83d68d4700347af46a18d320eb4817454d8bd2160430745498d32004c81744e589ca15242a685f8899f16d42db8a050999123e47981e888cf418c42344178ea22a8a1fbc8bb116e24e4458848f07ed04b62cd816b02ce04b428b80bc84a7034c2db41cb80361a9c31f40af8d3240bc00680af111e18f47cb8417109902be34c902f0a0a05d42c9869b015e2004267850f001a119c0e5806b205a3c242da82531f5a258a0e5ce6103f607fc7af80011fc102be2c9800d0ffa072c0578f970b6e223c00588168d3741e488b43ad83e207ec0358a5112c5094e34c902f0a0a14540ba800d1d42160451e87470f5e200438f88af0dea441c12983ac8a07166c09d86151c92171211fc68d02463c8411f850317f5077e42981df10a919f63578bfd0cfa1954501828f174919f65d38655176519d65708b63166a229c5cc41df83be272205dc64719f2101c18d82771d2e188c05d83d7194e1a9c05685b685df1114177408181021eda334c7cd0ff9020604089e8881316542da85b301ba302c204433981be0ce2332c0d30b6918b6401862c8c9b063400b4285862a0a1413f85fb189518fe3a3874b0abe1462316c31b22323a5c0958e2d04fe329c28c8e630c470f4422b8455018d184e4008dcb0b220bfa304cb93165e2e8458a85e315b517de2b08dca8bdf0ea440e45ed873a29022f2c6a10d4603622f1c58706ce0c1452545dd96b6187c5b344af874612ba205c14f1ed9073620581cc8bb7200c18d8ec70bb5106e5b08a7f157a28ec599841b1079176e2c9880322322abc45a813b028618544b080c7201236b22e7c71f146117363c987468b8b17144ed86110c2a157406345c58272268a232c3f308ca2262209cde313690ce619d81ff0eea16dc19c84c709210cee19d8413067d16c6328865914b516b606780031c35161661488011cb50226189808888271fe4500849086d333e4209864719f216140ff8369067a1fe424884c70d990da667c81ff0c8e16142d886cd0efa0da2265c61f0995056e0ad818a8b2f1e1c734457596b225ec57a455196ea15445cb456b8ea23aea2a8c5d915bd13f6311890089eb1c9c6604317862e3642271c69f0636446453e812b1c5a09fc8df87d7018e42144eb44dd886638c226bce7f106d134e4458f231eaa1cbc2a744b79abe33ea257c0df10c6285a0c5c4af0316005a257c0b303160062256c1bb03cd129e3c68c5e890f0fb448b44758d5a2962230c5730f8111466a8844f0115081e024820683571a7c0d5443d84162e3213cc87904f106be402854e822f1e048c940f9871e0c4c4028f2301be160c025811710c635ec07c8485035d0ec61c78313100208bc1d8440b8626200401d87fd0d4203621d8c357189203f60c880fc874b3a7406c439b8e1e15c40688bed0f821e2c45f8752870f41e447d437b8e0e1c5c3f58d6486e707641cc431f8f061c1c18f43698d3603621a1c395143d0c9678488c50c7a014c7cb90ef1816105c0058abb04850c8e3f586db06910c7e1bb83050862084c38b8d6112561f8c64a4319817e02f20f2c75507d2079444c8c0e818b0c2c062832c862f17dc55b42d185a2269c11a42ff90f23902171c6e905bb08bc16dc12b0ff906761c0819c8587209426942ad909e1f2a14ec46f05b50a1e2ed8b4a84f7213c42d425f909e2702127c7eb0fb108961938224848f00346bf40378b2600da115c3770e6d072634586128253209409441a3860e0d0a0c4c6fb1e81060618b832482ff0c5c3bc41598df6135a0a2cd9b0f99050e18d8c46827f1e846ac412b8b2a04aa06cc0d917e904be0978bf4826b04d45fa40d381a62fd209dc13b17e902be0578bf4816302c45fa412b8b2e2fd2056c0ad17e9026e04d8bf48033006409f40ff803203fa00bc017027d03f600b80fc82131f9465340f581ea329a081c0870106160412740f58ed63ce406bc07f185103063e68cdc80ff01fc00e872d00261f943b587630156462c06e83ab0fea1ffc40185b5103e405476d888f1ece18643a78f5f1b8e278c63290f31c76108c16140ab812e091202fc05f15b5025e048918116d902462ea895080ff007439680ab00261dbc3f2876b0ec61d3c34c87f30b2e16548c58bf503e21b2c2d785ad0e3a39341b083a700fe45ec1638091012b208c4e78522812301243fd857d012210648a4829d17f2020c4f489ef05fe24a4455825f041603d47da8f3f21ee272c5328fd5148d0246048827f0f4e332c0eb8c390846082c27f8095180627a44948d6b1d5a470204acb5b16ba187c04a407f803a1fcc72683a70e3a462c05580130ed61d8c3a7901522f6) (ReplayFast.packedGroup 6 0x7460da869f109e28cc53b864f1db630a42c2880519160c5418d8adb04ae2c5459781d1176d00ce5bb8f5e804306d4010803318490a263ff8879148509b63fb89aa83df3dbc0f7812a848b0c6c81a41ed900e0c4c7ce41c5809612bc2a78887196106f6721818a836b2a9455a85d11559053606c85b48263112470b410b933a278c358883503b20f6c84d40b98ff616da053c3ab01be1044727810b0b6e326c280409b9cbe00b40858f0901a61064664806b05ea07b2038c5170f99014600590a4809b1a2c5ca401f96ca1b32008c00d190220941f2883700222e840058f371da90046006800b190220941f288371daa20b41d98c6117ca174a005c00b00223204799804312661d3c026801f0ea22ebc2618ba2809b1ffc43f8cef0f2a21c42118195156e099c3a4855d0f3d002e0058f5e8087002c3514035a3961642008c00b19023d7c00680350e52004400fcbb309862e9a008c01f190220941f2800b1ebe02e441b8619105a003430d878f20f23ccc294874f07660c9c20c8803009a24cc48d830709821a6434d812b020606d40088361072e31441958a870e1a02fc45d84c9121a18fc15c8267039e09d408e83b500d6108c0b6898306bd0046095869920f200340218ca70c7e00442648357038e1b32021c267039e36a41da4035803e200c48d8c810085007e48d8c81003e00d4021c81d06c23ccc70f8c44806b00d4005804d1266246c640882507ca20b418387290e5a3d7c3518f33106e1d3c29489030982010c1958fe30bba2d72021c825106e1a64416861b0c321e3c1d98023017e05542dd85b511762284264812b121a239431f81b50572099c04f83b5097a05ec6308126806b246c1f283070016007c4228f5f1b7a0d8419580bf188a076462888810086177c006804d12663204412882d07663ccc41b82910c3214a430d8a87117622842dd85b511e6239435c857d0ff604ac4b782d1037a075c13383b5077605ec04f812718c229dc5128bb0803f002c3ff8f5e801700d448d83e500a2002c5ae888b00e22ebc0478dcf01362be4397801f1eaa1f5204dc37d06ca2b6c7918b2e811f078c72f8af880e3014401a800b16ba1ca47aa824480170144005837300a2002c61483e51236373c183832f00461aa46408825106e3ccc2948e37076631843d8859f006a213c02689330c620a0c1f38289087210d41dd811d013e049c47188d3019e0df40388b5b0ef62cb2038c641098e1ca42c98963011a2c9417c8aea8017320441283e5106e186479985290e9e38dc1d98c6100a21ec46148035009a24cc48d830700e22d7c5d18a37111618c414883e7065e10d405f8b31166e002c62c407199023ccc41283e5106e14a471b83b318c201446148035009a0acc0388a2f16b622ec450888b121a235404781e31cbe2bda047c59f1266246c41283e5060e373c19785ad06ce0df4596801f15ed01c6640882507ca20dc30c80511852246c183859319763204799874f104a0f9441b8619045a30a42c982b30a5238dc1d98c61006a01344998307004a078c0ee86ab1176228448688e505720474308864f00e2023c4018aaf0136049c039843904da2ada038c4351b022adc0538070811f2c9472f8aea80a33204028912722dd01c67628073024d0146640882d1e661d3c41283e5106e30a401a83b300a22d745af80af0bb90146640882507ca20dc30c8f330e9e30a448d830700a22ebc000872d0d321b240ec81f1065e04ac7a5405180a2320441283e5109e20dc30c8f330e9e30a448d83070766318403880010e5a25e42c986c10b72132426386990d421b247518ea112b5023634c869a80e320b44278b7700df17444484051990220941f288370c323ccc3a78c29064e0ecc400805118c201bc5d18593045a06ac598843514a617bc8e484b7172901be1f2891b0d2e3204799874f0e3e1b240ec81311b9d01464008c811e661d3c48d83e5175e1c7c34b86c90b9e17bc0ec84c715b6373c1be836715f20e1c5974035985210ac4998c8100de00d418385930586335c08e8a550c3218543548a60806b320452a8d0f0e9e24cc2158ab704ce014403780710c32335c237808d006a1fc43f987470e961e5c5b285b2811b1aa448d8825060e0c9c1d984050bea415201ac0510e5e320452a846f109e20b476d85d3068618a44fb892900de320452a89330856335c0a68d0f0a522adc18383e7009a246c41283e5103a0d846288c451b2a00d460d81b905e501c634f85cc80df01443d88c8114aa24cc2158cd7029a343c294830707ce013448d806f18a218c2037c05106c20ddc0378fe315f6200c6c3406f99022954687874f00a23c4c1b183610c320c1c48d83e50e5e271c5948b31165e207426187f30d862cb2028cc8114aa24cc2158cd7029a343c2948ab7060e0f9c026891b104a0f940288023013e22ec45b8c1b11e6243446988df22de30140378dcf06f2033c27e85a3024e01cc0e2896e80df06e40f48a55029a10ac19383b30472453c5598ec5127e01cc3c58c65024e17cc42c405186560cbc1bb8025037245bc45d8c05091d0136640882507ca0234047804d154201444f984c3156901462158477127e3194028406d90060d0a028caad197a2ad2026c5d71582246c02686c5188a397c54a81e315721ca47aa8aa5155a1764548404d809a02fc2eb8ac10c56))) (q (ReplayFast.packedGroup 6 0x3b6c7af880104be27dc494804f00fa03dc18f807513ca2e4a18fca8d172d01d64fb8947005a24a403e8e61100603dc33a89fd115627e44df87ff07763d7c3c181c10e0a34ec18f85d10e9e2b5c426836d07b601d218fc9f706d210448c041c1883e2db207bc7f50fe60e8c727858310862422027c803005a0d2c3ff80151db63d7c400825f13fa22ac4fc89bf13ea259c4fb8929123a20b41dd80f7121e013c5158b9317222e5c5ac8b9916221a2c3c184311ed20d8c36a8a0703422db469d84190a4218742fc404f8ffe3d7c1dd804f086222f45ae404f90061ffc00a8edb1ebe200412f89f7077603dc487859f13fa22ac494891d13ea45bc0e08a3317622c545ae8999093a392c1b1831f01e2233c503804f1aea0cb41f580ce83833c6c673890f125224743ff80151db60eec40081c105c212764bb89290d261a4410080f1052f34dc2e341c183820d8c45e41c19c96167c4b38345068e070407980f1117a233c50381a100a6033c195832d07ba14045d2861d09ce17e4092849d052e2392280c717009d03de12f89fd115627ec4c989f7125224744fa84fd01ee161c5ad89c90b7a34a207bca2b17262e445cb8b59173230cc2c784311ed234a41b18783042a281c100829711ba0684029856f0c3a263c75b819b01ed06861f581a089fb2c442c38b128697411c614404d809a2e5a0bbc423069500be1b18177125200ba27ac20100a5130e5de802d178110ee34587f3122242a21b8ca2b173a08f458843238d1602da074c8010e161ffc00a90151ebe18cc19180e886972e2c78143238cc22462074c3bb0ffe3d7c074878315c503a6109885313ee24a46ad86e119c61b9c3f5834b14562db456b83711ac22ea4191843b01d2130a1a5c21309be2b4c2e0911485e703bc1b8834a85a30bcc16841b5836a18c2278c1b51de10fde0da83f6847f0bcc0da823e89db0bcc0da859687370bcc0da839a887f0bcc0da843e89b306d43a944c385e606d426c4029836a0bcc01444b7836a0bcc3c8448f85e6288211ec2f3036a08f20cec2f3036a0672220c2f31e5d10e60da8c20883306d44d9440585e606d42c5402f85e606d401740d185e606d406843e785e606d47904177836a0bcc0bb437985e6292217ec2f30b190bae1798888849f0bcc12742a5836a0bcc430426b836a09aa14dc2f31a3d0a6617981b505d50a5e179889c846b0bcc44b422785e6226a100c2f3112907fe17981b517f507ee17981b5118507d60da82f3117d07ce17981b5117101de17981b500ed075e0da88a0826306d445d405b836a016a070c1b5116d026e0da8c2280a706d460d404f85e6224a01bcb5d0b622d6200ac01518521fd43f987f100261afc01b902d045a28e42a6850f00d6013c07081f7044e294433b8962809f30a400a87f300261fc401b902d14721534287822d0d7e0de403587ff04024434645813309e2366201bc01500261afc3ff87f503f607fc14c81f5054a3064356910c802b200461487ff10061fd43f987f1080a00dc3cb84ed002a01a43b482fd009e1534884874b21e23984282903b05360a5c029804b00ba29a419e8e2f149e0362029c72f0fc2204412e404f880a00dc15e878100a61ffc7af880310021fd43f98741009e04e409883d907ae108c0ca83db0c2218647968bc9173a42645e08b7b04f6357437f404f806e1d041218517080a005403487990f02014c61483bb0ffe3d7c40187f31cc210d460389f5190216cc2db8619009e017472f809b22be24f2027c8011852200c3fa87f101b207cc0eb823507421ada00ac405006e0af43c08053100230a41dd87ff1ebe200c3fa902d229a143c1218741009e01ac220860301ba422c3278e61148a00547558b11161a2c641a7c41113ed00de2028c290fe61fc41a78419205a10e42a6860f0e8a00dc1f38ebc88731fc42028419211230a43f982431cf910663fa87f30fe21da450e87470aaa0a5c3ee880f0fb50d3e61487f50fe61fc41a791c314da422409985c502ce013a208cd5b0bb21bfc56e440580a620043ff86af11223d7c123c5d116ed014e4008c290fe61fc4016863d00a6090c12386150ee614ea1f3c01b19650eee40183879f6a2cba1bcc7f50fe61a840fd81f10cee18340358c6b017908ee0da82f314562c4457a8b59173a08ec5954373836a0bcc5868b7b14462bc45aa823b164d0d9e7168531039503f61ad80fd06ad0c3e3a6855d0a65085e107821715f90be65c0865117050bce5378a670ba229da168c30f1bb1095e2e48b80844f166c52880bc84471bf458a41d1810602143118c74802b398400a89f713ea24a40058a78812b1a7c37886490c0a2a1200acc07053e214a008c8050e4e1a7c3d0822705a2095c16887a10d3e13d439282d1153a1f7c16887270f421a7c40086f30416088c113800d012a0db404b8b9301de07443f682db162a005479f8e610022249a168cad70567254456d4095812a2b644118ae4812b025412bcb9d0baa2eda113c8010de217dc30941d197061c9c54e8b5d10021fb479e8b15176e186c087880510bd005634f8801044e1c9c3fd8303062a1f3458a81d11ebe2a743d0801516ba1bc43098363094212a45c98bb7027e0fb43a7894f017e16dc45641d197261cac5ae81d104ad0a4618d88fa84af2d7427c834119d227dc4948257100a450a12bc7ed1331) (q (ReplayFast.packedGroup 6 0x4ac2da43c7973a2e545cc88910f6e2a4a1aac71303c60d521ddc8b3128626f46b843b1809612ba1cfc027102d0bde03482f704ee072c86241bd804e0e4c64c8445037a26b21cec75105ce24ba1ccc31b00fa009c34f84e305b61dcc117827f1e01081e6e288c11d6500ee24f803b040d0e26013850683e31a64013872d002201fc36486c703e2131c3e682da81e719b467780f2806b1a64013871f1b3a00d46a840f39f92009c43780f31e190bc61788c2886db19cc3e64369862a2a5a1adc59d1d390d260fd88f904310c7e34b897f0d910c7656c865115b503ce18f87a701e503f618e80fc856f0e3c15b433ba33e324219cc027062a09fc16d4275874609d218fc24108d10c465b7865116e10a5e06f8cf910860a5a162c12b0b710106034804085671e8434a4297873e3dc213ac0df06720adc09541cd839a0ec409540878f461d32041c08701063efa137c92d173109b604387fd1eba46ca12fc69f1ca5095e0d49158801f1a5c6a682c5001d08f6889826e81df2b6c5c98b2f01de26620e8c0270b02031c87a8f0c836b06d43888a74836b2bfc3808bc483532024095822f04d905de06f839f03fa0cea0b9c0272316012464387ed071209820b6cb7115f21c6c5d9413983ee0e62096ccff1abe29aa07bc12b19b903ce22f8552819b03740b640c38336034200ac0150b26463428b86a50bd240b413b91090552293200ad0a50272030c68c863d12c600343e68913089209dc0e8840107b6115c0c884230c32164c00a8f5f0bc202f405f80d322f6208441b89e318ca215c14f803706e2043c6768b1481871f342c9819503260f1c2f4813907a6244c2878d99025a01aa047c35b06b2082c0bb40758f0e1eea039c59b02761852027cc271bf609dc09d8110808f164c2e2402f99c609ac6624027809e009c5db8f2900e5009e0398047002a0eec3ff8f5f1002009c5198ba117622d742c38431011e01d40178b14811f030c013c047004e22f4039402780e61ffc0278015202a0eec7af8f8313ea32040138075011e187c68e8f1c811f01d43ff804f002a40541dd8f5f0fe628bc5898d1d130e08f203ac075009e200c3fa87f3014e153a013c3bb0ffe3d7c0398f8313ea32040278015202a3b6c30d8fe91fda20dc68e83ef07e2095c3ff804f008e005480a89f51902186c41b83db1cc215fc4b389f712e201d40828edb10061fd42fe85f9023a14841e989db08d605bc047812511c6239446981d7019a009c656408f802a013c30d857f13ea01cc3ff90150776200418880f112de172413a8b8680eb01d4159807280eb097c039c765009e2e743ff8015202a011c5ac85d31db63d7c1dd8ce913ea320468e8b110fea1fcc614858301be2a0a023c04717262a9c3ff8015009e40547af8047173a2e4c76d8801172e01d408280f322de1e0c42989fb132627e44df89f71252023c64083a90ba62e44515846f077603dc5b68b110e0a15c461e83051c6e130412d86870eae13c4039817306ca10e2079c075008e30a42698b11011e01d44008047172e0eec3f98f551cbe1ca457a89111729023e03a83a9009e011c5ce87ff1ebe00542e98801172e2e4480a8edb07761fcc3f889f51d56215c4298e6108461e043c1916f1116023c1ed903f07fa20dc68089e309fe14bc29889490bf216cc2bf408f8fea1fc4665827723420f4c2458e4303523404617806a80eb1d94023c04f1e5601d43ff80151db60da41dd83051ebe0c7c2c3825f115a013c80a808f036a339c07980f10b820a5c52b8c71199e07ec458834922de397c2e8804706da1ca47aa8ad286db0eec3f98af116e616ac48888fc86931ffc00a8edb0776200456d85a51cbe3d5457c8b710e5210ec5d7429793ee27d44878c8112ce30cc3498833106e17e411383f507e6148407041b580ea1ffc00a8edb06d20eec18f8587011e20040da8365052e2be472f85a513ee2dc44bb84df0b8d0a5e2c383bb060a1ffc00a804f202a3d7c3fa86bb1cc209d44b7894d121e27d44b289e917d109d62c387ff002a3b6c7af827512ea27d436b85c684eb161c3ff8015009e405476d83bb1ebe1fd46408967106e17f41ed811d158e0f4c4fb8423125225dc14b41b580ea1ffc00a8edb06d20eec1828f5f063e161c0478327009e40543fa81b50d76398413a8c811236259c4b78e371c3a20dc2658a130bfa17e429083db00a6047456383d313ee108c24e4275924e25d44fa83490b8e1b746e441b580ea1ffc00a836907760c1418f8587011e013c80a8803100206d4354868b0d5e25bc72f8927213e0d220daca330ffe005476d83bb060a3d7c2c3804f202a2dc426f85c712ea25dc640891b12ce25bc4fb8833106e11942fc8c710a420fd40da408f84be0da44568075063e161c1dd83050ffe0054027901510021fcc3f886190c3e16d42d98adb01ba12c40478baf01ae1e3c264863f01a609d4035408f8d521a2c35788cd1cbe023c4ce86d315f10da640082e117610c7e00a80e992f22e8203acf1d009e3cac03a8c2901d2097e2ea821e81d3013c3ff839d1ebe20043fa87f101ee464456f902701d103de3fa87f31c9e15e406f8ca10ebd01d603a8b710bb2030c2698ada80eb17442ea8ad309a630a2027c3bb009e0c34730807d060a3d6a027c7ff002a3d7c02784f9104e25e2027cc29100600b41a587ff002a) (ReplayFast.packedGroup 6 0x7d42c182bf0101036602780e9105a174c32f86630c4e189428e8007053a208c01a8edb10fe01a401b877704461c443a882e71c0e36341ed83ef01123984029829f062a07d42c1820f085a0206179831c80d309bc5d94007809e01a40038eef0e5a020411181fd00e9020601a804f1db621fc07480d90ca22ecc519865f0cc6001c7778823006e020449a89e9090e130468e82f90be6189431381f100a639840fa842719ad020601b83ed00d2013c0038eef0e5a24740a2829f010235d20a2c04f000e1c74777410b82ba062a06cc069009e001c777872d01d2208c01b882d0ba6036434c80d71196088c68e89e9123a3e4c38e829e81b3013c0038eef0e5a01a4040c1d900eb1a6406b86c8800f01a417d8239009e03a441180351db621fc01b868b000e45bc11187510df630141f689e913d6278c80889a11ab626fc6e18c9f18ba3a940ee80751726195c0fd81ff05fa02046a382fb06921b92040c823092a08d418588cc80eb356c2c38663080a243c1a4830b04d61b92003c06905f6013c0748823006a3b6c43f8037000e076403a829f01120204328887d176502065c98081173102261ed83df0112398422c8cbf02b6324203ac00703b20c9c03482fb0472013c0748823006a3b6c43f803701b219442c386630cbe28cc5d98751193e042c4ce88e907de0fc462189eb02b220cc0fa862500a5001e1d0806905f608e402780e9104600d476d887f006e193c00386510b0e198c32f8a33176601d414f810b07b60f7c19b83151cc1042e37d87510d1620d480889e913d607ec0fa89a1121e26fc47882d112d2370c64f89e1096612d4145846080eb1bec3a883270d1608e41898d3d21f2042c1ed8167119a20d480889e913d607ec4d089bf11e2327c0a284ac800f0c9c03482fb0d161aa411c804f01d2208c01a8edb10fe00dc416864f17262e642e986570ca60f1c3a886fb010227a44f589e31342356c4df8931129201d40fd88f11216036414f8d3d21f20f6c0b3814503ce001c0dd88a3037207e43c0825b0dc6126c27241f9804e086c43b8e6108460ed20a2c82d05063b84303841c81b3013c0748b930ca6195c01a8edb10fe2e643a8806905f600dc37d86a9105a0f1c4f589bf00ea07ec47888db13de22ac4f48d5b12522684040868b0472009c32780d90f0221dc211814507de0a2c3e0868108ed05160f389e11fea000c1a68e93068903663708ee11fe901a602780111db5013e01a8037004e20b4006888f1ebe013c7308069053e03643978145007e088c0058927087a3da20a2c035105a003444780d90e5e01a414f804f1cc23d7c01b8389028a088c0058927128203bc0949072828b036401a882d001a223c3978c290712164c034804f004e193c1d086b7009240b41308e9d1d3e258c6d591291f6503660278e6100d20a7c186800d006e3d7c01a882d111e0a7402e803f1852425c6ef8927190224cc2c9842b0c9e0b0a034c00d1ebe013c7308035105a223c03480d91dfe000411140d9801a017403ccc290b26009c846406998520e5401a882d001a223c39780371ebe013c730842b004e193c2c983890092098c55780690ff21a643528dab00f2088c0fc860301b2107410140798e5e0e240248e61001a3d7c4108327001601e44fa876905ea21541328781147a08a42aa874880d3009c5578e61001a3d7c32787fd0d360c4c2cc85170446047434a87811b81013e0068f5f104200d4416888f006e009c6148593002a193c64582bd0bc201a43b482771c7222d40a28749009e04ec30c85150446244c68e80c7084627a40a18929053e34a408780e706310bee5d88129172d0a7657c812915e9058e4278edb0c9e169c41283b71bde0c0c616829e815f004c0574035806a0e7a094c6590ca203ce7af800d01d102960138163185100d6013864f014a00d476d8f5f01e609bc094874f0ea23edc38f8c290012058e2c9814519b904a61378f5f0cb23b6c37c80370c9e04a473080090e4e2bd45b682e720a104a61378f5f0cb23b6c013882d0c9e30a42c985e1116a18640b18b9711221e0c09441639852164c393869f02c6446411d412984de3d7c41086590df21cb45b685750dfa17ac13a8ad681e700d476d80270c9e1c8c2008008806b193c6778037014a0dfc730800d01d2187c32886f90c9e09bc5b68571118e04a43a88eef006a1cb40794129a03604a2079c82d01e60a72052c037004e193c05282fb082221cc437845d0f3a0742208c0270c9e3b6c200cc2907eb00542c98c8b0bc20af43b482771c7205143a486ad0aaa3ffa17dc027105a193c5d982fb06fe3b6c3578c290b26337403f814486ff009c327887310de11743d381d085f7148c32787270e3e2be45d78777162a058c3358eda82c70c5461485850b26325c2f285b6814b148c01b864f1cc20f7c0528edb1ebe002421587230e4e1c7c84a8af9175e01741ce836b19620a7a052c0371cc20f7c0b18bb1014a2ec401b864f0d162ebc67780f30e5a2ecc296829e82c7003429186f9004e193c39187270e3e2ecc57c8eef05ce352c70340a58df21b445c9800d01d2161c29180270c9e03cc437829f0f020c3405283108267058c69d8af080e32dc417d8bb0808f164c31e90310266255c038804684e715c45ba41418c8a33e431e903d028209ca1aac37f06a90fce3fb85b487d7))))) (q (q (q (ReplayFast.packedGroup 6 0x208c003829d00d20b9c00e89bd13d2015428e85d30c3e189431386630cbe28cc03b8eef0eee1d446f88223106a1e041f7808900a60a7c2a78e8f10ee07d4107831d0846015a03bc077009e03a402a861f146620b42e9865f0cc614743138625003a27a44a18037000e0a7401a8edb10fe01a4173882304460fb41bb84c1180611cc34c80530e9e07d42168427053e18b47304077809e03a402a861f146620b42e9865f0cc614743138625003a27a401b8007053a00d476d887f00d20b9c4118275063a0e0403b883507de0224029829f03ea083c216805785e624ac454805680ef001c14e8037009e20b402a85d30a3a09d418e838101d2187c519865f0cc6189c312801d128600d476d887f00d20b9c3ac883100a611cc34c81f5084610b4213829f1cc20c4c19c833a80ab00744f489bd128600dc003829d006a013c76d887f00d20b9c07488230c9e347411180550252195c32987b714563bbc41988370eb21d5c1f88089027a014c04d829f05f602640fa836b09da13dc88e4055809e2e4c18880e9104600d476d887f00d200744f48037000e0a7468e822300aa197c3318a33128620cc41b875907e202240eb8053053e23ac0fa836b223a17640d24057862205b47cd405581d2208c26d401d806a013c76d887f00d2001c14e80e9104600dc013864f1252020406c86510cc628cc09e82fb00ee13b43c0887708460074115822300aa0f7c1f783f10112398404d829f2046146c17991450639015601a804f1db621fc0348037000e0a7407488230c9e009c03b878110ee108c00e822b0446020409e80d90cbe198c17d878703ea239c2768651146601540a8805702b225040ce814682b3208c452415180aa0b9c04d81510eae190a02ac2e700aa1d643218150803b013c76d80810d32001c327813d003a01dc3c0874704ce009c43b842301d2036432f8663006a21fc03482fb0f0e07d447384ed0ca228cc01b829d05ce208c28e85f30c4a189c04d83ef02a22504640893309820ee411183391cc1054623984770702069203bc0d90c9e013c76d8007010204f417d80e90ca228cc32f86631ab600dc14e803510fe01a4173882300ee1894313816d0622137c373821103ea014c1f787591c0104f634c80270e3e1e8470a84bb1bd2369471190010e8a28743a68d11200e086c1184077809e03a406c86511db600d443f800702da01dc06c8081009e00dc003829d027a0e040a3c31d028b09d4614413d80ee013c07480d901021a6476d8d5b125200dc003829d006a21fc03482e71046009c327813d028a0f7c0448e61053e3be41bd82fb0e3e1e8470a8de91b4a12ac83d8d11063d05168858472827b03a43288a330cbe198c34c8edb053a009c32784231c2a416443b82fb003a1ea40a280c7053e441424c8a11038e04f415b85af1b6101de02780e901b21944519865f0cc6356c4948037000e0a7401a8edb10fe01a41738823109e193c11183ed06ee08ac68e842313d6278c4f78e15137e24c445582fb235a11ec38384e10eb21d5c106814500ee08442df86e680ef07ec0fa81f300ee089c029893b121a0c2c0a382b9088505166b2842d049e07ea06cc037000e0a7401a804f1db621fc03482e701d2208c4168b930ba603643c087a10132051411183ed06ee34744f589ef137e22ac3df868108f505160a28035009e3b6c43f8069000e03643d080991dd61e040748b930ca6195c41685d301021aa46ad88ff006e0a741738823064e05441f7808908e20a7c1098ce3085a09240f588ef03fd05465b6844d1bfa20da0a2c04f1db603643d487a7018e00d443f8069000e1e8404c8eeb10ca1e0441685d31726356c494829d01d2208c01b80270456257c111829f0496022456b910b1ed5036606c8035009e3b6c43f8069006e001c14e80e9104620b42e9864f004e21dc2118b9305ce442c33f847681b300d40278edb10fe01a401b8007053a03a4411882d0ba6193c0138877084608ac1118b9301020b9c1ed83df0112398414f8315203211741b580c70cfe1a6423c8941190238743a787470e8a0ce428591451c0902060278edb006e001c14e803510fe01a417380e91046009c3278eef0eee1d44388822301b220cc4f589ef137e22ac6f88dc50f0221dc211808117261a0423b847901120dac14f4081809e3b6c3278027000e0a7401a887f00d23bbc3a8803701d2208c06c883313d626fc6f8878110ee108c173854513de22ac4f189310cc60514040805507e2054423b836b028e0a7c10d8e6107720edc15d81c3120e07fa0a2c007053a00d40278edb10fe01a47778751006e03a441180d9106627ac4df87111b8a15b41884081809e03a43318651006e00d476d887f00d23bbc3a88007053a1c4441180d9106627ac4df8dc505ce15146f889a10d6a020417c85cb0ae625a44b581f501360aec1f781e10529020602780e91db6193c0138007053a00d443f80691dde1d4401b882301b220cc4f589bf1be21e0443b84230e221ddc11189a10d6a24a4040839d0702012c257831c81b3001c14e804f01d2208c01a8edb10fe01a401b8eef0eee088c388875113421ad44948027105a193c28e85d30c4a189c06c878110ee108c040839d06c20dac1c0829f063a03e4398881c8103013c074865f0cc6001c14e8edb006e0f6c1ef83ef01123984029829f062a) (ReplayFast.packedGroup 6 0x15a43c287b8821737ec26486cd03ee0cd416240ed8636188c08583d881930b540ca8565018d03162238bd88147111463c85a10316302204fc31b059e0b4c0a183d102160d7a04ac3dd060e250c4a0891d12660cac1da90d9057605f404f81490129026e1909036813327a44f1892918ca215c8e240638e961d1c120855f1f71016e095814c80af005411687cd02760f644b0827d018d00a620a863d00521f342814047804e186430f80e90b260e942da40298c7a011c420822c80431cbc1c4401f9776007c0168bc908de2ec430f80e9001a2f2c20d913b170e08e4193806920a9007e5dd81e306ee08e451d8bc5036a0b9c00f80210a4a00a45e3880d13a627644ee899f123622a445581e519260944031815700b6255402b887b1d661fac34684fb08ea12fa02bc23906ee078c292880d13a6246c4ee88ab133e07944ec88a91926018c20b805680c711bc03140578e9e0f845e44029978a08e40da81e306ee18642378bb10cf61a1402b8bcb00521d3c3a887b3179221341ed8e9b128624fc48e8c6514e20ca2014c5710d0a149417381e306ee08e42378a3b0132055c1f4805b12aa00a44a189bd08f237c41608433053500a60f18377134224741c58eb30b5200a204cce9b1166250a02bcbb1004e2f141738239036a078c1bb8619001a2e9430f8bc910f2211c425874f07b60eea010cbc505ce2eec11c81b503c60ddc30c846f0042015c48f891b137e22a44e987bf1b8a2fcc207874f0ea214a43aa8bc71792211c42687b510f20f6c5e58e9b0f1210cc0a98f6c80af008400f8bc505ce2eec11c81b503c60ddc30c80570f82081c4de84b113421ac43f58475065a40e45c3405783c60ddc11c861908de1d3c3a885290eaa2f2402b89bd11fe324c42683db00c7018c04c405785ce078c1bb82390c3211bc3df8dc50e9e14a43aa8057178e20344ec88a91926103c6a2809994763a6c198810d029e087447c80e080af1d3c2378847109a1ed443c83db05822f2c74d83310f1210cc2054021978a0b9c5dd8239036a078c1bb86191286251449f88ff123a27544df8c65192609445f987bf1b8a0afc5e3874f0ea214a43aa8bc91762211c426887907b62f2c19483310f121f9c0aa84dd0041007e5dd8239036a2f140f186190146007c4a18945123a26fc6ba8f930192371200fcbc5003e2eec11c81b501462ec417383770c32349c02b891f137e1efc6e2874f0ea22f2442387b510f210c45e54057978a007c5dd8239036a028c5d8830505ce078c30c8c4f1aea3e4c1ed815717922134425874f10f21f041038bcb1372149c21881bd18ca2a3c7b6401f860a0d041bb83270c322f14173823914762f1c38c8ee313a627644ee899f123626fc4558c4f003e2eec0f1841706aa35d45e483db00ae34b46e2405782aa14940e1805b00a6262431c80c50b52015a00fc327178a2f1c38c834104723b8c4ee88ab13b226fc4e9891b0c321aa40e383831aea10c4216842f03b2007c2928098803f2f2c006869905ce1efc6e28781096e1d3c2a0801f0e8902665dd8bc7060a0c9c5e28719068208e477189d31236313c4ee88ab13a231944ec89bf12ce0ddc2378a3b038e0e0c74d8a271aea0894216842f029e076c09880e103ae026c7b689b111ca151c2a180991a9e1d841758a3b01da00345d282fd104618020e3c3db07da2a645e440ed978a0d042378bcb142a10c42448a98814728ec17383771762070c4a289bf1286247430c81e3014635d47c98df101930f6c6968bc881471ecc2a381e30d5214941828377064e0b9c11c846f1476268447f891d125222cc46486b11d6609442079167065a313c0ab868d08ea13ec06480a305360fdc07682a483871a1423d8157091d06f61bb81e3042e10b46498ca51ad506ee43c82f0834b104c2da85b70a72192c0af8be080173d7c410882d064e009c1d9805d00160d0c4fa8dea80d30c6c00a8593004e178415e85db1d2e0ffc034902c833b09fc7088e63039505ee5f780c082db46d4302409d813a0d1a0b1cf811cc1056e5888b9515ea1ddc5ac4159804e0e4c22281bd06b20d5c1fe818b1b32050c119415189fe38b20a3ce1104fe19341eb41278332045207dccef0f2a21fc013830101f61e7a08bc36515dd03668b58b948197208c70e88371a3a125c85d40a598ca252442b885314ae17e42fe817b0a9610fa04cc09f0292049204ac12711c207fa044c3fb1102009c1c9866d048a32642b28fca81031a2c63e4077804e33d2034ccc904ee04ec3a481430a2a031a02bc3790d65015638f8d30806f31546518d3e806b11646df4009803a009c32780451db63d7c61485930012004c2a48699014a05d428287fd1cc2143c24883ad00b900267db80351cc2213c76d801d004e20b4327859300121a7c3fe803700d21d4402a84910626145c74f829f0c3218ec21a8117150901567db801d109e3b6c01a8593001200dc03487511cc2009c416822300a20f9479989f513c624c402788050e4e00ec14f8435180e058c3c0863b0129013e7d58e60806f1a7c013803f1c161c8c17491cf056a09b427540099cc2213c76d801d004e193c84b8009051e42544ac86ea806b213c76d801d004e193c6148c8b0b2609dc01a9097051e425444583f4806b1a7c3348517010e474c065401d804e20b43278037006a013c76d80e910fe)) (q (ReplayFast.packedGroup 6 0x4054074842318d6034c035867100723fac24185e3112100e62bb80388053009c18a8e9700520fe43678c4b01620e92014c01d01d201f47b38823004e108c00180290fee15f4095833918960f6c20182850f02018c22e8f5f10aa27dc4fa8d5b1902259c03483671c5a042c27f80090bf2187c7458e250ea22ecc01f807080d327147b34029804e0c5474b80030bc23be46d383a5017a0644014806300d209dc1df820280d304443a490291bf5018e1268cb480531d0c0888dfb0a6214bc2dc401d804e164c2f0801d0b26031483085150c7640b430b903f04ee03241eb87f90ccd007600a800d0846000c072846b196a007468c80150b0100760068f5f004e164c2f080291ece208430c902d1c720dbc1ed883713c6319400488568007009c18d8c29000600342c98f5f1d2e176c0d58aaf19ba18f431d902d00d204ec7b38bff04ee223c77a86af122620841eb8f2308460f6c6fd84831fd63d8c448400380c6000c0138459063600741ca8359185237940958e97016644f465f8a810b69018e0018035185100760018c29003a00d643c8414803b30a401a812b003a000c22c80890636009c020808f02d6018424c8c910316018c1ec408f88b20c6c3ae8cbf02be062c1af8063859630b41194035803a000c22c8c290636050401a406182d6108201ace110d4e09fc61f401d80061164044831b02a6007401a8e111b3209fc126815d210a324400fd0c3033900766148003004e0c6c74b815308b2022409580531862337489881a4800730a400e8f67003e055c00140538256199201dc8050075000e614802700a60e5440d801d1ece000c00f831b05b604ac0748f5f104e3a5c03185b501a60182031c645107e399c05d40619852009c18d8e97072a207437c8fcf05b61a2409582ef00fa00b42da85b318d644f4818817d105e0f6c21183bf041638ec01889f70f02356c03886e1058e2d845cb8f6315bd014e00e8f670006007c614812b05de01f401680e91ebe209c18d8027040a1cc477380e31d2e014c67c85b50b6602fc6f18c6b227a050c818817d07b6108c1df8e3b006227dc4fe8781123a356c4558071058e118c6aa8aef15ea3d8c5644053880e1dcc13b82ab047a06c200fc027063630a407b8003803a3d9c0168c290636009c00d80030d3a25cc00f827f01ea01846fc401f8e3e095a001c01f18520c6c00e8f6701d23d7c413802700c60e5476d835701fa42f43eb8ee713ea1be44b38aaf04fe000c2be8d7300a5018e00f8c29063600747b3814100fa00f601e91732372082201ec6a70135007e00e8f6705de01f401680e91ebe209c614831b004e08bc0e981cf04421ff42be895d007a01fc85e806313ee27d44fc874f183e24744b389bf1c22312c1a98351023a17f430084ff0e9a1e0400f808f227e130a00fcb611632007c57e407f9ece00b40da84c317761c1c57d403d803a3d9c117802d00fd007601380a3003a0e4c122803d210e01fa052c185035901fe614831b004e01fc34c82db04fe018a01ec01d01460c6c013803d1c16222c0ac403d803a028c41680e91ebe19f4357861f004e0e4c64c844508de20b47af882718520c6c1a083b31f8a161c74b80a513c620dc1ed8e11016626b200ec0a3105a3d7c09c801d0d5e223c79191910baa3f1200ec139014620b4614831b004e3a5c01e801d0c5a1a9c0768e6302aa090c29a867109de051c1e883d304fa02cc0bec0272195051e22b8455028d05560768c29007a20b400e862d0d4e1fdc013831b1d2e028c12985b3034a14dc298845708aa19c42778147857a159c06340ed985200f4416801d0c5a1fdc7408c29004e0c6c74b81390999007601e8f5f01d2209c3a78cc9019e278c6328c29004e0c6c74b8f5f003a42f442b82db025e108c39c83d8807b04e4614838f007a03b43b38dfb0f5500f6614802706363a5c05187f70d4e0e9489885590ce213bc6fd8147007a465415e850b0aee159a0a3c31b19220f0405e40ed98520c6c01382db0ffa0ce465387d701da324209cc0a3105a30a418d802700fe1a6431682db0272051a051cc290636009c051871f03523372051cc29004e028c1c98245045e04ac12f40a398520c6c01380a30e462e3434f82dc819f387441a8b1507da2d72051c0cf105a30a40138eff0146223c79186370399051e614831b004e01fc19c82db00c60602030c0610f5d033e4168c290636138c616877f0256430c0a3409f8ce2159a030c455013d014e6538c1f07ad009651b86fb18b9008e01180250661000e30c81950e9e21341ed81551ebe00b47cf85f100fa055c76d817d00061e0c0df8f90800714a4413885313ee356c038862100062dcc5118b0d16da2dd426c868b0b0e138448784f306160802001c82710a627dc6ad80710682167c030885313f226fc2b887bf051a27f445589f71ab624742e88b59162228ac5ca804d089a0b7c02981d703920f8c47a81f511aa086421980030612077473280cf065d06560aa8f5f104e00b42f8815702fa3b6c0ca8b9316da36145cb4195904e065442989f713f2356c4df87b90d0601c20cac78305c23e420bec02d22dd055e148839882ab18640a9c87908cd02863538cda813b028404e414f882a20fc2528cd4829b14c43a241418c8e05020a4ce111b32063c0ae801682631e843538c311c1e07542ad873c821b) (q (ReplayFast.packedGroup 6 0x14c00e84ef025616d489e8c6b19ba16cc733853500c21d0c014827d05fe411c33881b300e7159c0cb80c68073006c03083d31b7e04ac00e827702d601ac29c85b7003a09f401c80c7004e006c6df802904ee33e403083d302563a5c1d2913d136a0fec03180678ce2065a031c0270902121440d4039804e006c6df801d005203a413b8cf91ece208c03083d302d601ac30c83db05b61d0c34f812b19ba3a5c0018387010a018c05f83a501a626d41fd867100723fac24183050bcd018e095807d0179018600e8027003636fc0958e9704ee04bc056806b1942009c00d8dbf05b63a5c01ec0ad07e500a613e8277002a322c81680c70aba258403983cf1d8d007600d8dbf004e007401487f90dbe1f32014ce9702760f6200ec01b1b7e009c00e80291d2e02b41ec40298052006c6df812b0ff21f343a68031894616ca014c01d0036330c01880291816192a014cdbf19aa1d1c6fd903d207e1fe435280ad13690076014801d006314f42988748803b006c0148cc3003900a600d8dbf07d5007600d8dbf0256009c035801d0cd240748e18e6b0b6d007600d806b0ff20dd432583f28037000c013801b07960f340c68e97003a04ec05682db025e00a403183f3006200d4605864501ca2832018c01b079a007401383cb1d2e02b416d8003031a00a403183f3025e04ec018864b0a1640a43a440318052000c00d83cd004e0f2c74b801d025604ec056812f031a018c0188f6705b61a7c66e83c1070e31bc7af803d0e921d3c814806b054e0cf401fcfeb0cfa2062018ccc90e9200c401ec51916ca14c42dc403181ca157460b4029804e006c1e5801d05b61a7c3448e97027603a40958cdd025e02b41e683c10846000c1c39047018a112c3678029007a382c664803105ee1d2433785b8807b3d7c7f58891060a02da014d047202a3d7c07484230f021e5c33e88911fd621742c38ef2803b009c00d83cb1d2e0f342f086a70b261934033863f003a411c062802901d61e8c06b877e8053009c2f0801d0896164c82390151ebe006c074857d023a30e427f8edb0c02259c4fa90bc803b006c1e680270bc2164c1e58e970d4e1934033863f031a000c0318533061e03946778035010d006e2118003070e009c00e80e9005200fc2f086a704fe312c0208061039638b40508ffd194e14bc3c080c5216a398c7af802d104e3b6c8b787af10ba173c4fb89f9125226fc044801b007a082c04783051ed2045c1a2408f96162c342268ae88037006c275897c8113000c07791c1100a082c01e4061803a00fc625827f0d4e009c2f080e90e9e307c7b38061018a112c1fe81091ebe17ec66487810f460222030c03f1896307c3a783db04fe1a9c00d8029003a108c8618061216a1e9c1878cef010f1dfc06b81f1027901867b38009234a3d7a020c27f1b2e0d9a01fc02700823a5c1e483bd06061a9401f812b00520074074842300060e1c1d98061005a105401a8edb22de3d7c072882710ae27d44fc89fd12ce26fc4558087011e186441f8cf91ffa1d1c3a58733018e1e043d784ff095205bc2e785f90bfe161c2c784fd172628ac5ca8b5906c604b40d0820b024a1bd446f86f90e4e1364099408f804e00d47af8003104e215c4fc89bf13ee24a474b86a52062213454c874f019a03bc8e4808f0e9a1e0409b81c0811f128c5da4087830e05c2030c02700823a5c1e486a5007e00a400e80e900063d9c41180610e9a1d2c3c080630e9e11747af81df13ea32040674061808204ac00e850d09463a02020c03f025600a400e80e90846000c01387cd018219a4344869f00c21d0c1eb80871ece0104731882308ba14642ae8cef011d021e1ed8027025619a434f868901d2000c1c3802d082a00d481e88431ebe14bc02988271c7616e4054860913ee02fc138891d1ded0186013812b0cd21a7c34480c10f9a00fc014801d01d2108c001806108ba00d47b38823010e21fc047c08f0c32187c0298608811f03a47b388230d120e1c05880e91ece208c344812b070e02f4073916f0202094c258808f16320ac458b408f9b660b5a043c01d00c200d422e845b018e021c013812b0cd21a2406087cd007e00a4211800310de155c04783d704ee1ce404c80b3017a01f40808e6704a502ce30c8f6701d2208c1c380b1817e034c3048f530147043c16b409981d23d9c411812b004e014c05481010c1202f430f80bf18d601ac29f84b10542205c8b786f91cda46ec85d8059162d023e030803508ba021c3e6803f025600a400183bf0e92430c6cb8c6b00a6040405e4061810e009c09586690f9a00fc00180e5008227fc67c8061018e064463d8c6b181640c41df874880c30b344ed8c1f0e91010601f8003004e04ac3348689005200742118f67008203a47af88270012182404c861f04e2347416b40418f9a04ac00180d300a602f4020819100c2266a043c027025619a434f86890f9a00fc014801d0846000c3c0873f00c60f5c22e819118f609041ed8f5f01a600b47b380e9104e182430f8f2c807f009c043803f08fe11f440d408788963d7c8238f67018a007407480271d2e1a9428983c90e9a1d2c04387810f2e1d3c06b80898af61aba01fc003070e112c00e9047089203140958029004e1f34060866907ae1a2434f82770e861cfc01f80bd00fa1334740407d825604046508052807f) (ReplayFast.packedGroup 6 0x42f200ccf5f0012208c3c084ff0032180200bcf67001200542c980e91046006c0958d991c2204741ed814904fe15f400e87810006009c1b4801710e63d7c13d89f51902259c03481510c01005e00d80150256384413f83691ece00242c980e91046366408e815d07b616542be801d0f02005c3a78cc90fca223c3d0883513d2278c6ad894900e2011c2fe40179ece006c00a812b1b3204742c980e9104615f40048e2d09fe18044b289ed1302356c708815d002e02145b287f70082042c00e8781004e16ec19980df066a207404d87c90dde01c457187b701b1007e6cc8e1102ba007a00ac01d0f02006c01385e1006200543e68669025e04ec09a873f049a0f44014861907b63d7c76d80390c8a35e47b34039a07a192a014c0270bc200c400a803d0cd10056018801b004e3a5c35283cf002a1d2c251802919863362014c031004e3a5c1e786a5002a1d2c251850d09fe1784014811d0b6603a400e87810c32192c01a8f5f1db6209c2ff80199ba2214a00ac01b0062009c74b83cf002a330c605853d0e9e00743c08f670c3200243258d770d4500562d9874f0062009c74b83c5062a178400e801b098a131c01c8c0b199201ac15185b5017e3cc400a803f0bde12340c18053003100fe18a8031023a007400183871ece1e04004888f001a03a43d08823019e27a44f18d5b129201c430f85fd014613f200ac0271d2e0c547988f67003a1e0400d8003102e3c3c52187310f461e940638015001200fa029c40d116900fe7b3802701d20064411818f019e21cc4f18f5f18ca09ea01cc031079e006c01c4031804e007400d805300621cd41ea82a91b2e16cc2628f1e8063009c00d801d00a63a5c02b80310b6e131401f806a8063009c2f0801b003a014c01480e900ae3a5c18a83030d4a124c3c08003070e02fc79880631ece00240308823006209dc13e874100d6146c262836d0b66304c26a861900e61e543d08f5722de028c58b8b190df60e32039c56309aa1e0401380730bde3c3c3e486ed0f5d01ce7af83870b0e3d9c411827b13ee27d46bb8d7912ee243c4b382932176171c2fe868f19ce03c40a584f480631a941ea874b187e00c2014c029183101860138e97062a2c4400d80631ece000c1c380e90ba601844118f570145018e20a8409108633e413b83d480c303a47af88271db6000c5c980271d2e0c54352801d0f02006c1c38f670ba60dc46bc8b5910a60f6c2f78f0f13ea0f543e48c8104ee45bc3db806b172a13146094057804e006c00e80531d2e0c5435285e1000601840b3816901ba05841ea8057109a02d413e87411cfa12c42638f6701d21e04039813f0f2a018c30f8e8b0ba62dc45d88bb30ea23392039cf67001203a441187811ebe19c40cb82bd018e1e8c429855111220d3c5bb4061804e006c00e805300c2128c3a08cc30b71018601385e10036007402986a50e9600a489c80651d2e0c5473e85b502f612c430c8cf902ca01840318f5f0ce2065c15e80c70f46224412386ae80c73d9c0748781004e04fc12687950d7a241440b86f90e620e9c8b7807300c627a2030c0271d2e0c547b380e90d4a00743c0800301ce220c07f808503260184022813f0f2a45bc03989e900c61be41c4871480e7208c16480ce80c726846ad807100c627ac4df80670c6a1d446e1827280cf2f7c5ca40638f6e032c5af40619ece00243c0802700c2206c40e811b0f92012c3938f8880c33d7c1d483ab04f60dcc11d89f7125217444cc40538f9a35b4334403f8ff21f34251910880730194661853a803b007401c87cd0ff2006c6df8277025600fc3a28bf70a1a39f4035403f803a00e41e783c30f9a1fe4013801b1b7e00a413e812b000600fc06380530942018417f814f181619c42dc840902c202d40cb406180721f3402984a1003a1fe4013801b1b7e00a4095805a80a7007413e803f018e1cec3a7805300720f3c1e187cd062a1fe4013801b1b7e00a413b812b0006397433984c500d601847b3891500ce18640b2800900c602d4150819710fe19c2031c387004e00840258113032621dc0318f5e80cf019c0d380cc80cf009c05a82a10b6a21fc0b0806680c300e43e6801d0e7609dc33984c500d609f401f80c7079e0f0c3fc8027003636fc014812b00060bfc0a78671081202d40cb81610b6900fe01f874f00a600e43e6801d04ee006c6df812b00060e1c0138061094215842dc88770c3233e47af8f670012018e7f682d680c3007439d8039079e0f0c3e687f9004e006c6df80291cba19cc2628061105a2454031887f1295018e01386710ace1f4c3e7881680c33d9c01682ff0ce23eba01fc01d0e7600e41e187cd004e006c6df8029025600fc01682ff029e1dc43388cfd1f5d00fe00e873b0e9e014c01c87cd062a1fe4013801b1b7e00a40958003070e3d9c0308e6b1d720db443b84e91ebe035c01f40618ff234040b480dd19fa009c150887f0fa6027a029c01d00720f0c3e687f9004e006c6df802904ee04ac823802700b613147358bf700a601ac44585b502ca205c3e8848c80b716cc740853d0299014e8238027098a39ac5fb806b111628d43e888168073009c00d8dbf003a00a413e812b1d2e0b6c66e869f0e8601841e9803900b616cc2da8e670a6a44f427780531cc60fec031867100e5014e013801b1b7e0b6c34f80391d2e)))) (q (q (ReplayFast.packedGroup 6 0x379c83a82370d1e08fa022c00f04f200f2020c03d00063984007894100a200fe13c8f66807b09a4016c0170052000c730800f22de002c368802d1ece3f8406a914900a217444a08118805b003c1c386d10006398400680e91056005c014916f004a167c6e9800b004e20b443c81bb0602262c03f81d107b605bc3e38d250f0200f48be8f1515ea2bec50785870baa1a2c016896f0cf203c44d48215042e09ac7e8403d96b22bbc5af858701010096012803d09a10096012803f1ecd009601a800d004a03a201fc035001e09e201ec0031cc200d400680e91056213c4e6802900161b4401e81bb11ee1724424403d806a00340748f67004b3c4c0128b5680730254531403780063984415800f070e0d8c1ee84250052374c00b800b00a2187c14084d7124e25040878885062e45bc0cd8a271fe606e40db81e9034623b446b80048063003c1c380031cc21094014882522920e72016c68b07ba10944158d29006e249c0cf891b12de30cc2c78440804b003c1c380031cc2109441580170052002c789861f17122c3c1158af2801f30a4014800b1ea6005c007916e803b20a42158f62801f000c7308307005a007400780170016009c0558a430712462c37c80311ebe223c19280e91dba455c4fb89f91342356c4df8025007217448aa832316e500e63c18b5916da01345ca8dc1094e3c14090811f073500c600e80ab07121be4013918b148600b41a080290016000c730800d01d221e44158f670012187c16b80511b2226444dd89e900ce2684345842918ba1d447368b6d1a72043425c857100621a1a007c8050092003a016c01d0016008404b400f872a005c01480270e4e003c01d4021801620140df401d804e00740558ee71e460b5c01a800d01d221e4134800b1ece187c004802900064524730882b002e45bc1cb8027120227bc45580211dd22c4457a815b05ce0ddc23d8059033202fc83f40218016187c0018e611202278c4a489eb137e27a441586f90b0e174428f85fd144604840918021060e243c3488693044e08d4276862f1dc20382010c0291619007601a80031cc20034074882b002e00a4005801d0e3e0084791916f10f23d9c0ad85d100ce2d54586877715e1008600e8003004e00843fd812b05c603f440a808a8043007438f800d0006009c34f81030f4230c40988451056621e4121805a803b06a40068003004e1a7c08187a1186204c4378816d0565005e0168f67003a3d7c01c802100da00a400580031cc2002413880171dbd00e600e80358052006200ec87f003a002c79180968053002c04b8003004e0e8c0148c29095e207406f8275103621e4025825902fe0cfc09590bf099d00c60cf80c28053051401480311852009c06f8a4302fe0a5c0958e4e8063009c1d18a1e80533d7c1d180290006009c01a80791db600e40e2803122620d6c60587f71432284469584988073000c7308f670762186c7898fe916ad00d62a78c288063019406d8092805300a40058f1316da2dfc00f9180805330a400f80910015007e07c81ae802f01444fa400b9726087c56d8017100a002c0138adb002e00b45ae80031cc22ec40188f5f105210ac7c88e3b13ee356c8c580708033000c88640179852002c56d81c515f2002c016916f16ba000c7308b15002e2ec400c80311ebd006600f8ac2802f000c56d800b002e12f457c800b005a45bc0018e61004e00645d7871f1e7a017200ccb5d162a0ddc0018e6107ba3afc1738384802f000c7308f2310f20172005cadb16ba000c7308f671e262e0c00b8af9006a002c4a08bb107622c541bb8019070e0e5c2848e1922de31a45d7401995f2000c7308f7717661c8c63f805c802f2b6c7b38f1317062d740018e61004e0eac8c58021100a287c5d7916f176215ac3a889e91342370c258801901be02e400b4019804e2dc48c58baf0ea220145d880031cc22d742b589e91342370c25983890df21a2c3ad8c9f001a03a45198b15031207741f3907508522e4a005cadb1ece3c4c5c186d10006398400c83b1162a2dc4004800b10fe00a48b7403595b63c4c5c180031cc201441d88b148033000c73080271e4633dc00c403195b61b4400188790062249c01a90490a2100d60138a42806321e4013891b148621e45ae80031cc2009c57c82f119ee2ebc52e8b1480532e4c26f86d1001a03a42c38b1500063afc5ae8e611056009c7b38051124e25044ba85c701ce00a48c58baf0d1625b42b5402996ba000c730802715f2144455983970206108c769401f8f06456a00dc34100362bd400f8e5f0039007e5c98b6d003e3d5c8c0401f80360d0457a800d0006009c00f869901ae1cb403a86c70a0a2d942ae82ae803f2e645c98b5916da1c1400d8af51456000c730800d01d220ac013804d172a1d9452188791ece174c1e387511cda27ac83a801f097226fc090811f0f0a034469c401f84b63d9a00dc2390682000c730801b003a2d645cc8f1501aa0f6c43c898a803b000c07d401b9eae1d9200cc511162a0144493401783de029a00ac697063e0d740418230800730a4001801b003a1e0400a857d0b2603a40958e111b32057408e8017208e00d46058f5f12ba38b441381df09fe314c4fa4017803600540958d990b26384408e83db029203a42be801d1ece208c0048017003e01147af8029003238b2014c74f2346) (q (ReplayFast.packedGroup 5 0x462c01940078252001401880031cc2009c1c380911eae31b47878f5f1ece222c21a885713ea0144586801f0a9e05dc5bb400585ae00540078387000a3d7c00380ab1e262dfc402801b172d001e00580910022000c730800f070e10940168363000e24a476c80051ebe00340748587005200546e98031002e243c36d8020802f003c0058d5b002a00a40018dd30062009c2e8918b121e0e2437c8b7516e61b646624011800a3d7c0088014800f00147af8015002200147af8003001600b473083dd001a03a400b8029001e45bc4f48c611ece21e4013830103a21f1c3c08387084a250c5ee801d0b0e0d8c23982df006224d486c81230a56374c0dd800715ba282c143868b0df625bc4d4802e800f00147af8003001600b473083dd001a03a44f48c61000e3d9a00ecad7000f0a2400a4005801e0e1c01680031cc20f7421280291ba6005c0188027000a24d44fb83b51c76298c1338a530f0201dc34f816d0e990016016800f070e002c1b180031cc20f742128031003a008c32a865b000a2b5c73281070071001600a8023000e3d9c4278edb0016197432d8655003a003c1c380031cc21094494802d06c600a46e983dd123a0cac04e8923020a0c9414c800516fe370446c8c5b17b5008e00e800f070e00b41b180290006374c4948e611246039c1ee891d065602fc00a80311d560ab44fe83ab1156049c62a401d805a0094007838706c6000c73083dd123a109449480291ba60cac04e80230016007467d89f513fa22ac0d0802b1c0a167c22085890d1a3c42015c00f070e00b41b180031cc2002c1ee8cfb13fa22ac62a8199123a24a40148dd31246039c19580bf002a0eac08a4025804a019c0054025801e0e1c0018e61004a3aac01589f6804b213c76d8025185100ae0078387005a0d8c01480031ba624a4535820b123a00dc73083dd084a00540188eab055a27f401a88ab005500de0078387001600b41b180031cc20f7421280150052374c018812919f627dc4fe8d63123a22ac105847305b2024401ac72d000639841d5825d03b2373a018c0031cc220ac41480f2805b00a45888f1b0015005600a8034804b005c00180ae802b009400780170052002c0018027001a03a48b7802d007a00c4354871f0d2e177c1ae88791ee63d9c2639149002a1d3c82b8941075e1744588803716b100c601e80031cc2005c014800f22de0e1c0188b0b15de2d7c1b28c69007d00c601e80170052003c8b7838722fa010458b8ae9006200fa020c0170052000c730800f001a45bc005838722fa1094074882b1ba60f74020852b144e11cc57a829d15f6283c17282df0b0e01147b3846d0c3e) (ReplayFast.packedGroup 4 0x5ca006c5d90001002600280271b6e000a003c34b0009000e614800d000e00140018a9d007632247af838700123d9a001c007000636ec0024003a2de003c0028003162a2be41be80191eae2b6a001c0050006013c008400f801e2bd457c85d10001003e0029047002600040018e611ece31a40074013801a00140018b1702c63d5c516400d800e001400688871ece22047af800900aa0e1a004c0090002000c7308eab13ea0144007d005162100362ef8007800a001c006800f004e382c00c400f800e001403d8f67000200240078437001a001403d8f671ebe30a400080310006398402189f521e601bc2c980030a92004c0ba808c801f001c006800500f63d9c7af8031000639847c88b1510a6010c4fa40079852003c002800700233d7c7ab8096800f003c0748001000639840088387000e3d9c35d84368023003c00080050c1643342e8884f000a000c0138891108a436a007c0e9001e00140018e61110e222c4408f67162a2ec45c98bb31ebe01444fa8c70801f0004002802717263c3c2294001800230a2005c0050726009c1ac80a51b25001e823800480032db45b88005208e001c00087e90002024400280031cc23d5c00f805c800300140018e61004e002c0488f571e1e3d7c445800116ee09d4586400b812200140138e0b1eae))) (q (ReplayFast.packedGroup 2 0x1cc2003c6d1004e0014001800b000e05e400740078da2001c0058009000a000c6148001001a221c2e88adb04ea1aba006c027000a32a4001400b800a3d1c0014007820a1b4400280031852003400388810bda006c1c38af503da0c4c227825510ea002a003c6d1001a001c007c0090006001457a88910e5a) (q (ReplayFast.packedGroup 1 0x17c0004005800a00045cb85d11761001600080070b860012003c0010bb20016000800505da2b6a002c00704721b440048c290006001401385ef04ea) (ReplayFast.packedGroup 0 0x5f58391000630a4002801f012e30a40018005003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1852785 : (runProg 6 (evenMask 217) (s1852785,get4 s1852785 0) p1852785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h64 h100 h107 h112 h117 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1852785 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3027 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,Z3896,Z892,Z892⟩,Z1512,Z2302⟩,⟨⟨(R u71 Z310 71),Z3297,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3968,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,Z2444⟩,⟨⟨(R Z525 u107 107),Z3512,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1214,Z4045,Z1214,Z1214⟩,Z1853,Z2651⟩,⟨⟨(R u7 Z706 7),Z3737,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,Z4114,Z1392,Z1392⟩,(R u57 Z2070 57),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z3914,Z926,Z926⟩,Z1533,Z2333⟩,⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z3989,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),(R u121 Z2528 121)⟩,⟨⟨Z596,Z3569,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4062,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨Z758,Z3778,Z758,Z758⟩,⟨Z1416,(R Z4132 u112 112),Z1416,Z1416⟩,(R u44 Z2121 44),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3199,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,Z3932,Z956,Z956⟩,Z1558,Z2363⟩,⟨⟨Z424,Z3384,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4009,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,Z2580⟩,⟨⟨(R Z631 u69 69),Z3615,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1322,Z4079,Z1322,Z1322⟩,Z1958,(R u117 Z2742 117)⟩,⟨⟨(R u1 Z808 1),Z3830,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1457,Z4151,Z1457,Z1457⟩,(R u44 Z2179 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3244,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3952,Z1001,Z1001⟩,Z1579,Z2394⟩,⟨⟨Z466,Z3443,Z466,Z466⟩,⟨Z1174,Z4028,Z1174,Z1174⟩,Z1760,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4096,Z1375,Z1375⟩,(R u71 Z2002 71),(R Z2778 u53 53)⟩,⟨⟨Z858,Z3868,Z858,Z858⟩,Z1486,(R u44 Z2236 44),Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3040 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z3902,Z897,Z897⟩,Z1517,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3305,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z3974,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,Z2488⟩,⟨⟨Z529,Z3521,Z529,Z529⟩,⟨(R u57 Z1225 57),Z4049,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1875 u5 5) u53 53),Z2656⟩,⟨⟨(R u71 Z721 71),Z3749,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1402,Z4119,Z1402,Z1402⟩,(R u57 Z2078 57),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z3918,Z933,Z933⟩,Z1537,Z2340⟩,⟨⟨Z391,Z3335,Z391,Z391⟩,⟨(R u70 Z1103 70),Z3993,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨Z607,Z3575,Z607,Z607⟩,⟨(R Z1291 u58 58),Z4066,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2684⟩,⟨⟨Z771,Z3786,Z771,Z771⟩,⟨Z1420,Z4137,Z1420,Z1420⟩,Z2135,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3206 u122 122) u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z973,Z3937,Z973,Z973⟩,Z1563,(R Z2377 u112 112)⟩,⟨⟨Z437,Z3390,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4015,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1736,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4083,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3839,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1465,Z4156,Z1465,Z1465⟩,(R u44 Z2224 44),Z2890⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3255,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1006,(R Z3956 u100 100),Z1006,Z1006⟩,Z1584,Z2401⟩,⟨⟨Z477,Z3470,Z477,Z477⟩,⟨Z1184,Z4032,Z1184,Z1184⟩,Z1784,Z2624⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,Z4101,Z1379,Z1379⟩,Z2017,(R u117 Z2783 117)⟩,⟨⟨Z868,Z3876,Z868,Z868⟩,Z1492,(R u44 Z2240 44),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3085,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3906,Z905,Z905⟩,Z1523,(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3315 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z3979,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,(R u57 Z2502 57)⟩,⟨⟨Z567,Z3545,Z567,Z567⟩,⟨(R u57 Z1232 57),(R Z4053 u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1889,Z2660⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,(R Z4123 u107 107),Z1407,Z1407⟩,Z2086,(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z88,Z3178,Z88,Z88⟩,⟨Z945,Z3922,Z945,Z945⟩,Z1541,Z2345⟩,⟨⟨(R u65 Z403 65),Z3353,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1693,(R Z2563 u58 58)⟩,⟨⟨Z613,Z3589,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4070,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),(R Z2696 u100 100)⟩,⟨⟨(R Z790 u112 112),Z3816,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1424,(R Z4141 u112 112),Z1424,Z1424⟩,Z2161,Z2859⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z3943,Z977,Z977⟩,Z1569,Z2383⟩,⟨⟨Z448,Z3413,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4019,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,Z2594⟩,⟨⟨(R u6 Z647 6),Z3633,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1353,Z4088,Z1353,Z1353⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨(R u65 Z832 65),Z3858,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1476 u125 125),Z4164,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 Z2228 44),Z2898⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3259 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1034 117),(R Z3960 u107 107),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1588,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨Z1198,(R Z4036 u100 100),Z1198,Z1198⟩,(R (R Z1797 u100 100) u107 107),Z2641⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,(R (R Z4105 u100 100) u112 112),Z1383,Z1383⟩,Z2028,(R u117 Z2787 117)⟩,⟨⟨Z875,Z3880,Z875,Z875⟩,Z1497,Z2276,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3100 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z3910,Z919,Z919⟩,Z1529,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R Z578 u108 108),Z3563,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1252 121),Z4057,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨Z739,Z3769,Z739,Z739⟩,⟨Z1412,(R Z4128 u107 107),Z1412,Z1412⟩,(R u121 Z2107 121),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3182 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3926,Z951,Z951⟩,Z1550,Z2355⟩,⟨⟨(R u65 Z411 65),Z3376,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4001,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,Z2570⟩,⟨⟨Z622,Z3603,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4075,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),(R u117 Z2733 117)⟩,⟨⟨(R u1 Z798 1),Z3826,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1452,(R Z4146 u112 112),Z1452,Z1452⟩,(R Z2168 u122 122),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3235 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,Z3948,Z993,Z993⟩,Z1573,Z2388⟩,⟨⟨Z457,Z3424,Z457,Z457⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,Z1749,Z2607⟩,⟨⟨(R u70 Z661 70),Z3645,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1371,(R Z4092 u107 107),Z1371,Z1371⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨Z845,Z3862,Z845,Z845⟩,(R Z1480 u125 125),(R u44 Z2232 44),Z2907⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3291,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,(R Z3964 u112 112),Z1041,Z1041⟩,(R Z1612 u64 64),(R u44 Z2436 44)⟩,⟨⟨Z506,Z3501,Z506,Z506⟩,⟨Z1207,(R Z4040 u112 112),Z1207,Z1207⟩,(R u44 Z1810 44),Z2647⟩,⟨⟨(R u7 Z697 7),Z3725,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1387,(R Z4110 u100 100),Z1387,Z1387⟩,(R (R Z2059 u100 100) u112 112),Z2794⟩,⟨⟨Z882,Z3884,Z882,Z882⟩,Z1508,Z2297,(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3029 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z3897,Z894,Z894⟩,Z1513,Z2303⟩,⟨⟨(R u71 Z311 71),Z3299,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z3971,Z1057,Z1057⟩,Z1628,(R u44 Z2446 44)⟩,⟨⟨(R Z526 u107 107),Z3515,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1216,Z4046,Z1216,Z1216⟩,Z1854,Z2652⟩,⟨⟨(R u71 Z714 71),Z3739,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1393,(R Z4115 u112 112),Z1393,Z1393⟩,(R u57 Z2072 57),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,(R Z3915 u100 100),Z928,Z928⟩,Z1534,Z2335⟩,⟨⟨(R u1 Z377 1),Z3328,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z3990,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),(R u121 Z2529 121)⟩,⟨⟨Z599,Z3570,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4063,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨Z760,Z3780,Z760,Z760⟩,⟨Z1417,Z4133,Z1417,Z1417⟩,Z2124,(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z141,Z3200,Z141,Z141⟩,⟨Z962,Z3933,Z962,Z962⟩,Z1560,Z2365⟩,⟨⟨Z427,Z3385,Z427,Z427⟩,⟨(R u71 Z1139 71),Z4010,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1718,Z2583⟩,⟨⟨(R Z632 u69 69),Z3616,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1343,(R Z4080 u107 107),Z1343,Z1343⟩,(R u7 Z1962 7),(R u117 Z2745 117)⟩,⟨⟨(R u1 Z809 1),Z3833,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1459,Z4152,Z1459,Z1459⟩,Z2181,Z2886⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3245,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3953,Z1002,Z1002⟩,Z1581,Z2395⟩,⟨⟨Z468,Z3445,Z468,Z468⟩,⟨Z1176,Z4029,Z1176,Z1176⟩,Z1763,Z2617⟩,⟨⟨(R u70 Z673 70),Z3670,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1376,Z4098,Z1376,Z1376⟩,(R u71 Z2003 71),(R u117 Z2780 117)⟩,⟨⟨Z860,Z3873,Z860,Z860⟩,Z1487,(R u44 Z2237 44),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3903,Z898,Z898⟩,Z1518,Z2313⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3308,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,(R u57 Z2490 57)⟩,⟨⟨(R u44 Z531 44),Z3522,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1226 57),Z4050,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1881 117),Z2657⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,Z4120,Z1403,Z1403⟩,(R u57 Z2080 57),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,(R Z3919 u107 107),Z935,Z935⟩,Z1538,Z2341⟩,⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3994,Z1105,Z1105⟩,(R u65 Z1681 65),Z2548⟩,⟨⟨Z609,Z3577,Z609,Z609⟩,⟨(R Z1292 u58 58),(R Z4067 u107 107),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,Z2686⟩,⟨⟨Z777,Z3787,Z777,Z777⟩,⟨Z1421,Z4138,Z1421,Z1421⟩,(R Z2142 u58 58),Z2849⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3207 u122 122) u125 125),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z974,Z3938,Z974,Z974⟩,Z1564,(R Z2379 u112 112)⟩,⟨⟨Z440,Z3401,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4016,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1741 u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3621,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),Z4084,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1974 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u65 Z826 65),Z3840,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1466,Z4157,Z1466,Z1466⟩,(R u44 Z2225 44),Z2892⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3256,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z3957,Z1009,Z1009⟩,Z1585,Z2404⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨Z1186,Z4033,Z1186,Z1186⟩,(R (R Z1794 u100 100) u107 107),Z2625⟩,⟨⟨(R u70 Z679 70),Z3690,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,(R Z4102 u100 100),Z1380,Z1380⟩,Z2019,(R u117 Z2784 117)⟩,⟨⟨Z870,Z3877,Z870,Z870⟩,Z1493,(R u44 Z2241 44),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3907,Z907,Z907⟩,Z1525,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z3980,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨(R Z575 u108 108),Z3546,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1246 121),Z4054,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u117 Z1890 117),Z2662⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,(R (R Z4124 u107 107) u112 112),Z1408,Z1408⟩,(R u121 Z2096 121),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,(R Z3923 u112 112),Z947,Z947⟩,Z1544,Z2346⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1696,(R Z2565 u58 58)⟩,⟨⟨Z616,Z3591,Z616,Z616⟩,⟨Z1307,Z4071,Z1307,Z1307⟩,(R u70 Z1941 70),(R u117 Z2729 117)⟩,⟨⟨(R Z791 u112 112),Z3817,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1428,(R Z4143 u112 112),Z1428,Z1428⟩,(R (R Z2164 u108 108) u122 122),Z2862⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3232 u59 59) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z3944,Z979,Z979⟩,Z1570,Z2384⟩,⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u71 Z1155 71),(R Z4020 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1745 u100 100),Z2595⟩,⟨⟨(R u6 Z648 6),Z3635,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,Z4089,Z1365,Z1365⟩,Z1979,Z2765⟩,⟨⟨(R u65 Z834 65),Z3859,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1477 u125 125),Z4165,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u44 Z2229 44),Z2899⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3260 u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3961,Z1035,Z1035⟩,(R Z1609 u64 64),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨Z1200,Z4037,Z1200,Z1200⟩,Z1800,Z2642⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,(R Z4106 u100 100),Z1384,Z1384⟩,Z2033,(R u117 Z2788 117)⟩,⟨⟨Z876,Z3881,Z876,Z876⟩,Z1499,Z2280,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3101 u108 108) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3911,Z921,Z921⟩,Z1530,Z2330⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨(R u70 Z1091 70),Z3985,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),(R u121 Z2522 121)⟩,⟨⟨(R Z579 u108 108),Z3564,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1255 121),Z4059,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1905,Z2666⟩,⟨⟨Z749,Z3771,Z749,Z749⟩,⟨Z1413,(R Z4129 u107 107),Z1413,Z1413⟩,(R u121 Z2109 121),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3183 u58 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3927,Z952,Z952⟩,Z1552,Z2360⟩,⟨⟨(R u65 Z412 65),Z3378,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1126 7),Z4002,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,Z2571⟩,⟨⟨Z625,Z3610,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4076,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z800 1),Z3827,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1453,Z4147,Z1453,Z1453⟩,(R (R Z2169 u108 108) u122 122),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z3949,Z998,Z998⟩,Z1575,Z2390⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨Z1168,(R Z4024 u112 112),Z1168,Z1168⟩,Z1751,Z2610⟩,⟨⟨(R u70 Z664 70),Z3651,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1372,Z4093,Z1372,Z1372⟩,(R u71 Z1997 71),Z2770⟩,⟨⟨Z847,Z3863,Z847,Z847⟩,Z1481,(R u44 Z2233 44),Z2908⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3292,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1043 117),Z3965,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R Z1613 u64 64),Z2437⟩,⟨⟨Z512,Z3508,Z512,Z512⟩,⟨Z1210,Z4041,Z1210,Z1210⟩,Z1812,Z2648⟩,⟨⟨(R u7 Z700 7),Z3729,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1388,(R Z4111 u100 100),Z1388,Z1388⟩,(R (R Z2063 u100 100) u112 112),Z2796⟩,⟨⟨Z884,Z3885,Z884,Z884⟩,Z1509,Z2298,(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3036 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z3898,Z895,Z895⟩,Z1514,Z2304⟩,⟨⟨(R u71 Z312 71),Z3301,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z3972,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,Z2450⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨(R u57 Z1220 57),Z4047,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1857,Z2653⟩,⟨⟨(R u71 Z717 71),Z3742,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1394,Z4116,Z1394,Z1394⟩,(R u57 Z2074 57),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,(R Z3916 u100 100),Z929,Z929⟩,Z1535,Z2337⟩,⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),(R Z3991 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1675 65),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R Z601 u5 5),Z3572,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4064,Z1263,Z1263⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨Z761,Z3783,Z761,Z761⟩,⟨Z1418,Z4134,Z1418,Z1418⟩,(R u44 Z2128 44),(R u117 Z2845 117)⟩⟩,⟨⟨⟨Z161,Z3204,Z161,Z161⟩,⟨Z964,Z3934,Z964,Z964⟩,Z1561,Z2372⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u71 Z1142 71),Z4013,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2586⟩,⟨⟨Z633,Z3617,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4081,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3835,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1460,Z4154,Z1460,Z1460⟩,Z2188,Z2887⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3246,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3954,Z1003,Z1003⟩,Z1582,Z2396⟩,⟨⟨Z469,Z3446,Z469,Z469⟩,⟨Z1178,Z4030,Z1178,Z1178⟩,Z1768,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3672,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1377,Z4099,Z1377,Z1377⟩,(R u71 Z2004 71),(R u117 Z2781 117)⟩,⟨⟨Z863,Z3874,Z863,Z863⟩,Z1488,(R u44 Z2238 44),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3904,Z902,Z902⟩,Z1519,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3311 u112 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z3977,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,(R u57 Z2496 57)⟩,⟨⟨(R u44 Z534 44),Z3524,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1229 57),(R Z4051 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u117 Z1884 117),Z2658⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,Z4121,Z1404,Z1404⟩,(R u57 Z2081 57),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,(R Z3920 u107 107),Z937,Z937⟩,Z1539,Z2342⟩,⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,(R Z3995 u107 107),Z1110,Z1110⟩,(R u65 Z1684 65),Z2551⟩,⟨⟨Z610,Z3579,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4068,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2688⟩,⟨⟨(R Z787 u112 112),Z3789,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1422,Z4139,Z1422,Z1422⟩,Z2148,Z2850⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3209 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z975,Z3939,Z975,Z975⟩,Z1566,(R Z2381 u112 112)⟩,⟨⟨Z442,Z3408,Z442,Z442⟩,⟨(R u71 Z1150 71),Z4017,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1742 u100 100),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3623,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1348 u59 59),Z4086,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1976 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u65 Z828 65),Z3841,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1468,Z4162,Z1468,Z1468⟩,(R u44 Z2226 44),Z2896⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3257,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3958,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1586,Z2422⟩,⟨⟨Z480,Z3488,Z480,Z480⟩,⟨Z1190,Z4034,Z1190,Z1190⟩,(R Z1795 u100 100),Z2626⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,⟨Z1381,(R (R Z4103 u100 100) u107 107),Z1381,Z1381⟩,Z2023,(R u117 Z2785 117)⟩,⟨⟨Z872,Z3878,Z872,Z872⟩,Z1494,(R u44 Z2242 44),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3908,Z913,Z913⟩,Z1526,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z3981,Z1079,Z1079⟩,(R u1 Z1644 1),(R Z2511 u53 53)⟩,⟨⟨(R Z576 u108 108),Z3548,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1249 121),(R Z4055 u112 112),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u117 Z1892 117),Z2663⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,(R Z4125 u107 107),Z1410,Z1410⟩,(R u121 Z2098 121),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,(R Z3924 u112 112),Z949,Z949⟩,Z1547,Z2348⟩,⟨⟨(R u65 Z408 65),Z3373,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),(R Z3999 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,(R Z2567 u58 58)⟩,⟨⟨Z618,Z3593,Z618,Z618⟩,⟨Z1312,Z4073,Z1312,Z1312⟩,(R u70 Z1944 70),(R u117 Z2730 117)⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,⟨Z1450,(R Z4144 u112 112),Z1450,Z1450⟩,(R (R Z2166 u108 108) u122 122),Z2863⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3233 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3945,Z984,Z984⟩,Z1571,Z2385⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,Z2598⟩,⟨⟨(R u6 Z651 6),Z3641,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1369,(R Z4090 u100 100),Z1369,Z1369⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨(R u65 Z835 65),Z3860,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1478 u125 125),Z4166,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2230 44),Z2903⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3261 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u117 Z1037 117),Z3962,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1610 u64 64),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨Z1202,(R Z4038 u107 107),Z1202,Z1202⟩,Z1803,Z2644⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,(R Z4107 u100 100),Z1385,Z1385⟩,Z2034,Z2790⟩,⟨⟨Z878,Z3882,Z878,Z878⟩,Z1500,Z2283,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3102 u108 108) u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3912,Z924,Z924⟩,Z1531,Z2331⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3986,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1659 1),(R u121 Z2523 121)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨(R u121 Z1257 121),Z4060,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1909 6),Z2667⟩,⟨⟨Z751,Z3775,Z751,Z751⟩,⟨Z1414,(R Z4130 u107 107),Z1414,Z1414⟩,(R Z2112 u107 107),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z3928,Z953,Z953⟩,Z1553,Z2361⟩,⟨⟨Z417,Z3380,Z417,Z417⟩,⟨(R u7 Z1127 7),Z4003,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,Z2573⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4077,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),(R u117 Z2738 117)⟩,⟨⟨(R u1 Z802 1),Z3828,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1455,Z4149,Z1455,Z1455⟩,(R u44 Z2174 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3237 u59 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z3950,Z999,Z999⟩,Z1576,Z2392⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨Z1170,Z4025,Z1170,Z1170⟩,Z1752,Z2613⟩,⟨⟨(R u70 Z667 70),Z3654,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1373,(R Z4094 u112 112),Z1373,Z1373⟩,(R u71 Z1999 71),Z2771⟩,⟨⟨Z854,Z3864,Z854,Z854⟩,Z1482,(R u44 Z2234 44),Z2909⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3294,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u117 Z1045 117),Z3966,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1614,(R u44 Z2440 44)⟩,⟨⟨(R Z522 u107 107),Z3509,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1212,Z4042,Z1212,Z1212⟩,Z1822,Z2649⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,(R Z4112 u100 100),Z1389,Z1389⟩,Z2064,Z2797⟩,⟨⟨Z886,Z3886,Z886,Z886⟩,Z1510,Z2299,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3038 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z3901,Z896,Z896⟩,Z1516,Z2306⟩,⟨⟨(R u71 Z313 71),Z3303,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z3973,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,(R Z2459 u64 64)⟩,⟨⟨Z528,Z3519,Z528,Z528⟩,⟨(R u57 Z1223 57),Z4048,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1863,Z2654⟩,⟨⟨(R u71 Z720 71),Z3746,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1400,Z4117,Z1400,Z1400⟩,(R u57 Z2076 57),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3917,Z931,Z931⟩,Z1536,Z2339⟩,⟨⟨(R u1 Z386 1),Z3333,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),(R Z3992 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1676 65),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R Z602 u5 5),Z3574,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,(R Z4065 u100 100),Z1269,Z1269⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨Z766,Z3784,Z766,Z766⟩,⟨Z1419,Z4136,Z1419,Z1419⟩,(R u44 Z2132 44),(R u117 Z2846 117)⟩⟩,⟨⟨⟨Z163,(R (R Z3205 u122 122) u125 125),Z163,Z163⟩,⟨Z966,Z3936,Z966,Z966⟩,Z1562,Z2374⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4014,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3619,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),(R Z4082 u112 112),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3837,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4155,Z1462,Z1462⟩,(R Z2196 u59 59),Z2889⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3247,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,(R Z3955 u100 100),Z1004,Z1004⟩,Z1583,Z2399⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨Z1181,Z4031,Z1181,Z1181⟩,Z1769,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3684,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1378,Z4100,Z1378,Z1378⟩,Z2005,(R u117 Z2782 117)⟩,⟨⟨Z866,Z3875,Z866,Z866⟩,Z1490,(R u44 Z2239 44),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3083,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3905,Z903,Z903⟩,Z1522,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3314 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z3978,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,(R u57 Z2497 57)⟩,⟨⟨(R u44 Z540 44),Z3531,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1231 57),Z4052,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u117 Z1886 117),Z2659⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1405,Z4122,Z1405,Z1405⟩,(R u57 Z2083 57),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3167,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3921,Z939,Z939⟩,Z1540,Z2343⟩,⟨⟨(R u65 Z402 65),Z3351,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),(R Z3996 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1687,(R Z2562 u58 58)⟩,⟨⟨Z612,Z3581,Z612,Z612⟩,⟨(R Z1294 u58 58),(R Z4069 u112 112),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨(R Z789 u112 112),Z3792,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1423,(R Z4140 u112 112),Z1423,Z1423⟩,Z2152,Z2857⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z3941,Z976,Z976⟩,Z1567,Z2382⟩,⟨⟨Z443,Z3412,Z443,Z443⟩,⟨(R u71 Z1152 71),Z4018,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1743 u100 100),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3632,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1349,Z4087,Z1349,Z1349⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1471,Z4163,Z1471,Z1471⟩,(R u44 Z2227 44),Z2897⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3258 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,(R Z3959 u107 107),Z1032,Z1032⟩,Z1587,Z2424⟩,⟨⟨Z484,Z3489,Z484,Z484⟩,⟨Z1196,Z4035,Z1196,Z1196⟩,(R (R Z1796 u100 100) u107 107),Z2627⟩,⟨⟨Z686,Z3706,Z686,Z686⟩,⟨Z1382,(R Z4104 u100 100),Z1382,Z1382⟩,Z2025,(R u117 Z2786 117)⟩,⟨⟨Z873,Z3879,Z873,Z873⟩,Z1496,(R u44 Z2247 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3099 u108 108) u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3909,Z916,Z916⟩,Z1528,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),(R u121 Z2516 121)⟩,⟨⟨(R Z577 u108 108),Z3550,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1251 121),Z4056,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u117 Z1895 117),Z2664⟩,⟨⟨Z735,Z3767,Z735,Z735⟩,⟨Z1411,(R Z4126 u107 107),Z1411,Z1411⟩,(R u121 Z2100 121),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3925,Z950,Z950⟩,Z1549,Z2351⟩,⟨⟨(R u65 Z409 65),Z3375,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1122 7),(R Z4000 u112 112),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,Z2568⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4074,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),(R u117 Z2732 117)⟩,⟨⟨(R u1 Z795 1),Z3825,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1451,(R Z4145 u112 112),Z1451,Z1451⟩,(R (R Z2167 u108 108) u122 122),Z2865⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3234 u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3946,Z987,Z987⟩,Z1572,Z2386⟩,⟨⟨Z454,Z3422,Z454,Z454⟩,⟨Z1158,(R Z4022 u107 107),Z1158,Z1158⟩,Z1747,Z2606⟩,⟨⟨(R u6 Z653 6),Z3644,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1370,Z4091,Z1370,Z1370⟩,(R u71 Z1993 71),Z2767⟩,⟨⟨Z840,Z3861,Z840,Z840⟩,⟨(R Z1479 u125 125),Z4167,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u44 Z2231 44),Z2906⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3263 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1039 117),(R Z3963 u112 112),(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1611 u64 64),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨Z1204,Z4039,Z1204,Z1204⟩,(R u44 Z1804 44),Z2646⟩,⟨⟨(R u7 Z695 7),Z3719,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1386,(R Z4109 u100 100),Z1386,Z1386⟩,Z2040,Z2793⟩,⟨⟨Z880,Z3883,Z880,Z880⟩,Z1505,Z2285,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3104 u108 108) u122 122),Z35,Z35⟩,⟨Z925,Z3913,Z925,Z925⟩,Z1532,Z2332⟩,⟨⟨(R u1 Z373 1),Z3324,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1661,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z590,Z3568,Z590,Z590⟩,⟨(R u121 Z1258 121),Z4061,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1914 6),Z2675⟩,⟨⟨Z755,Z3776,Z755,Z755⟩,⟨Z1415,(R Z4131 u107 107),Z1415,Z1415⟩,Z2117,Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3198,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z955,Z3931,Z955,Z955⟩,Z1555,Z2362⟩,⟨⟨Z421,Z3382,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,Z2579⟩,⟨⟨(R Z628 u69 69),Z3614,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),(R Z4078 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,(R u117 Z2739 117)⟩,⟨⟨(R u1 Z806 1),Z3829,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1456,Z4150,Z1456,Z1456⟩,(R u44 Z2175 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3243,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z3951,Z1000,Z1000⟩,Z1578,Z2393⟩,⟨⟨Z463,Z3441,Z463,Z463⟩,⟨Z1172,Z4026,Z1172,Z1172⟩,Z1754,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1374,Z4095,Z1374,Z1374⟩,(R u71 Z2000 71),(R Z2776 u53 53)⟩,⟨⟨Z856,Z3866,Z856,Z856⟩,Z1485,(R u44 Z2235 44),Z2910⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3295,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1048 117),Z3967,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1617,(R u44 Z2442 44)⟩,⟨⟨(R Z524 u107 107),Z3510,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1213,Z4044,Z1213,Z1213⟩,Z1852,Z2650⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,(R Z4113 u107 107),Z1390,Z1390⟩,(R u57 Z2067 57),Z2805⟩,⟨⟨Z889,Z3895,Z889,Z889⟩,Z1511,Z2300,(R u121 Z3026 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1852785 ok1852785)
