import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192090831) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 14564384919)) (node (node (lf 117108525670547) (lf 136904835801273) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 125357748158536) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 105181121531399715726917660)) (node (node (lf 1269787) (lf 3227913) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 128107668971721) (lf 6778806307)) (node (node (lf 53330676293661) (lf 3293509) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184567) (lf 16040714439) (lf 495455339820105770))) (node (node (node (lf 13423149193) (lf 508967238281003088) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289447) (lf 1474612) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117047) (lf 123709622493337)) (node (node (lf 47830836371475) (lf 8523726942) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 11953940565911115702338) (lf 69825364451359)) (node (node (lf 837756402579759250) (lf 3277077) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524872212) (lf 129206509478091) (lf 486445941139210276)) (node (node (lf 1008911880453079192) (lf 3178845) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9150449853405433495704) (lf 123709085573321) (lf 62129722712141))) (node (node (node (lf 13825851550) (lf 141303419347153) (lf 13825851550) (lf 13825851550)) (node (lf 1400875) (lf 131953610063926) (lf 1400875) (lf 1400875)) (lf 35738356162593) (lf 51133398278219)) (node (node (lf 963870386017198226) (lf 141304359002353) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737416622121) (lf 138553095848026) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 140202699612319)) (node (node (lf 10537361557) (lf 3195173) (lf 10537361557) (lf 10537361557)) (lf 12416639127) (lf 6241787981) (lf 57731139051561)) (node (node (lf 55528088969251) (lf 3285391) (lf 55528088969251) (lf 55528088969251)) (lf 104466155389082) (lf 5839151171) (lf 139104396091627))) (node (node (node (lf 29138736029715) (lf 6577340466) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (lf 1153027620231119024) (lf 53332555817037)) (node (node (lf 88520954929289) (lf 9482770506747171700960) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 1966192) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 123710025179345)) (node (node (lf 10805829783) (lf 3211577) (lf 10805829783) (lf 10805829783)) (lf 35737953542169) (lf 7449747535) (lf 1117024664621449384)) (node (node (lf 125905692598437) (lf 125354526933016) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311901) (lf 14497259716) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335443) (lf 140203773485263) (lf 1335443) (lf 1335443)) (node (lf 100067236446375) (lf 136350717116456) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705567) (lf 14430036119)) (node (node (lf 117110136316053) (lf 8389492828) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 136352864600136) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 53332690034767)) (node (node (lf 50031738707987) (lf 3260685) (lf 50031738707987) (lf 50031738707987)) (lf 1482805) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 10625756967207516225564) (lf 3227975) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136902151184565) (lf 53331750412361) (lf 131407546245323))) (node (node (node (lf 147339658756124) (lf 508966138500743216) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289445) (lf 138550545711156) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 136904298930377)) (node (node (lf 10256777031044749778962) (lf 69826371108926) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11879702695) (lf 1753174) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 123710025195735)) (node (node (lf 1286173) (lf 3227927) (lf 1286173) (lf 1286173)) (lf 101167217803412) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 3422855203) (lf 3211615) (lf 3422855203) (lf 3422855203)) (lf 33539064487979) (lf 132505178579145) (lf 59930565189677))) (node (node (node (lf 3422724115) (lf 141303419314353) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 105565599039546) (lf 58827831861283) (lf 58827831861283)) (lf 292768064398032928) (lf 423388948615282714)) (node (node (lf 18143619768341) (lf 141304358904001) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672361) (lf 128657893703776) (lf 62125695672361) (lf 62125695672361)) (lf 1468216364308684866) (lf 9371954918371161129118)) (node (node (lf 2214846491) (lf 3227943) (lf 2214846491) (lf 2214846491)) (lf 1515577) (lf 7315628109) (lf 66527500509225)) (node (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026797) (lf 102157552558725185994768402) (lf 130307900350669))) (node (node (node (lf 46732801122323) (lf 2089175) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944578930204834) (lf 119859653066816) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1153027619828400288) (lf 68725718605909)) (node (node (lf 88520954912905) (lf 9482761497348356702400) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 131957099724906) (lf 132504104607913) (lf 132504104607913)) (lf 468414498119122952) (lf 141302345490593)) (node (node (lf 12819095707) (lf 3178813) (lf 12819095707) (lf 12819095707)) (lf 66524279119897) (lf 6375989319) (lf 9150666052578913616040)) (node (node (lf 1026915284316102818) (lf 136349643374616) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 95509714830349899919622172) (lf 14295793812) (lf 9298240007367613317292)))) (node (node (node (node (lf 1122313) (lf 1080995317913600174) (lf 1122313) (lf 1122313)) (node (lf 2066251531580122365960) (lf 102266661453876) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 96114251527134608856825886) (lf 136903762043093)) (node (node (lf 954862087250813074) (lf 68726725247036) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1062946280693907620) (lf 119860995244116) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 55530505150531) (lf 69825498701911)) (node (node (lf 120407194837147) (lf 3211535) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 58829979623499) (lf 59930430971973)) (node (node (lf 123708011454623) (lf 3244363) (lf 123708011454623) (lf 123708011454623)) (lf 106115288604825) (lf 62128917192781) (lf 130857723322570))) (node (node (node (lf 13691617436) (lf 132507192107185) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289417) (lf 109963377180726) (lf 128104984289417) (lf 128104984289417)) (lf 140200551833775) (lf 9150593986187843240136)) (node (node (lf 118207768879251) (lf 141304358887647) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 138552827412566) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 123710025162959)) (node (node (lf 6241361947) (lf 3244315) (lf 6241361947) (lf 6241361947)) (lf 34638307680279) (lf 981897982156300482) (lf 127558718357668)) (node (node (lf 6644097059) (lf 3342687) (lf 6644097059) (lf 6644097059)) (lf 279256166205636650) (lf 1080978823360118984) (lf 62129722662989))) (node (node (node (lf 5570224147) (lf 9445818464107210014896) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 122610245001371)) (node (node (lf 252219172996694036) (lf 141304224751809) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 11216124826914795126824) (lf 139653010145376) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (lf 66524279136309) (lf 14027432133) (lf 136904835899593)) (node (node (lf 10773348927599370608674) (lf 100065759117336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 33539064504349) (lf 46734814781461) (lf 139104396091621))) (node (node (node (lf 46732801187861) (lf 2039929) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 128655746220096) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 53332555767885)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080969475564880040) (lf 136355548954736) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 128107132035271) (lf 1153045214564909264)) (node (node (lf 14966841503) (lf 3309885) (lf 14966841503) (lf 14966841503)) (lf 66524279021593) (lf 14027448523) (lf 61030211084331)) (node (node (lf 25841275035683) (lf 100066832859176) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244527) (lf 47834326425623) (lf 62129856929839)))) (node (node (node (node (lf 145140367032329) (lf 62129856946281) (lf 145140367032329) (lf 145140367032329)) (node (lf 3837174995301750308872) (lf 117659824472116) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405471) (lf 123709622509721)) (node (node (lf 47830433718291) (lf 2072812) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 52232909938767)) (node (node (lf 102815008776339) (lf 3326223) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524986916) (lf 12175328513094859710530) (lf 486445941139456068)) (node (node (lf 123708011454617) (lf 3244369) (lf 123708011454617) (lf 123708011454617)) (lf 7084382990303170461848) (lf 12396716473473078771788) (lf 130857655943338))) (node (node (node (lf 148439304618014) (lf 132507191877809) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371806279240076607646) (lf 9150593986187708924056)) (node (node (lf 100615985488019) (lf 17114718399) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 1785946) (lf 16040583343) (lf 16040583343)) (lf 1026932878649893058) (lf 122610245099727)) (node (node (lf 4093878293) (lf 3244321) (lf 4093878293) (lf 4093878293)) (lf 252231819058266134) (lf 5167996997) (lf 62129454227529)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 279255615845777434) (lf 6107603027) (lf 68726792429645))) (node (node (node (lf 10403094675) (lf 9445818463007429755056) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (lf 106115288670369) (lf 122060489179290)) (node (node (lf 88520954929301) (lf 141303956250849) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 136354743648356) (lf 106114751783085) (lf 106114751783085)) (lf 117661167575234) (lf 53332622934096)) (node (node (lf 6375596055) (lf 3211569) (lf 6375596055) (lf 6375596055)) (lf 31339772715033) (lf 1695823) (lf 136905372803241)) (node (node (lf 99517413499043) (lf 116558433779736) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977645) (lf 46734747664404) (lf 139104396091565))) (node (node (node (lf 86321931657363) (lf 16712016089) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 139650862661696) (lf 4094042157) (lf 4094042157)) (lf 6644359235) (lf 68725987057693)) (node (node (lf 7969822190145161576596) (lf 3326211) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 53328528793625) (lf 3350935) (lf 53328528793625) (lf 53328528793625)) (lf 101717107974313) (lf 13893198023) (lf 61030076801099)) (node (node (lf 1324083581899038754) (lf 116559507521576) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356211743) (lf 47834259308566) (lf 69826438324271))))) (node (node (node (node (node (lf 548883) (lf 132507192090799) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 1376296) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 14967038151)) (node (node (lf 117110136283283) (lf 1153058409375531192) (lf 117110136283283) (lf 117110136283283)) (node (lf 3984766962290204688420) (lf 1638472) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 13624713411) (lf 105181121531399715324264476)) (node (node (lf 50031738724379) (lf 3178765) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 53330676293657) (lf 3342661) (lf 53330676293657) (lf 53330676293657)) (lf 101717107875993) (lf 16040845519) (lf 495455339819909162))) (node (node (node (lf 368669) (lf 508967238281003056) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 128654940913716) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117039) (lf 136903762026697)) (node (node (lf 47832446984211) (lf 8523726910) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 119861129461846) (lf 7449468967) (lf 7449468967)) (lf 112713432342723) (lf 69825364418639)) (node (node (lf 981871590655615122) (lf 3326229) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973625493) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 1335331) (lf 3195229) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 132505178595529) (lf 62129722712109))) (node (node (node (lf 1204243) (lf 141303419347121) (lf 1204243) (lf 1204243)) (node (lf 58827026571307) (lf 136351656640566) (lf 58827026571307) (lf 58827026571307)) (lf 35738221944865) (lf 51133398278171)) (node (node (lf 963870386419859607) (lf 141304359002337) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62125695688745) (lf 139652607492186) (lf 62125695688745) (lf 62125695688745)) (lf 47833655337027) (lf 9371954918371161194702)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 7315529805) (lf 66528037642313)) (node (node (lf 55528894275619) (lf 3309935) (lf 55528894275619) (lf 55528894275619)) (lf 12550750362) (lf 5839151123) (lf 132507057873101))) (node (node (node (lf 46730922074131) (lf 2089209) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 109964048269376) (lf 837765199746654370) (lf 837765199746654370)) (lf 1153027620231119008) (lf 68725987057755)) (node (node (lf 119307817394327) (lf 9482770506747171700928) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751766697) (lf 2031736) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453641) (lf 141302345490649)) (node (node (lf 12819112095) (lf 3227961) (lf 12819112095) (lf 12819112095)) (lf 66524816023605) (lf 5302214727) (lf 1080992018976014504)) (node (node (lf 125906229469349) (lf 1245208) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810925) (lf 118761551593620) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597587) (lf 140203773485231) (lf 1597587) (lf 1597587)) (node (lf 100067236438178) (lf 138549740404776) (lf 100067236438178) (lf 100067236438178)) (lf 69823216672815) (lf 999917878962077846)) (node (node (lf 117110136348821) (lf 8389492796) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 46734143692867) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 3293453) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638579221) (lf 8560262142083443769480) (lf 59930162520133)) (node (node (lf 106113677910173) (lf 3342663) (lf 106113677910173) (lf 106113677910173)) (lf 101716973658265) (lf 62128917192783) (lf 131407546245291))) (node (node (node (lf 1417373) (lf 132507192107241) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866551) (lf 123709622395033)) (node (node (lf 10256777044239291965458) (lf 17249067247) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 123710025195727)) (node (node (lf 2214830107) (lf 3277079) (lf 2214830107) (lf 2214830107)) (lf 12148048020) (lf 129206509461699) (lf 129757943210180)) (node (node (lf 6644080675) (lf 3244383) (lf 6644080675) (lf 6644080675)) (lf 33539064487963) (lf 132506252353741) (lf 68726792478797))) (node (node (node (lf 5570207763) (lf 132506789224625) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 109963645616186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292766964886405152) (lf 423388948615217178)) (node (node (lf 13745439023113) (lf 141304358772929) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446957) (lf 131956428636256) (lf 62126769446957) (lf 62126769446957)) (lf 1468220762757857351) (lf 9371954918370892693662)) (node (node (lf 2214846487) (lf 3309863) (lf 2214846487) (lf 2214846487)) (lf 35737953558581) (lf 14027432139) (lf 136905372803301)) (node (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026781) (lf 1744981) (lf 130307900350637))) (node (node (node (lf 29139004497941) (lf 2089143) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422562) (lf 123158187999296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 51133398294557)) (node (node (lf 101715631349909) (lf 3162371) (lf 101715631349909) (lf 101715631349909)) (node (lf 864788446912544936) (lf 136355146301546) (lf 864788446912544936) (lf 864788446912544936)) (lf 468418346611163144) (lf 141302345441489)) (node (node (lf 14966579355) (lf 3195197) (lf 14966579355) (lf 14966579355)) (lf 35737953443865) (lf 7449731143) (lf 1925227)) (node (node (lf 1026919682362613922) (lf 138548666662936) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 95509714816837451367415836) (lf 118761551593620) (lf 1957999)))) (node (node (node (node (lf 40134926082057) (lf 1144046262788145326) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325284) (lf 105565196386356) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 96114251522628260181950494) (lf 119311441764505)) (node (node (lf 954862087519248530) (lf 17181941996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 53332690001951)) (node (node (lf 102814874558611) (lf 3244303) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286629) (lf 50033081278531) (lf 59930430971941)) (node (node (lf 106113677893785) (lf 3342667) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 62128917192777) (lf 130857723322538))) (node (node (node (lf 385055) (lf 141303419363561) (lf 385055) (lf 385055)) (node (lf 128105521160329) (lf 116560447045686) (lf 128105521160329) (lf 128105521160329)) (lf 7084410014100092207262) (lf 9150593986187843240088)) (node (node (lf 100615985504407) (lf 141304358887615) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 139652339056726) (lf 16040452267) (lf 16040452267)) (lf 125908377215173) (lf 123710025162911)) (node (node (lf 2214830101) (lf 3277083) (lf 2214830101) (lf 2214830101)) (lf 34638307581975) (lf 1053955576194228418) (lf 129757741613220)) (node (node (lf 6644129827) (lf 3195235) (lf 6644129827) (lf 6644129827)) (lf 279256166205636634) (lf 1080987069898670284) (lf 62129722662957))) (node (node (node (lf 5570256915) (lf 8892402629997261095088) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 123157785346106) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 14899962058)) (node (node (lf 252215324504653832) (lf 141304224686305) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 11216124835161333678124) (lf 1867876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (lf 35737953558569) (lf 15906513101) (lf 136904835899561)) (node (node (lf 95119098552483) (lf 102264782405656) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860085) (lf 51132995510293) (lf 132507057823949))) (node (node (node (lf 10182836931263069331474) (lf 17249018089) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009387) (lf 131954281152576) (lf 4094009387) (lf 4094009387)) (lf 6644342851) (lf 68725987057749)) (node (node (lf 101715631349897) (lf 3227907) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564863656) (lf 138554572243056) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 128107668906183) (lf 1013431976446263456)) (node (node (lf 8191210140627843104918) (lf 3162431) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94298575369917379513745432) (lf 14027448519) (lf 59930565173323)) (node (node (lf 30239321546787) (lf 102265856147496) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244511) (lf 52232641372183) (lf 69826572574799)))) (node (node (node (node (lf 110512261243017) (lf 62129856946257) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117051) (lf 119311441666201)) (node (node (lf 30238650343447) (lf 17181941996) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 3178773) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986900) (lf 12175328519692063703115) (lf 486445941139456036)) (node (node (lf 864779649745649816) (lf 3342673) (lf 864779649745649816) (lf 864779649745649816)) (lf 9150449853405433594024) (lf 114912858317001) (lf 1941613))) (node (node (node (lf 1433759) (lf 141303419347177) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 125356540198966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 1794139)) (node (node (lf 118209782145171) (lf 17114587327) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276696404162) (lf 140202699612375)) (node (node (lf 6241361941) (lf 3277089) (lf 6241361941) (lf 6241361941)) (lf 279253966913847318) (lf 6241755211) (lf 62129454227497)) (node (node (lf 93469629776035) (lf 3342701) (lf 93469629776035) (lf 93469629776035)) (lf 105015911211163) (lf 5704933443) (lf 68726792429613))) (node (node (node (lf 10403111059) (lf 811091) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 131953878499386) (lf 102816082649251) (lf 102816082649251)) (lf 141300197695649) (lf 14698496154)) (node (node (lf 84122774184073) (lf 141303956250817) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 138553766936676) (lf 132503030849709) (lf 132503030849709)) (lf 117661570236615) (lf 53332622934048)) (node (node (lf 6375858207) (lf 3309873) (lf 6375858207) (lf 6375858207)) (lf 66524279136297) (lf 5436465227) (lf 132506789159081)) (node (node (lf 125905692565667) (lf 117657945423896) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977629) (lf 414377900465750036) (lf 139104127590605))) (node (node (node (lf 99516071190675) (lf 16712016057) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 5570650179) (lf 68725718556749)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 128107668906181) (lf 1153045214162190496)) (node (node (lf 53330676293663) (lf 3178821) (lf 53330676293663) (lf 53330676293663)) (lf 101717107974297) (lf 14966972619) (lf 61030076801067)) (node (node (lf 1324087980348203042) (lf 117659019165736) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 69823350956087) (lf 51682885550102) (lf 13503521126143666798638))))) (node (node (node (node (node (lf 548899) (lf 140203907735759) (lf 548899) (lf 548899)) (node (lf 95668787273890) (lf 128654135607336) (lf 95668787273890) (lf 95668787273890)) (lf 69823216705591) (lf 122609976533143)) (node (node (lf 99516339658901) (lf 2072701) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 128656283091016) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 1826911)) (node (node (lf 50029859659795) (lf 3195149) (lf 50029859659795) (lf 50029859659795)) (lf 3959840787) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 10625612834976808796184) (lf 3162439) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288703145) (lf 8781650092566125297862) (lf 486447590205374506))) (node (node (node (lf 630813) (lf 508967238280806448) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117023) (lf 119311307448473)) (node (node (lf 47832447049751) (lf 8523595838) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 123159664394326) (lf 7449600047) (lf 7449600047)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 981886983818403986) (lf 3162391) (lf 981886983818403986) (lf 981886983818403986)) (lf 12349513892) (lf 129206375243971) (lf 130307766132901)) (node (node (lf 2617548835) (lf 3277149) (lf 2617548835) (lf 2617548835)) (lf 34638710399019) (lf 132506252353743) (lf 68726792478821))) (node (node (node (lf 1543675923) (lf 132507057660081) (lf 1543675923) (lf 1543675923)) (node (lf 32438613270563) (lf 138550679928886) (lf 32438613270563) (lf 32438613270563)) (lf 292768064666533936) (lf 52232909905995)) (node (node (lf 963870386419851410) (lf 141304359002305) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 62126769446959) (lf 125359358771296) (lf 62126769446959) (lf 62126769446959)) (lf 47834058006599) (lf 8265145767599913156766)) (node (node (lf 87971467575444) (lf 3309861) (lf 87971467575444) (lf 87971467575444)) (lf 12819292327) (lf 6241755205) (lf 66528037642281)) (node (node (lf 29140078370853) (lf 3342703) (lf 29140078370853) (lf 29140078370853)) (lf 104466155389082) (lf 6107586627) (lf 132507057873069))) (node (node (node (lf 29139004465171) (lf 2040023) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1153027620231053472) (lf 53332555816989)) (node (node (lf 119307280507017) (lf 9482770506747171569856) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833321) (lf 2064508) (lf 132503030833321) (lf 132503030833321)) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3277113) (lf 14966595743) (lf 14966595743)) (lf 31339638497305) (lf 6375989323) (lf 1117020815994978472)) (node (node (lf 125906229502117) (lf 128653061865496) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 14497259668) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597603) (lf 1144046262788374734) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 123709622509781)) (node (node (lf 810733705035423890) (lf 8389361724) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906250925) (lf 139651399532616) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 53332690034719)) (node (node (lf 10404368998033204142098) (lf 3326221) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280873) (lf 53331750395977) (lf 130307900137643))) (node (node (node (lf 1679517) (lf 141303419363565) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 102266795671606) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 87421443301523) (lf 17249067231) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 140202833862875)) (node (node (lf 1946378261) (lf 3162395) (lf 1946378261) (lf 1946378261)) (lf 101167217803412) (lf 129207314800843) (lf 129757943210148)) (node (node (lf 2886000675) (lf 3277151) (lf 2886000675) (lf 2886000675)) (lf 33539064422427) (lf 132506252353737) (lf 68726792478765))) (node (node (node (lf 1812127763) (lf 141303419117745) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 414381199000682522)) (node (node (lf 18143619768329) (lf 141304224751857) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446953) (lf 136354475212896) (lf 62126769446953) (lf 62126769446953)) (lf 1468220762757849154) (lf 9371950412022486253726)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (lf 31339772813353) (lf 13758980293) (lf 132506789388489)) (node (node (lf 10773132750418941878306) (lf 92369177608216) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723839311931) (lf 51132995625029) (lf 139104127639757))) (node (node (node (lf 46731190542357) (lf 1761463) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (node (lf 1080961229026328744) (lf 138554169589866) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 468418346611146760) (lf 123709622460577)) (node (node (lf 12819095703) (lf 3244349) (lf 12819095703) (lf 12819095703)) (lf 66524816023593) (lf 7449862223) (lf 61030211084387)) (node (node (lf 1026919682631049378) (lf 139648178307096) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1564735) (lf 1761367) (lf 69826572574827)))) (node (node (node (node (lf 145138219417609) (lf 1144045712696787118) (lf 145138219417609) (lf 145138219417609)) (node (lf 3837174991453258285064) (lf 109963242962996) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691405495) (lf 123709622509769)) (node (node (lf 1237015) (lf 2097405) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 46734412161093) (lf 69825498701903)) (node (node (lf 120407060603027) (lf 3260687) (lf 120407060603027) (lf 120407060603027)) (lf 31339638464533) (lf 58829979607107) (lf 57731139018789)) (node (node (lf 123705863938201) (lf 3178833) (lf 123705863938201) (lf 123705863938201)) (lf 136902151184537) (lf 12396644407632502292552) (lf 1071986469458493610))) (node (node (node (lf 647199) (lf 132507192074449) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 117659958689846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751483038) (lf 9150562459341049888920)) (node (node (lf 118208171548823) (lf 141304358756543) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 123159932829786) (lf 12819226791) (lf 12819226791)) (lf 125908377247941) (lf 140202833862863)) (node (node (lf 4093911069) (lf 3178785) (lf 4093911069) (lf 4093911069)) (lf 279253966913945638) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 11208532131) (lf 3309923) (lf 11208532131) (lf 11208532131)) (lf 279256166205571098) (lf 1080987069898653896) (lf 68727060930637))) (node (node (node (lf 3025491222364862709779) (lf 9445818464107209818288) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 252219172996694024) (lf 141304224686273) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11216124835161333661736) (lf 128658162139236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (lf 35737953558553) (lf 15906480325) (lf 128108474212521)) (node (node (lf 99517145063587) (lf 105563317338136) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860077) (lf 50583239802948) (lf 132507057823917))) (node (node (node (lf 10182981046451145187346) (lf 17249018073) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234859) (lf 136352327729216) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 6789122479188201341064) (lf 3260675) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691421747) (lf 139654083887216) (lf 3691421747) (lf 3691421747)) (lf 128106595147913) (lf 1153045214564909216)) (node (node (lf 1318945) (lf 3211583) (lf 1318945) (lf 1318945)) (lf 94300641436780481776779288) (lf 14966989007) (lf 59930565173291)) (node (node (lf 30239724216359) (lf 105564391079976) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 51682885648454) (lf 69826572574767)))) (node (node (node (node (lf 11275534473) (lf 62129856946225) (lf 11275534473) (lf 11275534473)) (node (lf 128104447402149) (lf 123157382692916) (lf 128104447402149) (lf 128104447402149)) (lf 106115691372719) (lf 123709622493385)) (node (node (lf 47830836387863) (lf 2089087) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (lf 11953868503918762827842) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 3195157) (lf 120409073901723) (lf 120409073901723)) (lf 252230719546621972) (lf 113813212455107) (lf 468429893160960036)) (node (node (lf 1008894837821505688) (lf 3195219) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9150449853405433594008) (lf 123709085573325) (lf 62129722712165))) (node (node (node (lf 1695903) (lf 132507057856721) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 1490998) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260913) (lf 52233044189259)) (node (node (lf 819742003801809042) (lf 1153061708313116862) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (lf 1026937276964839618) (lf 122610245099679)) (node (node (lf 6241624093) (lf 3293473) (lf 6241624093) (lf 6241624093)) (lf 12819308727) (lf 7315497035) (lf 66527500738633)) (node (node (lf 1351717) (lf 3162479) (lf 1351717) (lf 1351717)) (lf 12752216234) (lf 5704933395) (lf 110016382146554406048989228))) (node (node (node (lf 84672462880915) (lf 811059) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361715875) (lf 136351925076026) (lf 129204361715875) (lf 129204361715875)) (lf 141300197630113) (lf 122060489179290)) (node (node (lf 101715094462613) (lf 141303956119745) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 139653278580836) (lf 106114751783081) (lf 106114751783081)) (lf 117661570228418) (lf 53332622835744)) (node (node (lf 3468267126628559306774) (lf 3277107) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524279136281) (lf 5436465223) (lf 136904835670185)) (node (node (lf 125906229436579) (lf 119856968712216) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311925) (lf 50583239688212) (lf 139104127590573))) (node (node (node (lf 117108257235091) (lf 16711884985) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 117661166649416) (lf 4094009381) (lf 4094009381)) (lf 6644392003) (lf 68725718556701)) (node (node (lf 7969822190145161576584) (lf 3178761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959873587) (lf 119310502109321) (lf 7181475939)) (node (node (lf 35736342732825) (lf 3195205) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719529) (lf 16040714443) (lf 58830516477995)) (node (node (lf 96218610196643) (lf 119858042454056) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 14967054551) (lf 13503584176538449985582))))) (node (node (node (node (node (lf 141841429446674) (lf 140203907735727) (lf 141841429446674) (lf 141841429446674)) (node (lf 100066833784994) (lf 131952670539816) (lf 100066833784994) (lf 100066833784994)) (lf 69823216705583) (lf 14967038103)) (node (node (lf 117108525703317) (lf 68726792364093) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 131954818023496) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 53332690034775)) (node (node (lf 50031738740763) (lf 3244301) (lf 50031738740763) (lf 50031738740763)) (lf 92484965266054652776169490) (lf 8560226109437932765320) (lf 13060772240729089523746)) (node (node (lf 10625756950164884652056) (lf 3211591) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288703129) (lf 1712209) (lf 495454789460115498))) (node (node (node (lf 630829) (lf 508967238012370992) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 136351522422836) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 10256632915856673923090) (lf 69826371108926) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 105784551419033653416149022)) (node (node (lf 981886983952621714) (lf 3211543) (lf 981886983952621714) (lf 981886983952621714)) (lf 12349513876) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 2885984291) (lf 3342685) (lf 2885984291) (lf 2885984291)) (lf 34638710399003) (lf 123709085556937) (lf 59930565189709))) (node (node (node (lf 1812111379) (lf 141303419314385) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 139650191573046) (lf 58827831894059) (lf 58827831894059)) (lf 292768064666533920) (lf 423388948615282762)) (node (node (lf 1253401) (lf 141304358904033) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 1835104) (lf 35737416605737) (lf 35737416605737)) (lf 47834057990211) (lf 9371954918371161194654)) (node (node (lf 1302559) (lf 3211559) (lf 1302559) (lf 1302559)) (lf 855785096552431766) (lf 7315497029) (lf 62129453998121)) (node (node (lf 55528357437477) (lf 3252619) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026805) (lf 6107586579) (lf 139104127639781))) (node (node (node (lf 46731190509587) (lf 2039991) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064430763) (lf 117660629778496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 119309428007063) (lf 9482770504547611443392) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 2080894) (lf 132504104607917) (lf 132504104607917)) (lf 468418346611163204) (lf 123710025113761)) (node (node (lf 10671579287) (lf 3309881) (lf 10671579287) (lf 10671579287)) (lf 66524279119913) (lf 7449731147) (lf 1117024664621220008)) (node (node (lf 810742502202319010) (lf 131951596797976) (lf 810742502202319010) (lf 810742502202319010)) (lf 95507501207548606221221916) (lf 118761551593620) (lf 9298226494919463764140)))) (node (node (node (node (lf 13020446866) (lf 1144046262788374702) (lf 13020446866) (lf 13020446866)) (node (lf 26940786647049) (lf 100067638165556) (lf 26940786647049) (lf 26940786647049)) (lf 96111964126363120197550110) (lf 119311441764553)) (node (node (lf 954848893111279762) (lf 68726725247036) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218149) (lf 117661971955796) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 102815008792731) (lf 3162383) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834773) (lf 1663051) (lf 55531981545509)) (node (node (lf 123705863954585) (lf 3195211) (lf 123705863954585) (lf 123705863954585)) (lf 136901614280857) (lf 62127843418185) (lf 131407411765419))) (node (node (node (lf 1679533) (lf 132507192107217) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 105565330604086) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 100615582834835) (lf 17249067199) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 117111747322053) (lf 123710025195679)) (node (node (lf 4093878299) (lf 3195163) (lf 4093878299) (lf 4093878299)) (lf 1499191) (lf 129207314768067) (lf 1062977070777794724)) (node (node (lf 3422871587) (lf 3318163) (lf 3422871587) (lf 3422871587)) (lf 2287666513556575436826) (lf 1008921229322191048) (lf 68727060930661))) (node (node (node (lf 3422740499) (lf 9445818464107210014928) (lf 3422740499) (lf 3422740499)) (node (lf 96218878664867) (lf 117660227125306) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389089) (lf 423388398255423514)) (node (node (lf 18143619751945) (lf 141304224751841) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 138553498501216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 113812943986883) (lf 1843297)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (lf 31339772813337) (lf 15906480331) (lf 132506789388457)) (node (node (lf 10773348923201055662114) (lf 98966247473176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 33539064504365) (lf 51132995624981) (lf 139104127639725))) (node (node (node (lf 46732801155093) (lf 139654621479094) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703019) (lf 1572928) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 101715094446217) (lf 3195139) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080969475564880044) (lf 139653681234026) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 128106595147973) (lf 141302345441441)) (node (node (lf 14966579351) (lf 3277117) (lf 14966579351) (lf 14966579351)) (lf 66524816023577) (lf 4058707078566841499718) (lf 61030211084363)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 52232641470487) (lf 62129856929871)))) (node (node (node (node (lf 145140366901257) (lf 1974385) (lf 145140366901257) (lf 145140366901257)) (node (lf 3837174995301750325256) (lf 116560312827956) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691405487) (lf 136904298930391)) (node (node (lf 30238247673875) (lf 17181941996) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 1736788) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 69825498701855)) (node (node (lf 120409073885339) (lf 3293455) (lf 120409073885339) (lf 120409073885339)) (lf 33538661720085) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 123708011454621) (lf 3211601) (lf 123708011454621) (lf 123708011454621)) (lf 136901614182553) (lf 12396716465226540220488) (lf 129758144315562))) (node (node (node (lf 647215) (lf 132507192074417) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588483047582) (lf 9150593986187843141784)) (node (node (lf 118209782161559) (lf 17114718431) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (lf 954875284611965122) (lf 140202833862815)) (node (node (lf 6241394717) (lf 3211553) (lf 6241394717) (lf 6241394717)) (lf 279253966913945622) (lf 1679437) (lf 66528037642341)) (node (node (lf 11476967587) (lf 3342691) (lf 11476967587) (lf 11476967587)) (lf 270248416591036442) (lf 5839167571) (lf 68727060930605))) (node (node (node (lf 10134659219) (lf 9445818464106941382832) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 1523770) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744801) (lf 14899962010)) (node (node (lf 252219172996677640) (lf 141304224555201) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 97318524526761) (lf 131956697071716) (lf 97318524526761) (lf 97318524526761)) (lf 113263121064130) (lf 53332555735073)) (node (node (lf 4228112407) (lf 3178801) (lf 4228112407) (lf 4228112407)) (lf 66524816023607) (lf 1062963875027697860) (lf 136905372803273)) (node (node (lf 125905424130211) (lf 109961363914776) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860061) (lf 50583239802900) (lf 139104396091597))) (node (node (node (lf 10182981059645553156114) (lf 17249018041) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 5570617411) (lf 68725987057741)) (node (node (lf 7969714099905612644488) (lf 3293443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 119311039013061) (lf 1153045214564843680)) (node (node (lf 35736342749209) (lf 3277119) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719541) (lf 16040730831) (lf 59930564976683)) (node (node (lf 30239724199971) (lf 109962437656616) (lf 30239724199971) (lf 30239724199971)) (lf 35738356211759) (lf 51682885648406) (lf 69826438324303)))) (node (node (node (node (lf 13423018121) (lf 62129856716849) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372703) (lf 136904298930389)) (node (node (lf 47832447000599) (lf 69826438225983) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 11953940561512800755778) (lf 69825364451407)) (node (node (lf 120409073868947) (lf 3227925) (lf 120409073868947) (lf 120409073868947)) (lf 270245118056103956) (lf 120410416455883) (lf 486444291670442020)) (node (node (lf 1008911880453079196) (lf 3277139) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9150418326558640242840) (lf 132505178595533) (lf 68727060930667))) (node (node (node (lf 1695919) (lf 132507057856689) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 128655075131446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260897) (lf 52233044189211)) (node (node (lf 963857191877664914) (lf 141304359002361) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737416622125) (lf 136354072559706) (lf 35737416622125) (lf 35737416622125)) (lf 1026937276964864197) (lf 140202699612367)) (node (node (lf 10805813403) (lf 3178789) (lf 10805813403) (lf 10805813403)) (lf 12416639143) (lf 5436448837) (lf 66527500738601)) (node (node (lf 29139809902627) (lf 3211631) (lf 29139809902627) (lf 29139809902627)) (lf 12752216218) (lf 6107619411) (lf 132507057873125))) (node (node (node (lf 1220629) (lf 679987) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 138550948364346) (lf 129205167055019) (lf 129205167055019)) (lf 869299194036617376) (lf 53332555817045)) (node (node (lf 119307280507029) (lf 141303419248833) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 1917034) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 53332488618016)) (node (node (lf 10805829787) (lf 3309875) (lf 10805829787) (lf 10805829787)) (lf 35737953542185) (lf 6376005711) (lf 1117024664621449416)) (node (node (lf 99517413531813) (lf 123155503644696) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311917) (lf 119311307415701) (lf 9298240007368016167116))) (node (node (node (lf 99516339626131) (lf 141303956185273) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (lf 3615931174303144902723) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161560200) (lf 3211529) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405347) (lf 128106595131529) (lf 6778806339)) (node (node (lf 53328528777241) (lf 3227973) (lf 53328528777241) (lf 53328528777241)) (lf 106115288719513) (lf 14966972615) (lf 495455339820105802)) (node (node (lf 100616656707747) (lf 123156577386536) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 14564384967) (lf 140203907735787))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a695c1b703d934a600d80f49a4f05d422f4d25965a2262691c561105134860dc83bc9a3f006c31780fc9a3b198c4444d1b813e276268cc2870779345e2d386f296632cc401c4d1584c20ef2689cd0d08bd344634288a09a1f129c3954d0d82be04fc0ce4d0b832204740b94d09827e0efa683c4890b0e1412682c52b090d340e2df8a909a03237c2d6885699ff078c1924cfd89621caa67dc095068d2ee63cd87928fc31f545dc47df8fbe00bc3f049859392261267cc71b0e421bfc24e4cf785fa10141d94cf5964e228c679c3f5145d33c6016802b0fc533be04f85fa99db19e444681350db533ae2068ce98d4a2292673c2b304c933962ae85f499c729641e68a7099c3154c2d74cdf85fa33761f7833499b7075c3964cd985be201c42b4cd78b722d1a66ac2f705ea28b2669c6110bc9334637e8ade921f27244874ccf890614ca4dec9c91379333601c80a7122a27044954ccb85ee0c62664c49909cd331e3d28888998b0b344144cc39812228a660c39108bd32fe1f688a2997b1fac4514cbb8b7e1a1c2fa4cb98d1631ea65bc69b18c932d6272821899671a1c63d4cb18e9a2ed2657c68b114132b61fa88a299570bdc18d4ca98e9a2162653c6fd0e35244e48980389637001c0fa8b1a994b1f446284ca3812a17da650c5bf0d0e17da64fc7af0e3132762df8c6c99371e6c3964c9987a6223264bc8b70f21325604a805c99271ebc4444c9190261e42647c2f50631323602f8c849917020c1954c89887e1b6a643c39b01120e82642c4890bcd320e42a8c818fd6228263fc79b0e312de65bc803898fb01bc18e4c7b8b261b6263cc1c9063131de1f688a498eb0f1c1d940e781e2039c02e4c7383061b6a638c1c9064131be2db85f698db027c2fb4c6b859a208a634c7eb10a5319e2db85d498cb1fb44504c638dfa1e7438d4c618932176262fc73d16e531762db85d698b705e436e4c5985fa315e2db886098ab14cc3294c538a661972628c8c11125313e34888a0989b164c4144c4b81120caa624c4970e31311e2e088ea988b1a143294c4387de0cda620c30510c130fe3398888987b1e6c44c4c3b8cea30e62dd85bd166d30de37e87a709361c6261ac7a5111530ce466889298630bf44304c2f87f60cd2616c6fd0f3a1cdc38c4c2b800e251c477c9cb11dd30a60c08b3f967e00e2613c4c10bf1309613e82770895308e2c9882098430bd419b4c1f8f0e1e0429e8516983b05ec1fc8448983701ac18d4b9380de2e4a60cc3c7088d305e1b182f7078e0c6260ac6850cad240e481802898271a1437b47158e2a1762608c79f1111303e2db8c0d80de175a605c73d180523b61f683bc91d723b44754c0987da1192603c3dd11193016037831a9807126438c4c0180721fec48b89af138526364e4898c97ff120c2a684bc97fb235444a4bb38b562eca5fdc5530aa21caa5fcc36517ef004c06b4bf595061d045014bf38afa15c442b4bf1900a168c42b4bef8722066407e4bed8c561be25f5c68511492fa635886f097cf0adc11e4be590b22f8e156884e97c307f411d4bdf8f361caa5eec6870db52f6e25985ea97b307bc19a4bd7880a2e7a5eac3fb11452f4e3cd882497a31a445e7c3fb11492f361668218979700e42078915138225da5e4c1e30e9e1cb24b5c9cb12d5225e3e08896978f078c3a787bf0e592eae2af8baa97070e145c14bc585ba117a4d8c38505d2117a48cc9b111f700e447d891897870f4c1d94bc18b261b725dfc5bf0d0e19225dec85f0bb12eee08f83c497731f4c0184bb78f36222a5dac4b30e552ece3e98858975310541df47d78fae2ea25d8c42b077d2ebe15a8040975b1a5436e8bab8ac222825d4c7d900612e9e25785e0925b27244964ba582e210da5d1c8a50ada228a5d0c039021a2444497c9cb125d2e7e34888a4973b14742434b9b8bea15ac4504b998fe622825cbc2e908cd2e5640285a510a92e4e2db85d897230f344464b8f8d7214b432e4b8d895217825c5c7dd00612e2617a831c970f106c1df4b858d1622925c1c2e908d12e061c2832496ff12cc2f04b7d8cc622325bdc9c712912de64898989938e26225bbc8d31125254e49989c112a52dd617b83d306312dce24c871c96e316e44304b6f88de14e428b849f16db26344e4897a96d71cc439685550faa00c25b4c7310e5a155425b4b6784c21e625b2c6fd0f3a1e025b1c6fd0f4a1dfa5b0c7a516452d7e018851f00812d762a7828900612d6e2a7865a96b315f43294b5793be01bc50e4b559636001a5a9c3bb0cb92d4602f85d6969f06f43994b4d877e05c432b4b4b823e195a5a4c09f066d2d1e24c85d4966b001c0e58b34968b10b41e24b438a9e00c25a0c2b503752cfe4888b3d805223c6478890491d723ac0034b3b8a5e1e5a59cc071166f001c59ac02911d627244814b338e6e1c6a598c90f13922652597c28907792cb63e787cd00612cae2968b298d7e194a593c40511452c963d78b2387ba222a590c49914fd2c7e2678b1d8a52121a58dc03911de272c4884b19922200e258bc4830f212c561c180fc962702242f34b1189662c3e0f18730960f2c1c5814b0d86c628ba583cb05160e078c585ca2f16130db44f84b07960a0d6c1ab81e313e92c161a4832516072c045178363141d2c061a8835714252bfe5718ad30e6e2b8257ec1410061) (ReplayFast.packedGroup 6 0x174618e885b0ba21c7275ec1bf038a30e275dc65f0b72303275cc5bb0b7a23aa75bc6711d2d3ad605b80f89d6739e45094eb18b8e23ca757c46d09993ab673c89f49d5721945044ea98e922a02753c86d1475323638e8c8d06393a964368a369d471c0c2e288609d43061436f4e9f878e0c6a74ec1810db53a6e30985e09d33198474bc58d0db13a560ba84649d2706f43964e918e621cac14781e697f72fec2d74e8f941239dc5784e8d859a1112745c3cf1d13071418c4e878432085c0d281fa9d0b2ba42c98a849d0726344814e819532319454d4e1f8cbe303470f4e7f893e01cc49189829cfb197c2eb4e7b90ce37245224e7987ea229273bc2cd06be111273ac395110539ce48f89309ce3101419b4e6f98da2902736c74b0e5939ae3f68cae9cd31d141668c4c9ccf12b42434e658f462cf2731c71b16321e9c59e4e618812101c59f4e5f8b7e218272ec3f5173d396e0848b369cb3247c4834e57912a2b9272ac6fd10c1394e24f8e51800e260a270c4790aba1754270853f1c89387670e810a9c9f23cc4984e4d82960134095810a9c97124c2644e498e0238c2723c5631c8b127c4bd8e43930a1322720c4e10db138fe2038ccc9c7b24a44894e3b90ce28ea71cc86713e138de4338a389c6b0614719c8f9127538c62b184c9000e262a717c867146d38b63388e2b89361752714c687149d389e50d8687143138965498a910d0e2a3a711c687158d388649a81849c3f16e432f86d90db62eac484893b030a04ac3244e1d925e2c6270dc91d00e5386636d8bad0ce22cfa70bce1706da0d8c4f74e1793ea0d9c5094e159c2a0d6c1b38a0e9c2b27bc1a889f0938f0f1c4e34e119c22384c55a869b1549384e3458691154538465688ab30d0e2b0a707c2fd0669383612987949c172b343318abe9c1315d42bf850a9c0f0fbc1e684449c0b2b3457889e90db61b640bf8e0382f238062c8858b167d37fe52c8a7107de0eca6fec4f709f6214a6fdc08b064d37e66fc89f106e227426fcc35d06b627326fbca3f0f4a28ea6fac371002608626f9cad10cc62b0a6f8c165033937be3f08031096a1cca6f6c2b3056e06ea6f5ca4314ba372457c4de984c235cc3c94de79ae61e426f2c5e50bd2129431b4de3807e15ec3cc89b304c537862bf857b090d377e0b780c29bbb15fc26e4dcd99e637326edc3f5080a28ba679c8a51b9233ca6e9cdd31bb32bbc3d28adc9baf37245208c65147d37560b581209ba72bbc6e58adc9ba333446e7c7a50e3137365248bcf1459372e37e87189b7736ec57487a515ad372620288a49b8f160c40986c780761b2a361c6c7007a1b0a6e2c83310761e426e1c4af0a09370639d874515b136fe0f983389b7b36f44f88355139936f61b5835313a136ee3cf87af15a936e604385e49b6f12b429785e90f2226cc32d87c915f936d61578040933f267c444888b07a628743318a1a9b670bb41468db1850a1e4a6d7c4830952369a6d4c02d024117c62f883389b4f1e444d987e8934706dc4d149cb83922dd24e4c52f0a4e12e42f0499f933e22224e3c2f706be31e24e0c3ef06a611124dbc4ad136b14bc24349b38f220a243cc49af83060dac22549a3850e079a4cfca530cc629424cec2f51b5125e61538da6805325e4014400792f2001a491c979124500e64d7803891ef26bc47b493d935e24f2484c9c1121123e64e088f891eb270447a48f3938e23ca4b1c9c712c5250e4e389429253271c494491f938e247a480c9c712011c1e4e58706922b272c48a498f9396268a4b9c9cb131d253e4e5894e9283272c4a0491d939624724afc9c912e525364e4894c924b2724492470793661c1a4aec9b70e0d245e4da87068b93267c2e44915933a1722183c95d060d24364af83068073245c01c4909922a00e2014c90d0051241e483802891f32424014400791f2001a47bc8f7000d23d647a800691e723cc0034d31872e34c268fc3971a3d34ae1438d2a9b5b0e241924dab870a33fa667c54d199d36a642e82ff039a1c6a6d3c28505dd36960c18361088d368e5c28a929b43006c07e4d9f8fda228a6cec52d0ca5366e2cd85049b331bdc37881990c69365e29687909b2b160c2ba88569b2721442bb88589b23006c2854d8f8a5a16126c6c34f1691362e20588a29b13045c32b4d87803603fa6bfc78d0cb5358634d8a90922304fc23149059aca1fdc01c8911139624146bf8d609b0b1e444298d838ae236062a585ae9aff1eb43d580289afb1f243c8854d0e5535ee3e388989af305ac1df4d778b7e2a3a6bac06101a135ce3e187c5006135c612c83bc9adf04ec446490f921e00e26b6c28904c935ae2c386dc9ad31ffc3e185270f21359e27584ed08da12826b2c6791ac70f944464d61911622241f283e30cee00a26afc2a505460cd26aec40d1ab71a5c4524d5980d60f9418d4d5787ca354c4464d55857a349a6a9c13b0635242e01489af1215354634d8d4f8b7e17d26a6c85b0e31352e3cd87329a931e7c4454d478cc62a426a2c6ed10b1350e428855310ad35060cb846491df23bc0034981935e260269fc663182123c6167802911e2256269ec029093a241c4bfc9c712fd34ee14c8297066934e612f83bc9a6f017c18d4949938e25240fc4d3590be31b2699c99712fb272c4be4d318eba18bc4414d2f8f3a2a62696c0590282)) (q (ReplayFast.packedGroup 6 0x17a448384b3123e0ecc5468f65008e05440a48075002603523bbcf4b1d562b4472b8aa1141a3e6c57c863b07a632646b2888b0cee1dda7d0c157029a03527cfc15b0d1e2c623bbc2f719963a2c18d81bf1216017c4aa8cd30bca17a455986270c4612244f68a8d00c23dc42e084c30eee0edc7cec1531ec91dde14e824d1ef61ddc23f4f9b87a632646b2888b0cee0f4c5508ed315ba0bdc6658e8b063606fc483890b00be247c4aa85e9091212cc54687491f2e01d47b8801309d211e423b88609f2f011c02583b710c20a747bd4eab9e9618ec72b8eab13fe3e5c7cc834d06ce3e567ca8a389f330bdc1e98c99111615247458f9102620eca7cbc40514723e341b38f9590ce2b327c9c2f707a6326444585491d1635647c8c67f11f226927c6c3d305ee32644458d531f07152433f89a71d1600a2755ce571f063e3478988a50d2227ec7a98eaa9e27229434a86971aca0f4c64c888b0cee0bdc66583b1114609fc7894f8d9f120d341b38f8d11493e3e0dd803b04113e363488f4d1e393e2e4528f5b9aca3d6a7c4c63b1f113d6e34a8697193219dc7458b3d1eb62c6272cce5900e93e2617b83d3193235941d988a50cee1a5c7b24f839f06280a74bc6771d2d029e2fd85f500a2029a495c3f5080e102417b83d31f1232646b2888b19960c6c33b827f00c224ac59e88f91206242c4508b19126625344dc89050fe604343de83b7038609327c4c3d3193235944458ccb0cee09fc7bf4f839f0610147954f8780ea3e1602285c30bed3dfe59e8f7f16313e0e72b8f4b1eea3d7e1a4836706ca3d7c54e4f61838a0c7a6dbca9d15b23ddc6db808700fa17843c9800f096a095c0184f5f880a290c4f48f1b07ea101c20483ed0c760bdc1e98ced1ebe326444588a11ec219dc3cd87eb120a2cf457582750f760edc56c8101021a36dc32b865b00861e4c2bd800f037209741a380b300813e0620286911e993dfe34a8eff175619dc7bece350db93dee3ba824c9e57219c51e4d758a4e16ba495c407080a102417b86950d221b4c4848b19126624ac59e8275076e04347958d749ef312cc3974f778bca2a727bac63b1ee7326433b8d65080e102417b83d319963a2c7b281bf167a242c1db8b1912aa1a54126890511413dc66658e8b1edf06fc59b4f6d9d162cf27b5c5c3009a17da7b4c3f5080e10247458b3d16321a547af4f67895a17827b2c2f71d160c6c47c80471266043269bcd370bc93d8e00080050b913d7e49b8f5f16313d86499892d121224d434a8f5f9756061436e4f4b9cae3d2c7a28ad09ebb053436d4f4b9cae3d2c7a28f569eb7228c17b83d3053e0ec271bc34d1c6d3d664878c990cf619f474589029eaf0bdc1e9888b0762228c3cd877104821fac3c98ac89eab1dec1264f539e0238527a5ce57080a3d2c7a28e3697371a8c5cd4f518ad617d271cc4051c713d3e43389d09e9b219c4328a349e973d2c7a289fe9e97101c204863b1e8a2b347a4c36705ee0f4c64c888b1d7e332c770831b0a9206fc03485cf1206241c4798861125a2534381810d1e8f09341db4f458ce6326277fc6951dfd3ce64878f3916313d0e70086d89e83288c3f68a249e7f01b406b4f3d921e2c647608f2d0bae175424d84931206019c4774f3b921e2c647608f3b1e5a175a79dc06d00c63ce6481848f11dd3cde4b98b189e6b1c0437f88ee9e671a446374f3195961fb45644f2f9d823034796c5bb0b7a23ba795c04d01553ca60dc82629c7f102471f4f27862e305a786ce8b1dc206fc18b8f0d0812101c44f8e189e4b0f1c6d24f238b6e2aca790ca7907de291a780c69110da27ea70ccf01030a3862108c2f7063a01bc0348e8b1dc2228c45286970d2a3c84785890f163223f449a8957120624bc7608185021a1b7c1dc858d0b2206b400b82d304213c8614d829f054608441dc8213021a1d244988901002d3c7e7818a42848b09141db4f1d94863c6e3488f029e3312643a085d510b62dca78bc29b0546084a789c29f167d245e43085d908e6245a18bc8a50d2a1a5c4518ee1037e0bdc78981c5037e072417b86711d823af44858b1910c21fe414f891708e60ec418b85d89e273c2478985bb0baa3c5623988609e2723d447989331226043414f83b89e0b070c77082f71e123c4c18b8f049e27175c2ee8eb90936240a788c10107653c3e4878b1912063b0424d85dc9e1b3b8445088a30d2e1a542038f0b921e244c58c89031d82123c4798f098b7a01a42eb448f8b76123c2ea4f0785ee0c6c0348e3d866e357c71e80a89e0b0ecc76783b09e0721b45574f01926a24dc4878ec11dff2eac36c4efd8766040432b4efb89321c824a9c10d12a6093277cc86515593bde56b87ed15a93bd653887ed14e53bce37e8aaa9de3219c6ed4eef90ca299a776c82310420b0c7004eeb8d223ba643289fa9dcf095c3c94ee5878e3b8e0bd84469dc30bdc1e88edf80e20c6a48ac91510c13b7600982169db71e0429e87869db324bc4a7824d076e011c0864ed78f961cca76ac01309d9398e37e87f91cc504ae17b83f5078e04aa769c1c919953b460e487209cf739ec348886515613b3e14f8ba082570c6c1d984451b4a111c023812b05823b3603a891f12253b2e2bd8cce9d931bfc28c4ec78ff2228a762c7ed164d3b0e15e88269d8319d43388b3c9d7f0d9c745c2f71d15) (ReplayFast.packedGroup 6 0x40434886950d2e0bdc0328f5313f62734436861313e217942f08b271abe33dc043854d12120f1c1e883cf006224ec44c87d91f6e281a032c3671d7e1a5434b85cb05ee04ac03288a307660ee41e8829f1132242449d8fb715c2386646a87d10f8229b453881c90e7e398a032c6910d2a1a5c2028407113e3ec4484893b00ca28bc702c86d14cd01964a7850f05ee23545d08fb707a2332c18d83b7037e019412688ef0e0630f43bf4ba1948226b64368aac84230844563491785ee0c6c1d983b100d2055476746619f623c942a08b3c848b101c20284091f6238fc79c891312122cf40028989135a1a9c2db85f90baa125426442118eee091410888a50812101c1fa866113fa27e42dc8e1e8cc322941fa8407081222847de8365122e2a7c54e8a9114ca235475f8a9b0fe6306c7d88b3d1c02198436c49179d76381455f86750ce2245a18bc8a5080e102445087f3121224ec1fa82f71e0238841e8831a84231a2c34b869513fa2b045488abf062e3afc7dc8211080e0fd47d8890914d23b0449d88d5030a2af470086de848b1ddc1228ba1140622941fa84070812228470c83651d422a7c54e8a651d7e235454d8e810e8a1fcc60d8b19167a15242a28d7b1da22a52750c365114a0fd42038409114219d4338891715ee29d446a8af10fe63a8248bc06f06ca2294203840911420bdc75f831d039206fc7df890b0fee3af448b4e199c322a5a6a9c3d11aa53c060c28e010db9386633a8ae3114a0fd420384091d7e38625d0c2f70d0a2e844fc865702021a5434b8f0111460ee41d98273053e3c1e7608b189e03101478089f097431b4434a86970d0a0bdc5d083651e0e2a7c54e8ebf0256195c53281011836235454d87451e4a228c1dc87eb0fda1fd41208a991632253c59e8793049a15143e381bf03661c7454a4f25913e3ec44108f0d8a922cf2783c3650d2a1a5c31d831715ee3c1c4518f2514ea235457887f51d433a8458c4f0786ca1a547d88ea19d163b025d0c6910d2a1a5c34282f717422a7c54e8a8f06ce3afc095865714ca040446a8a9b10da28cc2028b271c1e357c1dc87ed03e637ae58c894f04992e8631d8deb0d221a5434b8ba115ee290c202834d164e3c1c1e383cf14ea3b0446a8b190fea2bc25d0c695174137ae3488f030d2a18ec5d0cebf1d823ec410842458eee0e8c5d082451b9237ac4f88a331e1a3ed2122c2f70d2e1a543488245141227e44f88e15080a2c9c7848e3d1c1e357c0378c0d16320c740d28f2c848b1a5434b863b05ee3a841b28245153e2a745198ebf080a2c9c0958a6518360cdc7078d5f11aa025c0f98b19153624bc4a787ed021a09341dc42458c760c5c57b8a43080a091459343178d2a1a5c7df8407062d3a8634886950d2e0bdc7508a9f153a28cc1b38405164e04ac5328e3d066e357c46a8001000601140288b1915363c1618e88610fda07243834ea18c762b8c7dc8ea104230d9c79382109d430d9c34a8697080a101c1fa8ddb148a23544878f69148224d42c88ea097430bdc3bb8ba11e0a2294204840707ea3c345058a0913f227d41b4806f11aa281c770831b0db20f3c7004f0d914a0fd4203840906ca381454f8a9d14ca3afc46a8a9b18363d0a702c365114a0fd420384091e1a2bdc53a88d51d16031c7024f1b837e0c72786ceff1f7d3c1631d82f70d2e1a547868a0b141227e41b4806f0bba3b8418d831d09120f1c1e781bd13ea23545038f1b11461fb47828a0514023cbe3e387329e371a5434b8407113e3ec44878e01167a255c2a382cf10493c363488f1b1e19306e17b83d118353c6e31d8f1b062d09167928a7511aa2bc43fa86850d2e1a5458c82451e5d3f067dd83b09e5f0d940378b1905ee0c740df8f2e862f01bc1b282f7062e0c7278dc6970d2a101c7df8f1a848b0bdc1e78c0d0cae3cb408082449f7f01bc1b282f71d7e0c740df8f3a9743280c5d08fbd952e3ed45714fbb84821e4a7dac8a507ea101c2048ebf1f7238625d0c69117423c364368a8e97431ddc7da86911f761a5434b82f71e1a0f1c1af844507660b0431d8f0917413c36348863b10da2abc108c3671e1a08427dacfb50d223eee7818fb986ce3b827dac6911f6a009c4368aaf06ce3da27dac3f5080e1a4434a869710da2ac453388d5121e3ed45564fb79c023a827dace01126a3a827d9c3d5111609d41d84fb18812101c58c4faf8b1213142754fad975615ac2754e7185fa39c23bbc77714413eae45284070812223444486d91dfe0f542a18b3e9f4f0ec41da830502193e563128b7e9ecb0f340c184469be715ac71f47779cae1ddc7b28df319313d963bb8e571f4e3d941b3834d1f2a3d941a687771cae3eac7558e2e9f573d941b38e570eee3ea26a3c6731a8d3ea67058c989ecb1ddc72b8f651f4f27fc7d1ceab13f93d963bb8e571eca267e4cf8fa29f4b21947084fa3956a3e6e1e982f719323e2e1d9863f1149267e1e98ccb037e0bdc18d8e8b1da62ad420384090746267c64c85490cde2cf44858b1912aa26e434f8f971ee23a8c5cc87bc9ee719a464c4f659cae3d2e7a58f8a9c433bfc36d890f026638827a5cf731d57198c64c47779d5628343bb834d06ce291c4338af88eef3d2c7558a0d15a218ec72b87771ec905460a8804d02193d9664c83d305ee0c6c02f8e8b15423b4c56e8d650cee))) (q (q (ReplayFast.packedGroup 6 0x403e1fa8a6f201b235c572500b83921ec418e871b00c23cd25dccbb9105140263fa88a2a00f3fe48018903200b19dc3da8888a00719e4800c3d711193d862c98c7b1d2e1b7433c8f609fff1edc7fec2c910513fee6768e9712053fe61ea8ff78f6e222a7fac29b0546085a7f9c27f11153fc6203840911f639844e283d50ff63fbe3d6888a9fdb0dac0c184489f733ee45104feb8bc23fa62418fe78a9a12e27f2c97d167a071c67c4fe38cae3f8670f85e89fbf0f4c7e74fdd9202241a7edc5910a8e20827ecc70510c13f5e2dc85d49fab1c0c4304fd390c23f4638188f29f9f0bdc69b4fcd89863d6a7e5c18102761b6a7e4c4b31f893f1e02f85e89f8b183c2f04fc3808a02a27dfc6130bc93ef631285e69f7301945734f7b8c1e17925d0cba1030d01960328ac69dd30f4c17b8f80836706cc7bd4ead85ee38e631f83b28eef242c4aa83d305ee3ab2032c77700ca38e45cf8ee89c7301943bb8e389f6b0b3c4144f9d8e5a1ccc3a884b69f030d946024ead96ea3e747564f5b8b8217d23bbc0650eee3ed47c08f2b069a3d6a7dbc86d148139ee2028e7a9f6b3bac0324fad8fea09347d4c90b12a93bbe1a68e7a9dd737247954ead876e06fc1264e7b90ce29023bbc0651cf63bac73d877700ca282c4688eac9cf701943bb8eef1cf53e8e04a8c6e9f1b16dc2fa4f6d80263db2777c8d1119a3bba77cc47909913bbe77c8f750d223bbc7c4c3f51ced3dd645283f514dd3be653983f5173e3be27b6ced509d6122c2664f6986ca306c7b64e77878e39da7b0c179167d3d7e02383b89eaf30f4411499f85ee0f3c7b0492b8af214ca108c2110ca50196032892b133e2a747a28acc933f24ac032899f1f513d2e259874d1e3b1efc395499f92560194504899f069a2b3478e88a50b963d7a4cfcacd14123da47558abe9257019449589ff06ce267c31d8f4b15263d5c20484071e913d2e2e583670c763e32495c92b1e270d9c501492b80ca3d2c7d1863b12563c4a7a5cf4b00c93da67ba8f889ea7268c3cb4f438cea01c462e4f278b221b62792c94d04993af63328ebc8adf2cf44818b1911d61fcc289856e9e0b2bac37e8ad89c671b6c36c814b030a16447194f018b2631ec09b86dc80cb01945634ecf8b1e1e844104ebd820619226f2c6490a76193a032c06515c51dee28c864e80cb01945724317802613a2032c065140508460b5865a80cb084403287771bca0c5c3bb821100ca37943bd4eaf830a2e86484893a8ef722941fa8367080e10246e4877b1ed22e84484893b030a386636e85410db52e865d088a10ad62eb40c28935124a029c70c4de5914a0fd46f28ae111aa29ba752c74900263eb2710c5450db137961b38ebf114222943a28c650fe6306c20384091f62380459e86d90a8a152476a88291da237947528e2115013a963078b7f15a5379660d8fb1167a101c2048e010db215142a48ed105ee3a94757805f1bc93abe18e81bf041e38fc0694ea5955635ec5534e3f813223bc2e0886108f217d26f2cfb1167a14dc06385e91bca38fa18bc367062d3a864368a309d0321b451e4e638a1e1e4270cc86d1c3138fe2448407081238047d886d9167a152476a8e3f09663b445694e3f897238866bd8a849c3f050402c808c9c33299c46a8aac862f3afc45087f3114a0fd42038409062d1dee45283f5080e102417b83d11aa6388418d4317862e24246a9893b1e0101965718ae500ca0da460d86910d2a1a5c345868504220bdc3bb83a30ef627f44fd812b0cae183c08089f71c32228c1dc83b304e60a7c1e38b19007222644fa8b3d12b61e6c46a858d059e281c3a188289c331a5434b840707ea227c01c89f512b6235450385930e862084413827b059d1dee032868b04221ddc75f8e1f11462ae41b48c1b0d0a0bdc1d1812b0cae04041dc83b3078e226414f86850ca6195c34886950d2e1dec58c8e19129e2ab43f68aab049a14bc59681a3122b0454007477b853e1a4434a86970d16172c307877b0fda2c644a7824d000200140d989148ef71dec00987490d221a5434b8b1912262cf44c4858d09d63abc2764e1f9d7e1a2c3bb84051c3e3a947084e1f86d2306c34283a30256227c1fa86910d2a387c5338fb111aa2cf455685910e8a30f44104e1f913e101c20286950d2e183c70f87451f623804776886d167a151c76a8a309c3f0fd4202886d174328bc46a8a408ef7298c46a8a86825717842f286570ca6050402c81210906153470f40658d221a5434b821105ee1ddc0328a0b11c22ac41b3881710da29142028b271abe38f419b803900a201344e1886107721dec3fd406580ca1a4434a86970d16172c17b8777174238444fe89dd10da184c1b38a370bca04ac2028b2700be29a471e8337063a357c46a8001000601440e48b19157a21843f6870697432e8434286570ca61a441d189fb139a184c2f085e509061534043807d0242387e44c803d165a14ca5d0c3671aa63afc342865702021b4434886950d2e172c17b812b1742228c1dc829f11322c6448e894f1c322b843f6824d000206fc03a831c97432e843a28f24974310145d088d514ce21b46ed4d5385ee354a032c6910d2a1a5c34585cb05ee1ddc0328e1113fa2b044368367146e04ac2028b2714d238f419b8d5f11aa0004001804500a22c647828abc80cb2b9434286570ca6) (ReplayFast.packedGroup 6 0x1dde39b8a008adf06ac0e7412b82563ee42b78eeb1396328c3bb834d1e551dde7ac8776993706f464d4ca393963bac1e982f70d9e328c316861f0c2e37cc1b28db713b137ce17b83d31be636de6db86a31f02276a6f9c9d9151e1a6c7c94ca39dd6272c65184051b6e1a8c7a64ca39dd6328c20283651e9e1a1477888dd1f11328e77589cb07a61b3c64c888b1ff21ed46a98f910d3e39824e5ceeb1cf6328c77783d31932222c33d867d1d16242c4dc8df313961ef26f9c2f7133d328e77787778d9e0f4c64c8ead1f3115be0958fb90ade37cc3bb8ca31c723da41b289e90c3218845578a9d0d4a1a8c64c8ff90cfa19ec7d64e398eee3c0c71c4f698eee3e5c781cf691e060d944f486190c422abc54e86a31b6d3da61fa840708121b3c34f869b121e2abc49a86150c32183454489e9206a2a72781c3d305ee3c0c6db86a320313c0e3678a9d0c423e4c4f44ca39be61ddc651834d14863c0c6f98777069a290c342886d155e1a943518abf20160f4c64c888b1ff21ed43d7879f15b22bac7b4867d1f5b2cf48154ca399463eb471cc3d305ee38e464c4fad9be63e5e3678f991eb30f4c17b83b3204e2e8c0aa8f58994737cc3bb8ca29e3f1ebc4104ca387a632644458ff90f5e1e7c5758f1f19462b6278fcabf0d3e3b62651c3f514ea101452186851ed23c7c6514f69953a3ddc32b8b7f1c3e066480a4f038d363c0a7a3c58f10413c7e3518f028eef0f4c17b83671932222c7fc8319204e354c3da879f037e1ddc1d88fad11451dde6a982f707a6240c3bb894d0c7e3d1a6f9c3d305ee1b3c57883671da63afc64c888b1aa6152448589b90f7a1c1c4cfc3b10ee2228a383cc9907a6222c2a483671aa610242038e610d3e3d247c1456f82563ee46f987071e3e22944cf856f06ca27a43108f968adf267c2b78b991ed23ec22b7c3d305ee2a742b790199f022abc30c89e89ed30f4c31089e91ed21ed4445499f86ce267a78fc3d315e20d9c7698ebf1932222c45288a11aa61524730890b0fee26e43de4df3a01640644cfc99f11491c1e0958fb91be61c1c4528405133e0d9c78f499f91421fcc74583d31932222c6a987b51cc11c1e7dc812b1be61c1c1b3836513d20664452870706ce267c7cbca9d11421fcc6dbcc991ff2328e33e867b1cc1267e383836706ca27a41a483d305ee36dc55f85bf11421fcc4cf805f194603e24cfc99f19323b66336866f1cc136de2e5836706ca27a42f2805f010e178418f81c915b212d40188ad9114231943f58aeb0f9636da383c8a50adf3b642df8b75037e3a2c4e588a10fe63ec44a78c65080e102417b83d30636218464c888b0e0e11e46a9866d10363e5c2b74ed991421fcc632840708122dd40df8e8b1f620bdc1e9831b1932354c76c4eb58212040c03a4df395e237cc556903f15360d9c1e982f706363e0402f89e703323ad46e48a409d6b0dfc75a4df386ce0f4c17b903f153616dc18d8f8118de3e142fa88a51b9237cc450503f86ce3f7a7f8c5bf193217d4450813b0cda13147f8412b8256280a81cc2c508893e260cc86f4825704ac7dc903920762bcc7c48a76a07b15c42d8503b919e225281ccdeb15c940de80b8b18a06b01bc1b28ee103122fe2817c73b205d246648c86a6a0671bd437d85750b6140be0e48c629f83319456f4deb91ba2252095c2f70256282c5048a07205e27d41fa83c7114a409c4518ba30fd61fb45028deb14021f1c7e04deb878e0bdc60b83b10766070c0e581551bd540be095902f141540c64ca8594a05f3ee4816c8d7112940ae58c8fb1201140a63ce8820a04f101c8044b8b8fb62e2a812c9d9201b066480650238332188437a502182861bea80ecc6515d5406e24a84e6a02f3cd44304e578432085414b82d2825704ac72b500f8d521bd2806c37f08c53a3e2ca895d8052266a330c79d0e31001e003895c82573ee4330900d11c6402c80d901d201e3a3c3a28e8b0256405a80fc495048b199c2ea412b87ea376c70283f513aa1a1436783a30d3609145348a650c4204aa807d01d2016403c747ca7507ea3a3a807ce8b1836405c3a283f514c6004c275900ea03b402c17b8af114e60fd41e38e8b182e0c6c1d983b11746228c0df8155008e04b414f803912122c64477895512660934751810ca037402c80c8a6f07ea407a80cce7914e5405631086530de614b429385b089d72eac2b484eaa01f227c730858f1042151c76a46619f72403c80688e30cc2402e1b3835f14e9198680a86612016405e80f8a6ea0170fd46ed8a7506ce1d1475f8e0507ea1a1436783a30d36091480c8a688cc34054330901b06ca1a1417b8ba311461fb43fa90170d421a6c80e901f14da2c648058f68a03f0f1c746501d85ee2aa480e861516fd405e1b282f70746407c810901720463e0403783c7063a0724536502394ca271c54a502194d2271c55b501f85ee0e8c55c9017203b2a5c7c083c71af629c280dc7451d1d19861b283f51bb629d43a28ebf1c0a306c1fa868507461a8c34d866114d2303c80cca65202f1874095501585ee1b3c5788a7306ce0fd41e3901506360ecc1d88ba31146111c0998155053e2e8280acaf106ce29cc1e38ed315ae0bdc18d8f8100be2a6c5edc61d17b5404e03785d8848b1a6c3518ee10cc23c2412250118c3a2dfa807d00f11493a3e53a83c71d1d)) (q (ReplayFast.packedGroup 6 0x2c628c8c5ad11be1bea8c7d11d05fe23ca8c6c02913761ef28c5c70d20554626041808b024541be8378656a30f0bd41a583348b2316443389160a30b060433a86daa3072aa419b9181813e278a8bfc2cb167d3d6e2368f5a9a7b21844448d6508e219dc3398d3ca2fb155425c517b8d3622828bcc625011945de31280f6a2eb15342985173896a17a28b8c7eb164d45be1438262a2db050c232516b83d20c928b4c351191d3d262af8f48a2cf23b44515165835a07e28b1c6a507fe229a8b0c6910db1457e4618892966b126c2498b348ad317e42b485f6a2bb083c069515b838e070459b515983860be418e515786fa0d1a8aac09f01a11d060378740a2a718a486b51518eb2220a8a7c0131daa446c274513f82ce02fa417c82f0ded1d063a0913ea29b0f640e583209ad735ac282514b860a0ec20aec10707e605728a4c3e10cde22328a3c6a1114901ae1f2806b064143de87b8204a28b0644233514384c61e4a87bc2b721ed4506231845f1092238289cc5bf227144fe0e48f8110ba2dca89ec48d0dfe1c7289dc5870a0d44e634d85f6a26f2eac2cc50dd8ce6437289ac2c51c01437686e885f181944ce1ff8b3ea2631a6c452512f8ce6319a896c673111944ae2db85f8a253194c893c5830f2144960a6814f1149448e037910ca2430644379511f86f20ca214bc2a1052d06be0d781a506310a5e14b8444a23b0c042de8860a23715742cc51198dbe157c2cb511789162cda88ac4991816216c2ec511390fa0ca2888c4930ba9443e334888ca21b16e433485d6a217164c4134e8987b23a22884c42d0779441e2638c2b985607e2882c3d90632440e13b8444a203060422350ff8ce6301a87ec25f078918163028504a1f7250c0e750f9924e02a287bc2af0f2543d612f8798a1e70ae421b4b4584be2d12878c669180d43be0fa8334a1db0f7422250eb84ca0f0a874c2f506960fe4873c0a5066d3dbe0e28f6ea1cb0f6c76f50e38d4613142fa4c1986960fbc60c50e19186225286fc8a51746246286ec3dd1809436e2df868718d943663489070a1af236c3ab8882a1ab1fb45b250d38fee243a868cbab0b29433e45085670c9d4336206833702b22292865c7b91da2151444450c9808e042a863c3e31fed3ed62a08fb4a18b103404d83369a97352c44450c38d16229432483ed02020efa860c3e9217f23e44b750bd8d72367285dc67b111142e648b8f909d4b18b475250b78ace42d62378516a1671a4c7ae50b1814a17da857c8f912de0f9a856c6c10ca542ae08e8656a15300640694f9980de3e62853c2ad05d93b961f98ee4a14b10246ad50a38fe61a8c45350a1889204d4222509f8a7e1504633509da136111c09b813318b9426e09e813918b942661628d5f1045425e3518b98a12b066437a86f70c5640f2849c3d311154246100841d068d423e0e583d9063142362058d5f1145422e12f8792a1134204444508790c2421638785d8a107174c18e4ca78e7e329a840c8610e16175283fc31d0e2e1772653c1c9194d41f639f81c90e3541ee37f870111d541e616689c0a0ef16dc5a3507580e241ce24d8493166d41c62db8c6ca0df15ec32d506d82ca067a835c6911b9941a63dd83df1121419e30685e4a0cb072c65350638f961f24018506181120c9a82fc02d00561f9a82ec7570a19416e1f683bea0b3045c32d50578b5a142a82ac48109b9414e2d686faa0a31a3c677504f8fd62142826c2890785412e0af86f2a0930efc1e182b11ad9411e0f1872ca08b0b343a28826a0871cec6e54fe58b2a3f944cb5041866e3ba41fc890ea07f222c44483e107be150474750358e3640ae42e83189393179470f89c90cb540960b2819aa03314e424e4b3583862cd280ac3e31fe31eec4454fdf8e020be44304fcf8c1a17827ccc3d306353e4e1c383249f07059c05e4f598ad23d260ad8b189dd30cdc15083389da7170426185f89d7f018417d831a9d5b12bc7e24ea5833203fa383c70707ea10141f68ca31f723a947568a7511be4092756cead080e10247b98f489d4b1c1c7748eac8e0f3ab46518fb90e0e3d6271fc3671da51c1e1fa870714ea2994310861d1d4a2752383c3d3080a0fb440b82f70d9e237c71f901520324094310861d0c1a3afc4eb89db0e0e3264445831b1aa63fc47c14e3f87a60bdc36783651f322a7475f87071f26185464c888b18362dd44508a8f1f0606fc71f4f998c3a2b8c752c36507a6101c2048ebf1932222c60d85491506004c3a48ea5114213ac1e98c991116152475f8e609d4b3a9459f4f5987ea29bc6518fb911be3ab41e983f5080a0fb47cc8fcf1eb240647694fcf9d5a0f4c1b28fcf1da62a527cccca31f72237c756840507da3e6480a90191fbd4096521900d13d140661a4836708c606644f45015a04a28ca5f4c5a517d1402e0c88fad85c201027cccfb919460d9475683d305ee1b3c5ba8e8b063606f402f8f990bca3e4e1b28a9d14f61c1c4508c991f263a9476c4f998e9a2edc3964f97891217827c4c69f11413e060e4831c9ed316ac37d4f5994da28ec80689e09e9b0b9c2324f038b721922756cca31d5a3ee2778c8df20193bbe17388549c7f16fc2fb85f51c7e15ac7d84ead9be62b9273dc19908c538e60fd82d3042537ce46988949b6f234c44b4ca38256280a138c1a704e209324e5c4c90bf1) (ReplayFast.packedGroup 6 0x495a990cad30e7e280a98fc281215d4c76560913115f5474e37e91d2a6370a3c19553198d7e1b04020531795ea0fec5394f2586ae3c9298ac08526270e1c19353118d2216dc3398c4f1aca1b6c6068eff114a44941528eae9f971b647e5895ca61f0fbc792530d965a1e4a417c5230ca520b6416882e817b015c05e4d7982e235e2985c5e50bd2187425c5309837a1c6a983c7970f220acc131530591721e42981c2b104c54c064688894a2a30e4c46d9150a5ff00342958264a5fb149c97dc03125f3044432b52f78dea1bdc30a85b0a55b059c95652f58dea210437952f38286066a978c79f14454bbe0b892ea99931cf466452ed8dfa30d43d28cc70ff21c6c624813d04fa23e459e89a516321a5c350867ea5d705a432b52e9822e0f0a973c2590f254b963ad9296a5c70d7450752e182e24b0296fc3cd221d4b7600d8234a5b70f7c1658444a5b30f8490f8890a5af240c483890f1286267484c52d583321be2792c3cd05fa2e448f88ff91c1e0ecc1d8854902621e7c4818297035a3c92864c64d0c8e055486452d38eb62162968c42525354b3e056800ea33f059c02d919ea59b16c437852cb850a0baa964c6e7032e35cc42a52c78ce6331a962c57f175d4b0e2978527022e047c01891a9001d4b063558040a57f22944508647054a159c60052bd8b5a18a437852bb8eae18a428152b98d0e1b6295bc34b18854ad652a81c913e54ace1a5835f13e14ac624284dca55f296c3d78a54a55b016c09052ab9426283c4e78a111ecb0d541f78f64a1bb2a5c5108ac714de43744f14d479a8e2a4c3348ab4a55316ec0e18b38a54f194c952c5710a9616ca951cbff0ca54a861a582f516914a7e26e929d8a12142c2a884bca537108c0205299803608fa94bc01b04794a5615b8040a3cb351c44444e190b613828cbc3dd232d1c1e18487068257083409550438f3a410a835c43b20d530161b48c0499472274651406586120192832c35523c937463b58dd0901f1ea4832480d901a00fc407518f90ba463a8cbc3e5232d1c1e1068706a5271ce4611412b913a04aa651c3091945019644e8064a37314748dc529185ee3e628d8c6fd23613a261af8e889c6311d47184e4988fa39226f1c5831bc537d63a48df49d631bf4758509186fa424280cc46f20314a3e4318ae6836709d40d94f29855e3ca2910c579244145be0db916e9f07016c7c145738a1215cc286513f80b644fa946c4b30bd14a2e2028e0ea513017c193528783064552942c1dd06494a0e1ee8c8f8696323a940c05f0bb930a60bd8c28a4ff223436d8281224a162293ec061063949ee443831aa4f3333c329527793460ef293ac69118c949ce004808c97331a545cc527180160482937c61b0a1949b659e8f48a4d701bc1a7831aa4d30f3483c5267811249961c58328a4c70fec8c3526191b639d2107cefb041e13b292fc1b703d142fe85f83eaa4bb06f42ee805f0659496e1308792a4b3028c19c52578c4a179292ac05b0cad494e1c586250112361a168c44708960a641685251918a2252927c2f71f8d49360da83249a9b35342ea524b801a12f2924c2f50671491e04d80d4a48b0f7c44552438e02069438d49c5938a1ff2631c73718c549062c587f310413fc61ea8ff0a47f048432b523d870e418291dc2f51b1948e6005808ca46f15242a186dea46b09e416850dd86c24372919c7a50dfa48c638d81bd064948be3318cc6a45b06d40f4522b8f66240a914c7c11131489e43c85e0a44b08fc11e81b503d9488e3458bcea443121426b4b4f8f362d3a90fc137088d48761ee921b85ea0c6a90cc13b1f213f1e7e3831aa42f19bc3368b3c9b5f12b46d7521580120482909c8a52423055c2fb520f87c2483633e888ca4170f7c445827b0895482633d84950ba945fe162917ea40f1cac399822b0ecd481632388890a1e1e6c3c85203a112127a900c3ed197947fe3fa8d8a9fef0f7c7fb51fd84f220a28fdc09d0d4a17da8fcc7b7111609e44114f518ada3d428fbc1dd06552f36009836b179947d63d791cca3e719a47eb51f1879a222a8f7c08f065547b61ef8444a3d7157c2b68820a3d31fb465651e7a10a31f28f2c3fb1691478e2978652a3c30b3422551df8f0647762878652a3b71fb45ea4bbd86d230140378bbc9cfb16e473e51d982f21b6a8ebc27b0889475608f83c2a3a71e9438d51d1923e01ca6b7c3e51ade0c823b7c6470ede22824aec95d0b2d473e3348c10a39b19a444451cb8ce63042758c7391d61472608f865aa38f082c11c41f1858607c410b4f1b85f23c6a8e2c40b0fea229a183c8f5060d470e244872aa38303fc07e805701892f7e2448bdf111146fe1b8801301a546f604485e4a377142c82a850ca3731f2425587910b02121a8dbc415236a05041df51b586ee0c9a8d9c2e910a146c63ce877e8be3217c2f84fe7962e3f9a8d7c00b011d46b61308796938b23ec4e251ab8d2222842fa856b099146a61478b4196820ef28d3c25f077a0ae43c951a5853240228d1c889111a1ed41eb8902a3430e341c7801c9d631e7460146118c2217822e2c5c51d61467e09f8120a33b0c0c4304e1d8c9e191c0a981311c39466e2f48729065546662d6861d0de131263dc8c48a32f0f4c1f1840f12be240a2c4ce970db21b6c2c48135167d46563698446a327228c5d191250536)))) (q (q (q (ReplayFast.packedGroup 6 0x4d46452940aa1f34fcc38e8dd114460724502442ba1f222649a8857b235a1cd424490950856502c3428c76a7c311442268854a6a3425487c906f113210ac08b83bb001a002424487350ca6147c2968571097213ec3ad94090de2237c9f09350a8231e9483e54098912502444c83ed2816503e9fd88a4a817374c57d5409807e21b410481bb27c306f49e2d3f30e3a2b4a215d06f022e00f400686bf1652147c2b884b909f613fc3ad886908564f0e46386f0885710ac018841b033e179464391c11c3e4df60ec8324a1f3425400690f90eae1d2c25d50f9a12a0034a05874d0e9e12dc0178551281e43e435c86ab281143e684a940b281e00343a684b70a9a1544016874f0e4e00fc00483ed091222649f08659278a0eec3f5883303764f0c104841521f21bdc0ba88a315f22bec53c8a2b1c2e4df287cd40d15f22bec87c8aa0a81f1d3435f880527c24f12a05d095001a12f45ff84bb005e15443ad940aa81b4fc4572540b8ca61ae435586bf2813160c01f8899280e1054437540785d6239442a540583760d1443753f1958e2a5c51093dd95524c466449310a78700fc01e83250656023c7c9837b086d425601f93dd20de0eec84a87270ea64fc284ac8992786122484a86850af646b4a01c73527cb4f9457253f5871a485a9f2d3df15c142569ee93e520de045c1dd93c3007e00f400680090ca6147c29684b90062219427d84ff0eba17949fa81d9011a219c4398437212a4ff69fe940195c23f0457353ff95f62ac43488acea7fb4fec57353d9a7b22a9a9fdcac70d222aa29fccaf5155a1a4456553f5807e00f414882f1089a114c20a8dad238202329f2d3dd007e00349f287510e4e1d4c25b854d27e94fde93a8adea7eb196c1dd93f190ce08240dd53e5a786003424484bd17fe12ec2a884ef27e24f92330caf315da198456d53f399a22b4a9f8c6ab0d721a141f6889927df2b9445293e6a7d306ec1a28208a7cf4fbc55953dda78600f49ee872727ce41bc25984b50776045c0dd803126764eac14882e30ecd4f9e9ee872727864fa435c857b27ce196a9f6d3ed15e14fa69ee872727864f849f453c7a78e2bcc57d8ab115da49d456753c7a78e4fbc5cf8ac6a7df2b448978aa0a7db2bac54e91cb15994fae33985d4a7d3195c9f3c86f07760d140dd53e5a35a20342c253e18e4e00fc006886d0ca6195c28f83bb096e06ec3aa8208a7bb41bc1dd93dd0a3e045c9f08030a7a72ab4565869127a54f8e557869115994f7644c93c3091246b432993dd277d4f869e08760a7bf3f046e953dd8d0a0fb439a88a51ba54f6e5768c6315b54f663488ac4a7af19cc56253d5864a0cac1c5808ea7a7229457a53d18dfa1c729e7ca9515322a6c6168a9ca79b2abc9e5caa7155a30b455553c390c64f0a9e3caa5151e2ab48e58aaaa7874f0c39393c720de12cc25a83bb022e1d9c0dd80312793088414853c7a7861c9c35f842b007e4f1c3aa820903760eec32b53c7801a12dc2a68652a78b003425b854d0aa213642c253c38d7e1d843af92a320de12bc1dd811700624f060e98291044206ea9dfd3b915ed4ef6591888914ca4eee3398a6aa76f4edc51353b995e62bb46168adaa76f28945118c2d143d4ed62a08f90a767344432953b185022cfa9d7c0310a4e379a9d6c79325d235ca9d5c2b5086d4ea60b3805b01894d6e572866915714b5646f92d4a1f328ac0d181ef15a243e452381ff1f72298489683dd26b6348287cc67306a20bd47848c670baa177492483351e5a01bc0ab90f8a74f10042018b18a74b078c9d1c38506593da646f8f68a7431ebc38d539f85ba4e7620e8466a5532dcc78485dd255217529cdd06f199e196a9ccc855109e0a9c142874f05d53f9e6f38d731fcd4e5e25185070a96121a9aad35500612fb62d68beca72b184c8de539383be0cb272dc1031cb53a361b68e8ca72327fc3a28acaa71f0474020538d925a042a9c5c3d31a914e2600f8234a70f256c168538583060f7459282d0a707070c47553818dc617829bfc2dd04694df61ee8446a6f70aac42a5379a2060b1c10c4f3f82fa3cfa9bbc2e304cd4dd642b884f051a0baa9b9c943120d4dc6297930698e7198c639536f808a02aa9b6c46b0a314dae3a28a02a23713a488d84eca6d300c425a85e0a6cf0c94047802b03d14d9614582eca6c718842f2536183ba0ca29afc1e506494d76269860aa6b7105453c52fd8d5e4bf29acc2df10a54d5e15482eca1a71fe4869501ba13e406a9aac085064d32263488673111a32245cf53538cd219329a8c03f007a00c4091852d269e0bc43ef8290a69f212441d8290a69b195c329811721db149c0184f0d87ba43b42238b23180e09ec8c981371e194d2e1bc8324a6934d244ea835713a14d261b7835d145d4d1e4f2836f14e1409637d90250de14d161e38bb114ad4ae632f92b8a687075c3985341859a3fb290bc1d506493b6681392171db24cfe3f98f889db310247fc8ed9121e468a90bd0271ff222945d186a1121e2c6490b91a29e4b0fbc792533d84ba010299dc1ff0ecd4ce65c58898a66f211c37a5335878605a4091533383361bca998c8c111294cbe1928c8706554cb64518ba318014cae5108a971406278c9298a82a3af0a048eb510384fa440a617c35305fe07cc617532984aa0ef2993c801264b200c020532380fa) (ReplayFast.packedGroup 6 0x5294a509497292210d4215949b1fd2529aa57d1e3295b2d2c00754aba69a096445c8792a953529421a8bff294f1e5c1dd865aa94b10d4a19842b294205c46f18040a94705c402054a1886a50cc975949f9b3a0102a17d487285e12daa4ed1e3001d526e252800ea933194c32b8fe9289a508aa4bd4330869525651d835d13c150be0179306a7df0ae43c84435913210aca17843527de12b4a3ed39b2843047c00753ef885650bc3938435292a48fc1f6947d27de4b84342949128d6003c02084ab0cb61aac1dd811700620a441739420a7df51f491f93ef086d525601f82b10556333c8e4865b001e045c255944ea7df51f4970923f07da109c9f75493801e5246020857b23914fbe43686850912010435593eea90b4f9c57d547fa392003aa3ed23f085a4b84a3ac6bf00814b865a5946b0ca510d644c942f25c212b4a3e872708560fb4a3a800f191610d4342947ea8c72974575948515ed10d6a17843528fa48fca318727282a0fb4a475475a8fa0fb4a489475247e518ea318438a92351f4a17874f086a48fc39383ed083a52443429415114a298402086ab1f7152462158435083a09aca1792e1096a1c9c329939b28d6045401882e70521523e5738a2115be2b94a46ca5705ee0f4c4cf9092a91722343398a991a922a6aa44ca211946295a970d47d247e4b8421c803f199e0fb4a3a8652a8ff2294530947f15f55086452942115f551d63429474a8432bbc5508af523962b429e3c0e504694b86a3e8435247e50bc39383ed09121074436833d278e50843a692e0a843521c32d8101289a0ca434288a514c22bec5e18a2aa78f194ca43874d28414b861f692e1278d50de52e8af9286e2822a10c3ed0912333c2b8948709f650827a0cf411455521e2a68483096d5216578938b144d520e52f8afb141604ac514548194c251fe5778af5271628aaa3ec435247e50bc39383ed08424e6c080944d06565094a3dccd5144151e652e8a2705ee0ecaa27c291006110d621a8685289e51de1f69475914a2b9aa39ca4f1946286221ad23f289e518c21a547195de1e7c57a544f9176513aa37d413149e31b44e9523f807a333c91f4c7585ee31d2a27c86b0cae194c0b48ccf286b00fc219542fa89e10ac9cd811f28d6194c44c83ed091250d4a17546d91ca21543af546b8906003aa27c899289d51a695a8a10a8b72914a2cca29156248ec4f5544fa8b6513c1f68489285e5162a33d44d2735519637086e310a9518e01f9278a8c3016c05f4ca78f4a329aa2dc8bb28b5517e1c58326a8bb13e42a885aea8b7513ca2cd39b02d25134329854d0906508c25c4b0d961a290c1a58a74961b2c04586542f8d0a50baa2bca6506ae28caa2aca5914aa29746168a5aa8a72b6c57686fd0cc1513e44c944ea8a321b4365544f97fe194c34283ed09121cd445d9350a89b0164a1453eda7da2bda6ddcdbb111536a625d84bf001636a2a18c4f90aa212fa84ac55110a910ae21592ef00824254a269433286151363939442a89729b41ee8a1ea893076414854478eae21542a884b8a863425421592ef0082510c2168ccf0ca61a142449430a85f1cd49a8509588564bbc02082b1175e425439381baa84b50945725095a86600ec84a8009285e13ec2f29429273550be2158ccf001a50bc25c543d9b7650f456d5445911629541e98a1ea86306f41f68735286150d645d8652a12b10ac0069095286a1c9ca1f9443008204740b88655199e149c13084b70f261d344095443856a510612d81baa87f10b42178040a86b425421583ed09122ffc8d6865302e201045d7842d286950f6576879d15e550ee57c943995ba2bbc6168af4a86b096c3428735037606f4a18c8a515ba4f44577504395c2410c56f5095885650c43939095199e50cc020817128664bac020543385720ac43c95095a12a50d40b89432a86f04ac51354358caa0444a19c041175e0ac40dd5431801a12f45ff942f805a4252a04c8df10a9425684a923f82e205a432a509580124252215c42b247e502427d803d001241bca1485e4a85b505404581d9006150a60a08120a81300f4215803f281210e421a800928521c9ca0a942d0d7215ec35585830f2250bc8379405024200ac133542f8ea650aaa16cd9d007a00fc21c800920de0484433886d0056099ca02542b9f72295a9bbc76726760df40dd9377046950a601e842b001a002425c802d024241baa13c1d50375502691f842b007e00f400486bf1656194c837851f024200ac0a0813f04ce5024a11c4fb0bc92f0e17b8bc2a813003425c87272812218ca118766a84b28845e18a56a84706ec43588af044a08842348432a8131d3c9f4c1bb10d6082291fc42b007e00f400683ed0912502439393e90a3e14b42b8857b096e13ec3aa874d247e10e421a886d113250869e386f108ae1bcaa0fc32506560dec979541d8f3e208a91fc86b041248faa0dc5b7154a3d1450c5419953616dc5565417952e4fac5ab85d8a47f00240dd8267005648fa9f4cb2907da12249f486530d721aac2c1879111324f1aa0ac3770649504e52785b714994fa601e842b28120034004874d27d212da9ebd3d715295026215803d17fe002400684bd27d300b484ac1210cb510ae01f909520de0eec21587270e9e4fa2215c899212a00341f684890e6a10ac3ab84b90a9a46b459486530d0a)) (q (ReplayFast.packedGroup 6 0x1aac3af84fb008256245ff80410bca54fcac6d5890a4e55b43c982532ab956263c882b30f2d55ee329949917fd554e1a8836913a153f652a8b2714754a8e35695210ca6195c27d84f917fe1bcc0af9498a28710d4955842b29fa1d7c27d92a32af6554cac4803d00761af40b781651026563c007914315ca23843428793050a11942f280832b19450e01d9142ab1f12bc3428ee70f2600c47948ae50bca022c43791572b1b2b9c5378e7914224abc5915589a55610d4951957b2b12371c6cb86caab134aac21a875f254655ec57188e12b11562e52b8dc91479562627d9553095e10ac2f286b90082562434282532a7e1e4aac4c031010e022c040814300be0104436947b001e55b41568ded08ca06f49a49587863a2882abdd2ab086a1d7c27d84ef09f253cc95186c12aa612bc2f2957b2b0b5604018558383fa06eaac0d563008155f651d957d143d55fe5208a252afb0d4418d557b810255e6020880b2aef55b40075553897a2ffc016802f2aa555d60e981baa2ef45dc07d8391033d55ce01d88132aa95546329852d0bca5264aa895718076204aab5ca5b19322892ab1c80b2ab3094c3c954458236003a9e0c7af21254a8e21a86570ca653f4955875f09f64a8c25785e52aa22bf402c878f2782003a9f6c7af15c11986a1e8660a77350f49dc871928894faea1e848917fe194c35693ed29fe4ee49eb87191b96216c54c93eb159110d6955842b29fa10d4aac9514aa7354e452c554783be0c92a6bc8e30dee057c0cd53df85ba11829e7d093143908ae193822b065510d6a6b84890e6a12f425d943117fe00b427d86530cb6084495684350d561aa4020886f21220804471902507060d1a21ac685279e4efc9f984350ce64f7c56554d7aa8e535caacc4fb0ebd551ea1e84890e6a2ffc32993f30d5a198621a86610e324f5aa8ad5472a29550e2be8ccea5831abc96054fda5561d82a6bd51527361794360944ca89329241fd8a2ca557535c95595432ac608442938bff1fd253f427d9559106e1e3cab5942b28921792ab5c191232151260458083006251240075559aa86558c1088fe909f6149ca7e8bff2556555432b95590bc9558eaa1956b2ac555be1e983b6aac31794aab852d2ac255b699e8792a9af550ca6b956ba9fa1d6c016802f0a9a554ca9055558222046caa754d7a5561d9427784fb2aaa558c1088bff0bca535cab2c6bd10dd535e32b8141255a535aaaad2ab2a861d9427d9555095e179443695632aca1fac419956b0d5e559aab5d52d2acf55a4ab38a56aad329e45338c4f14d5559e6568ae6aacb5544aacc6af2ab250aaab1d5430eca13ecaaa85e52aae14b425793250f264cf4ab0d55d2abf094c020555d8062556e040800eaab3022c041954faa9e00c2aabc6532a8a196aaaac4bd17fe00b401786532aa7196c6ea8009260d4aaeaa187ff08562cac95584f92aa6232445e88550d823eb2aa9d2ab0eb613e427d95430ffe1e443c9852717fe1794aa888ad10aa0a9c96555518cae2bf402c954f9dce003aaa6d44d0655552e5558ac92a3a2e7aaa4c4051465551e9cd85e52a8b05aca265543913254eaaa0c76506f2447c10e83469907237c1708c82aa7f1faca9ec8a115cd54ee24495338e6a54caa9cc405147d54de1ad8a04aa6b3744572553395a62b94a98cdd115bd54bea059529a6a254a4a95ca5f080a2912a94d529080a54aaa96c4fb09f21bc2a95d52b14a954a6a948a3aaa57374452c5529947e37dc6e55527840e09a415d552594aa0fd453655239406295c3838a20aa433fa4329551f94be0fd453b551d94b20fd4538551b85c22152a8ccd0d08c94f0e35693c2aa2f4a8ca8ac653293200f46675513952a2a9c9eb8c66a25b2a648968ac8a5573fa425c87650aa22ca485686530082201c16f8dcf915a215266acae51b9e4aac66a8a572962544c6ff8a3e9b9f4aac5e18a551b9e2962a89d4b1212630d46fb951187de29b2a87d4a5111a331c67152aba5562872a86cae72a17228ca84cae10fda2b7aa83c88915c954161c48326aa071aac2c248b391661612a80c2b105560a42875c42721d553fe9e78c67279951d62169474a9fb1d3c3ad84b89de73bcc55354fb95ca228c4528ba31112223451083e515be53e434b8ac6a9f31eaca7bc7f9167d53d67c1860aa9e71afc4048d8ea9e31ffc3c954efa1f22b4aa76d43304b253ae3c987970a5a204aa74cc071561539e0b68040a9cb28fc3cf8a40a9c7301c53754e184b20a42a6fd0dd15c95376a398ab2a9b7313c52754d990da293aa6bc60b10dd535607b823301f1534e7dc8a60a9a32e4453354c190da5302a67ca9f0b6e2ac2a66cc99144a304451154cb86560c941bd808ea9930bdc60254c7953e319c5585497807a525aa62cc1114b1530e43484d8a9833ee4a5fca4d28261752a5ed40f15cd52eea448ae6a97306ec00754b7949a2a846518a16a96b288464c8a56a9672f5c57d54b187a60f3450954ab80ba003aa52ca55172229b29bdc2b926f5526e46d8eeea92f00fc21c4435a87a10d2a49c86b0865410e501904315a54bbea1e8888886b2224330442b885610d4a5294972866526c25692ef292652b2a54d0210bc9528645d94aaa93710d4a4b9433294a10aca5081712922526ca53c4a7001d526ea508171086a50cca4387910b060102a4bd4a925de) (ReplayFast.packedGroup 6 0x39c2449389290a42f407384350962122465584b30eaa4e24a4295b10e4e50ac192832b0742021403d80310082094cace541f896256c427784fb0e4e195c305805b2b454e260738cab11c656ba655c0e7086a1c9c215941f0ece1964655837d096a4e24470914108c20b7417180311222062ca28d06f00814e263b395a72b524e24007933b267a06ea655d4c1283e039c21a872708561d9c32c934b096a32ac2ef95c12a9e5144893c52d224d553e01e803b02ca05bc0b5881300ba0514aa755c18cae194c296957310da18dc1c1804104020d1c02d800f1bda55b2adbca530d22293a655c5e500be555c29695b70cae1a144368ae31956297c53b8e7915f532ae65595c1281e29bc1fa836314215706515836314f132ae65595bfa81e56f653795bb87ea295a655ca61145652c465555b7aae65132a60c0e711c6507c21a872708561d9c32c84b52b4e56a42d894c10bbe1884a6b86e52b6e0102adcc3631e1956deac48651028a564e01882532b0b0b5c14854d791c6195c37b813f29ad53062f286fb25e603ac03e80d9068e4cec007541f81ce10d4393848909f613e42598755283e5054a5b94832b0a3ee45298673298156163aa8727282a12cca5b84f909f61224ac995850d0a1aa435594dd0b6e56daac2c4f909f6564c25887272a5a1bcc0cb845d00620a44129949ea83f561447186fb0de21abc35486ab283e52dca6e85b70d0a56de63785d9012a017c573868511421fac3c8956d0ca252aaadac695167d56ce6a98f908cb3521c25b942f0f221e5cac4802d0012196401e8812ab6300f4ab986bd0cad56bea9695ad8d5221baad5cdc70ca54e261be80410402424416e80af271156a6ad386af2ae6195aad3c52d0d56194aad1d59d267a003aacec793252a52e2ac9c6af224156164369485a90a503cabc83f514be294c5268c89149d55e65328a7714d644bc53340e79132039aa5fc6570cb61afc66754258762054c08653c9955249e663689e284f7209c13d8820a3c32a4c5528a1d1726277a856ca6f23c2280a6dac3b707660a7412640e781ce1b0421a8db500761c9c85686570a9a044408d95550062003c3c781bb27924fa26dac6c1007a49e227fc6c1007a42b432b854d199e1ffcaaa40e7886a1c9c21584ff096a039c35686571b6a2cacabc941780820454ab180309b6b1ab43298db5289a0404acb886b119650929e3c3dd149136d635688c72b2e25e63ff88bc81cf10d427f84b3096a1c9c2159417165652fc4348c970ece25e49e380411016558cac682dd0f2600c42f28db5022a039a9e3c42b086a1c9c27f84b3282e52fc4358869192e1d9c4bc8b2b018a4f1c32b88b72aed4f1ea2681210bca04fcac2863692f32cac47495790082202cab1958d0f2622f479485e512f21944073c63701ce4f1c02e54bf89fe505c595945d086a1c9c3ff956d0f2652fc32b88ad10aa4e6417382e104c552fe3ff956d122a56046f75417886a13fc25984b50e4e10ac9cd8101289a1794a0b886b10d21d9c31b9425072252fc32988ad122200c41718460a97f1d9c393842b199e00fca5f803102420b8c004826b052152fe393813f2b3a088422f5425865651eca1294bf15c956161c880f50462117a458c8b108c952fe51e8a572b2652c46a48dfea82f10d427f84b30e9e00849cd944d0bca1c9c21594170d761afc31b945d10d622b445b93a910aa56147d694beab0b37bc16d8040a97f04fc195948b873603d2a0bc74f27361c9c3298ccf2b2e21ac01f82092b3a37bc090800904d64d3a836c121005a04fc25b84fb09f21bca27fd06d0d5a10d439386530cae521ca2684fb09fe13e43aa952d0de6232c09f819b255a03ec435832b073541b621a842b091221a48368b2b282e522c258886b192e561445688b70ca255b43c9800f0082558c1538031297e45b4ad1805cab4b2a7c6378ab0ab47377c0c98464ab3301fc19555859656522c25886572b3222aca68d56d122a5612a5fcae515c62c1cacf95a10ce644bca6894beab432b2c5298a6b261e28e2acfca9b146629949878a4cab372a943398a8eab332cac21588bd29bf202c0204c97992e194aa45d4872837562402054178e9a1ffcab6942ea0db10ac21a94df20da1224434872710d6566427d84ff0eaa12c45728ac72916566c6679597007e1afc1048657289a4ea4195959d00620484004826b0522117407b94172826506c1e98a16ab3b333c01f802b022a099c0dd946aab3721ac329865b2aae1a1445693a90656566c0ba86db0ce6221c5269093142d566e23180f7073d5666a4387670ca6196c35f88ad00820b74a6ac46108ca0e44686506d91d2565c434872710d641b427d84ff0eaa53545725597999e550c35f88bca9ab196caab93a906560e6c07d90dca0db521c25b863115ca1d9c329865b2aae00b483692ad0656535486e54df90d210d4393874d0e9e521c25b86310042194c32d9557005a154435f8041255a201c456885505c2067c19580f729bd56569b981ccab2729cc1f78a40aa7f54fc51955918bb204ec2ea4cf3a8de33ccac7cab31542291c83889eca8df51bc5164435913210d2abdc057001d54fe1f78a64a5570e8419352a3aa1222828a1c8ad1125412e3398ac68cb3048499e85830cb110d68a184350d5e548432b84fb09f2412a21ad2ab086a450c951957b0d0a))) (q (q (ReplayFast.packedGroup 6 0x1d5cae954bb81c612ecaee94bb2ba73fa443c9551aaae1792a5dc0e30eba574ca5d95512855574643d8326aaa313ec25d85e52bc612ec25780e309f617940458031010652ecaee95d32aa221940078dc71dcd52ee07184bb0c3e1794aee94bb0eae5742a5dc0e30976187c2f295dd297657467f49556a977038caee95d309121cd43ae94bb29122b7457d8af5141a574451554bb897612bc071861f0bca10ac045803129760e2446e84612bab0a2c19254bb81c612ec30f85e5011646f427c8873204912eeaea80e32bba12ec3ae87572975575607195dd09761d7425e873509122ffc01795d5037a07a40db87972789579e4398892abbb577407187530e9652eeae994baabcb328c51055e3aaae4e6c66795e1807a5132aefd589217a3242aeec0e32bb71c9caecc87b0649575e2028a3cabab555c19555d390c6038aae8c7af1da1573e5698a0314de271c51055cd94de0fbc51e55cb94be294c526912f149d5726ae18a96ab8f566c55855c595e619cc56555c3a0962b92ae0c32b064a0e3c04755bf90d6290aad8caa918ce2a5a859d0b30b1156be52f8afb156229dc72e8aceab5351845725567831a0e7aa7bcc991431518644693c7a9624f1c508512995ca22344448ce30f3e296c5c88a72990721b4ac5465995ce1636a848435ab7a228a071c89901c5039e1208cbd0f25038e07384350e6a196489480e30e9a1d3c641956715c61224437946115ce50ac9ca8df914ae2b9456f8a3d1506280c56389e3080a0bf48018fb31daa2c9c8668ba30b1a53daab3cc83086a038c3a7874d01ce1c9cad49567290e3114ac555678912521ca17956729a556a664180e710dd320e4368c82aacf2bec5508ad10ce641b42ee4c8381ce10d4071874f0cb21c9c64195a92ace56fc57355a98e9e18ec39395a9291f523c57355239096119aa47d523291d56a636785cb282a2b9c57195a32b522b7aad6ca4b07ea298aad4ca57140629bcade89e306da2b941e691f11722111c8eb87ab02fa3e42ad1c6212379320e2448c832b1b2b945548a97225e2b1aa6ecaed15562b248978a98a25b44b45764c83886a038c3a684b70aa2039c89494dd11be366434286ab15ce320c02054dd95ce521c32994678d0a09aeade88a481c7196407380e304d55186a339066a89f542467a542f8d52194a9c4d093144133d667a944911454dde2a08ed49957375c6558a58a55b521c329506d80be0caa81eca491646284222dc4f909de13ec35486f30c16065c956865684d755945734221964e28f2071c86d01c5039697986f481c7039c8948659086a1c9c22d906d29ba12d481e837d0442519c2f2826b11c218dc07180af01ca4e7c9bb800e84d71884a30939a844310d4215872701ce196422d906d29ba12d481e909122ae4e6c110933b001e09ac08a944ea07b2b9ca84942f11421a149c4903d0ca55376a438ae729af54249d9548594b6328c512548194b2328c51152f180b6003a836c45b0ecd11769788a2488b7039c8948659086a1c9c24484fb09f212cc3aa84b1101a5214a0a94b729065374633867329025424450868508b63ee4529445b89f213bc27d842b29ae54b432a86f30b0a41b409f845b08ba010402d8031068e0abc14854d789f213ec667803f0af654b437981970332116c22e8031052209ac00481b9017e0d1aa42c8e3290a1bc434292a329ad3c867908a60aae73b544f1556994be294c3398a4ca25319648945565aa12558651e955f964e295a992c16f264954f61fd8a48a7c74f8c57c54d794c22bec53c947123e152e63cf91f0a64b059c32a4f239e462a82894c03d199e0842655cc6514b5196607384350e4e10ac32c8cab096a42f489494b9264a1e4cab6955f0cae535c85e86cb264a1e4c2fe9560a9af237cab954b9a25210d465590bd01ce1964393956928ba54f2894d129086a32ac25a80e70cb21d3c39394b92aaa5592a5cc03b041208443f5878f2972535aab2d5650cad52e608d94b8a25310d465590bd01ce196439391292ad24c9402087932ada5634007955f0cae017430386caaa7b4c94472953caae755cc77782e72b3b1b9c232557384c6557417094650bc955a685e93252ad1557e48a955f1bdd55a685e956d0f260104007958d054e094c2f294651bde536e08a8656a25310d465590bd096a039c32c874f0e4e21b4894945d29b6559ea0a942aa9b744a447294db2a7b4e643c954db8fd6559aa6bc6570d0a54f2a17d569195a536c52951298d5e195caaa815f106636ce41a86f6995710d432c874d290e50bc3c887971002084499e465981ce32ac21a8727085636cc3b38659096a42f4a6b91292ae62384ac9886f2b3a195c2fe85e5028600c46f882e307221182aced44d1f7e3432ac9d141045e1192ab9d1292ae656b432b5573a89a419c437554f87a62c9c50754d7a252535caa786cb2b4617f402085e52b120204ac680310f1e0ab4148554fa252195cad18041022a564aa6bd5a70b6256b49c4541f810e4d8a9c4c8e329ae18843785129ab6221ba6d9cdb3217b14b48944db3885610d439380e719561d5485e941f11c212c46d993890d96181cad180412b12194402e954f0062566403c8143073e4502aa7c25329830b641484db3807a00ecab988131b6611940b28656a83f039c65595ad2b4e4e2621a80e7283e21ba85ec4350966) (ReplayFast.packedGroup 6 0x122439a826b28154a4e34287352c4e4504949875b28560ddca97562791be1aac7d68464a5271cd43b282e908be0df4a97433f801a002c241865b1baa00ac134813f0422122425384ad067e4a4ab12ca4718da27b2ac6d48518ca5202949c685101a1d9cac680412526588e16e845f044a0aea19fc4ad001a002c241865b1baa00ac134813f04221224ac68041067e5862b10caa115a229e43398b90ac331a14949c26b15cd0cfe3a782e108ca117c41982bb067e081a859c79d0fda4a4a6e7ca17039227e216bc89901c6120c330865b022e084439a82d70d7e1aec356804128ba373c8599585a7d612943af4dcf8e4e129c255803104a2373cac287669b9f201c6e7553b914a4d446329316a9832a6caa08c6715594f9612894c085af42cc07184830cc21a14244873527ca038c24186612166203432d8117042210ac24484a7095a12ac3b3958d0062010416b9618a167038c24186610422196ca9d90b2ac3f290c1fd8a74ac3b29b4b0dcbcf147554ee08b953aac2f080415d553bac2e54eab0cc2512bba0a42b0bc4890e4e12b4255958d00620104128934e96172c2c1ab835b13e9584e02082eb2c1542561539094a8370a9c1de50b381c6120c32d82112166045c215941b094600c41de8251050a582c020541b88561d94b09941b0081585614283bcac271224ac6960b09520b94018561184a20ef2b05c5750b062152a0dc2df212a0ef29a8ca71179e28fa84ac2510566425401850b3822e122439384ad095600c4ac6804104a20b6c1484661842242f4a0d44bb85ba42ca071d3510cc2038c25d842b1132582ca03d40725c1582e43186852802122439a874b0eb253ba9a8c0e308564d44a3fcd7126994d4621580e31a2a52fca3f46618856038c33093512c1651fc21580e3297e4d42b05d1ad0ca24e8aafcd5ed297f19441df547d8d82047c5a29490a6a31984071934d04b24cee21583bc8cc3226433042d1958e29bc1b183ff121e2cfc4ab818105a142ce0fe82ba8cc3038cafc8ecb04221a1433094bf28fa4cec21584890e6a582c3ad83bd04b6010435c86ab28164d44572961127e62b4c45087191ba20a943dd888715562a148598ac8ac23222cb07cad32c1b1e9456f560ba67612ec39a848929dd57e607195f928f958165138aeb15ee29d45b08ad8a9df53bc5724661a6761d7c071947d08561cd4a038ecb0cb6084408b889909120ef412a825b0062010425786b90d5619826e7c2db1b9d57ee40388c92a3557e62159406a97f038ca5f811d28fa10aca0386bf2c094cee44c933aabef5714452533b8e4e51f499d80e30856501c765865b04224ca408b84891bde5634afc5407a652582299dc0e328fa10acafb88990e4e1224afd875526525824765865b0422045c01884b52676501cac6c6b90d56563299dd33b03fa21bc35c8040ac13194c32b854d2c0f045c018560395ce5424b00d5c5114557fe51f83fb14e157ee3b384b12bf657f63429400abf7195c08b9402abef038ca3e8727085652fc08e95f70ca61afcafccd21280d57dea5f81170a9a500aa3ed47d01c557ae12a81baabd340bc4f855dd843a0aea330c66109fd3f467e88912a62f4c5c52055db91be3662ae2ca6f07f628f2aa0d5c5153552ee1ee8d48a88f570c2ea5403a65200c29d1c2610789346668c832a89774e8c43c84bb0bca020c9d18865001e4e8c24480e309762264aed94bb237a10ac2f296012a421a147f48863235a500c0458df1097200bc10886cb007e160c3ac887310f6511c23182eaa97712ec9d1861f0bca020c045842b01c6576cafe9606a747038c44c84bb0912577427d85df2bee3fa425c952123921544a5d87652bd64e8ca36c1d5001d4e8e3b286850e6a0ca49d19265045e18dc35d946d1902502aa5dc42b0976038caee84fb0bbe57dc30695a31fd24724a5d95412bd221baafbc7270655577625d85e50106003c07184bb085622648de85e50116020cafd95dd2bee1534329865b1a1a12bc3b282110aa257e40ea96051652160c4d88325045e51b2aeed5f90e4e57746f755f9abf257faafdc4bb01c610ac2f295fb0106580cb03cfe92a420844355800f2c0b010412d83bcac071794b00c083011657f2affc75f2bfb12bcafb55fb8106022cafcc4b52bef00c4aeed5dd077957d619580f1064957ce3398a988cc3198437e94dcabe319cc6495533837a1c82a89c71d09ff544c56d44bb8912038c21584bb1132472427f95eb2a65579e08e86af0ca913fe071842b0976472439384ff1f3a00b4ae0544195c22a5c56f95c31821501ea20804089ff1c9c071842b0976472444c84892bce1d343a784b7005a00bc2a895f309fe57d4afb958d0ca61ae4a0388151bda003aa03c8e52732501c42a95f1001d57de8e495eaabeb038c21584bb2bce4724393874d096e00b4af984ff285e194c35586af001e010412d81bb040621baaf9cf9323dd13fe27f874d096e154439380e32392194c45b86bf115a003c42a9399008257c615481baabdf1ffc9d755ed8f22562440955e781c610ac25d91c92bce1d9c39384b7005a4f52af5d1ad001d57a63568652abcf1c9c258832b077a0efc57e95dd84aa003a25dc54d17fe1c9c1de83bf0656047c57e825528d5038e07195e70975574e7998aa8a9774c9405f44bb81c612ecaee95d329751b1e01f86c6aba7)) (q (ReplayFast.packedGroup 6 0x856afe82151af2422c7ae8040ac0f0e1c9aa55fd842a53e68458f5d25ab42ac020508b9006422a8dfc61925a93d7629688010f2110fe70f83c4842b2b9c10a874d0e9e038c39a8f5d29f210fc57144bf882e12fa21fd51315ca280c5418aa92a5e1a1445087eb114a172c31d86cf0d561abcad185e10bd201044f1946500be0dc400982e1237e3e8406b809f087d544e184868507462c6c35586af15ca280c5418adf152e2aa402085b705262e6c90488a1114a31bc1f6815721a6246ca8980c72bfa19f459f87ad11160f7c53788df070e13faafecc5d111a04e40228072aa272aa46378157121225dc4898b7b0b6e278c9e483710026103c7438f3f058e2cfaa7ccf5d042a1d343a78ae301c61cd4342951315ca280c5418adf14422aa445088a5054a0fb4afe94f9158d57f634288a10fd622941b385cb0c761b3c35586af0bc217a4020862128ca017c4f182e1237e004c5fc809f1f4210faa89c8a1114a2b7c5728a83152e288455482a50fee16dc637920902ae544c33e8b3f2be70f8c7f7551398ba223403883e3167d3d7610a80e31eba4dde2fe85e09ebb038c3a7874d042a1a1435486b90d7a3d7418483a3163722844528b1b054a1fdc5728a83152e2b1c67695c3187e3adc44686db0f5a2cfc0bd931e9ebb2b8c7ae8ae514062a0c56f8a21158e010414988a1120a22940ab85e10bd2184c02f91bf13c549fe1f1888c9ebb228445282a514422c6c5728a97158e2414ae18f5c9637229445082a515da2a1454c8ac90ce649fc61f421595ce4ddc10a874d01c62c6ca89952f8bc217a40448636aa272b9456f8a2127f62b1c45288a107da1fe4a7cc90507fe29bc2f085e90c6e03c407691409637085407194f916962c6aa7dc1e506552c6e32b8653163617a2a7cc21501c6195c74d80e31fc14dde10a80e30cae2d2c32985e10bd2188470f8b1b8e6607940ee952915f910fe009837115be29bc0be843f1636434c4d0867f0a8a4dda58dc8a311420ff422086a312262dec743443f911a2224140843f11462e8ca7c4215aa2654bc10a8b1b10de10541bb91b7077e0ef419283272282047c0f281dd011e0364132940d855e0d1a58dd40d15cd0856a9795130e9a1d3c39a94fb10da2b9c571830908760e8c5728a0315062b7c54b8a3d158e570c61f835b1aba223477f87ab263e04e409a85d70bba1b7c2dd85bd09ca035c4f18f93037a08540f98b1aa9f72b9ca89874f01c653eaae5c529001d53eeae494faab2714a402054fb8e66268c572888d11120a041de83ed29f554d61df83c305620992a89c74d0e9e038ca9795352bb616aca8996070cad54d6a978b4b0e9e038ca178657022e54d43998ae70cae047408b942f11be49dc1f6841711461fac02085a50a3e56367778030aa5f1d3c071952eab0b2e6c59f552f96961ccc3298657022e54bc4d183bd2af30fb45718e1715ce29bc5108f0d15c954d6399952f83ca077401895298a46003aa8ad12529f1544e4378733082a079493b55118082047432e54ef8f722222a63c1df27a9530640388bca91729d41ee8a26a5430fbc9504ddb9bb63c82a2ec02129153d367a68030a81729046a48a3ea7d71694a814c9fa7e62b945708c9f15a54efe2c28040a6a31ffc58b533b900a010299bc1fd2ae921fe232887f08bd44b65298b9114d543769518af4a12b28f46ae8b3e844f2e4453c40e381c6120c11386529b53297c5588a4518b22a7a66ac61f067d10ae35c86bd0081089e113886301c6120c21586612bf930ce51c8673146522c6af98ac88ed30e2427fc3bd054e118225fc2e108c910ae07184830856089c3ab874b001612fc1138879044e038c241866108561d2ca8a44bf897e00b46ea865a8857089c61982270e961d5c21584bf005e038c241821110c613fc3b488650eb21b2c01f88732c251da611387570e96038c241866108561d6400684bf005e07a424487351b5a53ba215c0e30906196c08b84a9044e219c43186610e9610ac24487350ed2502c3a586850e6a2b4ca9a93508ed300c446d82e710f6118227fc0e3044e13fc24186af0eae1d2c3b48da90cb51da630f955089ff038c35786ab0082089c46c84830cb6045c84a933a844f038c24182270ca50cfe99b86f2844f226411342d786b628ca113c2d701c6120c21587350cc20cfc35d86ad044e13fcac28489095a5304abc94dd2b9652e457244ff8906084435f80410d760034005865b1baa00ac134813f0e6a13fc45893eb094a1da2458c4a70ecd13feb1182dd1161089e19f86ad0d7e517407184830422010435d800d0cc20b5c005865b1baa00ac134813f0252555c235842b09121cd4afd90dd044e12943ad93f32a2613fc66a8a5f153e282c5678ab1298e071c0e08671120623ac1828c5699ab3744671912c844f201c08084890e6a1d9416f93f305760874112822704020cb49d480f519a937fe44387a51bfd4a4ea888a54a1bb1c9c25384ad0e9e0084318886b06564ea4572839b01fa437219fc0e30906196c16b86612aae0844342842b09121cd419f92932a524efca1e940b111622946718dcb2a4954a60058dd5027e00ac342800d091254a40f4943b2b1a32ac1bb832caa531cd4a9488e12b2554a634286ab00820b7422f837d2a5250ea949c4890856038c16b84830422198432d800b1baa04fc19f92930d0a) (ReplayFast.packedGroup 6 0x35ec868805b1d1608541bb83250e4a2262745ce8b00b6523c10a889511ae1d54a84873511321e6c5418ae118462b1aa6ccae915923a144104215842a3a2c2c6548fa1a23a2c10a805b0b1a225446b9481290a3ee4529927529b1502e52d8b271481434674582152ac930563578656842b016c10a8b8b022e3a2c3e39509182a2282745c05b1c0b1f4444c4b1b8d22381202dc05b15cd2c4e33e867b1205087635486150c15016e02d8ae283a31894589405b80b608740e8820383c64d2a0e8ce8b00b6087458d81d104061d9a7bac0af001d080e26f940b15ca590410187eb21a258d4399879103ca07742938031291e003c7ba807f2369523e39981e50fd61e44293803103ba58d43429254a1a31e6c39291f1282a29ba101d6410e6a228c65688a107da101c2048685040643443cd96350e6607940ee93070a4e52360189255a9b6003a101c6852c8229cc1bb948d2c6a080c399834703ba4954007540baa162b949518409080e542426f873515c243443cf8adea1a3222441091eb0a821b4459890d0843b016c58d81d12c8208743aa940b14ad52363928324a817559457282212b1615b444f8a3d0fd60bf47d9940b0f36418c444812921722b843fa8a03152e0d6c33d90cd167d502e17e96350e661e4c3c881e503ba090429383b9001e00c4080807f00ba0c9c04a83491ce144dea848220843b016c58d81d12c821d9cab28a5715ca078c76b87330f921e6c8f8958b14de1a14b2293a480b72c6c0e8805b0eaa5222101d0f7226e080ca75405b9636016c52b940b043a2b92a05d40b05ee288210ed6411636074402d8767291e295c43683ed291a3dd4510837d05ee0f4c8498b4f0f360da4b1a8733037a075c10e831f001e0d1c02f80af012a17a44ed8c6f13b1523634291e31442424c3cd87330ca6195c0eb81e10a4e5234007548f80b62c6c745947b2bae502aa46c1150061502e5108ae507a6424c3cd80e69d172c6c52b434195fa17a202dcb1b03a220341a08e8b14ae542445183ed07ea288457292a314de0bdc1e990930d0a1e6cb2086530cae04041db82410e66075c10e822922ae0aec0b3805b2b9601025a7d093169e2dd2745ca572a122b94aa78b272815325650b835114650d06a46948283a32b9c57196411d1607443df873303ca2c6c0ee93070a4e00c4297874f192a003c08a807f00ba0d041934c95a60e149c64a834926aa37e264ad3070a4e00c42978a57147a003c738811500fe325285cc08b0bd13a2e58d81d10f7e1d3c7458af7144e297417b83d314121c1c073c0e707613a2e58d874f0c76295c7dc86cf15ca280c51083d31932424c38383671d16152445188a51746354c85c5137837243da4cfc3d305ee0ec21dac36706e2273a0e8cae715ca523c58d874d0e9e205c38481d10e9e280c39a874d14ae205c3848a8315be267c4368aa92c861fdc3fc9515111a222c2a487ad0ee244dc45283b50d4a04c459f51378fee102444f8fb11cc2434c7e6897d0cfa19e44ca8a9709422b1c89b95a32ae5545655483d507ae0c9419381e52a2a229434286a5167e14dcb22cafd0cad54561e68a6f07ae0f541f68409113e398474b8ac711be5452b21caa9102e1c2465688a31142313c53783ed080e10249fd86a311be23ec4c1899b2a2a223444585490f5a2cfc89b867d1ace2a5c009963fab46278aa8ac3d507ae0c942318b3f03ca065c29b8030933f0d241bb837b14de56f44f18cad079a47c4223817d23ae2e8ca8a41d195c60c2452b8a0315062b7c51e82fd06b610148668b27066a3ecc86981f3127e0744b1f899f111558fe56f8a3d164e0bf4501835b219a434c4ab87f9080a3ecc1e683d705a658fc4818df52a0e19ec4f18677152e568c56356418e46038ab1fcadf147a1eac17e90cd164e434c481548f96361d3ca47548d94ae28845018adf0e0e523258dc215163658ae8319513822e4ece32d878d07854076578901d15f12c6e58d821515ce5424a8987e50a9e4ecaa89cae72c562cba58dc2150e4a1cd43df874f0e9a1f543f0883b107e045c58d8d89175258fc19583bf1af2022c20b80410d722b9ca898ae2ac7f045cabc8171082e5142abcc46108ca064c1cf4b1b822e0e8c6c486852af20c2419595351af20f0c045825b00821aac58d8ae6aaf3045cabc83beac3f587c57c563b94f619cc53f5491a9222d2a2cfc0e30e66167c0ee81e50e9a0854a9a811f022e2ca4018800f0a46121c43484da8b3f038c399874f042a268cb1d859eac7b201c17082ba8b3f58dc2cf563b8e9e268c10a81db23aa2ca4b1cd43f07792ca6ae58b28ac6f22bc1de5627900a2152afcc11d267722f4403933a8b3f0f0c1de8117085a106ca1f803105d620142cf8854842b226410a54a3877a449e1f6940e842b589c10a9637224e57e4a1994a2abf3449cafc563781c60854b138733169658dc0ed934cac6f038c00796358a5e121c3c885812bd9589e57382152c5a589c071873303ba2d2c0f2882eac6713442435627842a58b4b13562fa3ba1dfab14c6570ca6045c2918030ac4f58a4b17962703ae58c65a5882f8cae045c018882f001d58beb1480e303c21cca8efc79f23bd58b634292a2ac530854b14962baa1232fab14d2772c4d45e62f491790bc1459ea849166963f2c7c007562781c61ccab09cd212bd557f637b85010de9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26a49768341114222943f583ed2d062c6ab55c4991ba15a96976934c86830d045715681907a43b46b952a989324aa261cc5dd0baa01c461c52ed8f8a5a021a0c05b15a62b94b52834125da26a2b54c3d511154bb639a875b15be172c34291dd0fee4bb454156a580b62b4c02d834113521d6cb06cae527e62a5cb0694db98162a0a1a0c3411ae620f441d879b0d0a016c4d4875b29b6195c3299559828253e67f485e8a9b71a148768ae5296b5a8c44450ed8dee04fc32b4341aab2038c342834121da2b921a0c6570ca6149c1a050eda9f2556487694db296a5a8eb538ac6acc3405448154dba6e2038c34296610062536c34296a3001d43b6aac94f90d0a26a4b5286570ca6045487656a58d0a5a92b53c673152d5a969b8800f2d425a8e97c969f9eba5a7a9b8c00d26e15a860ea93d4ad3f0104401956cad3b237c5c1569994a6326450e55598d0a26a48f19699001e195c08d93272ab2527ab4cc2e52d315a6e0c88040ad33074c12b8290ad2f00542765695952e288460789e2ad270e440cc8468ad2314bc4d9568f94ae2e44537568d91be06445c1568b80b20caaa7cc68529f25a263e2934ca9f31a14a7c568783a6003ab42c52f1eba422ca885683805a4eba974d2e9006159862d59660ad030b9412c81df052159ce08f8b4b171e0f1435e825f0081593e786951b87fa593a4d4c9a915c5316e0148b3d13362c642cb8c5aaa2708141a34f3d8a5e58ca4d4cf3d2452016c3b28f3d1352546c41d883d1ae659cca118fb92a26295aa11d0b90116508ab39c61d295158d60a185e4aa37546c02d87651e7a26a4b2c96352d023ee4b398a56ad03038c0e888a10fd622941f68b1b2b1656f41bb91411bf637c4a14567f882a2c6ab39c8a507da59cab3ed0b9006159ee00b8218ace7596458d563581c6016cb2b8764aa37016c3b28f3d13525964342951b27f6183cb1a87c50cae2bf42f2563580b61d9479e89a901c61a14a8d9634acb31f0c29385a9095e155ab24c86d1bf150a632b91e3042a17a4aaa9428aa37187432b9199067e569c8f1883b1066237c09f815f01c6066cab685e3181301f400749a99e7a016c3b289a915a6592460487c30a4e16a4071855698132b9454b84df102e59ec5378c09158e570c6768c3f1142229477f87b90f760a94b2c4c0991be59cca8d883f105622949648c08aa37237c2d696730d5e1aac45080410fd6546ab3dce7914ae2294b3cc3ed163559d6293966d8b52155ab2ed0031cc15636487947f8dba40064ca85969fdb19f48004f179ae656326dbc80305c2105c964846496370efc1de81172cc526a602d8f3d0eca137c40b87350d0a59744d48db714062a5c5638b1b2cda295c78b8bfd14dd3c5e34b86850ed610eca3f8cad1fda4cb40e38f16acdb1f04a7c547f87da51fcade4fed8d2e4cb445182c11e2e0a8c85084491fda070410b86d3002e23f447f8eb91c562cf258dc36d06b62ff458d49a9acba016c79e876509be205c39a8a03152e2b944d48ac72b864fec61f86950d2e22343dc87bb2cda59d4b3b835b1d0159de78b88a305320a84109567583821c5c2ee85d5027230e2b36c90f2cda2cfa4d4c6852ce629bc1b689a8ace716b472588df2cce200440196718082064437b4e4b8f86038cb3049a98d9e2a5c3b584df102e1cd431d843b241e59bc72585ed10da28f4ae288a3174659cc0198d5f0d4e2174b3889a8ace724643fd90cd137e2174b38d4111679392eb378a97241e2aa435186a50b6e56c459e964b126e261c16083fd0892228c0c382a3042e033c06685d91c9644aaad8ca97093619ecad8566f8f764912b36c995026a165c36f4b1b94d62c6c517566b8d2a1a5c58c8b3d0cf20f8444656698a921c62b33c5ad11be59943e28eeeaccb00c40cb95fcacc7096401856618f8647b290fc3e1243e2232b2fc86d1465597602d8ad2a3db149c2ab42c7858e47b2b2dc547111148361f2920ca9df19dca77565980522cf44cd8b190b2e449436e56578c3a178263fc735091231fc0715655967a42fc7718b18aca70a1c92f5651987e19cc6768fab263e2232b27d20f22653cf679e8adeac9b21b4555564b8d4a2c6459e96458cfa426c446541189361ee438c4f3da822016c3b2873514062b4c79e964515ca5926b2488a4ac8b0c248e98dd1198e30d40e38545027a25be47c896f1206228445287f721a639841ff83e69e7b2b4c9f987350c765914572964b1be64fec9f98ad317fa29bcb248a971d0230bc79e564b912a20ec46980e32c6b3f149fd4f3d91461fe45d1836d186e4474b25879b0f523cf4b1a909d167d592e61b8ba31b961c6c249915b11e604a448987d72c693cf645187f9174618ec3cd87a92c6a3cf2b24cbfd07da56f41df81172c8f1f5c44c56458f4a1a148e98dd1198e30d413e81c10a8a04f44858029120625544c9964316c61e143fc90d304961a9434b83cd15522b1c53786150b5a237c37856438aca42d25f6c8df03322fb2a08c05b28224fcc5018a2115a630f483e56358d2e2ddc56355d782be04fc0cd55cb8b5a1854378557385ea2182aa7c5e12a2b17a43128e1ea8232b9402d941115bd3cf679e8918a8234fcc5018a2128222b4aa75c415077947768ee8b6296c328845378b6115a5523e268800ea1a316ac0184e8b86da0dbc4e64215810617a202dcae700b6) (ReplayFast.packedGroup 6 0xefa7dad6b92d89320e053814f11c213c402d875f0ec21cd47da8ae108b62b943d78ac7144222845cc8c831112359480a87f506fa19dc84a51fd86221c72641cc830d721af4452804107da4f7a7dac3852d8a183c2f285e1011612bc7d1d5470061116e5728ac70f5e1a5434b8c930da219dc33c88291042222c14d8279167d053e02d8ad309e2029c02d8ae30ebe1d8439a8ae115ca1ebc0a7845b1f4628845728ae10f5e1b3c31d88891116405484988a11f82229409e8a570fea1fcc1f68d1523fa278c7da85cb1f2214dc58d51fd87220664315801b01fe03f422f957b05ba4b048f14fa380b6029c3b084f1070a1d7c5718ae515c21ebc0a7845b15521cd4444888b1142229409e87f50fe63e8c4f18fb52cae038c25795470fd13ed65548a972b6231bc0ab8099167e2c6479a8fce9f470e14ad181990c56006c54b8fa301f9116e354845b1442320e5728ae121263f044528a5723c60fb4b39445b8d522b8422d8fc1114a0fb4a178bff1905053e5728ae10d9e10ec26f820d0e6a18ec0a78aa90d4a1a8c3d78889111604f493687f5121e255c4d091fd0b9619fc0138fb4a3fb2aa435186a50f5e2224445926d0fea243c4ca8a972b62592c2ca91fc829f17b45728ae10f5e1b3c39a863b1112222c8f5926d2a121fd444f814f12322884a17815921265b242938a572cfe28f2936c13d104620844518279234a1504936414f870a2b9457087af11121cd48f586150bda1a14367863b2a121fd4ad389190cae051c0ac814f0082116c54b96cd13c63a041ae90cd01a221742e98718ad9b0b740cc801b01fe117c20b944c89f31bcc27c9656a6ff07f49bf56cb805258c64d3868088b72e04b2b963108b5320e79e8c832ce73454b39800ead930d44610513384c206ea278c0a700b613c48998ad2ad8f19dc44451338e6a2b845728a6f158e5b1c3d7966f111222845cc88a50cee19e43fa9132ad8f2b1c57287af2cde2224368867710421fd4b3556c595c22b4c57296c3952e570c64944f1814e238c02d875f09e25b1430e95a30bca178404584f9204913c636780a700b61d7c26f873509e21aa45708ad315ca29bcad896c289e3029c02d84f12d8b2b845698ae514425b065928a6e89e31b3c05388e300b61d7c26f87610e6a2b845698ae5152e29bc649867b2d865b0427856c38f5e2a5c55485b7173659bc445903f104220a43fa843d2c962292b60cb4b2c62195c08b93d4ad7f21b4554519f82860c9a278c6152bfa1bc4278821d233e195ab18c1df03aa58c2b5ec5a70de130ee5b981cb18755aee02580749b0321546c0879491ab0f747e3489b91aa226c23481930fad5ae631291bc9883240c75c8c4111d5029e0538ae6ad6f09540ec934ead6b000418181a707620edc1f9810cad6709641e156ad85620efab52c4af2cad5a3628f968d0aad5a5e170880325915a364158584aca3200c3c9560d85d2392cb57969d2d1a2ebc0cb92a900614ece2db8a32a70f105c23245d18ba221829c2c009011d4aa61c281df046930ee17b81c3255230ec43040a7814e4dde44a883b113143d647f96969a4f040463a49a9949e0bdc50c496f94a60bdc50e434182be0102168d5550081029e571805b15a62b9439a805b13521d6c1a080a71a4e0b449f98a8315be295c3d28c491f9e30d484983d712dd349e5728ad327e62a0c56f8aa90f4a1c6c6248fcf198e30d47e6813d12de240c0e1830d11d6170c43042d1814e0d044d4875b00b6349c569873500b60b4457283a327e618ec5418adf158e1e9438d8ced189237447e78c35114225bc2468ffb0ff21fdc0e1894d131a092c28b87849f9f1eec38d8faf84fa222a693d60d15a5029e571805b15a6029cb5983410e6a228445282a51f9e349c5728a5715522b1c73c90a520063fc474b8b3f1efe15ac7d78bad019a17ea693cfcf014e0d0445088a5054a0fb4b5989a920b20ba45728a572b162b1c85290031fe20df474b8b3f1a4e2eb282cc86d1b993f3e0538341114a26a41f6958b2ca256f2759ceb3142115862f085e9011635cc018942905ca5192168d42f1fd23f3a053cae5270e4ddcb5985610682016c4d4875b041a205c45088a507da0a9482c90f5276628845548ac72b8a29bc80a8e9719da3fec19783dd06c60ffc59e892505a225642b59385014d4ece3ad82e90bc218dc1c8845f01da17a287ac8a10fd622941f68d152ce6003c29791e321ea10aa9bbc56113521d6c02d96a520b24ddca9753878ac20d0402d89a91c964ecc572875b20b2392c36785cb041a205c31d88a1114a1fac1f682a50bc2183431096ad14422aa44f18a6f202a0da46038b230a923e449c38d5910be2e6a82cc0e31fd241646b953b3a5da4ecab59c9a90eb62a0ab56c2e911be119437681971e2d4e1e1ee9386a7672c6c9748031077642e49d980e28ac31584571565186fa0ba4b5645618ed60d0402d89a90eb6205c39a965115062b4c54b8ae51442405490688a1114a0a94b588903137a1fec2b5856119915ac6624885b24114e1e60383ff1f2200e409b9386ad070c442ec565195ca5a0c1a0805b13521d6cb288a83152e295c7f888a1114a0fb415295bd08125abcae18ac70b122232b28c3090eb62a0454a8a55114a39e41f695252d5e2b1475b9650acbb3fc4b2e56af85d20e14b56c8df08c1392e2d58e4aad07)) (q (ReplayFast.packedGroup 6 0x2e0a119c7ff23de08cc916925f0f3214b402091fb884658f2119c32b028245b445d86568457016c3ff8f1710d21f0c3e28d73107a20fc119875b23f608ac00684d929e6075419583252aae0504112878d2c9508ae936822aac630214a2f51fb963622ec9a6423380b64cc41198f170f3647ecb18564b8cae1b0445d82bb008158c657295072b3355a4920d1f114dd47ee3e187c51ae6045c9748bb124be0c94195808507413c5e119805b0ffe490446491ef2d3e3c5c3ad82e910aa47ec0168b2b0b5d47be21291e78d8222f278bc05b24823c5cb18802b26e207a4acc800e9e2f490407187652cea016c46487ff1e2e212c2d1964b00621ffc3c99563050e479c8f7564b870e11a4230818d253558c620d8b1b0a4e325a920c23300b64cc43ff8d7f248200b401593712c96003c03f9630ab6356c4558564bad3e1b04aaa8656ac63245400786570d0a1aec02e809515ca56c4b06cc6f152d56c6ae3940594ce2e44527524180b649048fdd5ef0ffe3b9c0ef8f5d0f22558c8fd524180b61ffc07187652cea00c47738f5d0f261e44ab1828723f714bc00791e7ad16471602086c10cad388645d886b1c4135fe02d87ff238a00b4015811716364ba45a2842f0f220984a488d7ea38b016c3ff95ef04b24eb279dc0b1001d08ce02d87ff0d5a231c72588bd2d023d74a1987931e76106cb33916f0eca0c94119960c9e77231c3ff86ad1e2321ac45e930528661e4c2978e218cae55541dd843280b7016c5734d6b810e495a679c7b11206456418e8eb90e2e1762622c0691669029eaab85e880b7016c0538ad28c0b0f3c13b8cca829f217c87240a795c6029c02d87350c76592c3cd8ae1029e4fcca848adf0e32208441191b118ca228c29f8bab234a42d44b98f48829f1cd46798a210c0a278c0538ae100b61d7c0a7964b0f3635ac5639241188a2a5c71088a10d0a4fec32b860f212938860a780a72c961cd402d87610ebe137c67986051442278c5708d6b0f362b1c9208c45152e2cb409487eb0fea388442d86ff1e222aa430785e51c3e050c32b906f0cb6225434286bd0f1a239c452804107da588a788d1ab23f62de2710ca210e6a2b1c9208b3318fe1c640e58fc50bd24fec70f865720de1b2c0a38e011c422cfa622cac70f9e2cb41b48ae100de45646228a57022e22549a688e70d0a2ea451e82f5238a43146028c7d04fa3cea6b5cb2d025228844f1879b110a18ec3678d6b152e18742f29657205a387c0a180810912129432b865b1e221c8400786a90f1a06f4a0293a29ad70da40378d6b10b621748f34d6b96661c640e58d6aa12b387c2f2500f9c3e4e6a6b5c49b166a00a4b188f08988b0da417b90a5204e306c5cc8c0518fa09f47854b8fa54a16cc2bb8790855f09648ea41b9855e06e4105460580b6029c3b0875f029e42543028adf2a122b848d88c650a1e3112302d00f158e2b841c884df0c0a189430d8a9727f62aa42db85f7012a226459681931a52017c2ec84931732503c45091ab02ae56c2302d00f158e0e4400d860527f62aa45c780e318fe2cb442d81930bee025407e4b8f8bc22a5c63785b7012a17d407e84c102ea35aa302d00f0722006c44c87cd165a064c07f80fd010e05045c785b30cb6195c5ff8604a01f0e4400d88d7033218acafe900f0d561abc8e0939f0081425684a8ae2ad9f18942f05095814e4254a8496cf11424fecb68c86d2c015b3e39a80a700b61d7c26f909527e62b84a84863b0d9e592c3cd8adf185a2084450853f0abe16543bf8995131a42d2b66c1ff0469425684a8ae2acff097c1e1564b9132053a84ac14f014e592c84a567387f65b22b25ccf3029e016c053875f0ec234940ca964b1e2329bc51095bd14ae0d8c1e382f70636017c7888144ac970654015802d0c56006c9a686850d521aac357964b070657dab25d1c10082109c58d53df94de0d8c5104d3d995a295a073c3f5078e0bdc0734cf3829e016c05387610e6a33cc1c293df029e33cc02d80a71a7a1d82ad8c7f516f134f61c28325070a075419388990f9a2cb43e78d3d24db01fcaab8d7f8a5e003a69ec1171afe4ba2679c14f014e42540a7805b014e1d7c679861d0bca595c0458d2527e631fa679c14f00b6029c3b0873519e654249f988990f3633c438d81bd269633d49ea8009023e4122679c05b1a7a029c3b0875f029e49b469295b119e60754ade88a524ab1a148f1925499e74d2c679868523c62264192832b044a01fc0a0800f0caa1e340dd55b1805a00ac58d92e9269a0ac4960526d8e6a0e2c9368d2527bf4fcc9ef546d8a3e148c26e53df91321e6c918526d8c560e2c04281951b0d450644c945f010a2cb269ec14f00b6029c3af87611a7a053c053909591ce225269ec6a90cae34f4ad1965709de08744368f829a7b50bc5ff8ae1212a21b469e50958d52195ca178f3d0a4e22643e78b2d15fa0454a36832a9f6b077c0184d3daa12143c8d895ff2a15053e0a78ae6990726cc9a644f191160c3469e445b9116483c43083df120e06a44a181cc829f016c569814f014e016c3af84df19062b8422d8ae50f5e2b1c51093fb155222844528b991112359480a87f50cee240c59f898502ae17dc2fd85c10991116e02d80a70ec213c41c287350ebe053c5708ae50f5e3ed4563845b114a2e6444483ed0cee59748a08a571a1a) (ReplayFast.packedGroup 6 0x5904ac0886b1c2a522cabc55a5969e2882abcc86b1552108c212802111121e6c02088052af2194aac0ce1729165182abcc57110aa4f8422991c12d2953763ff87bf26ed52660f596412851522eab48b4f28fb285c3398a1ca853195c2f4942382d251329bbd433269f1e4c8eed16f0e653c468458d73022e2d1263fd48b111531462968c829883147c32945618f8231420f5c1eb15c50c0e0b482d083d72b4c02d856103d60c0c3568bfd18fe106c6208ade98ff016c2b0830310d631fc43481eb27e63164788875b11921ab44348c4115ca1ab4435873523a606f4afe844f15520c94a3d8c571b9d3c4635688c92bb620d42d585a523de22f432984232459316654c8aab14b2316451f43038ac22ff42b0805b0606106c39a81eb27e618ec710d37715bd310646491dd15c90c0e2b08bfd18fe1cd402d886903d64fcc18194231882297c7108a9e98835724663430395322aac5768ac92606537452c94110b6e2224249900321121eec1818c4098ff2b4c9a7805b0ac2232463f86ad0cae46643298fe91e223ea620d95f89e23016c46488951f522b9263fc56100b650a49a788c9112a07ac9f98c7f15ca016c20d88c91e2247768ee87eb117950a602d856111922254572805b0ac223240f593f318fe4d3c7d48f118d7e1b04020805b1192108c1708f1108c211946f880eb0bd14dde85b8ae49f5347743f591ef05a1116e2a2827d027a42bc7c885cd08b5158602d856126ee07ac9f98735269e3ea45698ae50d7e18eca1f90b69f534d3c02d856103d64fcc9988fa915a5508e5478aa5258e2ac29a7c1eb15bd2d865b08adea60b0bd47e350b7998e374461a87a523a6151409e827d077a240c120898d0f0242dc3c24fa995ca1cd46e88cc70a8a331c61a873523a609f409e87a507464774329850f0f0a069c14f8fa904954c0e4588aeca4db2b7c5b08ae4a4bf29b45628aa714764a1c4f051c594ee2b3c5228ab1250e27aa4e3c9c7155515862b088952389493e01e803f100a10cc45e522dab2614ca8f3c2fd0765471657281eb238a2b4a2b0c05b115a15828e2ca5715be1e949204c3bac1e211a2b0c1eb00b6230446393f30ac230ec52f8a9f107e56c4710c5b710c20bf41154c3baa1e55a49eb88b10f4a47c453292c714d515862b0805b118220ec07188c703d61cd42f485e100be022443486370eb621ac1d08ae51bf22aa44e3923315a5271e5388ac913ca4a1c51f483f90d2016a2b0c05b118220ec07188c703d64fcc39a883f0ac22b6c53b8a5f14522b3c5768a9f138e30dc61d8a0b0eb62a2a2b0d50f2ad24f5c2b087a514462b247a28a98907f20fc6ffca7714be28a46bac3c706c6493a41fc6570202543c2f4805f10d6211ca3d88871bee37fcabe422b90d629120f5c05b0ffe08ac0f5883b107e35cc7108d74a07b065c37b4e2180b647bc71086bf0082108c435846108ca55e409f82250cb61e3415d4f1180b621a48b685e90bca13ec31b8765032638fe1c884669c4347bc45e84231b032cac0204d7583d635cc6ba811700b61f149a68b2b0cb61b04a3e852f008235fe2168d15001d35d60f587c10f3608ac6b4cae5108f40f42b0d4b1111508cea4c82d083d707ac2b0805b0ffe07ac46491ef0466038c6b48b2b05a21ab442380412bf614042f04b9587a638fa423c05b11921ffc3b28d7505d22152168cb950cad07ae02d823303d6211c36086ad0d7e35a43ff80e31afe5a7c330800f05a2479caf74d7f8eca16bc42a88b585be0102423c05b1c4207ae11980e300b61ffc42381eb0eca35fc35f86c1116a5a7c33091ed0082003c6c08031010217a26c0c849238a094caee4d7f9afe211c11980e300b61ffc8f1865723da36020f5c05b0456231c11980e30eb63c4435f86c12d3e07ac33080412cb2003c8e2803123cf045404085e3028a18940d051c584a64d3a788c2332cb235fc071805b0ffe478c32b8d81aaaa2e56a2685e88467016c3ff82330eb6360446482e910aa35a45ca8d759aea1afc2d74d758ffe22f49828f5d1ae92e563ff88c90d5a2e5496888bc9b03016c3ff91c504661d6c7888e210d7e1b0402082df10aa36042d78253005a57ba710c7ff117a4c143c994330a4e3882788c05b0ffe47143568e4b1e2138862978e20a38b016c45691c48cc314bc33051c58ffe3d743c885270a5e195caaa94172d3e003a64bc8af00b508ce115805b0eca08cc2b08bfd192e2324af793710ffe47bcb4f88690f264c0c1318915117a57ec170800f0d0a1ab42c3916d00ba0254ad290ed2c1a571a876c6d92d31325e3ff88c923de3bbc2d195808ac3016c3ff841b0f22149c58d423380b6314411582330ac21d94071805b2cea00c464b86ad118e16b48764c97ab52573cab44561845608cc02d95ef022e3d7484591c48467016c11982d18ffe00bc64b8f5d0f26558c2978e2123ce0102119c05b0ffe3b9c0f5802f269e094c3ff88ad1eba478c16886568457016c11582331ae621a404590b9284617947f487650ca61ab4b188636846708ac071823321721d6c071805b0ac200bcaf745618ffe00c497685612a5e1aeca14423381c608ac02d87ff0eca5964b2b81d11e2e00ac11988c923de0b9c777819d0b464a6c2324f17a84600c2119c05b04561ffc4358793050e4cba115c05b1e2e20ec41f8d730f8a08ac1198385233e))) (q (q (ReplayFast.packedGroup 6 0x2b94112964100b621ac52b8a3d0a02078c399879b064a0e14920450194420d445a744f980b613e440580c3044a3674b2080410a0220fc399828703b62cec65244f9818608948f684f915c947b6b20803b269e1f2c41f44f980b6030c11281eb09f21d9c6ce91ed0f361c948318657289a04fcafe832b1196211a8f6c7910a4e14bc78bd4d10cad365e4048d96907f4bf432944f981860894b2084f923c6569c32986570a4e4bf401881150082003c0eb933d2b05030e41f81eb01863bb6a208ae48187030c0f5883f1dda2d640614eed902200ec112964105a120fe5728f17044a20fc3aa80c300b6202c404964103d621ac45588b900821404399916f26ca2cec77681dd19493bb670a948b1dd93c5e02d82252c82030c405883f05a21404399916f0f2e149c8f681e51e2d47b65bf95150cad3bb6a9f9460907f0894061964100b6202440581eb0ece20fc26d89b50082140439981d7194b003c08d86568a03418c3c481110ca913e60f08ed681872b940f585010186510212ecae118222b7a061c05b044a21ac28084f90eaa20fc5959641194a030cab486530cae478c293825d00765134a68879b0e4a424c195947c84bb4d3c83181110081030e444879b0f221e4c9a787330a4e14bc129825d0076268ca688031001e01fc193805d070e030a652c50103d6089402d964111d222f49bb879b0e4a4ef4510865728460caa27cc4f90a0207ac3b382252b925904444879b0e66078c5af44f9844a590402d81eb09f2140465292d100b60894b2081eb0a023294776803b269e4be48314eedac8207ac3b3805b09f220fc26d89b50082194c32b852729a2418c3c6813f2c45329643588e9117a4ddc3cd8b072b3e30fcad044f9807e14b427c87990f22098c3e4800d0b6a530ca79450180b607ac11296410a0223a44dbd42911791406112805b03d621acb20843b10d2329416887552c821cd40a38501158e2dfc32b86530bd21894088811b1c3e26dc018854f0a461ccc62cc1dd001d26de1848df904da31640f286770cf21ccc3cd888b215e280c5708aa9147a2b7c4f18b3d1dda0bf45a487ef274d14065bf86570a0213cc4db4ca580b621a4112886b2c8254bc51e8a2106a22d3c52b49b78222418c4db91ed2aa93166444879b0e6607945afd4cd298a55aa27cc52d13650896572805b03d61d7c27c8225194a2d6443487eb16be21acaee8c59101601040c895fc98b34fcca1e962f18b1329602d81eb09f222f465295dd23de4a6a652c05b09f221ac45e886903d61d7c112803d007e10cc595943d27e62d7cafe8657089e5134193947b14422184849941296bf195ca9695fd02be2d7a112cae503d632940f595f925d60894408803b0465089602d81eb10d64bac11988b909f21d8498791e30cae194c08d811102be149c3c7800f00620b8caba822508cd4c3e0f5875f0ca61e2407185e10c4a4d245708a6f14ae4c3c51e52eb80b613e445e92eb046557e601e8232abdf14b46d344f995ca016c27c88cb03d657765708ad314de295cad8c7af23e1529656b8a5514da3c9451d52afa94a222444692af0f5e0f3453944f989f22b92ac3c385064d13e60f584f919494eee57e90ed870a551a652cae12d862b4a618d4191862290227cc1eb0ebe13e43ef80e32cae07ac47484f90fbe038c3af876100b608cc21286570bd217840af86251c3e0e1422f8229064913e60f5875f194a187432b823302be13e2652c05b03d61d8465288e921da4eeaabcc2e308bd4eee11991e30cae08440af811b0222149c007803104ae55d4171822508bd43b696888e89e2310940204ca580b607ac65288cb1b3a50f46d4cae5111629bc1e68a56994b32940f58d9d287a4fcc02d883f10d636a4ae48888994b07ac6ce87df01c600f41684b5f8cae1874a2685e283d707ac571482b90d6016a2cfc807084622f20f5c1eb00b620ac5af86bf0d8232942cf87e1022e01046ccc42d077d3296788804096bf016c0f5882b194a2d7c2cf4ca58ffe1efcb42879304c252b25afcd890fc120ae0f5805b194a016c41586ad03d61d3436086bf0d0a1d3cb208d9916be2b9464b90ed25360104ae482e111121e6c23284612bf60e1c2d7802d033943b6ae490ec96bf2b9435686bb0d821afc5af929b0bd2178431b80f101da118a876c88921da01043cd85872bf52d7e35686bb2a5e21ac5af4d9980b622b44154c97952e570cb474b5f9c2e5184423947b110e3f1c510482b83d6016c65281eb0e9a1d3cb20805b16be21ac4348c97117a20ac41a883727762b9445e8805100e21ac6cc95678cae0d0437b4d999b3254fc2328461070e343432b553faace01029ddd53f27761ccaab3c4652ace1182a9fc6570bd21bdca4cc15f28994eee0de952f28f638542f4805f2b0d325e02d886b118e232464b8ae51b3355e4b479569186654fc1f793ba992f2b9402d886b03d61d3cb20874d10d2231c41d87332a5e3854a3d81bd1192325c2f4805f063a284450783ef1425325e02d886b119255e25afcae500b607acb208c9729ba5264434874d16be56c421284231b32194c2d585a5245956c61f6886b2af3195c08091e794de295c51e83cd23cd2d7ea4c805b192e21a40f5874d0c6255e4ac084250846195c329944d2b260cac0f281dd001e04545af55a98a3e00c2ac0d6a32d1d55e6434874d0e9e) (ReplayFast.packedGroup 6 0x3e660a281630341089e1138ae48c2f18a4ad7422790ca089a1c0c34b1e19089e5698a5710ce2a5c11383810c2e3e645418499018639d4a628a3c9ceb23743168e74a98b218c573840515522a5c4f194c514062e4c5108657011e561a7ccc8dd018618a4431888315ce0e241c994888c2f2b4c52b838115c256c45374381844e236430b8349152e53341c092bd07120e4c1ca947b2b9e295450f8f9913c1573e5108a0313c61d0454154cd90ca219c52b8617069229bc51e8aa907de0bf45a489e3071e0e5ca6655af91b216b437846178c2e295a3a0c3650e81185ead788670c2d3516174823d047e06d40f68469051e351230bc22701862364441861710c618b4314801f0dda280c51e8ae7080a5312376c2e9047a08fc0da820b056e0ad442b86ed08cd56be43382270186236444186170c5a29bc4f18a3d155249061f79240aa930d2c1a789d4a4830bf41aa8b48844f218c11396c4a0d70d847864227844e294c5688acf2a9229ac1e688670cae28e40808cf6992f325c572422790ca5524ad79549044e571c43395ce844f5524433906b044e2982835d06b2482293aae7c67318662a845e88a64aa932194aa48a5715ca2a5c56995c914422aa417b954f8b6e4222aa4c8db01860e244418657297a530e193808f80b2050404754bd864e03b4a26816908c5509e42f8b51064d089e1138afaa0d741ac5c88bd714cd41ae51a906b145d49065168bd114913cce26e85068c23287c3ce8a228187030c431861099ab2b1c51e8bd715511846a6180c30c2240ec52b8ae7147a1014a1394bc994b2a645558f331591314e56e93d92c35184665280c318a6295c57395492c821d4ca9f861100ca2882308d5490186314cb20953f158e335457392412a12313c3088aa8aa9333545728ae114ae2b4c3d7938918a6553caa455bfa4662b7aaa4d54918a7030c4318c52aa4f21ac51e4c5398a6288466a8ae714ae030ca938ad30ea6328aa93cae514ae3354a45d3c115c1314e66a8ae10186490456f948b2a4e030c572924115be1cd45698c53071a48ca629c0c319aa2b845738ae524822b7ca84948b0f3e1cd43b18a0318d629bc4338c52a9172b943cf94b4a74f30fc563524199aa030cadf952715a6030c66a8a5715ca56fc9d38ae10f5e4904061875d19aa237443c948b2b4e4b329d3cae515c22b4c3d78763274e4902adfca5715ce530c51e840501862194a07434d869a0d944e855a5a12628aaad0d48515e955c615a820aaad700f4ab8554f81861d74a909227018553f6a7e8adcaa9333543b180c32a92038c25787e9051e5762aa4ccd501861d8c31185e0aa7f187c2f055278ea221cc43c86532a471bc4a8bc5710a9616c2a8ac499151953ce145832a98a718a446e83892d7a599401595d1064a0a2c2308469292e06640c8808f289a002c62954c390ce030aa45c5270ca54e9e31488dd07125af4b328325050e0a3c14587930f2e118423482b90a5a5a6a66ac0c310c62b9ca458cd5274d522e06188632986219452b8a2101861d2c569875715062a5c24c875915523ee45c989e329165336ae78a56a987030c3ab886315ce1d645018a570042530c46c886510ce28f420294c5071e18b432b86f52752063ca2680faa98b295c17e89e306b2460aa61cae50186219454b80c30eae2a0c563874b15a612648978aa8a93323643ab875900420e540cc862d01fa1be48e0816d2a45522e0cc862d067d51f60cc862d01fa47040b68462a88306d4007543597ae27eaa13c8650185508e0c180d6a74f21949fd937790ce562a9a7c49921f1335632b861f19aa52642f2533daa922932652c863018531165a791ee92a70d34513482b83c20a42061c0c315c513e68f18ca485e701c4622425d94ea0fbcadf423381460cda061c0c300b6254c061805b03d60974870823309f220ac1794725a1724ce2179c6530cae225492888af267200b40158111022a0bcc44c8725267a14cc01f8b2904ce4fa299ec00d2a4e564a27cc05b0186195c08090e104664944b20886b09f2078c3998b8b02820caa987caab16922792280cac90306279227cca6f14ae28f41f7850114ad08ce0f5876104ba1d7c061805b09f24944434886b04664c3a995ca7106ae28fa987ca5727e62aa454b8c5725f30bf451e42338cae545c18484df041a172c11985e92d72057c02f9349250f2aa45638a3d14de4a1c995529b94a629245168a4f250e274a27cc1eb04ba4fcc3af80c300b6545c44a8657118a0404aa7886b28f621a427c8a5725360f1c5328c5714cd13e652b947b09f14bae01e9434a537285c62b8a18a3db00f400585290242197212ec0c303d609746bd876092a722ac44a44f989f20eca14ac445088e0a540a4895284bb030c02d925104b9477e2a2966884bb016c061825d1056295c27c8657020214065108c7514dd13e6ae68a5684bb195c8f18b2b0ca62264596878d022204540078041049307f4a13422583be4d2a061cae500b607ac2808767044a030c27c929b1196295c5a787eb15c2194c32b95fd0a1e15f409f81210016010c299853704ba2b7c7fc8d490f3e477c09e877f0492240c38188ea844b016c0f58225018614043b391ed25d6232c45e91ef0cae57f4a26844f064d4bae0f584f92537295c5708adf0f3e49028f6ca572c8221ac70a95a4969f00f401d88108a03)) (q (ReplayFast.packedGroup 6 0x12ee017851f2e5e010420b825b09755d5e46e81990c5a1bd2baad3f3287a2b4c601cc031505548eb3c974f11ba548aba9c01f047d548e32b8653022e521c5a188792a452d0eba58b430e555d461ca81990c5a03e29d9d3b314695276b3c8657023a5272935c2f524d55d3eb3c90ab10ce580ca4ecb4b2b4e4d34a4e80412352469aba6d125088d5d2e398828f0e555d26a848bd4ae8f047460a5511aa2204745a593a3001d544601d803d2a215d1657a87af15b95d0e037831eae83047cb9fd6ad00815cf61a78c7cacf32194b3c573b85be5ce6100823cae6f045cb56d6ad07855cd642c884f055a0baab99c7a514455cc6446888b26061e949eb572f83da0aa2b96c0291306127ab95c50b0a1215442d9553d866e39c4a9e45018a0229c2b94cac5159629fc7588ac8ae4f2b8450187471505140656485011d0a1b724f7c34b06a627ba308c611144930861a58c20ae4b28ec51f879d148159e6b3c8aa8a58f2b1c5698adf258e2b92b3cd6792e020e24193805f2602572654b95c918b959e6b3c970126022b1c54b8ae510ce19cc2db8a2115a628f417a9088acf35c04b3c9301152e2b1c572874b17bd59e64319679158e4fde57093f715cd59e6431887126ee5c5c5739679281d5c8e18088f2a75b200c12f93ac96b72d6c3f447d38fa633f2b90c02d00561f92b8fc1dd22655c7601581e516d55c6e01881172a695c66a848c4eae2f1f2429395deae2b0c9419381e5010a00c2b89c73301c61cb2a74d5c729d12f4e22486d717a62262b88c3d91c015c3e1fb82c508915c362c9917f104d5c2e47e8903002e071410c57098e963c72b83c11707895c1633a970382fe1b6ab80caa910c62b1c573869115ce219cafb54ad858a208a6bfc42f29592d166bf811f168952b608e93a300761b04a5695118a5e54426bfc80b04be35fc2978798adff22941f68d149bb32a845688afb1bb230fab7ec6290ea2220ab7dc4690556118ab7cc6852def562c57356f59ae650228d0c62d2381089e1138a569dd7236431485ad110646848dd4227844e1ab43428eeb15cd4dde9bb8ae297bf19cc5ef912eade74a14154c23f04760aa410556f1a48227a2b75c183030201cab74c32503ca581a9bbc2270d0a218c9bb8ae69f9715747e556d594d62f3c51c4eb39d6628aa6decdbd15c5586646f82e10f7e200c4284dbdadaa36f452b86ad0d561abcb0c930115ce2b941e996e92dd62b84651888b1a921e6c3d78adf2bda2b4ca4387530e555bae5548a970d0a0c24b7556e995ce237418486292dd2328cb77c3930eba220ab0cc6ad2c315bb608a8144add7024c4f190711e550e6644188670731414e3149052add3024c3ab96e18c5216b48a880af803a46ea049c8dd1cea06641ca862d2dbe1d6401091c101fe03f4057804101260b8420e916c9a8b0e4c6a2915097cb23643ab85ad17c95b5e16f96d69b7b5b543428a571b7a4c04b704dbd94ae36f457256e78f8e59d4b72d16f0f255b8e42b8ce110a15b8653788631cf22b9ab6fc3950c5e435ab6ec7bf28655b6e6e6963cadb3154c2d956d78eb22142b6ac22715c55b4e17181e12d155b0e315818f0de95a6625880309b2318ac2d68d90ad2f01c433a85d6ad2b01c42eb49058ff224128d1cff9234545de00d91769b2f046c6cb553b8d9e01929a9c5b926a533ce3d98cf2922f15b448b4d4591be3512a5ec89d2a7545de3129176a82f0e1ca5e4d979b2e505a87cc70921f11c1e44e8706a933526473a44ff882e13fa964c74318994b0e3c692c28dd31ba496452bd91b64af28d4c261235104ae184812aac871ba4b4b4769882e1da29d0c73727414ade17a92b6a5530b8c954556f85ee55ba9cfc37d273d4aee2d692ba9e370d9c78d4ddb8746376aae8c43b2ba1167e464859ea5ff14e4b214b0d86122c328bac03f25fd42d629c90b48907120c8ba568b87224a62b42cfdb093d5a0613b827f184a1b544144ee387e63b8ab3ac7c70e5959a60bd86da9ebb1efc7ae5667808e36d2113c22720762194113928f10c64c044338a571bb6503ab32d3f310c144ee260913a9cdf506455689e727f239bab25d3c9147958f65598a6113da29e49208a46ac5f153c3f1560dac1a296ab11c1e50e59586e2bc850aac1b32b453955d990c653de43293fc98a7314c53654b390b2364c2d7504f919a225268dcd1b151d089e43282269b1b4a140f1823f04760b7410542278186089c6c68389209e39d4193808f0cad413e8278aa8a4d32c9c527504f90ce49a2623c5c3188d36364338d8c9b7b572464c4d8d844e030c6de8e751b1a297c5588a29148a27ac1a7809f10c639c457d4d8d818639d4a3d8d8d151e293c51a8a1913b60f4c9354d8d94ae030c73a886315ce51ec5108a3d13c610146c64dbd9b7a297c5678ab1148a218ca594dbd90c636f45298a4f209e29826decdbd24d3218c5638ae7209f1a44ac54dbdab8e53da113c22715c90e0631695d8844f219c52b8a6f044e325c1c08dbd2b9e28f45709269140536f643180c311b257f452b8a6f10ce573c5738dbd07ea0f3422291f111460af43cd904eabfb18b41c788828703219c4318a6f14422b9c51e95bd070157e61c089d0abbb0fec1c04f538f7e1cac39694871ea557661cb8882aba355241aa89ceab9f0e3467f526583c64992a66c1dd16d15316ac4916f0f2d) (ReplayFast.packedGroup 6 0x16b430b86ab0d5e46ec4f78757045a010495688569a8b43ccbac843693df0e640799052855f351443389ef07da5434b3c903b24ee363c93c87e900560abcb9752798a4e579c879843705621e6293bd7171b1e1f2c974825f0f1a579c21b51d5ae9229ba7a9cafb14ee5d245224d8fa86653b421b86af269935164f783ed2a1a59e44f7886720762b9457395f71a8a5d7c3cd94329a8b1a14ac74d419566291ca4e8a2a93df27bc4338ae72b8a34e4a854d0babae1bca65ec88915f52f8e2d084cf2b26540a4f7c867012259e457395c52a161bb402086ab169634542d086ab001e133c65e8d8e9097336ca538b1e907b04741df46ed8d5e5442118d2770e610246b3c82272cf208c446c883d012236b41c48327109610544f78be3003e023c1e196530eb21bb25f1ce7528fa1d6401049ef91b20e244258415083236b4baa81dd03ca023ca9a865b290e5c22425c3bf08c606640474091907a08c4b3c8df311b2024420c841713de212c572804125822a5c68588012d1235143a049efacf223643a580410d562d643a0c5a50d56215c049c4530ded024611896791be620f45f1803f0076024c048884b0e822a5c4f788031a172fd46a049ef846220f45f180912cf2212c01f803b012637cc54b87411a161cd44f78d409c97090415d4d41a69e2a0a685c2e111b2215c9c386e718f350041de4091a55a02425f1d67917c64b0493c8b59008131566a087e097c708c4b3c8df3107a0244425802117c6219c62a8c7925822d2c0608d0b0082351482f95f9077935162d288d92936038cb1486f709b2065cb46803098f3526435791a098ab392c58d4be3acf202446f988d91cea219c9608b4b17c6030468580410b4a215c42782e70fce58a428f93ea97c74b04a8880410b4a5a24427484b91b21d646a28381003d0246b3c88d910ce1d2c73a801f0dda024442592771cd9212e3f08845032e045c8b681448123213c3f08197022e051437b8c1501221aacba046ed91b20e4c3769150907b08c4b3c8df317c63d4cba7883d1006315241ed679046223645f18f5310965d3c63c82ab0562475439a93ad26f616ac41e92e92a0206f49f98ad315062dcc54b537b846259e46f9974f10962f8c7a988d910ce31e415882ab23aa4eb439a8ae52a621a149bd5531ad5a1bc437b862d2bad47566a1885125d24754015972ea6f757dc835caa1151a2b74b558aee98f30efc1de8117023e594cae04c5595ca2a0c54b8c5517eb2fd45694c5595a61264a98484b9ea608c4b3c8df317c6212c3f5886715ca580463c484b90961a147a982312cf237cc5f1886715ca57dc63c49ef84be1e4cb838d7290975d3c7a982312cf237cc5f188d92eba212c1f6842705622b9463c8c55107a41ac3c98a9715a65d7c53787bb0f4a1ee44f78ba32c9e288a62ad76126f5212ebae974f007e136c7a982312cf22f8c5a596d7109616aca18975b10ce00fca0082bb040e003462a575dae9e3d4c11896791be62364572975d05562144bb0c79b2ebd41ae5178a0f256641aabafca6f16462882baed6792dae16ac43394010cae045c01882db05763484103575b9a2a26d4007574facf208c496096d70b4a5d1c02056d791b25b5ab97c28f2b814d3e9a78ad298f329e456e8a47145628341ee89ef05ea31e2b6bd72f0c5a1bc2afccd6d16ba003402093eb89b24faa3a0ca9f15b62a2c5148a0b0e8227aaac7d0ab086d5166b0a82eaa4f300f4a8888149ea708c4b3c88d90eb20e0400f92790d561abc02082df1ea60e34441823d0dc20adc42b4f53846259e46f988d910ce1d641c092790d0a1aac357804105be007cba783ed21e64eacb6b823d0f360d24ac78f5314ca2a7c5918a169ea741aca2c8f5314de41c4afc89ceae9f2364ba741ed851e07b2ba7c2df0eb24ab46a1974f077d49e6118927905be00ecb3c88d90eb20e0400f886717c637ccbad90f327565b5c6a18239051e4d343f3575b846249e4b3c88d905be1d649568d430cae5d3e08b961100614ab615983bca4f359e411888d90eb20e0493c80410b4a5cba93cd7472cf141ae5228a2f1e1a283a7a9ca67143241ac4ed4be3acf208c446c874b10ce4ab435586af24f23d4c020974f17c643cc15582b1176621443ea92e897c70efc08b808f0fc2346401885ab17c62ecaba7c6af0e9623641cc86e12e9e43ccbacc2ab10ad3d4e93c9679255a1abc355886704621d2c46c95fd1ea60104ba790f305562ecc42887e1022e196ca438533001a3a42ba7d74f022e49dc5b5574f878a096c32d94871d2149e6b3c92ad0d5e1aac118874b11b20e0400f804105be2eccb9b9278ae5f1bdcaeb8656a55b4ab411854019696096c128882ea55b1d2c32b81170fc24ab4395527985be1d2c3f080312dae078494a8238846359e4118822689770b649c34231acf212ec35586af2e5e219c342940100822a5c51e8417155216dc93c88dd1cea0e540cc862d23821d8c1188466a80312ec342974f28015d5673a8395033218b48e08753004146861ca819923415d3eb9784bb2e2e59e435786ab1636105c020547d91ba0e54a3e572f90ce12ecb43c6852a4757dc573549da47627b225dd6792076548c54b949d2e9e2d2c32b8653023a045cbab808f09765c9cbaa44bb90ce59e446e8393064e007c54b880d2eaa1cd425d803109fe0b8cac99687047d)))) (q (q (q (ReplayFast.packedGroup 6 0xc0e431830315c5306657b949921252fce17281df047d23562c38c68908f0d24830430390d2218c46a81eb239222d432b86532302211c464886b27520c0caf18ccf2b2e2fcc2f2844d05d2114c31b802101e90c0e45a865710c654bc18188c90cae22f440283410bd2178470f80f108c5211e8c0886311aa07ac8e488b50cae194c42395e31fd2550c667803d0ae2179431b8c192e3a5c1c175885326771ca4aa64c1990c6460442395e3116a179431b80c711aa4cc432b81010b9621ac60c8c749f0f326c5ba4c19a8c229bc56f8ac71442295c51e8f870da6306263aca77148a28a452f83ef18e9211e43188d5266254bc0f591812e5e17a402f8dff10d651eca878847110e5c228c0c86311aa07ac45a86570ca6045c08e945d2302232420d933aa8bb3fa497096090fc2500e0ed872ca30322d43298657022e218c46a81eb1686218c46a93312a5e49b246ac869239222d432b865310c6235492891812806578c2f28637247a5af2a01c8b50ca6195c8e488d524a2460406188632a5e584c168923f82222d0a8c0c41b1696045c08e9593001e010428f940291ab472445a865310c6517447488d52302565c91f9492a30322d446a945d10c6195c080952f10d65b5a46ad45d14de218c47491c9116a194c32b8b4b022e0474ac9800f008215f428f886b117a00c41f683bb11aa3fa40ed8b0703764fa40f795e72e0e28f419d91811551579e51e918714412356a9788d4a8bb218c8e488b50cae194cb1b80c32bce5cbcaf185e50c6e21ac9d493390056045409f826728d629bca2e81dd2be95176581947b28ba075c0dd81ef147a337452b55e79fd2579ab1bc8b5112a195c32981172c6e5cce5ae889891ab235451e51c9807e22d43298ccf00760b44884d401221138860bd917e916b218c57191c910c607ac35686c10d7e22d461dce21008122d68e4886303d622d499886bb0d5a30ecb9795e3096a1b0435f80410d5a1afc2d797330f361ca41958d68ae67201c456884e9f0f29bc5548ac71442295cb4682f706c6424c3d687ab19da23e418d89211f0d5cbe2f485e12aae18dc0438b42987722d48e4933110c61aec3568c3b09122b945698adf15061cf46e84c3baa5e30ec572571786c64faab84cb0328960c6cb994e21900e232417096e2916b472443181eb116a22dc45691c90d5a1afc5fd884f2d121f8245ad1c90d7e1ab443181eb115a22dcb7188bb26621b0431d88b517ea4fcc7108ad2ad13045ca0bd6ad2631472643186bb0d5a4724b1a96892bc64e6c2f28637115a5c24a0b96bd94ae5af4570570995c22b945378adf2972295ab83c38b19fd5b865378f2515c95b5e52b8a3d15ca288453783ef17855af656f938b94424e2c572568d94420f4c572568990c61aec35696352d122b8aa3ac74315054726a3a86c10d7e218c571968d1d9612b48e496ab801e58e6020825b2c715a3643196350d761ab4b44d52f10d628f445d88ad0bd2178431b80f101da118c46acb0315ca288453782f511a951d64319475091257e4b1ac8ad112957e657f8c9ea8eb51d443186bb0d5a54bcafc9613a87a4e2652b938915c957e6a3a86ad0d76218c92895e7aa5e2b8cae0ca57144235d4537547590c651d457f93f30d761ab4456886b2b82122444a943d2b1d5706a9785e90bc2017c31b80ed01e222545718a3d15ca288417a835127d6118c53754758d8251d2ad7d3f32b1f1c64569557d8e862a02a98c73915b15436579873715b5540e70b831aa7b74f6c57954ed94020d6c51d53cfa79e294aa4ec88915e62b3c63d8a8a98eb297c63a8a76a9370b6422f4cc1831a3302a4ccaeb15b21e9457b544b95b6512cabe547d8e7a1cfc4fb53eb87ba0c6a7b2caf31eca29ca9d6d3ad23814f965709727198a280a9d6d635033d425684a86569ecb279c5208acb1eca296a9bdcfe90f314d9e4f08a3b14aa4904553534f93c62aa452b9241147902368b6808ca57b2da474881e7005e12da94bd367064d49e650f9277954e28ec91d89e0a36303cc00e480d901a2a6a7cec2590f8a1e4a5f1d1d317c53cc654387ed15093bae77b8adc9b1f09541e14d458fda46c2695ca7d14fe2a1c93a8a8497c73bec5424bbb807e00f4ac9865293df287c17a8a3a901b1fb454c46ed9e622b421c0ca95154e2b749ec8f8c844f218c11342318eba0e5c94b422d91b21d641c0422790ca0246b3c82272cf2024411682312dbe1d5cb7086ab257908c6b3c822d11ba024431496ef046236b41c4876926ca5bf423483272ca6066404783c2846359e411688dd012218a41188419082e185e02082af8d5616843784231acf208b446e809104621aac3578041055e02bc43d84fe815f237431496ef1cea02ba157c5a70dce12ecb9b8030846308b4b3c88dd012218a49808231055e1f7c4068b4b2d7a195c1de811d022e34ac018961327ca003c5f18040855f08b4b3c8a9710ce28f437682af0d0a1aac020825f177603141e28d2d2ea22aa483889e2855f59e4048822d0c522374b5e8b1a846359e411688dd012218a4b7787511cea007411886ab0d5e46ec3738465077a0a9c02042318c5223743a896ef2d7a195c11883bd022e129c4d18031165e3e72116d679012218a415788d90eae16b44338617045a3bac35595ae8c2f351435781630df108b6b3c80910c520abc3ab88d91106) (ReplayFast.packedGroup 6 0x3b5e6c088631dae12249cd8dd519e222648f3d3f315fe4ee276bc6bf02363b5c2d98d8110c617842f491790c4a555c6788533090a22648ae88ad10d622ec7d482dd011945763b09007803a141a76bc02d095e45e26c0c6c10d7e010436086bf085a401c6c09639077a0944b8d4d8190c61aec08d96b91dae50f46c0842d0d8218ec01684af033a17a402f93f315fe479c1df886b0ca20ef42ab82a70b0e117c1a4838524322ba45558ad513ca28fc5768a05274220a404f915ca4332b9485b8ad2a3cf2bfc9f9886b2692471492f90b7138d3f1e7e3831d04fa13c28e4ca23144a3524514407d80fa3ef2803c8631dae50f4216811b077e2bfc08f811722f21224ad74ed7a2863606b1a87de98a328e44e89423145d26de396885309cf0a9c8b743418846202c45e411b90c6046c5714303a0c6558a08dc4e70606195c59591e30ca6149c08d87ff20a2314480387bf29a1046e18184e70682478c32b8ed7136e4724061811b23920c0c27386530a4e478c595865705a2360440591e69b03360418151e7a67653428e4c30309ce194c293934d16361f2ca50411b907e046c3e59403001d26de1a084e72392030c87089b6a393139c1818b2b0cae2d149c74ed786060d0459584e70ca6149c2d890e11dae00ec6bf9567119622d2894cae11442295c9e08ad29daf139c80383031656113a1a0c4e70606218c1a087ff03d6414476b87bf1eba3c746be93511e2d41468f186530cae149c0888d732aa93b5e1a08ed709ce401ea9082d09daf0c0c27387ff18a33e749a64c3b83ca3b5a1a0c86910c60c0c27383411876314489491e7008247245418ac715c2295c554900714ae2b1c0a3886b1f5228f417e923d13c6027c1ae8ee9121e131482851e790c60c0c2738c3b15ca47266bd95212a5d30ee6288c3b09ce030c4dbc86b136d46066238860a2532cac18149b795c228844db8a569f532b8452b96e1147930ee2738303112a195c8f186531876149c0888b2d11565552628c4e706064d340178c5108362c6a628c30309ce4d346b4834110c623a41818c5110123b966bf804098a30c0c27388bd085e31440204d698f9e22621a0c8690682139c181880b168a00ec01f91e30ca6195c16885271ad253426bac90f200d30ee1688d7b2a410d062738303168a030c5708a2114ae0d04928886b136f2b94b468a3d212645a43cd87af037a1cb4569434195c20c0c5a28a5714422b1c55484e701860a4c01d803f27be29bc7728c17037a0d04347890f200e2b9416896752a410d065378a8315c22b1c2c986dd03060d02273c86315c626dc43186ad0d821afc27381eb187535a68be90630e5226f6045832a89cf26dc43186bb0d5a1b0435f868506061dac2e5889d15062aa45638ae1008231ec3a1859305262d14405925114ae2b9467686771ff2401c7e686dd137a35a4a97848909ce131459f87fd029a052c0a488210bee221c42f83b29ad3241c4bf8ae514425a3417b90930f361ebc25084e70f2613141208b3f029a0ec24dbc863136e2b8a670cfe909721e542a88d74936f26dc9988ae50606218c35d86ad1022295c3608ac714de33846b486850ed618ec67691f10f365a7c00780430106179431b8c6914060db4a938a6f14ae0f3419783ef05fa383c0f991e71f660a541d84ce18606218c35689b70d7e1ffc0f5852f0cc24c643cc8ce1054e3b3645688569ad30c0c35689b726621aec360868510223b346b44ee390d628ba6b4c63b14de2a0c5548ac714422b9452b968d1ad21e6c676969f001e305c7e68e97008609fc481892d2d6a23aa766c6610f3635a26bac2a710a526de43189b715c531a6044945e936f58d41818811116b2b8452b96e12a4d204636086bf089f2d1402043418b9629bc5108a57068212246ba434194de2a0c5548ac715c2288452b93df00821d0c2c983c705ee0a4c63d8ee3063604ec2738f85098a3b32181c86910c62b8c1818c69119622d4329865710c6113c0f5859f102226dc40295430682559c1688839188b109423249b79196194c4db88bd0e82333a408c8cb1f51113e18188b518d221ac465865321c2195c36785cb0c763114408944d22520b44acb8ccf0ae20c9c22786f6a2532b9452b8a3d22522ba4511835107a645a4849827f0f6a56cc5af512994ae3f869c58ae09023232c329841b117a15f463c881098d3218c57188b50606194c28790e118d2030c7f09129118e48642d585a5199e42e44db80310fd65c745728ad316c62b7a894cae514ae44a45748a711e4a549a894cae514ae29bca5c8ae09fc331a445a83030ca6195c89488c72432169466789b7100e0d0437a86211fc144a618190e118d21b3c2e5863b230218848e48a5715ca2ba45118a71268e3fdc84991290f6a56ca8e4d1c915c946062f295e30bc131a65418adf116a0c0c87093c318d2568c57286cf0b9618ec8c0886b147a4d24537826d15522b844f187430f3e30446a4809f027a3e442c7882927ca110c0ef906d01a1460645a8657022e047408f91810ca54f0e32b811d0ca6231c90c85ab0b4a14ccac9842d29814866463865727861bdc31095d698d32b7c45a83030cae194c08e886b18d2045c08f86cf0b9618ec8c0826d147a29bc5108b23180e0f74a5d82f50f564864abf51c994de2b84a5d8a20a30358a4018851f2d5531a618190e115c9)) (q (ReplayFast.packedGroup 6 0x68600484f90341094e431811b060612cc02e8811095e12940fe8d9d04a6322c6cb8d7f001e4bec435825703b24fa45c092671eca3ea452e8ad915ee56c453a4d978606204402e8c8b293e07f2645c1fd0236129425782531b3a12cc01d8b451016003cab687e9051e553432b42538236218c92888992d722cb4007808b10d60cac19381d507410176408811b060612bc0fe86bb0d7e1b0412980830082202c43593231bbe0174328811500623834643c28f19150686041811b24a2226499181a12dda2cb2129c6c10d7e01040fe811b0606129425788112c6a1b0435f84b310c6202c007956d10d61fa4146828f11d222b445d83252d72094c195819d08ca321a6b4cd970cad334639f8a06902307f44088d9d03fa046c18190951ad235fc2598cd0a3cf0e7c22f509582360c0c2598d6903fa113c6684d699022494432b8303023612bc0fe8d69022e35ac84a860f10d62aa44f18a21147a29bc9508a569f8f3f1c50f4d699ad200c2408c1fd0606046c2599635102233428e4c86b1be34d3c53744dd837a0caa181c30303fa046c59591e30ca6195c29392a51be242e410a8fc5006245749c7800f03b2095c06184dd27d206ec28382230649457601d8b45024137c61818b1e969f2c345818a2686072d3c35d81fd02360c0cb5c90b9042a17a4aab852f0a4e4a9499d803118761b0435f81fd0236218c8ae804104a7003c129933691d300b40158da70fd214bcabb4303a6322d3c2f4955703fa149c29796350d821afc08d8863101622b443588bb11d237c40408303006137c62f4805f0bc218948bc800f028655b43cd8b5f073e118c571947b1c2a37fc510909327d629225afc755268523a645d886b115a07f440586bb169e17a4aab933b254a14bc08d85e10c4a58d436086bf10c645745af88e901020b746f8846498ff554c97189ce96bf178431285e91c3e45e4007802b16b655b25a7c6c10d7e113c0fe48e9ab821c9652e8a7514865bc455741fd823607f4356861d0cae404487086530fbe1c9466780e3007a16842bc86f10de6142c465813f033603a42f2472583fa595c08d425d98fe2bda0fec86315c6218c08d8725096607f412e84af11d21224afc48e9abc64e82392c25d03fa2d7c39290b901862d0c329472590c61c940fe811b04ba07445af86530cae085416894291f8a17a4952803d169e22f447491c9256245728e4c38527760c940ea95288e4b046c12e81d1061207f45af84df10c6172c32b92511f8a17a4686805f10d61c949f9934915fe497c94d89c7155249dc38d81bd2435327e9b38a6c84bb07f44318c9f28c6218c0fe8c9f14ba289c5af865724a2040453a83c704ba51e264fc1fd2392046c64f84b30912218c8f351c98236327c25981fd2bc6122443192510bca495c307886b276e3f1c5708c2d15bd36860f08236993f2d7c58fc2f1023520be1c88da085e35b3c7f141fd96be07f464f811b09662d2c32986570bd20474178802f27822c7c91642f195fa153c417821f83ba1cca0fec86315c6327c5af81fd23921f7c9709609221209540ec83bd05220c9420d821f05e1472664f811b03fa0c245af84df10c6172c32b925111325ae4b048d0d051e21ac6c0932f160a21a402f91c8a78310b4b0841fda7821f7c4318b5f193e046c0e886530cae0854952811d03fa00bc8849593001e14cc12a81d90af20c94148915d043f087caba41fd8cae047432992a50bd2046c7e2821503a2218c57e851f28da4574417804103fa0754a0081baa783218c5af8c9f0236074418484df0b96195c92888991f8a17a443586531a1a4d24b17828f00be486e99791c9841a4a1a64fcb5f0236327c25991c8963f00fc08d84b3163e5d2c0ed82550eaa4fa28e4c6571696045c8bc4c9f96be195c08b8b4b0236218c8bc848915fe327c431811b1696195c08b917915fe4fcc24488990f36563a5afcb5f2635399e0c1835522a92d7e08d8b5f09661aec3428b7f0bd218948e490b92436399caab850f10d62d0c3aa8adf1bf22b9457089e30f3e35245548a572c9628f442d885f16920e943c24e6796be472435d811b16fe189425982150d821afc3428041085a52fc4359639001e399c2608aa913c633bc51e521b823612cc39251c996be046c25985e900be2dfc3129635243621ac98291c8a7730e945a45305ad1a295a90dcb5f023612cc2f48b7f0c4a387ca0b51c9a392288c90d8a3ea39347245128a412437554c98251c9a3923524aa9921b14894e8644c93519b021f8a5afcb5f2637218c5714b6da0322db485a45638ac642d25afc6c10d7e2d7c0204d81a63622625afc86b1b0258d4431943d16be4d44af1832b27e606f457f93838e362b4a9a8d63510c61aec08d8b5f2d72360436085e92172555c0ce92a51f52108c99d915d070a0b744568466a67712146ee5277ae4a1e744f3924114e548662a2853f0db13b5e57686fd15b533468948ae496bf360408d88631dae4c8c5af848923ce1aec431925110d64edc7e38c3d19a22bfc38c4fc794764a4c93b4b5f90c6046c991804300161afc26f85e900be555c29985370a9e22649f9886b287a172ca3d8b5f2a1a4864a3d8fc7279d48665128737143d3f1e6dd83d32aa63f1ca2a4b5fa87a4ee44308471093a25ec4bf921916be36ec9e78679120e0f541f18a10a4334f6c56d93831451) (ReplayFast.packedGroup 6 0x1743428269102e2a5c0bd84df05263e346378ac7086219cc89786d90db648642ae859702962cc2218c26926622b920bdc05d04d24cc464b805d04d24cc435d82930d0a10c45528a6714fa571c558888d0db60f7c0bd85888863097421883a304d24cc418488170d0a2b7c5638f8d15ca19cc8978ced111a222436c8c5d243239043d68fcb263d158e54184fd8e7a2b4a218c05d04d24cc435d84fd04d210c402e9331152e07ac227c44f158d13f650c94e914cd113e5ef8ae4886309a4998926c85e739047c642d19c023312134c86300ba09a454e8acd15e22bac456889523962bda134c6bb00ba09a45558aad2c6a571c6088ab084d309a435d82d100ba1a141798a970b6e2b8439a87430e8a2a0c501886b03c6592c1c5801b2de50bce56f8ae110d61aec12e868504d20b4414982f3147a137c2db8309158e29bcb2591850606162c3f79045104e280c15e81e30eaa0e2c94c43038b6e17dc05180a518da3e3458c8913123a262403984c91eb61762179c5b71f1a17dc5378ac7147a02948c28a831d6e131416d87a3167d09a635d8aa915be2b4c02e8a970b6e4fcc134886b14ae4be44304269a7e62bfc31d842d216e09a216dc593098a313471086dc85a32b845108adf14de52ec134d63515c9097602e8a9684470af4725421594422b7c54b8ad31552048663181c30f3a30dc4078c2d07463e3463782f3158e3d0c59a8903014225344c68f0f04961fbc09041fd8fde41120e8cac9158a287481789fe83432a1c6058ad682431e0c2b18dca82372a0c3a18ae0811b5ca4549407d95263174552405d8236017403e86ad118e466203ec121011a017403e87ff1656414402041218236048402e9331011a195c03e91e30ffe167c5a2803b289a59642f281a1022a003c129969e824301f45a2803b05a2023603e86bf0d82023402e886303d6010402e88c9023659643ff82e10846048442b916d0bd213dc2f241a19ae600c416d8dfc811b4c6402e811b10c607ac03e96590ffe22b40908d6b10d6023435d8df0824335cc01882db10a1023636086bf089e01f2040c46501d6118203ec05d2662046c43181eb00fa023404084b3095e0682040c07d00ba0234464811b0102074443490b910c607ac32986571a1a0484a148f4d0b52153ca3688590a0e0ba400e41218236074402e88c90b3e106c08e89b1117a1194ac9801d100a20e4799408d810201f4431811b00ba07ac32986572d7202340fe95e30bca13f4af1811b095e0174431886b2556333c01f803d02420454a3581d52a990486018812103be0b9400491c683fb218c040811b00fa194c0468ccf0af201742d181eb25c2582443581d906560c9499785df0a16088caf5408d810217a402f811b1f8a42e403e86530a1e5ae4431805d03d64cc4046886b16860972046c07d10d602042f4805f02363f1485c86572d723434329830910c601740f584df0b9602342d1851f0af2141c018801d2a8e08341a49286811b195c08e91090081020603e8863023601740f59331010212cc257808d0343194c4649543199e168c5f8884f05ce1f9a046c86b023601f4040865702020234259805d266207f2046c07d10d6046c04084b30912218c02e933103d6194c32b8ccf0af2047408b85a310d24ea4046940707da2d84a2d408d8c4a0234285805f00362b94b02932121f20c0a046c19f0c4a2042040cb1f00fb017435f86c1011a010408d807d095e4e6c08a803105b6068476588072aa213dc27d8ecc80fb023410a808d00fa1afc360804100ba046c3a68807001600240d085e90102555c3f085330e5e00bc2d4935903cd01f602e86bf0d82023402088070016218c0d0807d11920b840f58d430a66029a03ec6bf011a1b0402081a110c61aec08d808d00fa017499885e900be09a20d0c11f1b31023636086bf0082068404686bf0d82046c252800f2c72578c76584b300ba4cc4431939b2d7221ac6ea95512a9a417c19384f703aa57ec1d041a1a632023485c805d023606841d4c7e11961068604690b90d82046c0e8819d00ba068446482e1084611920d0c08d0bd2017c85c86c1023607440ce86bb10c6017499884df0b9618ec0d08269aaae143c435825d993e1c949a489c7238a4a6c3d286fd186a47c43c28a2f14ce27541d493b88343017c184842d27e621ac0d08acd155e29d45218e6713d106869a4925f138e471485b873f250d023636086bf00820174403808d1d96046c25784b32662218c0d088c905c2108c0f5885710a213dc3f38b2f2aa10686046939b0202046c252800f00ba12cc99881a110d607f65b08c7483431b0435f9638811b4c6435f805d023607f43a68b7f176a1cc43e9974b0c4a1e6c3f085e91c3e196c299800d03ce0b7c0d088c9084602320d0c6bf0bd2387c32d8533001a017c431805d26621aecb448269034209744748dfe8343201c21881a091d32c0c44594b1253522ae1c1801b2e7520468bb839b01f10c0e4f7944a83fb0174998811b10c645e42f481412d5a07f446482e1084645b20fed5c1144e306452e41a185be585a02ec05d0d5a046c32b861d034201642f241a183fa017435686530a4e046c80890e10cae478c595861d034235fc0af86f51156232caaa82538f3636a20d0c0410076202c474915c80bb046c18184b3095e204412981fd00ba06846b48c870fd1))) (q (q (ReplayFast.packedGroup 6 0x47c0bd92510ac21c9402e82330c76194c061850f0082051c27c81a3152e5b9c1d7cac714de295c5708a3d2b9a2b4c1ab909d0b6e38b42c383af0dfe124c633847f17a6131c8bf43af85fa0cdc05188f50d2624cc08683ae8e4b047c0bd876d11721c942968b530f311c963b6842f0e491db608f8b2b02f6047ca8887258466010236ac1b504151afe1f1889088071e7c17e85b718ae222c381870507ae0f54608867b0d26100c8734693920e240c4798c8701463ba2227c10d076d047e554811f0d262b840f5825d089e4b1a349c05d023e205c77643eba7e61afa08fd25110d6047a168c05f28bd07f61438264823f2b8c08f933115c1047e56f805d0c76047c5548a970b6e2b1c52b8a6f147a573417e835718ae1c0c38281fd0066091c774909d0772028c727810c823f047c554421585961e8c411411f902e085408f8aff0e8a2b1c5378a3d1406078c195832500be0e2c090ce6713c5047e10a812114de2c1c02e8a97158e16dc18483a3110a08cc0bd8a3d25aa202c2ac82d1023e427434787a10f4642fc8bf8444823f0fb434983bf0252060484d811f215a078c9ea42d18b6e202c18483a3110a1fc458c8913123a25ac4808b7b05a20fb484e86d50e4a3a349a083eb05024de473480168e4b280c0fc81e305fe0c945a4838b13c51b5684e85b710160cd419d8301231e027c03985d70bb219c47ad8c3d22fe1b4441442d1877e045c99c4121842a29bc02e8817152e4fcc168855902420d5c5829725261228ea090c5b70c762b1c4428a3d15a6202c6318121037a0fb41fb832b077e2c6402f8141023e175c9ea8ec1038e280a168c23302f64b5210aca6f02f6085411982d10e861d145418a030e4a4b52168cb0302f6085412e8ac70e1208cc96a855905a21db45108559147a42742db880b05ea461c408868f220a1e8459e917f00522c64413844917a6260c0fb86d518723d6cb42476d8b6e28f4349969714411a4e2db880b07ee2c6434787a11cc91a3e4118821213e45fa168c17b0466085412e8ac725aa15643f88a21147a0bd48748f4316321a4c1688a030d1e1c94541468f9e8643a4964868f22fe5b2475b85f320350b4674482d08e4b1d545a586571096045c5c5468f89be1a3c96446938eda315a347c2cb08823b04580421580ba205c57f8a9714de0174581863b158e2214119817b25aa1564349872515a61e7441182c50d1e0852392c2a50e491a4e5698121a13a0e8c6318c3718ea440c019869302425952668c1bd2e25327e3ce87f118d5322e3d182c91045321e48788eb014615a22c3c2fd07de16dc6af8f510b0d31d663191030e6e30dc2db909d18ea2cf43f88f51163131d63ce9029226a208a618ca5907de28fa60cd29314752c7e58f8a5897e31d0c3a289f697bf06f483647778eee2bc46688ad68eef37043bb8a0896632cc45788ad70e7a2a1a598cb312a622a22580cb010dbe5c3c2c98e0114fa3d0c50a4b2195262c84562423390c608ca5b0c3cd1df92cd65268a5314be29648e58a5a96631cdcabe4b1f94963ac452a49c790d22a92119c23311d321a4554423380ba05ec11988e9152e271c584c0c3089d27be67f8a02938f05ec474805d0466271c02e82332d89271e2cf8c9691d308cc0bd8b4504ba23a40f589c7007e195c3298117199e2d0a4e3cb45258d23a61198b450d820972456cb6b03c200c2405c69321611f9e1ab8b0884674cc4119925114dd1c9656f8ad314421a3c090423382f61f9c061823310161c94570480b807600fc40587c71afa558c9b88f168e4b017412e87e726ee2b1c52b8adf0b6e0a4ca9381fd86ae0fbc17e8cdd066e218405180a50e061c144778947163207e42c581fc84672b8431d829300ba09743f3817b01864ddc57f886b158e069611985b714ae2b4c51e8e2d06ae0fbc17e924119ba0cdc4f181ef014a028c0d285f50b0e162c262856b208a209c5418a03057a006c1c5823c8b0f161c58c423388762c0ca3d85b7158e295c51e8a2107de33748748ee10466069439285f490233b3cb86468f95be2b4c61b868e8fcf05ec884468f95be2b1c5698a210d261a3c4078f43167d161e84e86ba834b1a3c34985b706ae42744848b19121e24cc086858705fa383c1d79241034a240a1d7c3c9088a09bc1d741a59212248401386710bae3ce403981a5182d1aee8bf8b3d079211122c3ca5b14aa1cdc7168f35167a5a043d9871a88630f2459e4303859a59ea0bdd31910c621ac0bd8b450d76017418192510846202c14986850b0e2a9452795c7156228d43f3843115591f9e17e8ced11123fe436c86db0f3638043c98403029209041dc458784ba0c0c9288685158e10ec1498ae504d319cc6768c5d1f1a31bc36c86db0aba09a2218c8c905c207ac2184303860601740bd8b45192d0c0e0bd856102f60c0c57f87c722850c0e12e886b14de161c57086bb155201740bd8b4526ee295c5638685230a31bc2db8293147a0d5c1f782fd1c1e028c05287251af62b4c44c8e2d0f360b6c181858b0ad62082392c3c7220a39dc0d791071e15161e34286bb1f1a2aa20bdc05d044e05ea218c8570b0e1c920bdc17b08461a14218880711920b840f588570b0e2b1c392ce950db910c612e84310d832b8456f8ac723962b9235fcc3114b510c6928817b90c605ea134c14b01923aba0bdc6bb1552) (ReplayFast.packedGroup 6 0x2da45ac8489152e27d42ec4b698b42169c020841d16892d6600d80df2d7202545ac850496c302b4b5c83430eba2d2c04a886b16c12ca68da80adad72037c1c8801b015a4704589c0d9064d2c2645c8b0911722c4c5948b6915621ebc8f24b69a25632842608ac11a8e44bc68386de96c32a5c5548e1118dd2d2e02e805a815b0d0c06f80950722006c056818d1b0e02145a58b5989822d4e54b912b15512d2e0b68b4500be1d6c3aa80952d4255ec25185050b4e154c2a59325113222e45808b09951e32845484b0193ea2c242eb49f58b7216dc55148b995962b3c5628d4719250d0e06f839100362c0401e80b5016606346c692530686003494f434381be0e44580818d1b0e021492980b50166006c6c6803d2376059c0b6957b06860aa428481df090a00c44d885a70aa64c941df94c5113227d445c4b01944e037c1c8801b011201ec04280d9160255ec1a18509099e134402080c505ba5ce2580c00d03aa4a145f080411602134c94e4343aaf6128c01882e306852d16abc80309657166c2834b29957a2b2c6508aac96272adc5628ca1154d037e06f8a2691732a7c5588acf1582197c34388b89613351c32f8ac086872c1c11e845f0686082a583c03f00760b7411e8baf08bd2c169c9803087d7318c1f54b01801e031452ec1d503fe08ea513c391064d27d66a392ee93d3351c57248c386d20bec93e430da3a6070c40786fd198e30d48ef830d07ca218448385c51f2122e66338cbb0db2122489d48938aee160c37c4859871237ea27bc62316fd0ab6425872b007e0ab427b884e90971cac6c9885909ef13dc5fd483f8b722b0a3b6c8cf11251d06193832501160a3c01847258cd2303a356d50929b1116e0a6814b066d10ce342805d21ba1a147e081ac86830bf472a425d84961e120d6c05d15cd066e77594fc823f32ac57740c39542545456e405d90c6047c356819b1b3a0974061811f0d5a066c219886900ba06b46de8a2725a20d04582804084bb030c219889504b910ce061811f1196230c12eca7515ee06b452e886b1096290a129c35513d106b612e819a8187066c08f86ad1b3a066c22d81ad023e1ab4061834115c21ffc3a040c38336116c0d6886b023e1ab412e80c30e4a2b843ff88bd0b0e20fc21982532865161e3e28db110a106b60cd845b0e4a047c356886b04ba030c31d876d035a0d042c389f5117201045828817147a28841a88b00960b047c356883f03220d0402e846508c60b8c1458285051a0cac1c393e9167655ec047817296034e245108f87225127d608f86ad0c760974392886b035a0d043a0d1ef0081161e12e8a5688b7066c08f86ad1b3a21ac08f88c703362b8408f88cb1186097431d81ad8ed62b9451e8a6f035a0a5617e8a56835b0d5c52b83cd07de3fe466e8c43243e0ec41d981ad009a0a52201c5470a92319a12ecb451dc9066e571886915be2aa40cd811f0d5a116c12e80c30b0e100c40287411179100e3b6819b04ba161c08f86ad10d6221402e8a9714ae28f457085b705fa3f842018e5506920d6c1ae8ad31406278c94293a500f602148f6800e8b0f066c08f86ad08b609743b6886b110a493c7d4425d90d22aa40cd858710d60974020811f14ae28f417e86ad0186315c9f986530cae333c91f484b85fa0fbc08f86ad16c1066e56f85870eda116c0cd884b00822b8408f86ad03d61694402884f10ae0a3437b86530cae04fcad443bb8f561eb4483419b823e1ab44258041033629bc20d8b591179066e42580410876212c08f86ad2976524459489f5117a195c3298117077628842b8851f25d21bdc37881d92bea066a4fac11f0d5a2d6222dc86908b527be4fa837113a922d6161890e88b71db422d811f1196231c44288b492f347ac672882088b7116c56f48918f6a42ea22dcaa9023e232c537845b023e231c570445b88b60d5ca93445b90d628f402e876d1122156454b8c110cf61e7c44583e11fee116c1fb83f9167d116e2c38891007a1db402e8c1129222ca40d1879f11160f7408f86ad17761b3c4638559152e19ec1f08ff70746221431d845b120e2dec569897909be40fc4f787350e8a288450181dd27aa5c8482349ef904220a466287f122fe07e4052833a92f328840ee8b69064a59043b392072e424f5222dd4bb182235243cf86fd0e6e318c7588dcb08b6247681f8cc49123047c2c386ad25a9212e08f86ad2155204616681f5174211222c3c86b10d22b8c08f86ad0b0e1db440880c31096295c57088070b3e22f453782ab079a2edc428484b95be1db402e8811110a2a5c5548a57147a16dc17e938b080639541a4835b13de2b4a408c11f0d5a161c21692ad11791db65728725a1c2047a2c3c86b15c6047c46188cb118e3ea4216811f0d5a31e228dc18d1c7d13e63a685ae823f218c434811e898f39cc03941a5953e2a6c6498a9482f712242ee411f80ba1c949bb811f02f636740d24233821a069c1db41a5955201740bd8725034a08cc5848a96875f3fe458991a2846701740d287250466325c788805d023e1c940d28c9702f65b140fbc8c912f106960bd811f1b3a2aa4435811f1af6494408f817b0ac2131c57f872504ba030c3f5876b0c7628f45378ac714ae0bf42db880b06ae0fbc66e909d15c22b4c71681a5006e07dc27c83ae834b069457044f98d1e146c3d98e82898f)) (q (ReplayFast.packedGroup 6 0x3bb670889f5158e58947768a911466346c89c4eed9dda44c451b4eeda1b244c44ee4ecd90ee22522f5c7290bd532462aa85e08e83225444c88770e821554468c8750bc123362f085e50aaa2bf203dc895071e0c9c0429061044e01ec7668325036e0a1c46888bf10ce3bb401d8265165a003c018803d119a14946484eed82465ab421b83be9dcb022c2f24ecda66a0ef275bc8d114dd3a5651f8eb114753a0e540879d150934be6978a949ce719ec734c7ab111139964488b3c9c9f0c7418c813905024302725d2190ba938fe2df869d216138860e185c510c10bbe14682ee9c1b19b4326853d111137fe2df869b1c3a17d423a85189bfb241445188a108161a544874ddf9dfe3abc36d4ddb8cc649fa6eac5ad0eb6142a6e1c2e90eb634026e0c5b9093236f633485d49b63470c2ea4d9d8c521d5c82b40f7810e065407b4d9b8b4e370a6ccce7511ba387c1c488829b2f00ac12c930c9b1b1f2c9734d7f8d462282698c5c11fa9307660e970f2e22112a426c627003634c41cb93ad007a00ec8dd884d25ca1b5636a823e9afb154437b4d6b8fae022c8334d69954219cc57d4d4780da175a6a1c08b233534d68dd8e090de134a62c0850a9a0f017c04485d71541340e46e86292ddd18be2dc910f1112175414081390a8e240c47c80291242260c4dd8d071a5201cc1878d030c5e2182694c0030092480a683c5b90baa151c24c848b0f7a340c0398049008e21843b993529a0717542a38f090a6a23aa67ec003008e4d4c7818ce58aca146266ec6910d0e291c02e8a36998f5904a9f4cc182de03f264bc61f0bc910c61e5843098eb29dc63a8a44990f2a9455886631545015e1938057252d31e66198a4498eb2bec9ff8bce988727ac5678a451582436c5584c419a6a4192608caa50b6e2a4a5fdcf2300ba27d25f9c3c3077a05a48794b6987da0ef45f749f596d227d45474bef9e42376ca244be19bee29125e9d10d0bb22e86545849915b52e7651b83fb14d12da64fa8d02968b29dc3348a6496574c5c5398a2518422902582c7b12455289e0f280308fa31f44658489b8cca5c0a365c4f500411b16358935c8c5f41ec38187bc8a6b3f7c17c8fd90f790fae0b780b6868723ec4c585b718de17d466680030991047eb699698815b00c45c58cfc80b71b1402d861b0c4a18ac31780ad0722006c29a889b06861d5427d84f3023e2c14018807b01da077c95496a1168a4d2cab8411f87220c9c5a5839101da0fac16e909108be0ad415c82b1082e108c11a8e11037a4c3408f43eb80f65a8400780ed16960e443658a27064a2d2c5958e11007a204c0de822908be106408f8b2d0a4a1e4208fc11f203a0fac5694a2780f65a84076802f0722048cafa822908be0e441148469118a10e48a095348d97532c114845f083e2e7402043438a6a1b1402d861b0c4a18bc056839100360d0c17182dd0062289c03d80ed2d42003c36595f504362cac4378b61883e0d1a595c8c5084a118a1a1c391064e1b14b4581df006207541c8801b047a016c03d80ed28822c1c1a186ca91370e44174889a8a6b14d402f8a2696132a7c5588ac10cbe2f7245cc7af1a391b2e2518041099e2caa1a1c21b0686082a362c0ad072202140c98d288a6b016c30d86250c5602c21a1c41f198102c6ae48aa880b702b41c8801b01f62fbc5b0882f00be022403d8175031a02c402d86cb0a6a22e41a186c52cf22d2c58446c58d8a2c268dd85092e5615445f98030868702b400d839101f601ec02d882f031a1b2c29a88b9016205d4044805f17de003c24286530d8a02b4417801b072203ec03d8bef16c20224058805b0d96063429a88b9001e12143298041212205d402f91bb055236340ef80310b520d0a45cd48f0c151b2e02d80ad26ba016c5b086cb11720b8c6208030917302b400d8bef072203ec0449679169601ec5b0823d2d1606d400781df099e4e5c01846cb816202b4417817500360e4407d807b0112017c5f786c50d965c1c1a146cb8722006c17485a3047a5a2c28581b5099e003a362c7550eb60d0e58488b90d8a2c045478a910be632ea02dc0ad00360e4407d808900be016c704857f0aea1d745a5850509120d0a362cb010db6351c54f4343952e17642dc8ab880b702b4417818d00360e4407d807b17de02dc29a948f00360e44056882f031a14d45f78b6100b60d0a29ac1d526fe01021a1c01b072202b407d823180f6003a02dc0b7001a0104848886910ca1b2402d82a9272e3ed206fc4d1099e02de362805d0d9502c605880ad00360e4407d807b01122d84b50800f105e0634267804121220b7426880b708462ebc118886e816f02b4417801b072203ec03d808916c25a84007818d099e010484882dd09a2020446288d110dd02c600d8391015a03ec03d808916c25a840078bef0162531c01840b189461424282875b0b365b6444c40ad8722006c06f83430eaa1d745a580ad2d7202c45b096a1001e1344193832501b2077c114803108be128c05b85350a0902de05680b501620d0c3ae8b4b01be2d8409180b70722006c4348b6905ba0ad411a92a903aa00c400784a30a4a58ca5b4c0410872134c1e1825904c200c400784a31b352d861c8808516b3064c6c34535a862121c2a585710a692ca69548030815b0d0c3ae8b4b072202b405996b91652017c04280d916c2) (q (ReplayFast.packedGroup 6 0x49565728889249f4d6c54b51e79c22562a889c469266e118a79ed1c51579045683191e726ae0454b3c90b901161ca488985e4822b1f1c57291e726ae1f1cb1590630f36222408a8d432b3104563df906323ce4d5c08a886d0f3601743e3888911c20ddc9bc919f281e31661f68462822b1e6c831962b23ce1f1c9ab937716961f2c3e4937f249e3cf408a84b32171045602e938b0d0a195c57e811518b20caa927d35700ba1f1c8f3962b20c61e6c6a1924f24aa4e2a79ec4a71e794e2e444958b271335a4568537f80ba21ba9bcd1e700ba2b449ab90630f8e350c6b453778f8e2b929abc7c726ad479e3e391e726af58ac3cd9388a3cf479c6a19062a3cf479c54b8aa90f7e1f1c831812900ba58ac5708ae70b6e2e6c52b8ae5204e22447fc8b3f1cc233a28f3d063285e1aa48f386570a5e245297ed28525ef01fc19351e7a6ba1f2cb15805d20c61f243e387bf0f3650bc35495a725fa1e3432b804115fa04fc97b88e310da4de49bf91e703ba4dda8f3c1bb06560ad49ab91e6a6ff075cac15379a5ee238cb0386190de616c49bb83911b0d4ddea41948923354b4696889cea6e314bc25680a6a6cf3724a37535da6ba1f2c3e48afd192e089a9aec6570d0a219cb15935980ba5bda9a9c5b717354d3e0cc862b0de51b1630a86c4a6871a2c951534190be175a2e6c85b1112173438c53358bda1b3c343933527f14cf6757958c914f102c6af88a6a6773e3463386db0db23d6c0c2855d1c8624d299bc2ab26c909a677e8268a34304d409e86da998321941ca819923423304bab533580ba2af2992cfe91b5e45f43c85323864a1da49b28468a633041c59f530986a63c3297dc033006a1fea97cc41b08c52c0654d8abd15e62b2c331862f16014b1e2f085e5273612bc57e500fa58e1d64113861f11b2220c1138397071a403a974c7590726454446d82e90c461b5401f96e2a5cf060436e52c7844e03743ef92c701c60174a9f94f6a58f089c9638397071a4b9c807cc97201e54fa963d2c725cf219497341d383a608fa973c05d27f94b1e113861f192e54fc44188672bc64e6c02c92c72a8e4fd4b8d84a9001d4b1e113953f2736017446e8c970c3e387c96396870ca54b1e7f48ccf0ae2006cb0d50b393be0d3c51c4d1fa58e27445078361145d337651c8cdd1469234653e8aa7154a2aac8598aac81bb037411341ad9b3e552a0cfccf11131037606e8895033e578c43a85e4833f234444a40dd912a21d40d68895119e4c0403d904f0bc21794244939b022e047470f819f267203748218d1f1fd2535a06ec5e500f617849cd8e1f01b6037444a88cf023a4c0408b819f10ce21948e042b5856a0822971c6cf1f72534cad08a4b1972294296ac7f504f54b4665189d2a59b2024a6f52c9958a2b243ce8acaa53f289494f8a1ea2bb457455052c7aba2552450952b1821e35e41df816d0c154aa699e8aa0817302e4007483f907e2a82950caa90d362ae2915c84b24561cb294fca151d62285a94ec02d25994a6e0cc88df08d11f4e3a687d2a53321ac6fc529785c2108c23352938c9204041e05287940a1e94500527f895a1cca93ec45f2c2a49dea0d82eca4db0b849ce5267833218ac37d5257950e2a14ad68d9e9c071b6c70186d8a4a715f42414e279432389c348805d1455493e00694cca47f1cac2558030a45b05c405b522b855a0a2c175521b810a0dec193407f80fe003a901c6b52405482651383249cdb1efc736520788c611a415582eca4071adc0205021a0422bea8f7c4830afa1e4a8f6c0d501ae011403b44e7909e21442d2848309ce1e528f1d2fd0421472e8a6831d22b20c8417d83db20e533ce03783690f66472c2ec8bbd10be33ca8e5c06f06d2456438b88c3064204f483951c78e0207e2732d2db241e39928e2d131155922fe01e88be892323bc2488b3ca3874804573519bab4a29828c7c9e91111461e3c9857d0f2d45e670f83bea1fb109c87e5177859a1cec109515d8cbe2b0a8a1c3110bb543ae87583be82d30f0c1de8169086d44ee30f93690bca3d9caad5135844e2a5c607930126b544be17a973c9aeb1a5c6ba5129a33e067288bc5b9221a1754904806d00c6445a890c2610785442625785e6a20f28e46e48a52a07b237c81e4b5f89662d7a882c4a50a0543e63599120a1e7058437950e78e5a1cac0f284b5006143764f687ed13c9436614781e8a17f502c57a505fa0be2ada85dcadd158a1a2c55b50b782de4702858c419077942ae20c8040a12b00b40158085274a1fa2836ca4106ba279a82fc7371579415e04f9138a0a324d40c45047870a37ec7d1503f95622acc5278aad1db22a8a810cad11a3a2b0a80ec0c327cd3f862a587909fab10642324fcb83323f2a679c13d19e53f2e315882e8dab1d643138867003e1b5411e4fb5954219a45614f87953a19a455f4f658dee1bd42d686349e9b1a6c5604f43850a0bb279cca4f05fa28d2799c08b00613c8e6e485ef1ce13756315801b1ba93c8681090249cb3070c0009159063204e472c4f1794f201745344f1191de3cb423685d88ee71dcc3234efd91420a944524b9787222e5a776c75517693b36523917b14693ade1c488dd110522fe01f84368e83279c64e8a4080f7225445f88cf00f61d0475b8ecd064e023c1df886707da089c4328eed154a2a8c51a92231565) (ReplayFast.packedGroup 6 0x3b1a7c4d449121e434c7c44f179ada0f02769c821105209dc14d88f099331a1c3488f1681970bdc3a185cb1932424c6a490c70f361ebc3da8a6d019604ec337831f19a229a2065ca6d05ee240c483894d123e250c76995152a22170406588609da729b417b831b063e0d9c0de8ed3039d545603a80012ccd544617b83691d7e0c6447581bd1da706acb898e5f14d1032e26184731da6032c274550f8d321a744894b03a37a21b458155079132350e6a18b8aaa071ecc59950d595e6435457654f78cde241aa73c0310de215442f052918572539a1acca21152e4a444f1434d869a273c1ac8a0ea22f19a488b54e99946284aa6fcd5d1209535e7cb8718a9a7236430f8882a9a316fc34e809d0bed5336334862e9ab70ffc6ad4d918cf2223207dc01b14ba16b43158d910a1a12041188f7501f544162689104a9970be40e754c98b022052a63c86d2bed53061ff974ca0c30dec83054bf81c654fa9c6cc0901f546863438663111a0a042df85f723421b6c43086490296013c48183ab27194b4e46f82e90b5a4b4a6b1c66f1ac552e6afd88070b5a1d9442854b18b4a528241cc19111be20e47ea483d883220f2a53c13717f152864649626a93f089c80792e8a93b21446c988149fb30bfc7ec54939dde524681e8030a91f18ac8c852138d4a484a943c62d198137de20e841f00812f865f09287291e0d641b88df710ce5262a47c9e50f4a27825f0ca0b13d60dc41ac949910ce2f82a41c8df08c611840cb82e7006151e690188bca8e71a2c6e44167a8e6059c95e5473a5e2059c0054c4583223112a36ca5f14922c8c8de8a10a8d71b6436d854318511dee2df8dff1ed6000c3bd545f92062c140e58720a1eb009c2a48541273a3b4487a545d89321cf442d871d181607240e581c31d7223f448185490a861774276806f0029516e8928188a8ab0d4417a90cca8970fecadc54498d420ffc45254418332237c5cb50838e1e420a83acc5d0baa3c2483a54318e5a07940ee913aa8531d1c6624cb98cbe32e2930c62724c1508e30f91512dbe008466041498292297a072c5b1007a15d40725417838617447ef540783320dfc23354018eb6336239cc7390f66071c77d41498b72197c2eb888d0272175444485470502240c4968649008e042c0a486da9a67127c6998596806b16e4324864719fa042c01a8518a7d71cf46e553e98cfa351a9f3c67b2cb6319a9f2d20f1ce6240ca8d93dba1a6228a9eac7b307b2072c8158b3299d30ffc67453cf8fea4f0e1fe88a2a78322e452d53bb8d2e449436d51d98d2e47629dcc1390bb918be317910ca75b0bec034831c8ba3216c42f85d0a73b3cd438d8719038612429c9d06321cd05560aa815b28f13f463c187850fe21fbc7e8538f8c4217947b38c0890230d4c40849179dc2245a426d6df10994d6e4429598979b5c9c5e652e38bda592a968c3092a0533864018ce0a0530174aef4c9f90e21c1a093c73b193d048e39b9028812304641df408380ba0242007c083001d044e089800e8233046400740bb8176003a03cc079001d016602c800e8087010c007400b8016048a092c00b024d030600580c08013002409252bd8012048a05fc009017d031600480c4979b280c4f18a8315c22f34537529d93b2277488789eaa4ef27f433489f8a3cf2d14534519b8e4e1412853ca2115c62a5c4f18a6f268a532452b50338cbe59a280fc5b9203d40862dc86670a7e175258ac01b16293e9634e8e91814a31ba684c1150f8e1e6c9c9925491032b04567868715611c9602f910c8bd7219c3e3811510c61e6c3928ae509ee220408a85eb10ca2ae443fd13115511c969c787c7022a418c3e487bf0f3621fc392488195864734550487f95ca40cc55c8877a39a2a5a392c8630f8e17ac08a879b2042229408a8fa48bd74e3c43187c7022a17ac3e590630f921efc1f6939323ce21fc39292e31a2a49dc74892bd290e1204684888110ee117a684c5b513d21e6c09f818b0782097c3c580410b0a1a14a4e472590fe4b448f3939307da4e3c43185eb022a418c3e387bf0f362374432819711024aa45728725233522063e587bf1a2a119474882ed214e0a9ca43879890ff479c9c983ed271e218c2f581150f96418c3e387bf0f36220493b8d0910fd22061f6939d25c6065c903887f11020bb401f929d0d0a2b94ac5919aa5a31efc9c787cb20c6064c9ad92d0a73b2374971c9e91f724b8c529535b872a21cc90352d1a71e0e54831819323ce00849c983ed022a218c2f587cb0f7e39d44328e1125a24d6c22f8d2d05da0a9c1e052d1ab16534a8f3c3ed271e218c2f581150ea24e749688e7510ca479a968c75127260fb443185eb022a1f1c3df8865273a4aa4947952b0e4b5794968947314221c9452851e7a3ce534a9ced0631a2a0efc7488113294d4e4e27b87bf0f92418c9c79033022a1f1c3cd9392a067237430f819720654e4e5728ac71112198c55c538f8f8e1e6c2f5938baebe2b929bfca690b7229929bcc25f05754dde2bd8482a6b705149d480f48bd7218c2f5485983ba06ea2f5c867022a418c3e3879b10b217ac92a53578d364cde51a83fb14cd463e9ad888898eb3cf457a45eb8116187c2f5832a90b321643e3886518ea0454831879b1a86463a42cd5cf0f8e045483187bf0f3621641c48dad233e444c46e89e92a0d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xbdc665831f00be13dc18485e90bca12d43138cd310ce347a669c74b11b652cc174806481c70f4c44690930a9235947b9881705ee583c3b580e3231a3ecc2028e3a81c7424cb07876b07a622342a48d6516fa3dcc75585eb202a038c534890b11f225544908cd3037a072472489fc99a7172c1e982f719960c7ca8a834f1c5d038e849960f07a61e6c7b98eab05ee0e8c3309181063e017c2f48cd30bca038c31184b91fd23384a90802d005e25c432d82110b064854131937aa303424c1e9888d1d5640543b585491aca17ac17b81bd0392070c48589551b6a040432b86851b92219c5178e4913e13dcea458f72a26b00cc0864f73958e0f4c44e90930f363aac17b83a316fa2b4c032875310ca2ae466885e9096a12b47b980b10e5a371c36396e49ee73aac1e98b7d10ce2ae417b90930f3633442f494e519ee04049cd4eab844e2ae47b98a968bd72c8c2f587092c1e1e6c07345eb980e22142f585cb044e493a2f5cb230bd6205c17b83f51f66301c2a48bc302623aac48589b90f7a2dd44cf8775128a069c0e7820d0052269c7a7cc0707ea2f0c0988b230a920bdc03288610d9e190c33f4eaba26a301c591879b0bd646041b0834b05ee0f4c7a7822d10ce28cc51d8a390c4e3aac51b918f99a217928c0c361069622142e591351e9e08b44338c78a26b219c95945eb980e0fd45e18131164615244cf82f71f660f4c2f580471216241c481894512aa247c4968ae1164a44d4665836100ea4b7c2e7810d006606cc4305135834e073c1fa83090746083473b94849e2b073c2b787af23022ab22f5c31b063e0d7c0d38ae112162c942f54e49a2a21d641c982e90c4e188cba94cd180be334418f456f8e1a15ba238c4711e29391e390871b092e40ac83d81ad04f2240a29cc4730c8e3e3429c8e491c8d44ae59e853d0a8e43242ed505d9e121754b4b9072a0674e1c0204eb7a8420f0a684ca4706b62832187c30f2681162e2c586890db131d60e1871c973b13248954b558c362d2c28640b181625c4a50dcb4b176925c610880b70ca51f96395974b0fc91d4634690328c531c048ce46178b161fbc09145eb928a073a22ec8f9120e24cc479846f21910c0e0e4874506ce0c0ca81827920f65c2a181c90b120e25c4480830307d106b609a813901ad02c60eb81e1291901ee058807b044e06b454b8ae501e703cc56941ad90ca089c4338c74816301ec57380b110ca237443382270c2e295c9508a3d1b922b9a079c7af231d02c698088650162017ca82407b95ce1d440d680f300f62194113845d1c224a8a22ec6291d6d01ee113807b01e62d5457381ad10ca2e742f58a17143611748e645eb93c644d455440f3844e06b4079875107124a142f5872d0e56079425884a720ba00c2079c75101e52e765608af3156232dc57641ad90ce06b43a882272c0603ce68480f2835b089c0d649c193ce29cc5209241155906b6432886715ce2704a8481ad11464d5c5ce4c75a62e31d20d6c9c1035a2b9a8d8cabb0cd22a624e0c86713813cf6258850c9ac3358454749c18bd61d44396872b03ca077479e84b10062129c45f89c102260efa4e0c07b13813cf611384832bd9270652b822710ce2b945378ae1079a270493b8b9093830b344e08a3c919f45bc01f848281e71cb439589a30962129c1cc407b90ca089c0798e1115ce1d4403d88cf260206b2467d6750f8e268c39591ef0f2d06b643394bc81e71d444678deb01e501ee03d8d7b01b901ee980886720761d4403d91b110ca2b9c5f781ad1e7946c6b3a87c7298a1cac24184b1094e00fc8b78398a31317940438d24a0bb01fca824f5383060dac06a4ded8e6612b40074d35981217923b6c1911fa91da641f88608c2f18a41c48dad0ed24c8cb299505078642c40cc808f0c2e46221ccc7930f2e15f429840f387321db43148867073203cc2d085a7110603bc4318d35044e54fc64b8a3d094a2b9c5378ae51bda57745104ded9dca0c8c00780311b523b9caf195eb056a34826d4cded102534d64318ae710ca31364338ab92b8a21fa5f2d17b15510e661cc95fd0f3640ec9c543998f3603cc2d3862901de218c1cc8867112a1f7c27b822724a91f7e3cd87df0fd200ac1478289065636a41de8bf302d20f0ca2189b300760164961800a8bcf0ef42148427008103ce31488830de21bec8d88e090c5221948dd40ef8eae23642d685e701de00bc2aa973481df179c0778c4d0c521d5c46c88830b5a414c37880f3031e06547048d9d008212045f287e10979179e46c85ad0c521d5c4418c4d20ba03cc37d40ef989a18a43ab88d9110616b469a85e701de417269ac8d90eae21946268629110616b469a8d9d01de4d8a709c03f00761b3269ad055007e16049ba4c4d8b5a23643ab8629003a219469a4b55989a2d545738f530b961d4473a822710ca2ad470992a29ea7219cb014c4d8ea231347a98e7515ce13dca98886714662f545324f5389ee2a4a626cae109ee089c54f8a911a7e2a625aacae726862b9c5aa8ae110ce1d448e78acf1cea3d4a5aad53110ce1d445648e752bfe228a04ec09d01322d5203bc07722a91d1e3a382c90f6e31320aec09d02b954c6a84928ea61329bc51e95c5261154ae51c8ad10dda2c9aa94c07f295551465a696ad28a12d3608e8b4c9fe70f8c7f9902aaa23444c1924ec787fa) (ReplayFast.packedGroup 6 0x431c18481b307e608341b38fb91aa6113e3678f9087e706cc1f990930f5e0f4c44690c71a9225420d9c3a3061222140718093102e424c3cd87af07a6223406785cb0a92431c6a482f7157e518c56c94370cc23bb45a5872d0e5633440de84b51eee0c7c058813b11f2242c7c8892112aa1b3ca8a80c70bfa18da067c0e308f2024c40b8a9d075e2534496920d15f2033c1e9888d21260bdc095844f063e173c03482dd10c206cc1d94479819e024c40b90930f5e431c1e98d49111a0fcc23c8aa10256254622781312ade0c5c0d390fb12a1113e84987af07a622342a490c71a920bdc47c890b0bd624cc4a2895510c2073c18b8053089d11e61f990930f5e0f4c4468549218e352417b920d075e242c496894d128a0c5c16e831b06ce073c000844f834e509216ed20d07a6223484982f70b9e01a4430810d02a60b721f9c3d3012622348498549218e352417b8ccb063e0da409d88f9121624cc49089552a2a173c034886105ba2b9c0d9c407081206cc22742dd933e2f0c89a81b2819f0f4c0718093102e22348498549218e352417b863b221e19bc7c38aa111f2242c483892112aa04ac0658ccb063e0da4a8a40cb87a6223433790930a920bdc7108aba8127038c1e9888505ee0c241d1805d1a6e024c16e9093111a15246d980cb16ea0c6c6a9827f11f2242c499892112aa033c8f384791a920c5c080804707e604348878eb5018e429cacf43f380660fcc3a5c271133d11e655e910f1535033e02e8d3701260b746d980cb07a622346a990930a922dd413f80291376241c36785cb1f22033c53985350e961ef2067c3d301260b74446805d1a6e36cc0658d53212615245ba827f121625546a480cf062f0f4c17b83b32ade0a7413840cf81260b74849805d1a6e36cc0658b7504fe0f4c4468d5305ee15242e586cf1f22190c43081ab1cb60f4c02e8d3701260b746d980cb21262dd413f888d1aa60bdc2a488f91242242c4aa831b0b963524a8a8ebf08f225142b787450f5e2cf44a3805f08e20c5c5818f25059a39dc22583f1019e3a1a581ca6d17b6298a23cc09305ba424c02e8d371b66032c5ba827f07a622346a98549121625142b784791ee1032e1e9888d21261e6c442830906c6385c1b48a7323ce27543d7862114da2c0c7768a670196298a55dc5eb10c118fe8338f8685bb36cc69b809307a62aec16e886b10d22b8402e8ab907a6431c4468d5305ee424c2a488f912420c6c4858955221e5454063890716ea388443081ab1b6a18fcb254a3795361ebc54a42dd91960d241b38a03146e480c21182dd08ce06644359552946f0d44465805d061221acaa98a372046443c64a4abb9a6e232c04983d31a922aec1a4835106d229044f384211cf52aee02e809307a6352455e853516e927c64348aac8a6b0f4c849888d0cde38ea049cd3700ba0f4c17b8817212622343cd85491576024c3b587ad2c1e36cc7558b750636354c1dd802913763a4c29a82f713e22a442e780691fa514d63d685490a6a27c42e78a909d2734dc849879b1576024c3b5960f1b663a4c755c8c706920d9c50182e90e9e52c44288807008210948a24e93a126172c3d683d3111a15243678b751aa63e4471dc3bb13e315241e982f713e238844304abb957636ce0718ae2957729bc55d83d3111a424c2a4881705ee0d8c60b88610636354c7f9918b0356241c8c687030eea0edc02388f293e31c143d689f09577017455d8a690b7e334e4348a6695770f4c44690930a9234dc367805d01c60bdc55d8f8706c6305c18d8d5304fe173c6694abb8b9621a469b86cf00ba038c55d83d3111a424c2a48363182e354c13f8cd39f2238844834abb957e16fc55743598b3e2014b4d882c812734dc02e80e307a60bdc04983592c1e2aec56a8db3111e2dd4336866f0396241c710966486b334dc463805d01c60c243ff879119a607dca3c8e3b0d6a57ec170834909061b84a5c85e107220d62724c669152938ee3ff88c703ee51e4b219296812734dc46380e307a60c2404981bd199638ec6d9c8c715d636cc1b4819913c936ce575836706a20da45018a3f13ca10845cb40939a6e231c6d984250846010490194b10b4a024a6d9cd37118e39242cf88bd100a010439688c7032236ca724cd370d6a480c403873300ba120c3c88ade9c771ffc3c989a30e9e46ca71bc99f1786091c08193189c5f120c39949f19d461dd44f84e218c8617140d3956e9a6f0f4c69a8b7d158d34d602e8ab899c3164c6b34cd387da3eec4cf49f19cb60eda3a5c3d305ee0d8c60b918b1c4117ae13f93730add0d3625a94b281c74a3c1e982f71d56038c30f8d3701c617ac46e8eab10ce1d2c30f83d30692220c1a68a3d080a267c12090931b761e6c3cb87932a7e52fc929434d8c3e23741a4888310ce13dc3a9802119820d322f5c74b1d56038c30f85eb061229cc84987af0f3629b47b389f119461d4c433872d1a3e075c69a49f186122dd40de872d0ea653a23a5c5eb14de038c755861f07a60bdc433915128460d3418d805f192d0d36184834d13e20d3c4e640e39d5617ac1e98f7301c629ac3a58ac519a6332c71b89ff0eb2219c93090b299a706f40e48e4913fd1d2e7b985eb01c629ac755874b10ce49844328a3913be2a94202923a81c73dcc849879b01c61d2c7498f7301c60f4c849879b1d56)) (q (ReplayFast.packedGroup 6 0x69c1d883b708120432019c0b9212609fc1e9888d0a92242c4aa8907128623e449982f7039e30d46da8053021a00cc0a9874a84eb02e484983d3111a152413f890302aa012c17b86cf11be06640d985eb10c2280c5cb83ed133e2f0c0d386431d723e420aad09307a622342a4804b0172033c17b830902560c7c0aa8acb04ea172c90682dd0bd60c54430957f10da506213ac0cf15962af4184909307a622342a480b904fe1e6c17b8a9b1f22188409d81312afe55bc4d681a70466463c56b423384fe30d43868db510c225542e185c111ed0556067812b063e038c184909307a622342a480b904fe012c06382f71e8a359447c89071216240c490894312aa05540e18c351e2a5454436957e82ab2af43cd81bd15ae2d2c396404b8172033c07183d305ee012c57889e70256424c446831f06d230146ac8ebf04fe152447c890704663e42025c27502aa0194106804b063e0f4c442888d13d2172c032820d2126152405c827f05ee277455a83691ab23afc47c890704670c5c4998943186a08ca025c0e321261e6c05c81bd16961cb40254233839e4294119404b8c7605541e98275111a424c05c960f0ed6012c9eb871706ca19cc5de89de86cb0f4c4ec83691d7e0c5a025c2752126583c3b5863b02aa019410683d3111a152405c827f05ee172c1b295530636354c47c890b0bd624844aa88612a2a012c18b43658b96038c13a90930f360f4c446960f0cc21dac0aa8065169618ec1748549017209fc0de82f706fa08dc0ff8043062e277c4f08d6503861c3448388f310c2170443689da862f424c1e9888d0a9202e413f80cf05ee0da46ac88f912163e448c6893312aa070c6da90a502190556071888504ea424c1e9888d0a9202e413f879b037a024c17b8e0b159a18ec5a58f451aca2a744858955062e28242f582e910c20554521837d047e08dc00f81ff1ef22b64a4c81c3186a19846da80430add055605c909307a622342a4827f11f224cc0718309074633dc029810d02aa372218bc309041a3ee213ac0e315c60c5c36783d3111a06cc13a834f9aa60b7213ac8df0692554c13a8a0285bb0bdc05c83d3111a424c2a485eb10c209fc367831b0b9e0c7c7c841b38172424c13f83d3111a152406782f7172a327c1b38bc30636354c8c681b30b9e0b7218fc0b9212609fc1e9888d0a92032ca7b431791be169418b86cf063e038c2ac803d0172033c1e99093111a1e6c2a4827f16962afc3378e611c6e2bac8c69327039221541748a08863f156405c80cf01c60f4c849888d0a9209fc5a5834f0b960c7c4ee85350cde463448381c901950c7e05c909304fe0f4c446854905ee0da46ac831f1f210d3e05c909304fe0f4c4468549110a0bdc94e8369180a3564548831f9cc23e2a18bc5a511be1b3c05c81bd1b66424c3cd8d93109e0ba440085832c1e0c5cb8980b9212609fc1e9888d0a92221417b929d24ee0da46028c9f1ab23e6c7c843178b4a237c18b8d930e5e0b9c25a9490862f40f43f042dd8c863e4213ac2e91bee118205dc5a51b26215c6ca882c81730bdc1e9831f1996033c849888d0a9204ec16e8709017602e447c918d126624846d9836910c21dd41d883b702a6011c18b810c8367424c07182f710c21c1c3ba899e81730bdc1e9831f111a04ec8498ccb0126038c13a8fb3076e054c02380b90cd25d0c086893112c606cc57c840507ea0d3a0d9c2f707a622348498fb301725d0c33985cb07da1eb413682dd0366332c049888506ce305c501874f08f20d944ef89e5253a27547ae961923c601021b2c3ed0746412c1b295bd14f111e61b38a0306a211e205cc2f707a60c7c8498275076e011c0808fb302a60fb43d682dd111a04ec3cd81b300be332c4428db306ce305c1a88369140601d448d892d021a18ec5be80b908f328e451794412aa502e605c89d914ca27a41b2c2e906c3237ca0340b98e9e0e8c396872b03ae12b4a558f750172277c4f289d5264e237c273434f8e0e0dd205dc2dd05ee0f4c18f888d0276424c2a4879b0366017c66580cf0126038c1d185cf009602ec3d682751f660edc0a981010c860434498892d123e268403a867f018e0da41b286cf15d62a7455f8a0926e22d2c7bb9713176a195c0eb86370c0e52aa05dc04b0b9e1c2409d85490f36017c1a488f9231a24843b58075018e0da41a7836106ca2a745218a7514120ba43a785e90bca12b425a84b3003e5cec11f949d03c2075c46f80311c1618dc48a80bb29550b7617b83d3063e223409d8ccb01c60b742e7804b08f201d41b48ae28adf23e449981010c863e440868abf0d9e051c330865720de5a7c05b80410176424223cc3d3111a424c2a4809305ee246c490892d11f2405413a8fb315ba0edc204864302190b7617b83d3063e223409d90930a92332c071886105ba0da40308ad907e741ecb3042dd85ee424cb07876b07a60c7c16e8ad2862f443c03a42dd87a6223409d90930a920bdc80a8fdf11f2242c499892112aa54546da866905b906ce57080cf8126038c1e982f7212622346a490c70a92033c2e581b30c7619bc18b8ccb063e017c59e88f9121624844aa951506d22be4705863f155e425c7d89130862f06cc1e98093102e3524863888d21261524337890b12aa0c5c321894505ee21842b7812b15cd06ce06785cb07a6024c44690930a92) (ReplayFast.packedGroup 6 0x2ad2199cefd19da377a0a4ca51149a0524529412f802228f402d84df025e48f41c395d5066504be0088a3d00b6031c21d84df025e1dec19982ed082e506a199ce11070e031c21d89f506661dec7c98327010a2af444c8b8b114a594c4764abd95a24574683477b93ea38443bd8ad1158645745508ab314c226ee75e880b26751dee6e488a511423bf48838a5b14a2293c526840d0fe61fb447d859113261dea199c87111c22b9c452821787da1182097c62501124424b034011947a22dc02d84df033218ac00888d7066600bc29b85a7157a237c9a786851c260bb4ad18387061210ec10b83a31376117c09783ed114a3ed24ddcac115622bec579931d19d63bf499f8cb71e6e1dea1d3c9fb0e8a2ab2097caf913ea223444483a71ac22a4498f812f0c910e9e44689bb15462ab498f91ff025e0e9c7814af995f62a845598cbd135a223255ec8d70666169c933463f801a4c1a199c62b247a00440cc86cf147a22dc02d84df23220e1c10b97150c7e0ccc5478aa3155a2ac48fa8aa68c7f2b0c57d8aa115ea47d456e433393ea33ac19993530c7e27f45608abd156e417c9f3964523fe1ebc4878995120616547fe463f99d61a6c89c8775012a2b6c39280f886672a7c54d8d6115222a5465b88a5192646c41f683bd08be097c7a14217a07e0ccc10b809501f2017c31f92a922622a4231fd3530c7e29448868a5e8c7f33ac17e8dc9211a1a6c31f890f075e2af2199cac315f62a8457a8a610cd2443c4488c671ff2324c17e83d708e25cb210bce7122722942008c62b03320ccc68b902d17da568c3678a3d116e016c26f8011042e01042d086f2934b3ce48664217828e20f410b8a5f14c2293c4f98a4d14b647fc9a993e70e8a23ec58c899b0b2a59144d242178c760e1c17e8ae71ce24234202928b16062c9a008c62b03320ccc8168a3d116e0e1c01d91c1002206643158d1717da568c367805b09be2b9c1c38abb052618ec184821715f20bf4738928b080a2c9c8668b03812a2e8c86f80f9121200e47918085126625544308031036209b47aa815187620ee4097815095f30a4c21d8a5f149e27cc5268a5b19d64d4c9f3874511f6266c2ca8af91146367c3f58a591606117ca19879b1112222c414813d059242ba581c2bd054e2ee257cc3ed113e3b0c22f4333870e1aac3578041116a18ac0cc91c100221a14ad18a3d116e016c57382179b9222941f68abb08be293c4f98a4d14b60af463787450666085a55dc41714370ef4153845e93774f9c4d649b9a4262f2a4d6d09b263d26967ff8b3c91af18ac46b49a183b208c24cfc62b03320e1c19281e51a2e581a45bc8b706b628f24b2cc7708c5258e315819911961bd446583870332480c211846292a311a41469206844f06641c386f5044e1ac4b7d804091ef1ac4359804091af066402d838711ae4644a8848b780b6280a45ac199291d20b63a18c22855f1f4cb8e9606844f1accb6140af91b2089c64b861f0b5a414c1578143015e40923dec2ff2e450e9e34f86a1239a443c140866916321ef41f0920d074d1ef649785b922550e9e14085b90baa175c2a38139167a42bc1d386a10d3e2c621d3c649074e22923bacc6f01464d4c4528efd066240da3aec91529551d2e5268a5f221e2942397ce2714391c1e39a872b15fd046613082590232043c29280308c8700ec01e85e702d118fe7a68ab08c0f2c9c66e88a08bfb1ebc56245cf8cf638aa2b7cfdd003114d62d28d950de1139e2d2804088f31d6c2d68cd92406370c402967087a70ba41e9444f8eaa2c421e9c39125c90d6645b8358876f044c01843978cd2319a1bac62126c6021c9b44365872239ea1b0c28911990d3e0cc837d0c561d547e5801b01662c1c02085a11c124d3a18fc1e328290c5e3a78bb2862b01bc5fc42dd894a178213ad1a5059d08ce41189791169074ea228c148367446436d4155870e4a6a0a9c25f082e0ef2098c1152d662d6a086c1151435038e071866f0cda242a071c88d11120f843dc890a819f2e9c01840cb822e514205cc72d03ae078489d40938eba0e5c6dc801b1812074c01840659c3e5142029d41f0fc100ce049803315cd012e30e9190806700cc10680b9241a014a019c03307a6012c44683092a76385c03281b3069d02e601983d301c6012c44690930f3602e417b83a3041a014c33c81311aa619bc1d9956f06d22c341b18a69034e27545328a6b0c4221b45338233231e5492029d09307a622342a480b904fe0bdc47c85eb1266014a019c0e30096424c1e9888d0a9202e413f80cf05ee29d41fa899f1786069c098890b11f2240c4dc89a5019621843218eb9006608347a740cb84fe1c343ba87bc8097033c086804b01720f4c849888d04fe15240a98155133e069c065820d039246343ba80b921260f4c446854904fe240c04982f7061214d44308fb91d72113a065d09307a622342a480b904fe241c17b85eb019600cc43041558172424c1e9888d0a9209fc025810d02a623e44b2892101c6031c21d82f7080a1c1c2f58375063621842e796ba82a7038c0678af107a60bdc33c81311aa62b341d9834911be066462c410d809610ec1e982f7111a055408686790262354c0d983b314060fb4174847906c22b1a086d09307a622342a480b904fe0bdc47c893304ea019410685eb00a7218418f80330002))) (q (q (ReplayFast.packedGroup 6 0x20ec22b883303d6096c34286c90af60c94143879527e60a541de8a56852b0bf46e4876883d720cc2f684d304e60104b5b8251040e0aea070c07d0022186c1c3887101c2134426984f5086603f407f80b5010a010401882d903b2117c2349501084620ec47040e181be01f4008861b147a22dc1c380e10c16025419383252c0e0214143828b02ce117c1e183ed052a0cda070c3870d0a21a4070947708c6212422f40e190e22b9c470896481bf21c45a5838701c207ac008861b00fa0e044b1842b086612f40208abb2d7216cc34280df05c2117c1f682b926aa0174b48935f114a37622d9c963070e0c9ca268656897b1ae45dd442b8022186c03e805d01c207ac1c089632d7217b451e88b7070e031c00681a3250a12f4281842b100a21042d94963816a1af430548418b4615dcaf745b38b660104b4f82e1108211a2402ca57009a3762215c83d157610ac02085a3254d0e0602e80110bda28f445b80c704e620f41c041eb81c201f4438805d00b60e1c01781eb11c2481a219c2311e7603e20f5c02f0022186c1c3887103d616a4219883d15760e0421596090a0510ce02e80110bda28f445b84328ef717b4219c0c704e72b9c52b82fd164e3724202804d219a15b4097c0011c79013617e8b271b921014738908d219a15b471e803900a201344aa886119ee0ee41398f5481c321c402e8011147a0e1c0c9818d025e07ac070843309a2134c02082e1262603a41188ae70e9616a45aa855510a645c452b474ba6fa00c2219c1eb01c2186c1c384330b52142c317c0e9064d10ce0c996b9070e00c4193861b01d21424b8e8bff2aad096e30d8b130c1503860c6838104b610ac02085a301c1096e1c384172d5a0ef4128825f04b65c6c193942101d24e5a1c0c4d109a6010420b96ad077a096ca10412f831a004402e807d070e21c447080df254e0384269812f09fe0102070c61b0c162d2c070850a825f004403e818d00ba28f40ba96b9018e10ec269804105262b9cac58a97158e295c34b82fd080a2b9461f923720063ecc7bf40df802210ac342805d00fa21c4470838709fe4d6203ec07d070e0c9c5fe8387010a037c1929339113208cc329828f2c5d037e5fe8233086501f65fe889900b60e1c119879b24a20c9c1928085171606f499093f30e362b9c85d92a28023004492888b7147a004491e805d00b60e1c06383090876137c4b189e9025e11cc06f807d07da108c2128041070229445298a4f0d0e05221c0c559102e27d426f82fd1c1e0cdc5638aa91016028c251890f132a0e04012813503650e06487891b1d5e01cc36d85d70701128e0fa8a0280fb10ec063805d1192205c4f4846308c205d40c682e10082201445e8685029201f436d8a930c5e2ad2239c8c900ba0e1c5c3841b25f224440c6800b257a0abe1188326825f01744f4843b160204bc1578149170e106c08083bd0662117c0ba86db15263c0c55a4331854e3d0a157c05d13d227d4184843b11020abc5478aa3154a175c88791e50272224498f42af80ba27a4184843b070222344448891135904be4f489f507460bf406f812f110222247fc83d70f6a0cc4157838195221a1c549412f8746037c17e89e913ea01f44448ff907ae1ed40978331951e0abe014898315f104be2fb87b5005238cc4c18af91525037e4f4874b111a220403ec9e913ea2b045588a9f13762b3a008d6b9025e004451e88b700b60e1c063843b09be2b9c03e80df08e6571c9818ceb055e4234698833115262a7c93a8691189e19e433b87f721a63abca3f4331a11a33ac62b93530b6e1c1447d89131316272c47942afa606571c42f8b9b06622a4c1578ace8663217c3488b9f066217da157c30105fe217c67580c7061219f4157840b0662243c58c85f9123601cc78842af8602217c43880c70612228c55e87f921a607ac48d82af00e60e042ec4473887611cc3bd40df887625ec5478a930ef61a445eb88a52ad20fb441e96ff16360efca57942101be128c4da497b89be11cc94488712b8e4d4c67585b709be1764244854512f60bf4ab4883d16060e045a5962b0e552c0e149840b1dfa010445186850a5a1fac641438186020bfc4898b190f7a3c44249838092f74d4c67585b7211a315c238890f11f62c644bd898b093e3cd44e5c0a3139511cea1390cd211a11cc5528acf26a64f9c44688892c8a4ec2239d08d219a3bfc4878913163225ec494847313f62ac461f8af90b7a3cb40548dbe95f3175484484710a8e127a239d08d219a3bfc487897b18ae45842db8c670d2211cc84f8775093d1dee5478a93153e33ac348833280fb08cc03e43a793161322119d3151a4901f60088a3d15ce0e1c03e8aab1532329456485b7014a1a44193808526721dd456a407d80b622dc0978bfd002228f457380c70876137c3bd807d11321e6c55e840b081a2be43f683a7152627fc552939126a608cc41089950a8216521d3c7ed18ca49d436883a710412be65568acb27f22a6c9a986710cea4cf255ecd9f27a51dee31d885b10be3044a0c90cd211a49d45cc87ed1b3e3b1454788fb07da504c2dd8993077a090460f407d80222b9c5fe83872512175c03e8a9b24ea2a3a097c011147a04bc91e8ae7102e031c21d8bfd13ea38444f488a51dfa10343bd8ac115622a7c5678f03173639f4584812d1d5d1dee1998a93299a) (ReplayFast.packedGroup 6 0x6741048fb914ae17941cc94511c3e1d5c930420990c62b9c98088650106029c27b806507022aa4563869110ce0e64ac5419d90ca020c0538623174e411c4328083014e13dc5548ac710c62b9c348886510ce503cac583ed1b5a0456b2983bc80cb219404180a70c465764032811502cb2194b8040dda7f657da032c8650106029c27b81652c1e57643ab8623258e0374431886700ca2134b6f8fb928da067414285e083cf583c444419d8eae2194041862310c6219c01f85a3117e0824a2c83bf033a140c2529329284106762d184cf0b025084429828f2bd5019605395d90eae21940418623258e00ac431806505ce236c8a8801d1f72295c41e819d097601042d18d2910ad01964328083014e13dc0b2960f0c4601920ebca6b1932299a032c88b278e01942f2416581ba2b9208ac38921ad02c656397191551029e4328083014e02c406e8165022a1e6c144828f15ca075c192832b10f60e24ba584ad04b5075e51081d72126295a0ebc86510c6528c573411582ca029cb8981db051607940f080b110ca020c4318ae7022a59049cd84ad00b250842f28a5710ea212caf241658162029c432808310c62b9c43381e702ca5c4c08a9641273612d4256803115fa245408b81110bca075c52b887510fa5794156922b087224420b2c0a70162079c432808302ca4e6c25a84ad0e522334018887510fa189c48a811704ce0a16667897084cf3cac4318ae714ae1014433947b007e525c13389110376347c5ec4165814e02c40f388650106218c57385e90bc221d443e86271fc6387c34286c720de01040b88165077e118c13541e790ca020c0f382850cb64e6c2a7967c850b219404188cd10f221f49428285217217a45a1805912e2378432942858e520c920f3c86501065c4c0ee81152c824e6c256891521cd0456913872a8163029c4328083022a5c4c1428661217a25c429380310162022c0ee875d122a0fac32b40b190ca020c0538115050a42f44b885270cc25c4c058803110c6079ca15934d022e48b49d14285814e0454b89886303c2079414381db16763adca1540a790ca10ac1c780a7100225c4215838f014e4c9c3f5886315ce1e3c142811d197e0f12142c0a70fd63cac431955f15cd029e1c7842b10ca020c22b828512e2194c3c880a7052a378a142c38f08560a149d7886501063cac4318ae708ae295c2028fe905b242e40438beb1fc50a163e289b30f26360c142885510e6214a22bcf9d01964eba1c7c393071e2b1a1c9c86515510e3e1c78ae510c62b9c348842b10ca020c433845707262fd222bc86315ce1a4421588650106219c22b8393abee1d648a8949f07260ba493086d5003e2f9a22bcad308ae295c4318ae70d22219cafb886315ce1a449f98f2b114a22841f683bd2ca636b4510960f0e360724a6f8a0488af218c5738bd71e5510ae431886515522b1c9fb838f10c62b1c4328aa915ce3cac5e88a6f07322f5c52b439990ca020c4318399005e149c32d934d205225c46e3857f0aaa2d9c2f48b1d00b10e6643188651636105c20c80412bde14b4ad5438f90ca020c82780dd112a21d42f08fe92052196c3e788cc87034ba48a8839305d2200c31186d485b317a42f286231fd10a56006917c816302c40f081d707d61944018955b2955074e1cc8793264e074ca0191e282cf219c0b3932684e71f84873425b801e578c4318867168205a2113c22d2dbe03ba10ec5830d99059e31680211982059c827886315ce07ae5108a0326122b920b3c18f11b218b41c795fd01fa20d40b786f881f34d6c44440f3a8fa3aa450040e1a3a62b6c54f8ed717421c7206dc62b200d01f6799930a80230e1c008807d0c365ae443880e10d522d2c4cf8381043a0c9c06d850917fe50ba070c07d11ae00441c3816701f2038446581992d72186c02d80f30b4e43e437986850d62010420b81eb08be2b0c57d883f1f6a0cc494940f380fa235c008838702ce5ae4b8a8a9715ca03cc57041eb8d0a1acc35892a3114a010412f88ec82cf066430d919081f3004403e85ed147a22dc06380e1119609ca070c61b044d01f61c3807d0649037e464929680fb0384017807d0022186c02d838710e2037c0f484b1055e134424387d30a96141419380e9222621a447040df836e004443480e1005a037c0088a3d116e03e495e83c30ef503e62f680c7216209ca070c0df0022186c1c380e110d2096c07c818d0d9218bc70440f984b6004406f88690c360e1c0b380f9010a0c94018828b050e076422f843302e2002c16c86c882cf096c14a801101be038443496b90c36016c1c380b50d9238242ba80db0a060cb40b3803103d6051494284a725e1059e1c3832d01be00ac145828702ce117c16cc3c3292d096e14a801101be038443496b90c36016c1c3825b0c1602d419383252c0e021406d81bd050e0a3c0f2828b02ce1424990845f078612245ff843927de4f1214ac01110d201f430d8a3d116e0e1c26884d3052a064c018832713420c9214ac8710bda0e1c063843304e60a5405a8041082e118c22f82e111c10a5607c80850e9507ae92581e881c300440708193006221a402d838710e207ac9af876083d7063400885ed147a22dc1c380c705ce07ac23082950082105c139429589a6096c192828f2c1507ae173874d116e0044b5c80df031a28f402d8387018e)) (q (ReplayFast.packedGroup 6 0x11c096810a8d9b0f5c7304551a47245f2072cf210aa20392365c49b0cce319a364cf8520f51b1ea248efd163119860ff91328c4f2a7c4f48cd6840b2eac1024623a0f61c72102c90f200106d60da82048c3f5c3c4874605929e2c62133c2671595146e0348b388973109428d417994e60d5c52040cb819622643e38b2d0f9a022c4de85e90972003482390d8822b226444a87c7165a1f346fd808b208e114408a832a81974c045718bfd0c0a032c44c8d7b0f362ae40bc8ae08197032c69246058c46189c980861f205a2ff421d88990f362b8c52b8a2115c2181432ac36913c518160958ac7204e42945cc890f12ae1814414862d8b262a0a302c60504e905e681686230c3e288431389e302f204a46924179950618b421d817907462b1c2c9868b170a562c4148bc107da0df46aa462f995e2b1a0bcc62d041a4cfc5638a830b2620b43458b8510521fd45e08e9911e205e4769827922d22f2a316c369158e2a0c5698a030b26072400988291186391a313d25117fa2b8457385b3018e40b421d8ac715064fec5548c7b178204dc84b88a10fea44947574623a4a22b9a30fd30117fa35ec59845b38c2646222cdc4d51a0915d6043850886cf0d9c7c0450987222d6227ac20b037259421c1c3dd064240ac02f8c850e390a2e00d838309ea0104100828b019d13de0598b1489eb006c1c184f5006215cc252828b03fe3dd49c6428b84760a2c11e44f5895e166c28644d3a0de02da25ec3831b0d03ee3ad80fa897734e4a3c4457a81216943b6804088571fcc58c43999a7623c21cac2ab2dc50e4e01f803b016d0e3e06980d5121e04cc828438d9ad62dda1b5c18306d63d4c9b780d68713277434389de87031a1432a8e1085b305c496242ad8f3a29b214ac1d5223d0a1e00785e4850b4b3ca554267a66a2ab212dcae10e76280a116c08924c9089e0328af6843b289ca0a4211921e40c2104c0870289028605088ea83d700fc1be8df71789074e0e283e322d106ee0ea8b80833b04f47c8416583b20dec15740e78f5a1eac48140af959a2abc9f1868700ba2afa049ce151412254c521407b83ba3e4a032c86315ce3cac03d80e7015e0e4c0328acf17a229da032c86310ca019403d8e11015e2b9c7958093179e29aa049c065015e06745348093018e0e4c03d886310ca3844795816515cd06761c988631e562f4457340af90ca2aa40738ae5015e16fc431806510ca01ec7088f2b18da218c573807b158e02bc21d806510ca384479581658cc616fc40583328263436c4e740e790c62194032807b1c222b9c43393012bed01ee0738deb00f5020e3348c0c80f701ec03280e7010621945548a9715ca493c5108c0f13c639d40988a03045a1d4c5708c9315a504c654b8aa9249e303c4f1820d1cea0e549278ae5152e2ae446e89f5221a175402f84891d4a1b2c01092bb2dfa2b84077d1f515a501ee431806510ca2b9c950886515522194431806501de020c073807b004204c44fa886725c504c60738867250d03be07788630106039c03d886500ca573c5548a83249e41dc56940ef81062a5a03dc3891a06454c03d40e790ca01944318c4d15cd020e0418f2b2b46278c4328aa9013e019455c886322722b9a041c8630106413c5738867012608b4a1181ea8127218c0328f2b15ce219404940b98b7e55ca057c0651571020e4328aa90106218c0328ae710ce57148988ab881070194795886315ce219404183950125029e03088f2810721944318ae700ca4a849518083041a187c46e8883014e1d8cb52886510c6019481d88dd0c3e02bc6d3956b043a54b42f040af8bc24ddca9640a78106083443180650c3e3cac573886510ce13dc0108cc101272aa455c905713c5020e501861f11ba220c431806520762b9c43296ef0ea64a8464093252a7d0196432808310c6219c0328c972a7e187c049939b2bc6047405388cd051e0a241de80af198e3d9c6cc8059275606ea057d53f15ce403c15a95eb25c24b0434284172bed029e432808300ca54fc049939b0c3e325c4318ae710ce52fc6cc80af201e029c0778fe90ca61a14afb40af82823d9c9b4940300b1029e049886501060194a9f8489201e410a049c86501060194a9f886315ce029c057813102ca2884049902901723fa452b8d0301ce29ba049c065014e2194ad380830c3e54fc43185550126204c3c482b916365542049c065014e40ec0578865010654fc2aa87e9051a218c0988165192e187c5738867264a36bc0498e1f0cae51440b3c6852b15059643280830c3e54fc772838d02ca15547d1416590ca020c64b866127ea003a098c0af00ca029c43295a70106187ca9f8c972076218c0988ee502ca1984814800f0a4e00c40ec8da91dcd059643188670aaa00c4147832507121f7a098c0af00ca029c43295a7010654fc81d886315ce28846518a572e8e010405c855502622c6c96182b91b4d02e6ad39747234e0102057c065014e2194ad3808310c62b9c9ae8cc701725c4ca1889a30f26204c8d39488814f2194041861f2a7e029c9ae8cc71ece12d473680b92862268c0e940a790ca020c30f80a7045a1d64a6980af071a2722053c8650106187ca9f80a71b72089c0b38fe6814f2194041953f2b4e415430f801d1b3a27247f48ee504224c9c6f3406582ca219404180a70c46019427b88632602) (ReplayFast.packedGroup 6 0x9bc7d3412f86f6486c904404d97460bf4097804c961b1bfc2664b0987ea465473c4b038e8a0862580c85b21092be64839073123e21c2561cf190366005c22182189583486424e45af8ffe230445e88552c1625e42d74abf85f623ca55ec9050d2a2c6255dc69725f62282482c90511412ade7008f7c956b45940a84aa39dfa2132548c62505b929a61958327070a07a2022c04511dd29463d68fae944f202c444888b0cf209f434949fd8f5a5aa21edc5e113d1008e1b1802307b64394038832110be0be417d85d90bae1264245813711d6112c49f82cd039d27d61b193d50932517480985d90baa01a487a96ca813705dc04d80d093df1c6c60591031d1d2776489830511e5273eac880710e2e472a4e5d3e507be3fba4e4d1fd0bb126f662e914d0bb21514249890311e60bec87249bb8b7623ca4dac60d26d1218e1668ed1039232d4a1444f38c4246220c3cc2105ea111c18d84f3019201140c3939d126d0b7616e886293670b7414341ef87de07ba4d7c37b077e088e047832a83df0bf41e68cdf1c0e0ec40f78222934f45e42f449a387da367a18bc2e9062d268617a908c876f0edc1de499f8b5a1d3442743b7876e1e424bdc1190f210ede1df811984be096408c80410a4245d41db49798aa63f824b8c4172155108e46f85a50082167c21182e12b392596174838508c1258e13c8df492a71ee459e4911a3d62462476c08f175123760d68d9082c30ddc6fb845f2252058401d81b5068d236e09b8f9091b32e3414348d7a04e243c1d7428b8c4a15d414584f7831a13da189c71b0626222a462c2e925350fe61fc8b18916f25244894883a4860bfc19a487d90da004243dc139215d1c3e249870f0f7a218243ccf5112f12026a3c8c451012010243acd3515cd21ce55b805d15b90296052833702b631ba438c5d92b2201ca433cb9b27ce2cfa178c68505e23842432c7970f2655ac2be929490c717842f284af2ab921369dd8eff17950cce9dd83328ee7198c32385110ee5212e37e8e5e8ee7198c68e8773234121263318c7a9087123438c48418bca021c99c483f99da1b64444888d1f56150c98f483d90b648122f1ce8b13dd16164fe805d1419156e444888d241e0a042a0c547231913ce1fc845b088d1246222814d0895058e2d285ab11be5abc5c18163032e2ebc5944425884a07da1afcd73264e213c77784f3006214842c242c1830e112a14bc3711db9096e0cc837b082a118c46f927c835f0d5c1fd9195179d01ae2e9820d2642096c3cd81af102e2b4c41e854906be07241ee87bb063240ac190885f05f20bec38e805f027641cc2448491120e2a5c2f1891f11e601d4246846d150601ac3078ac7155236944d785f505823e7a12dc1af15a6096c0e4835f205641f45918ae3209e2b9212dcad307ba2b948278ae320fa48a49f941af95a607241af820d15c2096c166855b052e15040328ae327aa45dc10c81af027a00a44c1883f20fa3b4442e86ff09ca420c24e483f964a20fa0d7c43b035d20fe3cd883d91322b9214bcae1059a2b4c106825b10521ebc4218ae4835f0a5c8568321035e04cc0fd8b7b120d174e0328ae28ab7019417a835f15c20b3457187451d12156c56981c9164a0d9c57288430276150441e80291206269c34193ad0ba6188a2adcae115c61d14384883f10823a3464783fb07ee0fe40de88490a82156a424cae700ba1dac1668827198a1fac4e2879b0ab238bc3c8483f95c21d1456f94bb15ca20fc421cc3d198920fe570874515be52ec572835f059a20f4563883f18d654248708ae6907f1e6c40d915f17aa2b9a2adcad315c60bd4570820d1d120d7c21d88411d1a42b483c8c8f25a20fdc1fc8133037e241c47c8b3d167e24cc2ad812d1e9220fc02e8ab90b8a193a420c3dd1af62b9241fc32f0876548a41ec6d7089604f460e483b884220c446384648fa31f4452b4831918e0b8441894788843106c2118425084220ec52b8041147a065c22985a505fa52843f08d7327e6017455c886903e120ee21184250082169490188c70ded1f460198a2089a70b9c7ea41f19cbe2aa2086c2f51dd1033601c895a80d718740668ad30392137c2e58369202a432c1c1806b11862cf4014890320f6251c4ac89830e3a1274002847105ea28f471c886b2cee2b9a066c4d309663f1455487d115ca137c1b488711aca043439a8b4b0eaa1d3455c8a0315c216fc34386631bb632ec65086db1c06191c04c80cd03e238c2086c10d17691f46086889889a74044563410d8612134c3cd8871061212cc7ca90110fa220d455c805d021a2b9cb168fe28fa33e544f19011158e2b841b484b30f8e2b7c7e28aa924ea2b9c02e8ab921b628f42f4830900be387c5d8889514ae231417b8a6f268a0c6a269c79b0fc21f445729011106a222c55c9305022e36245a68fc909a520d657288339a3a2b1a409c5110cce191a402c3770b5616946fb94828fd3216c54b85d50bae11c424a851b0e0a2b7a3efc2e92d251f1694581f300991e2622f884308c51dee24c93ea8ed3237c3a782e918aa46ca3b1c7f715bd1d7633b8e688eb3288c03789e48eaf011419b47538f264b2c42a418f831e02cc07e46b18082169435891be8e974a7c511473b8d362e6c3638649125e042a15ac207056a345237cc519219113867c684e125711b562449280825b)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4e9c8875293d34d1c35a46538ca62ae232ec65d157126de9a68ab891cf022c15848e59e762e32471c35d13c52386018807f14d101960328b4e81270194049477780ca1dda467c06525551c1e03287069183019478248bb80ca3d92457c0651661225e032961e91030194a97486f80ca576a41ec06529fd20ee032943a8fff0194997476780ca4f323b2c065276d18c60328630874301941d0476180ca238a3afc06514111d4e0328acc8dc3019453a46b780ca239a319c0650c651ad60328aea873b01941ce439b80ca0e6a1cfc065073d1a4e0328a428c970194578463980ca238231bc06511c918d60328a888b5f019431b456180ca2aba2adc0650c6914c603286388a57019454e44bb80ca21ba241c0650ecd1096032875e87b7019456c43b780ca1d82062c0650ec902be0328afe80ef356c77e890e80bb21a42b08077015e031402e8ab9158e2b945698aa90cc616fc3438889111a1eec3dc83e1120646843248f6b20f50eae5638ae50cc65a3a158c5e50bd2183c8be41f7a3e2347452941498216192a057c0650ac201dc02e814915ee02bc3cd80651c162222057c561029221a43ff80771cc602ba0a4ca6f07b605241d180c500ee1ffc02e8ab910d621a420d83ab03ee1a141db8a29143e198c68e8ced056222321dbcd1500ba2ae421285bf1562321c444879b076d10965728ad3147a2aa41a882f510c23f7c68e8ced1bb61bfc3dc880b0d250f6e03b8ac687571ffc7ce841b1a2a03145c38a6912f605046b9414980ee2b1c0a48a5685631ee498f414990d2017455c8149045316fc554414990d2017455c8ae5029207be3438aa882931ffc02e8ab90cc6192441e8b7d0756218203bc7ff10d60524114807709760194463947915c62b9451e8a6f14ae0d5c0f74229918e225a03bc06507da0524463886910d6017455c82b1287e22ec5718ae5147a2aa453785a506ae08a496c83db05ea0c04445888914420f7c92786690cda568c47c86f713c624840ba807687b70194571835715ca2c8c4448b49144258fc927422980ba2ae43ff88c710d20ac455485bf1f3a50fc2d28149018a2b4c4358a3d15ca10b43cd87bb0f72496c3c888550ea6213c2958521045e08a40218031064a04a4510890305ea41ec43042b1829229bc032805d157221a40a4886b25d62aa42df8a57147a0bf457180c515a62b941f683cd06ae0ac402081471116487c3dd87b910c20e2637f87010d250ac652b8ae5079a2b945db943284a701949a48a4304a629d20a4c4210291081e2d286f1207a0d7a0a4c8c70ffe07dca3c9643029220ec3c84149918e1ffca3c81f72c86037c17086b50d0a0314434886b00ba227424182b11ae61f0c3c6916d0a6247ec2f4800d0292081a158c06505c21a14463889d2bf62144a3285ad0eca17840a4c39117f6592a062c7ff0f7e03144638149056207dca3c86b7084657ea158c0c50842052606288c70ffe1efc3c88bb300ba4e642d2848302925b74020842f29b9052606288c70ffe1efc5d993990b4a1e4402e85ab0a6221a428788bd112e1a143708b17113a2fec02e8ab9249e191a062c0c502922ecc3ff87bf24b61e4408c8b868293158443487ff0f7e1e44287870900ba2ae444e876b102e05245fd89e90c8e220471281d70ab617520a4cbb30ffe1efc062925b0f22046458988af077d03160628bb910d21ffc3df87911766017455c84250e9a360c0a4916f0e661534a4382b103ee23244358eef27c20fb40188dfb155216fc971838919ba48ec39742b1818a21a48e4414980ca1ffc3df879100ba2ecc212874d1b06031443486370a1e2ae401f82b110d60a9cafd84830b5e310c2f083db17760522212c7bf084903163ff87bf0f222ecc02e80c50e9a109639688cf1e3903163ff87bf0f222ecc6c189b70ffe1efc3c88d83177221a45d9874f004223040fb88c910d657ec2128eef27c221548b7826308a61ccc06280fd290e177c07a48c18ffe1efc3c888691b06143c5d9939911822f0c02e8ab9178a191c2df940515612f1602e8ab9177a2b925e1c05d157222045dd8bbd8cc62b1a5ddc1d7225a2e447144bb990d21ffc3df8791176601742bd8393090647720a4c05d157227a40a486470b724dfc5c88a9e815f019402e8ab9155e16fc0578af71c16191a5d9c7bf29e12ec60328af715da2b6c5798a9f174230b25cbd3f30f02281456a907d14452e562d3850692f725ec3c94b8d80f252aa25dc8c70975201e403804096eb17542eb806d20e5039603288e301c92d9e04b88ee96b740d44078ebf1836070c59b4b598d2a35d20fece83150d06de0db81fc81db03b489446058c0a092a4eaca6721b627524e6c9cd21b627ea098c131143111f623e88f296ab299432f8a6a8aef160c2bb86f2969b2a9c6598a80962f2c5c2f04b4badfe4a8a5a1cac72ba62a5a288c5150a222cda5a0cae7167756f45c24b39a34e1e5c3c981690afa179a594c363211d2c763f894ac9637072483e8367063204e458245f58db217d42ae946a962b0f741b18c07111619e433b87ad1e1a2cf46ad83fd15792c4e3df879319621e446c19398924b243c4928ced1c32240a492d66b0eaf48dcb6342a38546246c19d80730272440219dc0490ead0a8e492890f1f860a8c19d45bd8bae4d042de8e3c9623486c7d1426f87ea464c221892f167a) (ReplayFast.packedGroup 6 0x15349c04e198bca17a4371854d0ca5385e3468b1887f30fdc1fc4e1593ce30b44f24e1395922b146168aca9c2329b415687189c171f8c44c414182822292704c65b16ba0f02703cd25022e16442bd885882832e1434281409c03099c6cf8aaa856334946bd95588283226432b86532a1634946bd852f02820ac4a074781801a00fc8dc82648a2f581c2ad86fa88a7065c22996f4846f1e143c087f70a2d08d611a82370eb6007a6f5d217001d378ea628bf90659377e29387969bb314bc3c848939126115a6dfc5272bd936e652b9473147936d629689709b6719d433890c09b5b19c47ed85dc9b5347fc4508f49114520ae1718259105536960cc8ab712e255e46cec1991b36149c03c80309b37562402086af0ca510ae3fa842a9b3347fc6ae842b114136466c887909b2b1e447ce8d918a4e00c26c4cc9719b6341a6c3c11d264e18ea69bd35319d62c62417cd37105d235645088d50db1360e38c87210e0209f4aca4d7580361d6c912828f047d0b3e3fa82ce8a7314e44304d6b832601e608b9121028a01e4297865a82df05bc32b47898fc2064c3c4482f803620bc58380409ac31a143294d598222195a417c0b50c3620ba6aac01b0eaa49ba6a9c5530b6134de00d87550b4218ac70486f29a671d0c4458891104647fc13c88f09a6314b43294351947a174c1a88a20900f232417491b31b26201a694c1170cad347e3da8b3c956f14b43cac6ab0ca515de37985b10ae215dc3ca427ba6d2021c833414d87da164c39e843b019a31ec5e08175026e053422f82bd1052209c3d987b10fea2ada066c6970d2a227c413827b234a033413a4d178d16198c1994b798a4e194a5afc0fd216e1bd22c8c1170cb5052e2c886910e86164c7808bc1212e31bc0a58e3525aa3aba588c5bf22f63bf490991ab1ea22de2587cae10f3e2b923f2d01127f90e0635b889485e31f945af8381251a3bb45c5955b08d612cc3aa8731037a2c3c02f8fc91f2a40441068d171442137c18e82f505f20bec47788ff00322c4443582f09a2f0e042598755161e3f24808925105e30bc457347e59f2a1d542598b0f0ba6113e32a8a2087033f247ca844f251a387c68b901115ce1d542598eed0fca153c1c092a285e30bc49514d179a6a2b9456f8ae10f3e404441a45618ac20da44ed422b85ea08aa42cc971077d135e47b84d70b620104879860a849f003c7728859049e4da216fc74f05be2142683cbb30cad341677e8f888b03142c2c091ba9a0700cc52b457d91be16942be9492862f237c18b42b785c20adc42a42b385c20acc42a4cfd8016016267bc11d0d5e195a66bc5a50d561bda668c6ab0de532a625f80409257237c454c6190de91dc62d68ca88edb237c174876c890b121449543b18d0a195a081c3b30762041c0818771048e240c454869f121d331e080865699832b9c44b8d9e997f1f4cb8e9354869b32c43a782e9069a1caa65ac3270656078c1d04c87990e1ad2652c74f19b5327e3a7949d10a20ae49564c9984820ef2302c29d0c09325e256872a992b0c9c192808f1839321e6cf864a990b1e8c3d0890299072e6c03b4c818a462fe2635c68b107d31669c291f698ab16a479e4c4586ee37ec10e84b50bc232c46224c519c3e17a42f28c4d8966311643685ae9887143c3294c1f80162ae41184c1d87865ab40db4c17807606dc2814c158fee1a544504c11877a0efc047832706560de4b2946bd8d7a1ae40204bf98ca6551432d4bf79d96333caf08656974f18945d34295a70a0a52156ca73055a29c25f3cbe715592fd6463947897e32fc45038749150d2f9e555879f15612f66555879d154d248e6978a9a8bef583c8f840a18b7e24fc4a1890f2a1e17dc7ad80a085b71d0c2c992e71a6a3a6465d8c3d05b5132626480731246262a3f3cf851cfd1dce05188ee8ebf16fc3b943538fce1a4c1a9875e97a716dc3488c5d1736484c77e8f0697a3157c84f902112312f164118543104d138612f85e68713216c1c442d58d0e138213ac27505a903863b580e097870be472c4bbb84a6497a5dcc6791d3909a63488268976f2174841497b8b722f4a113c22728a505760bb815c8c77496c4bd40098c76002255cc63b2579002e31d800a824b18ec09246c38c761b0a32dc65b1571195e32b8ab89767508455c4915922a2ae2294c529157119463288ab88223044455c4117822e2ae208ec11d1571148e2918ab88d7b1af455c46af8d5e2ae2355c6ab15711aa63548ab88a5b14b455c46b98d722ae228fc51f157114be2978ab88a4f149c55c4b8d902e02ba1c4c85d0711138632f84e0806b19a401a40e18e1203825bec88525dd26861a889a0969f102c8774b318cd233f2588c25318a12bfe442973095ef53bcb2e4af1aafe192a366c6631721189e31d86268d3b0f54366415d8d3a0572575c36327a906860d0864a95c73ea42e94ad9a94a0f6a067c61d019d22b63a788ac959b14fc69948138b72204a14bc749052d0d561b88bf681370d5404d46438e923b52281d0b10c85036e06d850281f70dec07d411f8eaa047a557c37b162115d6312857486970d2c90e4479919211e254ec8cb18892a26307910494bb0de452e4a758c3a366a07bc62101ed22ae3ad88aa882f105ca4d411984c204620bcc1790c951f2e3e5962294874f7c2e94227aa1a089a504d32b0d69)) (q (ReplayFast.packedGroup 6 0x23342f48bef0dc612b439187290ca614cc01f82ef047e58f44e08d9f29012cae32b8d432701123645780a11676225444c879b16562fbcb1e89c124ae367c2468aaa9677419c3548e1f0cad2cae2a687e304da1e6c1d188af1656284c5368a7914ce298c5398a2f14e23bd437e8b330386515484b848d0c0b18145b24b2b9656354c5594b2b9656285451889d7151a027cb394b2b915e15343f182890f362da4246c48d1446279451f8aef013e57fcb64448da4f235046e586fd11462e8c6cf848d0e361fe47a08b2b13ce070c04e4341958a294c51c8341159127a656883f514a52756adb826a930302646ff47c195ea0fd452d477fab762b9a0bbc44502ee111a36bc9db226227b20bbc1771c31131699f8a8d1566131434c8d4e8d6f471457a4497945e2754535416b97ee17920aec8af02fa2a3453c89ed14c22acc0ae8496824f2aa46508095295604045df40a18142349404588990f821e6c6bd85e909120cac0de80af0e422b4a050c16b024e4cc4a8380a1011238ec9d040a1824e21ac05081272a0e4cc40b588990bd212bc35b87e284ef040436b40a1824e21a444c812710d6049c870879b00be541c99880a107421ddc5dd93f32461028609390e102d6541c51e933109be27a42e5820d00be1e6c9f980af17761c6c6f88d3500be4fcc057879b158e275459d8719061209dc1f6943f1106156488181cd128a260480c8aa90f0a1dfc14f80a084ef1e6c02f8309077a0efc120828902022bf429b8ac713aa2cec3c286d70c823f6413b4b3b93ca399c55546d7977e2aa213bc6652b2a09dc61286d7030620a44f34127824e5ae40b54127824e05ac7bd8b3a9ac345ec450868b15492cee0b58127167639fc2e988990f3612ec1958327037a0de49f993212705350e32d8ecb0cad2cee30e85e48d8b1a2c562462faa1218ba093c127011639a21c6cb3b158d049e045816b024e3ab4018860f13661b14668886d071a174c0b590111f8a1224a27943899a309546c7850315711b167e28ead0062183c3548bf719a2363c3298f830d8a333a093c08b024e39a24eecd611aa6299a093c16b09be1b3c30e89b313ba2fdc8088d431be639d43bb817d14f22bbc56e883b13da2acc57a8a0d0f3a53442df8879024e3314487853f2061350e4ee8df097ef2fe45fb85e093bb05ac30e89b3011627740678cd184aa363c28185e72bae2ae42d08cd093bb174c44c8d431be605ac30e89b30116033c006802f04aa363c2818169157200fc29985e10ca6122434294bd2871233e217800a8d6f0cac0ef88ce8a03291c86d8ab282d705ac28086b702d622643e085d30a0243849ca8d35158e2a0c5378ae115521a1c16d46b7a1c238e2280c16b1af622643e08d25011600b444a86b70a020cac19383791cee4362280c16b113222543e086b71a4a022c83384ba82d705ac435816b10d205ac44c93312a0e438469a85d30a020224440855526a114063cd8e5900be2eec2808489110114064578e131b961d9c34385008a53060c1aa44978b7e2bd45778add28721e7472a862910f2123458e89dc82fb14a424b416b82fa21b444c889502fa41840b58e591c6e1ada0b5c16b15cd125e5388a67196e29ca0b5c17d092e05aa294c52915562ab48f48a4e8a531a6c8988e792a3a32dc52d44979be608e6a848be482d722646a18df3033e1e6c44a823902d645f42f4938117f2003c32b854f242a00f4299416b892e194c32d816b24e1125e28793f32a12542c3bf951c847322646a18df3033e225411c917d2702194c5ae9166847322646a18df3033e2254006904903d2179cb9982890ca61b8c46641e98a521e520bec1e9047239ec2e989e9113237cc3cd8d43033e22bcad18e29148e2b744f68a8d15ea20ec5778ab3013e125c63181bd0656017c8aa80d3013605f4272882110521fbc8bf4e299aa652f435186a50d0a358432986571fd22d742a785e91c522fbca26803d0a6611ac4e08d9f279e3a0c48949c19382296a714cd53297a1a8c352816916d200fc1498533122611ac7148d9f1d0728fc3de930e9c53279c52087bd20c9358634d94bc9aa72aac51a91db15591f665c29131154907a611c8e7f1132225435b87d7011639643ec81e88473174c6b0860d071a17842448e2928724e54714860d0bc2419c045838d003e2264648917d1c160034147828d0ffe109411c820b254600fc01d86851aa64cca714ce2920cd398e5c28ac69ac339fc44a88990d6e398c3eb8fe9158e2b9c7418bef04d62e146b04e838b221a2cafb4e7f912a381435b4e7b8ba6541c5368a6314f229c444a88990dfa1cf43cd87190912398c5338e7b11a629cca5e8d45196e310e3428c429cf72204731c5e90bc2022c3068e629c77022471d4e77801a4c2a73ac1d5269539b646c80309c73349404585e510d216ba0f4c089237a17a48be800d2c6207a4afa4e2981164ce24f4ce2910d638e44f4802d1cd3226444a8e638fae1ada72cc5af0bc9391e53c836d141938ee2578fbc93d337cc71c802d0ba638a41a49061064a34940de89e90bc6078c71d836f13ce318c4f04e3b94e6318c5364e398ba638a41a49061064e0c94045803103be178a71bc08b0fad38c600f8425047d38be291800e9c570d5c51e4e29908e094a712c1990c423da2710c15b242138660be917e8a9b386470f865b0cae) (ReplayFast.packedGroup 6 0x1cbc0eb95b70cae0fd469344c5898a2b9a281c6252311131626285330d16531c281453380122b1a281c4c50012021c26f87d91ac22b1c1d18aa909fb0a9444f85bf1aa238845cd8913131246ac23ac00308ea38721b0c36114cd131600484c518ee39a4279c117077d135e5d983be898b1a1432b81171cd1130e7f48bf8810f021c573448589fa210a043c08710da57dc0048485091b1a2c563448595ce021c05082ef0d0a531a1dbd62f11310bbe46086570ca6184c394408780120bbc04383b716822b421e3c9e914d50ede1778239010f0edc0438ae6876f48a405e408780120bbc0b585af017a021c2f48fe928ce194a043c0872c8d0bbe05e922905dd0e762938d870cb50bbe2e98ae705de17a444c84890f362b4c9f98a8309fa1c621b0cbcf14690bbe00482ef010e39a2177c00901420bbc3ec83ed22f10bbe004828d1cd10ac62d78e1f1a861782146c1171a8617a42f080870b5d02f61c08009801221ac05e41258d362aa2074ca190d363aca05ecdf3001221b40508009017a03a430e85e515ce04940438d25017a187400480a101d2225c57341258bca017c05082ef0bca028470f94670cad03a630e85e1094a12bc2f290111132098c8c4808718121234705812519a20a3c14685a10d56194c379848501d603a428596cd076d098e2f084af0c8a387c24640bd817a174a11cc3c704d6227c43f40bd817a35ec32c80bd04c635ec11c8ae684c722546bd88991656057608b8b8a817b02f431093630bc2021c2448fe902ba2fe4692817d2871057605e86210bc212240ae918915ce54248bd93ca82bb02f431085e100123fa4460865b0d56049644c83610bcd02f605e815d056222bc44a8d25113200b4094802b0f360e7402f85e90bca4c2c377800d028a049401d814704c64dec3f583c714f22bd454684c51042208c2c7917e878f45ec4518a6707ea293a1cec0bd02ba0ac40508ae705df0bbc4d48a190ac2299c74f8a4e85df56f489842b1912a07b47f482b10a9907b65fc86530dc617920aec899017a0024050815d112a1f3c59687cd03da387c08785e926163fa42408ae705de23343c5825f0dd61b8c9df42efa6f648041de42a98f16097c9df41ed8f3622bc51090fd22420efc17781ed07da1b5c35b833d06d238c443f8a79151a192456e415d912a164469240bd814202f41ce82a91f2e0f1a05ec0bd02ba028444a86e30fba2caa05ec0bd11310f1e41d87670d3645ec89c8d510b7e3bf47758f311ea2130c7ef809d1c290aa650c8a2b144632dc51240bd99e2002405080bd005e15542f48e1f24e643aa05ec03105120f0c2f385031c3e4c2c00581e88013438405e86210e46002446985ad0df606543eb8b7680131c8c05e862101420f1c7df8ead1f8a3f240438489094a30242798765107614cc004816b05521a4a004c0bd078e3efc3918fc5094a30240438ead0c4214cc0b5800909ad14ce018825519a20ef435488bf0a66194a1e3c723017a18841e3901109e6218a1e3c0bd0e46404427980bd0c420f1c44bc17d02d50f1e39180bd0c424d8c5d385e1010e382c2528899051230240b48cd1007e333c1e347239be61c8c05e889715ce13cc6434723817a1c8c7df80871a4a2d9a3cbcfe90f2d2d9e05e87231d361224310884115ce22bc9f9950b1c2257fc98b83fb185a28ea59dc6a9118127063f58cf48e471c8c27980bc91833fac3294723817a188442080bd0c421c8c431cf9710751c8e05e862113ba17847f483c78ca6061e34294bc817b02f430e818711a616b4a549024830f174c05e861d0142061c833805f1c3e135c322947b06a22884537831b078e295a26bcfc91f8a12247569439289e1236705904d1131061e05e9011091a02f430e80a1030e1a0cb1e41878142135c24680bd0c3a0d44367868317de27047e386d722621cdc50c8a67146a293c5758c3d078e306c0c346838bca191670f8d25224200ac16e44d7891a02f430e80a10bca387c32d86570a5a1a1435780412d5a5b6a246c0bd0c3a02841ce90110e450e762f085e51c3e350a05ecdf3017a174a154c3db0c961ad44608d4518ca1914ab940bd89ae1234833860d1af622bc05085e1003e0e741a88d2511321e6c8be800d090207b421282a9144202f453c8add151a2bd4324c863141902f6afb8ca30d0a295c30592b10179123626b8d7b115e028426b876b091a22146928895113204a43cd868316ce19245f74683915e0d445158a7915ba27b45468af5148e2acc6a0886315d6534426283f725ae27147a3464982521b3c2e58b3b16ce4c5c2f286ef028a040499b85bf22f61a6c9098649085637944c7868296cf49e436b91310d6e22944518a1914ce28d4350842b15d65b2404b939c9677017c70f91212ab611ac82d835124f21b5c89886b7114a228c50c8a350d4210ac8ac8b672d91135e2468b3b16d202848338e1f09ae2fbc050947b091a2da4833805f06a2542c5158a791d3e298226bc60d0bc212d47b383bf117e5ab426b4b6993ba2b9a59dc48d01421c8c833860d0bc222642a8ccf10aa11c8e4ee8a2b15ba2bbc5238ab30dfa02e2246c48d1af61c8a3eec6530e53387ca7c4723891a028459d88951a4a1644b1e8dcd0d0a195c15886528b23164408b8fe90a9b4e0432b448d891a028459d801f073a225444c854d17161f745958e1f022e))) (q (q (ReplayFast.packedGroup 6 0x9c443685b11b9a05641a98431149639c4518435384a60d4c8a08350886344942f687f3089213a44c38985086113a640f881d19922c34605443191fa10c489284488863126440f881d059a13b46059115002a018c79a427190da09c2099c5b9048a10c435d84470cd604cc2eb44dd960a1332122c5b909360912266c59522fe20a2138ce2b0fe61fd4487842b0bda22bc3678a830932437c2dc901f2b222cf458291031df5019e569802315c222bc0048a9700ce33a4554406784e21fd43f987eb0ed61b3c442842b1226263c48089890ab613741b6836f002a2a0c24c84ed09d2206c2c78c0b222a353437f8f3500ce1a0489884cc89bb13744a7890f0b6e44c484e8b050c6a292c31486bb004e126c12685d90aaa1c6231ac98f12822d1c4fa8c0b1df61a0438091030b1e33140e6455b90fe192226ec69314f909c600487f30ed61b3c26e8635085609c452a8a81154e28ec17e8e7906ae156ca9e46358c960d5c31a464b99d228d231ac6b5134909c63fa87f30856244c5bd8271149629f451882fd24820d5c66f8c57213a20448e342718c6a0d5c1388a348c6b243c349866504e309c451644dd8fd613745538a3b2262365c4db864b0d0a310431a89e089bb1fac26e9449028e365c4db864b0d56045cb3f80408d6b1a9474844dd8fea1fcc3f586cf0856137453e91311b2e2fac4db44dd89ba0d241ab835127660c9c02f8c6089bb243c44286930b6e4274898866518c227d45828a0f00be137477d46938932243c86f85b9203e56448bf8b3d28be2c1422287391b0519962db909d18c22c1419d86599e6a302a325cb2d1b2119266cb89b70d5e1aac020825f084e0ef2322c6a9136d18d60ca80788c0b078c24145f384c202422d8d4490b231aa4078c657022e3492052c0a51abe3002011c02301e22bbc2b0d51d2a15156e84e85f320361aea138c49917464f3c3a185b719d256442ec80391632243c58289551df6302c138855590ba3d7c79a40f181e22b9a2a9c5b90d3e39842a6c66b1a8d140e3f6838d90da33d2090cd3d0dc103c601180f114de1dfc6cf40f194e61f04a858af4804703c401186b50c9621b466040bd8d52194a011c0f100122b8405e8aef14e22a1454c874300462b541c6901f071a512444c879b171654247e0812910461a7c8bf4023801202f454c8ae1150a1d0c5388aef0d9e22140908a2300462bac4fa901f28924cfc59e93cf1631048600480bd15322b845428743024216e4630805f11320cac3cd81bd1df502f605e8ae6871b1aa410ac15d0cad02f608d8ae1017a0e3407880090a062a0c6cf83ed098a29bc632869f0fda3b3c10a8a208a071fb428145339a5e2a5450b86fd1666072c295c1c307e10e3657080f1024202f408d8ae70d9e1fb41c68a6317aa28c410189f7059a4cfc45086a1178a41149e78210871b14ac3f6901f18ca2264350869f0f362e2c411812922fe29ba05ec009071a2b8407887ed0a5602f45318bd51d4102f6758886d017914ae3f680090a0729945ea965e851f1bf459981bd064a268c4d7412181e2002435488990ca6195c2a7815d0fc63604147808f064a186409043db95362ba456b86fd07b513cea8583ed098b09fc44c4337aa1245ea10acc651b3e056c3f6821484ff13cc5c540f195ce03c4a84950b07da0efc5f2815d82ba2262078c3a30d9e0024442833704fe4fcc54b8ad305b606f4192832b1132067c078837b030d0b6e457871b18be07f213fc3370e964f7c1c684c504fe0b6c2dc83db10ba3bcc37e86cb0d364d4c53886c71652439459e43db87b621840fe8c5f0622318213fc8af0e964f7c13f86fd14e22a145748a99004627d2262c337115e1d2c1c68a6d15aa2a045538ad7152a3bac7678ce926a608569e78023042a2cfa13fc3db055a07f44918c5f093209fc3b3883d0b6e15244e796ca87b722bc38d81cb03860f6c1f88a8518162a621f8cc651b3e1fb48f5815b0c090f6e0d08a9a878f28c45208a3f1d6228ca1c6c0c328710cde1ed86b50c6a192c758852a85b72a6454d8cb7151d061e9c2808f209103c644c879b001222bc18480bd01e2216c42e8ef30dfa2bbc5388a852bfe2ba454c8a3f18c2282419b9099213a34dc5a480a31c3503c600488af017a22643cd87190e36030c0de89dd064a0cac07881870243067c44c8009024203ac37985530b6215c43294121a35e4e1468340f181e2156a05eca6d15aa2b7456b91db147500262e98a6f0a66002405e82db1f9212cc5bf85e90c4a017c4358a3d02422aa216dca83017a14cc99888e91a6a1a1c16d8ae083df018404b80d081d30be455f40bd8012381405e408787e240e2004c08710d2002455440a1955a2a9c7798aab0ece21846318ea31582171c0e18e508013021c00480e9014221ac69a85bf147a140c9e440a1810e34d42df80a114424fcc43081d785ea549a004c087263629bc0048087266203a45638aa915c20b6c5414111830219945ee40e9810e34d40f78532810f2b9c00484c5071a021c07484c50d0a4162043c08701d23f14252860f0bca13140b58ead0cae513402c8afd022221b412b89c1261903a60508009098a021c26f81d701d21f646b083c7054a15345248a6705ee102465d85bf1ea2218448989891df11536152889f1cf2293c65d85bf1ea211d458841d7898a0024050826b0d0a) (ReplayFast.packedGroup 6 0xa3c53744f39e5a2182147c5030012157c54b8381102e5b449f98ad310da2b7c44f86970d2a1a443fc90d3147a2c6448d895706ae13cc39f828f0302060c3698532874f30dc1d34533a23a14cc17a8e3c8abf008c9fd4533a23a01cc2de44f3932a30dc2998ec1120613cc6148597088e12649dc45338f52440c38d450380462b1a0a7c14f2d2d13ce6148ec10dbd13b68c289030ce23c9a1c0c023070113362668c2c89bb4fec45044cda16a3512265ca231cd6287224dc289159111fe34887a91906240a224cf410e5e228221ac1c90b721bf472a82f905f6203c38e838d20e508e64368238874f203c481438d8b7219acb4a43378b323db2168d449211a4cb2165ca990dfa2a52011cdf3004501c654b8a21180a278a011c0711af6008c108c86d2c05008e57380711af61634038802314e229cc5338cb709e5008e01184e905a20b2c26f83a304210b465568337059713cc038427f8b4e12c41d34211955216e434d8f8d26a633a445293cf071905f62a296ca8243367c1f6827e80e3174c537812110da38ac5378ae700e204840048ae110da2fbc67a8ad317464f3c2f686cf14ae2a5c51e82fd219a437c099842a80e32b9c03881210b22008c0578ae109be1b3c43685ed15a60024afb9601267e4f3ca24891313122c6454b889f099628f40be8a2105ea505c23f90e51842498c2d88f35012e20420bec89f279e4cfca24890f02fa280c16690a1160a08420bed33f279e51244898901041a006418485b9163225040be866b1e7e175c16889e2851f112491a844684e315742af8f8c82432b9c2e98121086a2b4c537812100e2008c0578aa900122a5c2db84df0d9e33a4135869b0d462b843fa842b128209c41b18a4306da0dbc1ab817d1406278c51e81292b222abc596848909b909c621589410d461fd4487889f213a2c14147817d921e265458284cd09362f4439087190e0205f20e6cbc504e104862e98a6f15a6048427481cd15c20b2c554447f8b722184074849308fe1c7431e91428597008c26f86cf059513762d383a78a4e155a165d1630b6e1cdc9a993cf121e244c4ca84ed004a56442ca849310421c2c43080e9144104860e680710012048445183ed07f6192c76641cd95c2073427482cb15a50e3647d8475074d0b2e3fa87f31552288452185b719d20a3c48789cf16090736038800902420734553869b114a0fb41fd864b1475073657081cd00e2048401184df0d9e22643cd8b2d02521fd43f99449121e084639b85b909ba126c333872117be176a0e6c07102420024547869b22622f3c1f6864b1465048644c8d250f9e045c4db96ad1af21aac020407180e2048457381cd1dea0e320e6c2110a061582090c12115cd05f64148cc505960732090c0710046542409095092c1a29bc299950902fa32b452c417d815e5424b0684df0d9e1e740be453395aa54946cf417d8fda228461688210abe14fc2ca89951a8a05f44c692fe80e301c457342c590da0d42144d41707e101c6038828915be367c43695c4855b1bf4599428994e601c4108d50917aa3eda038c0230d9e00241448211055a01c45778af50f3a2b72156cbd9155901c6144888500121b3c01182110ba618449ef8923055a137c16285330ba62b5477587a30f42458c9a993cf167e2c64487909b21ca01c44a0899506420be42ca9045039d14ce2db87b30f62273c9a993cf19d22cfa162c5b715d22b5c3d487a71fbe41d44e789032d961a6c68242118746137c2e98ae715522b845698a6f0e6e196429985b7104620848b182c5213e0842299c533153119664068f4127be0a3e39b8aeb0b6e1fd43f9941719d210ac489890f137a01c4034939c8513174c44c828915cd061e19583250716061a144c023001229bca84879b09be2b841448aab154e2f541478a3485135424678879b015e1b3c32c83ed07fe0ff41de8241051200c429b86810b6e2084108c87904211a0654c8b6515291966a8480af0d9e2a5c410882322c6428c84f82c5042113764ca84dc8047008c2e945b197464f3ca2488b724c5156e430968316e515562c785491051008e573802314dd01162db8fcd18de3184314804480cf16dc3ba4023804635ec0334353841a120a033c06707ea2b84011855514ae0fb41ff83fd07f60d4c32c88af0d9e0024ae28d710c96191445085b10d3e2a0450a891311f6243c2ad824527be266c24984dd01d24392332c117006116c66b888af0b623a9a32cc0092cbd155603383f514ae00240118ae100ce0ffc1fd83530fe610acb2f889f1d4e2a0c4b9892f07fa0ffc48783f507da1dac24c8d710c8a16e41228c612b2204b4582864f1d92302a1a9c8af07f60ff41fa83ff00120d4c27485551505192e6088649a43634922aacad3155212642db85548c6b43f402045b18932156c68889b68ab716e412288a12b221a7c487917f160a208a2aad0972b22243c276cb050d1d13a60048a9688631abc02043538fd61fcc44f842b121e24bc4b98a97086213a452a8a4f1496504c1a944e987da1dac32484e9150229f41228343130231ba274c5b91a2a407c27487910a1e193c569812d18c113a63b58b2d077e0404089936d0c9d10c651d8a3514624ecc1a9c49918c256447c28b050cb1019e0118d7b00ce228a138ce8f104d0566020811d0cad019e570800900462a5c0338ad3115e)) (q (ReplayFast.packedGroup 6 0x16d424080c102e60aa2179c0071c0e2302177c2ef05e6041c2d788990bc215442f242ef820e0bcc1d6833b19560d04342868b05dd0ece3f68caf158a4b242958c62867722bc08388990f361ab46328d9f0d0a0fb4177833b0d890eb60838ad714822ba4565814107da101452d833b915e22643cd8dcb0912269a179c2f3115e0834083800708760cec655819b0682050434580cd03623a121a0d52b14a50cee003838521da2e040dd8c1d182e29a40078dfb1132002c0888ade85e7001c1c2810714822b2c0a083ed080a296c5c083bd077e06dc1538d1285ab0ed450142bf9d8a283a141cdab000d09de4898b1911e62cf43338f0884e30a8414b42479446283c7628a10848b1264630945f00d241ea0fac0070876221403493ad063609f41f441d795324aa46cf41b198ca310c6a241878b7235da0a7d027219a10146e48b271ce2437c21580a30bde405a088cc651b3e1a141f68653165e58ba086cca32902295495a8c62820f40b400340098b72175c2ea8f090012123c22e4023967a242c1fc8b19128a0cd40fa81ce801316e478485d711e6144449890c8800f174c0c38023020e3b8c0048007004628841d9810714ca044469a870919a60bd416a8c56820f008c4358007004628849ef83b31a6a13a42dc865f0baa12243a8814f03ae0444384889d020e1dac3e38f2f0e0e06f418c83d915c2197c2c585b90baa39f40348ebb147a06c40cf810d1fb62cf2083ce7d00d22b7c0838a3c83af001c01181d71441090e346845b0db504364938b1901520432083c2f50ea2197c75d85b91d463f6443088ef11e60b54493893101524adc7748107025904462e9802310d60442111c38d0621060643082fb20e62722088c0070b62008c004811100ba4f7c5108d3515a62a5c53785b9030106c632f858b0baa1a1c65d8cb31eb6157c722419f9abe27120c0cfdf0302218417a8a391482197c575905c830321741228b291fbe1bfc099c51b16020c72088c02310d2001c0118a21113a00245fd93f310c20bd451e4109a242075411141078d12385a043c3a11929001e2e9802310d604cc6bd824714de021c1d980231a6a041c2dc819f0266438438483090baa001c40b8aa90d0e32ec95c8e411eb609c45664007947a0d5c00340878766041c0cf80231a6a39f402f832b04ee3072003c5b90bae175408483ef05fa337c0c0833b10c2044423881b1010e001a088c267155a0bcc1a04109949e296c343858b19663d6c1fb4107833e008c8708d35113a002454c8a9314ca28cc1238110810f0bf47518fd910c2021c1e482430212041c72d83ad0a221e847e842438c9a1df41dc411186ae2fec5478fd90d0e202c65d8ca102222efc36c86470146157428a851111de23d458c83f923ae440c1218933057e0a0c1e4810a833f008c8708d3509d2197c5634133833e04ca1fbd0db1976328408880a309910d062dc8a5b04ce2ab417e8f850a7104ce2d88023026601741848d3500120d045628ad7152a28ec434865f0b7217545368e7d169a2a9c26f868721b604447ad855f0fcd0d06537802310d213a4011813300ba34d42dc83410ed622741d985d700be0cac19381bd069228f42dc85d509260fdc2dc8b4715c22aa42c587b30d0e32ec72184ec87ef02bc3a8871b10ba2aa457090990222162c4e2868e876716c4563434189d204cc01185b100ba1dac69a889d0012197c5aa866b0cce22645658a390f36271c39b85b91f4a21e4347917f105227141ab83f71abe21744f7424790d2008a099c02310d604ca0cfc86b004504ce0998187a662008a099c5b1004634d4004813314da2b1456b8a9515aa28ec2dc865f06ae175c7ec87510b16061c60c8a550302383c19d82fd1d46021c47788eb07922c6464285110fe2091c3c141879a6a197c2dc85d700be0cac60e8101177e21a45534133801216c40118d3506120ecc39b84e90b72061c1d186290682197c2c5819f14e228fc5048c310ea20bf4099908121322c620cfc7370b72197c2ea84930b161e7472a82fd060a28bc479819e830f00240118d350b620c241d9873709d209142dc818714e22b2451f8a0914b239f43a8865f00be17542c5832b09263074080864d0a32264c4c888fb0ac2420484c41878012008c69a85b106120ecc39b84e90b72318c3ce8c2d030e0d0451686170e1e29240cfcb1d0ea2244a0c3c5b10012008c69a8309076613a42dc8c2d0926318c0de86fd048a0cac02f8e7d0bae28e4335911d033e22648ad818713fd0ece5658a7315362ba452085b90cbe1bf473e8b471fb2447443082450baa1584249899911ea06cc49096ea810f0bf404390790766042461545b1a1c2008a2cbc8a1114a16463f583ed0c760efa1c0c5b90d160e021e5c47f2daa16e432f8381a7764afa011c3812452008a0c0c1810796111a2c6cf2d1631158642f91110f79157e3388e4a8a6724bc096c5b90259140e4368d6088ff2a4c53292231465008e0118e050701008e01185d2874f31f403787148047008c5734311874e203c37e94171d72218417d90730bb20c449e8428f8dfa1ea4281412d8bae04b478142058db24eec102402394de2b4c011828f00120e0440b93f3152e57dc5638adf065e21b445087f71ab63bf48c28aa9168616dc23f4503838e1c6a23fc8611c5a013c23f8ccd1816060c10286dc851f) (ReplayFast.packedGroup 6 0x47fc6ae83db13f2086450b43db8d165bfc00380c7087616cc44c8b2d0f9e04a40c9820902262a44757846b17822c4453e43d98e6e0e8c06380070876221451c89ff0466287417a81c904321fcc5d588210f62393a119c233000d08668ff8737000e10ec44282f528aa07241b3890f22d204e44b483e904f22c14013821910523b44272970a818328f407883a3011a02840cd80c1152d0f2635e815883371a2c1ec40c1800e0e4410680c7020e03c40a085b30d16053444c96ff165a15d40c98209022629f42358b108143041c563408d814202340cd8ae1014202340838cab06822e6434580c1147e28b46cf84cd12e63ec2060c107014202341a08cab0d2e1a2c5cc91ff11f6264c2668ade811b2b84569808d1479015604c8054813b226c2df8ca1160a18a404c809d1eb60aa2046c08d1bf2041c05080c1158e0f6c1e48607251639c417e840517ae4294026842b1a36025c4fd8f3503e613ca1edcdf9158e17b4ac586970d2a2a5c52b9027251639c417e8405164e013458c8a0303e6025c796901687b3197c6ae85331b3103060468df9020e028406091ff158e05045cc8d5d080a2c644f989d307b656dc5278cef18da17c42e085c307b10f6eac586850d16226469286530a5e239a060cdf928f63ee45298a55142228b44f989d3256a43144618b9923fe243c0608b1881432b8456980a107b62b7a1f7c5b90cbe430a1edcd9f0fda0fb464c8b6487b307cc47743ad93fe281463287ed1a8a30b43ce8b990d1620b45b64131947e57a450740a1820e028424680f0825b4d0442e8cf320f90286078808d020e02843b583a32dfe22941f68167025a04c454d4167800e0efc6b8808f14d104c66fc933f1dfa22940968167152a28cc50b89f913b2373c6cc840d05ea230c48780c19e6a2c6a050c10701e2030452089e71596436c0508aac8183041c0038115011a1ddc2e583a308764cfc4528efd11321e6c05080c109be081409889d1146a53445e541319b3227344be8131075a278486d8aa6875b0724768921919f1081651c89df193a2a92050c007022a0eb4065408d95c2041c04680a1091a083410283b991c628f2102cac70d2a1a5c52b9027122624245bd8933147a06869458e7105fa101455a40a1ab160236003808d070a041c0508c95064e023c1df83ed1cc603c2046c1a1011a55920fec1d7153502360d080a1020e0d441d18a97040a0ee434b8695011a0d4456b8a4115d228944f386fd05ea01bc43089a122b21632046c10706a202840d083a3152e08141dc8695011a137c0fe83d91e82287c5118a0f024613344b98da887b302841a881a107462a5c0578adf15a60a263ce880f05110ee61a8822115ae29045748a2513ce0bd4453806f180a431463e9705114209f43fb8f0e84430d44003843b110a319451f89e514460bd44538c0518fa5c1413e8db31c0508165628acb15924b2450e8737101e126a0fec12d02ce1a2c32f8c651dfa204c10241a1820e02840d081fd0ed60f643428a9715c2331c083835128f6053c52b80af0d2a1a5c8138a2100722554110889f122e0ee456983cf282e09321ecc1a12b150bce13e8db283fb36e40b3ca930b72059a0d0c76b0142041c1d18a97025a03c20accd3102b104b62dc81670cbe1a2c9dd8381025a2284497842a82cf0d445628a3913be28745ab82f50213421c63e408d820e02840038531021202340b38385192a32ac342868b0d220cec4684167814204240b3819b078e542454b940b164e2c7a0b3c007020e02841798109011a14c421d83a3152e07f43a5833b02ce1a140d041fd811a39bc69588d11d2a1a44838814a834307f40d08ad713ce0f6cb82945c8343319463d8ad519e627920b3c167034206c43f6882d1501068656b86fd0341059e56a8a850eb24452084c107014204240b3826399aa0f220b3c2630212041c050853102ce0cea1d9ca55149a302c525426384c6042600383b3070a028400f8109064e023c44a83bf08aa1094ab8823c879356dca3743b3820e083405088af05e603c41d98e6f187a51ec1a883c926ce4f64adb91eb204e4a2c8668913248625221e4c3c91465053e5628acb1472053c52943b3820e028417980f107650f2651d8a0f13a228c40379114876714c4b7c833b8ca6195c91094f481e303c400342f3952e0cec17989e713be32e44eb433b943a289465c8a1485e716e475d8b2120250bbe0838cab0682337417995b681430ecc05082ef020e0f241a8947b06760f64ac593d919ba56dc179814e87b3183c2f2958b1c3e0ec21e4c4bb000e0f067569046876f32ac345834087670284131c10702231234ac540a1800e02841c2811521da2e040dd8327076e307460b800f1bf6002ca848d110ca50286177810706a20f04050889904c611240888267254504463cd811115922b5451f89e515561cdc17a90cd013e49243488cef18da2284215924308ee170c47740a1820e0e8c26f85cb076635843ec84490dda227c27e80a105ea28d21d9c10707463ab4705826d015e4d0c5648acb07662872131c60f04c61792078ce0701e10f0617783ad09750ed655485bf2c950eb6307868285df001c06582ee867729045658a5b05e710140a042a99e6a1c620b9c4c30bc9030608385af05e635843ec86c30fd60fb46cb8899119a17842f28d25192245f41e08fe90286))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4003843b05e234ac3a19509281e0274563813118c903c608380cd00020284065810d01e2098a086c68b030e592a065c7c7000e3bb406540cd800201140509509019a4d0c0468685042a5582084c4511b4103360229509014208340008107000e10ec7e4811b0282027463280ab8c5a033204ecc3d29b102366eb806184422a5a02bc68b195e375c110880c808b35ec000cae1008a02340838061011a001c0009415008a06f46318ade808b000402b804515a5015e324808c808b0234003800106ee50548da810701560114050886d204e42945cc940f16320fb404e8109011e015c926834702de02fa02bd65321b2015c43283468213022c692404581560e8c003808d000246d402f8377014221b481390a51732244c58c8989013a042404786570d0a2aa454b85b7008a3e342ec846d2355042600380cb03ae37aa055c08d000e0004a0a80ab2ca6295c060d4eb000d02ae003941503aa295c0038415022a059a000c001011a041c02ac86d01610006000808d020e001c05080ab00aa031c197843b204e42945cc886d152e4fec554814b068502ae0838001000e01547dc80cb0aea349202ac0a1011a295c197800708760e8c4368109195e1a2c3fa87f3114a2f2c0ab8ca115510006046832f020e001c21d805501822b144f08a1f152a01bc73e800114aa04247758ad518ca367c5cc86971796469415080ab0eee28046d6882719163c6c14b86d11e12303461c85bb1ca502ae05781a080030da4037812b204e429460d82f717322c644878913180a31f44a088fd12520f3c0e78b3f1d822f4c00085dd015612548544109800e10545d48d71077a097c08c81228183041c02a808d000e0304096810d1f72042420a8a97077a09040fe8f4116ca288a0fec73705aa001c21d888505121d64502836718e2072442e93412a0636ca086c10700aa03040968737011a54249a181a11732542c0868a571f6225cc11184cd06d22792086c10700aa1cdc060808d025a54240d0950b1732295c7d8810d12e6088a0d0c00706fa10545d48d0d0342117a086c737214a2e648138b1912e607f4770810d06222792111ca23099613320feca99101a32bc266412d8e6e2b244ef8a1d15260ab41b482228247047408b8041165a00c43c8858316f1042616a9469296e27cc4e98a1118fa01bc09640c1889e041c02a8ac717320304084869714ae409c54b8a2113c6043617b8ee100de30141e78f0e82131cdc5cc88a514422a5c52b8fb113c60bdc03794171e5a0422060c0f107de2a5a030cad518ca21b49ec405595a6041c060805500c2023495193430d2206c4b2640618e6e2b244ef86ed2592294c50e810d12de0da4709812308e214fc5ad83a51b3d015622780a1020e050406085cb011a001c06584df10da295c4f19027173242944878fb10e6e13744be889f14422aa417b8c1b160a01542388ac080ab1c64154885b00c23dac02a41d7894a14bc0e8cbf90bd102768138b99214a243c39b868b13c6027455440c1820e02340038ba91c3e0304686873703a202340038415077a0904a848c3d172d0746003841506fa117ca8481a1857a3d5a086cac90dda2d92060c0071752105468a8d250bd2032c2528112811b2b8456980c1011a001c0868011034207441e381d7163e3b1456f41d1834202340608107068232ac34581f483430234119810c829f0134593410d8e6e030404680c7020e0d44a3d814f03a232ac34581f503fa091c086820d034228fc51682239dc20c420fac2ef0c2605aa0e8c107011a031c060835128f61cdc0a781d103ea28b45078a331dc2409c8528b99282e3c2c1e781cb199507d60e88107011a031c060835128f61cdc0a7888503ea3ee4a3494b713e628448b485d1275a38b4b4b8861048a0c0a0fac10701820d4404680c728f6053c0e88223041a068639b8b9923fe43344878b19122625a44978b7b034228440fa8a4c84471a2c5c28dc903364aa20a7ca3914a6053c8668405164e17b402641d186a2041c060947b011a16cc0a781070b6605040e8840504333374ac541d1820e16ccadb958a829f441c552869b029d03060608ae0829b070c64640c181822b4a098c59301990306060808d018e041c003814d026200441c38f93247a0c9c0de805f18c62a1454c83d918bd04c61d1835103a2086454b822307b604c2111c3510e6e132c0cd8223147d08661a883a30b960eb416d81b1147e288c5cc821885b70d44265933f205e086451f414d818202340038391029a00447c9923d064e06f454b805f18c62a1416d83d990b631820a6c73701820e8c046810706a20ab41ec814d152e0fc451f8289141d0fc608383a3055a0f640a68a9707b71cdc5cc91ff1aba243c47d8b1912d2264c0fa84cd144505360038391041a031c0838141113206c41f6814d19e238245428625165e23321ecd343055b1cdc56486ed259228744078b65055a069c1f840c1818228ec046810701e22b141d183d903362a5a1ecc107158a16cc5538d610fea1fcc67583da8183023406083d908920d421ecc0c10746023408383d908920fdc1fc800708764cfc3458b851dfa2f2c0ab8ca1146a16cc519865f1099112600393151f262cb4b2983bd230e25c21fbc107011a03041ec83f707f334946b5800683eb0bd4a0b8f2d2d2e21840fa8f3487ef0e8c063933f0336) (ReplayFast.packedGroup 6 0x3bfc83f895d00de04c671a86de825b0004906901510be0be417d9073288d04ae42d87010dfe173c099409d813a174a091c2e9072235d2090c3e51dbd027604e8a96822b17042e180291206260c475849d18e90276000809d1a6a017408a8adb023f583c8e64115813a045402e8a21023e158cb0793f31805047e000856327e634d42dc8a8b1742156a08ac09d1a6a288408a8669023e4c8423c94e2823f027408a8a211a6a19a4603805d144234d456f8a6f08f210d450141158002027402e93f31a6a16e4510822b10c1027604e8ad281e3045c6b98d8681571aa430a85ad2b961bcc32b88df2bad027640b86cf144202742b1810f15061264055885b0e021bfc63096b1202a146a055cc5f0392070c0e5855b10be517475c802511fa265461c911b027a301400a40698ac6043c5548a830b6e12649068b4718c219ec03483f30ab50276510809d0156043c57385ed2d7e28f4a2588b514dd02ae510809d01e202ac08740f1a7be3c4c5f68dd507a60b64a2040ab81562b9a060d417022902ae80a80f10c5616b45018aa90eb6006c9f393530b02593c6e18a6e813b288404e886d06a2043c055932113c62b9c51e806f05ea57746028a6f07c60f9408393f301822b7a055c0ab021d046630a85ad2b961becb2188f6813b043c08c89e315520da42db83a71726405404e41198caa02ae80a920d282e045442d885d0b9e422405589e2822b4054906941112063ae40c0410f80022b92086c8df05d20df40468235264e08042739408820f237c96982e91b8635cc3f593270316330a078c73f0392505c80a920d21964eb448190730c45033690988668197360c44540c185ea44744308e7322b216ec59b40bf8ca614bc68340ab920601bc8ac8eb90bb22edc05540adab722922055c861013b4fa417c82fb20e5001e4b880410322118a000c00717fa0002046c191083e119a030c97108c9000600085d280af06f49c1400180024944003400180022b9a02ac3870326021407f404d82f61cc2022c4ad122900060008057009a011409787db113101160008057009a041c0038011008a01545f88ae100c254245418c3d184501860468007070e0edc03d8f932e2a30741938c17005a33f202ac007009a36ac000404d820e00040268d7b00a9013603080cd00ae031c000810706a202745658a25153629044d0804d159629046ae80c7000e10ec44c80ab17163bfc0948eaf0db61a1410a404d9482357452d940b080a2f5c02640ab944a290417a8acb06a2001c21d8885074622645c58193022e051402f8af105e60c7204ec10701563ee452b8007013a018408380ab1f7201141a880cd00ae000421d888511322e2c09081290326045c51f8a23140a2a640a282f500be0c6c18e8f1b038a36cc1f48f090bae26ec4b640ab808a018406680570002041c003809d015602b465586850d2202fc30d86570ca634b49528509023e355205fca3515563b1452740ad819a015c00380010156006c3aa8391008a0d4444a88991716064c08b8b07028a017c0908a3f14462e240de823f047611546908f16815702741068045000e10ec0558cab02362a0c098950a8157001c0308a9707460d4404e820d008a033402b80010876221444c879b171604840948193022e28fc5118a851d0a051417a8743105a20a402f831b0fea09e44788db3014312542ee409d808a03340008107011b2b241a08121113101865708057000203347ca809d10da041c6bd808d00c23ee4a4095b718c9018600080cd1af6015c083800708760834178808d02d6184c0309509158e050445081311a55027606680011af6041c02b81f5011b22644208b8b0c260a32030c0cb05e2046a02bcae100ae00040838007011a018418f91b5282a0ddc04781dd013a21b432d86570af60fac1c98df72a25027602b8007011a01848da808f1752000402f831f020e35ec04e8caf1cfa203204ecac913be1bb454989ff0ea6294c2dc85d71142199c64585531b3d01860838057000202747dc806114ae001c0ae8ba8813b0114083808d00ae0004a8480a1013a2b1c5108a5705ee2a5c4f18369180a542c1e783d1074a10242038c7d17323c2c73081ab1db62b7a050c045041a041c003843b02362b1ca8580ab1f8102763aa800706fa10545d480c11a1a07acabc8265015a07fc087886d017e455a046c0012a0e011402b8001020e0184046816b2a12344432b8e1f189a17a2046c00718a22ea2030c0610d1601149514061808a015c08386ed0a05015e5708001020e027402b80450c5e55940038895192a114426240578142041c04e808d1f720114030868500ae000410a8a5680af0114083809d011a132c02b8a93071a37e451c8ac913be1bb44ff8a930ea60bd486291ff00de322c99f8ea31e3609da04ec0012a0e0004022809d0fca027402281070b5e03c415885e481e3358437687ed21ba28fc86d8aaa813b01140468001020e54240668fc917e202745638c650d0a085452b953b057d033602281070c5d02360008283041a00043848107000e10ec44280cd01e2043408a808d0d161a4434b869519ba389c55589db151e38042058ec50fda01bc935912f121e23ec13e893f132636cc0e785dd0e0a069c97f8786822b28e44ef86ed143a2a948f08a931ac201bc935912f18ba426c13e817c821b03c408380cd041a)) (q (ReplayFast.packedGroup 6 0x1749f98d3510d221ac55480b91479012e034804b021e038c51080010b961b3c057830d0066295c80a820d15c22b9c56f8b250f5e324c537888b027a041c7c8812d276a14dc78f88290fd609d46d389570a5e14b483d89711a2a010a083cae1192602bc3d7888b027a2b9c5928033202a083436785cb267e07ec111821512162cf4554895b04ea208c095842a81c7041c0878ae7144229bc1ee86cf00d2172c0198c35202a2c8c6038a5715be1e6c3dc80e31f2233dc09493271b29038e5108a6f1646205c034817d15521834071871310da4a0c51e40e3a02a2c8c3dc8d6311f224cc07189c3120e2cf41ee918b186a00cc1c181c32b721714a6083fd10c22cfc17d80e90d3e05320bec3dd186a06aa0a6c8a125f6042c36385130c9d043669c8456820f05f402582e911be043c5108033020e295c67b80f1264e195c37486ab2065041e0878ae7144205f40258069021a041c2b1410d8066295c0c589e31ac640543b5843b102e1b3c0838a8301822aa4306818f029a08ac444866d11f2240c49d907b28b6230c0f781bd021a28f2115c7b90e1a240c461907a829b31240a68906831f18346b98197031e4bd20a6c18b045621840a685c484570bd40748a3d227a06f4086418b91be1f7a0bec04b05d2043c03485cb14422b7c1158adf144201a40c5860d00960ba408785cb27e6237c367830d03ce1cd42b18d010a6a1fac40a8b63052619040be418b80960ba408780690b9628845738adf155208ac34d8efd031508aeb0786cf061a40540f3888b0e6a158c0ce8d010a761fac5b1418ba7e616fc0bed60f00663f7c430901503ce358c17d866d046505be30686a920464664436833a8097012c573406b818a01d2025c10f14424c84115876b0d9e01a42e5804b00d504aea2a8e8080d740545708a030f5e324c0e490cb02de3e44481933f025607ea025c069009629bc501806b180d01d646f9327109e21442d28fac8097012c30688df0876205c99085cb1406072408c967702fa2cea025d3210876205c80a80330b96280c52b8aa90392432cb3b817d19ee012c9938a83227a35bc0eb8b3d120e1e6c4ac891f01d2496c6ec82d306ce010c6fa807482fb05f40c5404b91be33dc8cc804b0d56590c020422b821e1b3c03485cb04562882119c9030a22253412e422bac1e4fcc990907d061a2812113c2270732208a113c90b1386357c4788d230ff9056e0008adb102e2bb411390d51a8a31946cf829d0aca4bfc0ad8f3684471ed4110c66d111104ae4c681c920fa59dc89e885b10ba41ec095890e842b1a6c7e685bf0d3645ec8988fdf1c423bf489c842b0ee62f2a0fec69b1ac6431c44590971a3e1b1a0fdc737218e358c99f8b250f5e324c336890b167a241c4ad899712fe165467c8f1f1052072416740ad806602b20faca6b14720fec78641eb8f26161c42882a705d5036606c833e83af1cf44458889027a40540ce8903120e1a447e680e903ae1c6c364831c83af313c5cf82a50386311c5139213232d072e00981ac838b3474331879b11a906ae2df869b22f62e6c9098efd18010246048804083433474562414b8b7e052c7109130830351240c0418f91be36dc47b418b911219bc3369015120e25fc485895b1296240c59e8b23039241f40bd967710b641eca2a8b891632011c34f90ce8303434c9e18f8882fb1eec6b187b91216256c169890712fe252c59e87a5039205ec109916928aa07cc4438b190b8a1a7c95f417b839259dc169821303f600145e187011bea127438e416f827604f4190416b8d5e35620b3c19700c1054609a931e804f04f43d7812d10ba1bf438090cd013a24bc4a7896b131e19fc013824d07ce10140a88e7082bb324c3d7888b027a4cfc76c88b90cda05748578903279e5124487415d8e6e09f4164872110522c0c2728fe482970304869917a8283237c1bf81990c4249b466b818f008104b609e871b23be09f47c840c18b7e44c48bd921321c60a94600406980d2174a04ecb1908562eac78f4069952e2b4c04e8069025a043c0608351028234d42dc86691fbe4054444905d0f5e2b2a0a0c363158e2b9c13496be818304b405780c0825b00045148a1d2be22892034c069152d04ae1b38519008e1a84327406995a602740348a21021e5b04570406995a604b4510809d00d20b14095412d813a2884096812b15a504b651083511e260da44f1862b033221b427b8fcb003612f4554809500be16dc5a985d90982122428285a103d60102095c0af0182043a091cefd137102762e98a970002027440b812b06a2048c56d8a1f06d25334439886d0295048e09583510246288443680688257000404e8123102e04ac56d93d7158a287c5408c071e8a29b452a920d03ce2234444876b00ba0f8c3cd918d15ba125491b93bb1dfe0e042ee8d8700de2ea475789a1147504ae00081231442158c57280c1a02a030442e812a80cf00045678afb1aba4ffc0338ab082472a5c0968351013a4f7c0a08a1f1e260da43ad82e913c221b4091814b15ba232425c8806829700045538ac526222b6a0a0c10f025a0d44436812d013a288456381410ce6553c55441418ce60c2c9a0412d952e2b4c04e812d1442043c5638133a1fe29ba096c09d1442137c40b812d1a6a017408f810e825b000421d810f202a48340968ac72b862b9c61f94ef2776) (ReplayFast.packedGroup 6 0x2234140843b04d21c246b28321155221b4179412988760cbc18c8128867303c40d791210d721af427a897110064de2054c0a915cd0c8640b876b231a150c2a386d90baa1a142dc81ae81532b1c08480a902672a5c0878133144102a60548ac682531efc094431f8cd2303ca664129882a03c404883c50fd61e3c09488a086231a140d740a982122a5c054843b021e06fe1348aa8815305c40848a9701522b1a048c0f127461e4c3c88dd904be14b404840a985f61d3c08782e9015230fc339879b11aa1a140d7886d05e628820d7c0f10cba14b442c418f949a063c1348a4e82e328840abca570066043a084c1090ba504563df859682132b9c08a81091f720bec0ab8ac702b229bc0878a21162a2b7a0acc23716261fac40188a10d0a1a2c0ac4157831e4f1c5248a53111a06bc516886d13a90456573810f02123ee4188831f158e0bec21d8a57102e0454a078a211aca4fec5418aa915be280c77e8e972be624143a48903167a02e48928157188e256436e85fb037e138c72b411582e2045218fcac705f604247dc831114ae12ec3a6843b065e0c6418f431194422b9c0848fb9021e2b1c52b886d06220bce6b28adf147a57cc3ae82f312050c66345866315462e12188c0c9158e0bec0b8c68b0f7e2e142c888a082132884188810905f61d3c18c81c915a229e40198c0716462984331879b1b12336c64b8bb30cb615ec05b8171077d0c66087831102120bec01989d50e9e503c5378ac707da301c59186630f36336c64b84d6862328840878ae705f6042443683110e9e07d4afb86850d160c6469487e08633336c64b834086232fbc05641099442043c18c84bb06420bec18c8d0306220ce457384ad096a340c174874f02121f841a181171a850426174874f19b652cc1a18bb307865ab41df81b9021209921a1c0a9158d0ce617d874f06320ce21a0cbb31b125ab435e433985f61cc40de85e900be2e2451e431185d21d3c3df8f1d0622336c64b84b509ea22b408988e5077e007c228823c86430bec18c8fc909750c6617d8d03082a0c7418c431f976a1f8408b8ba8863b10541be874f0f12336c64b8f75181252ac3958113096a22b218ccc51077d0c463df834c841333dc0788ab70c6903de0cc8e25006203dc9d48208861710548064303807e200422b42fb8086174a17cc663177d0bde8698d8b121d0bce6ae8dfc8003000458742ef80022f9a16dc00107550b660008bb081cb000407242d58002189a169c0011069038600080e0859f00045f042c180024e2215fc00119790af60009094856300045a242ad800225ea154c00117410a9e00094ce854300046b44297800231e20d2c00103490a3600086c08513000459a428380022b8a13cc001260509de00096c484c70004aa0425d800255a2126c0012879092e00095c2848f0004a8f4245800236ba120c0010ec108fe0008aec8477000431c4237800218da119c001148908ae0008a76844f000451441fb800227aa0fcc001153d07be0008af283af000456741c980022bea0e2c0011515070e0008ab08363000456d41a18002282a0c7c00114bd032606480f112e21ae4083417d8f76254a021c04315a505ee24882c082df32845ee8e4d177d053669c8158829300040d08ada821b237c086411581e203246da865a81c7237c0b7404b81e22ea2021c0010096010c69a8ae5158e198c6498ae100a301740f340438002012c03485cb00862b9c0578ac714422b9457094ef006640546b287af11722e6452b81b115be01441e493fb15523bf40eb80b910b60452028c03f0526097c59f85e728aa28f2021c001009601a42e5881700862b945638a2115ce29bc071800115ca0f740198c071646295c33181af2c1e014451e412b8f860e72094c6850cb9041e296865c80a30f2407890fc8087043c57380690b96012c40b8a2101c6010c42f805110da423451e405180d2172c02588171442038c2f69015158e53bc6b288f90086014439a932105d202a47b18033120626344a68b3d137e092c0948abb020d04a642d87a50f0a11ec11b410794ae2cf440b8abd265a2b7c1f680c981e20efa054c68b038901462f6843b102e01444d08e8080a34054a778d6511f200cc59e89bf120624b40948f63131a253442d824b00a22aec3d28dd123a608dc24284f080a34054a778d6511f200cc59e89bf120624b40948f63128e2564483897f020e07e44ba892710be216c55e932d167e103c19c8051015217242388eff175a1c64064927a82531a2c657922f0b8e198c77e87fb0ace4bec0a4410790b60724653817b20fa45a4b3b8abb167e221c77f404380d2172c02588171442038c5638817006653bc6b2901514ae2cf448189bf020e04a443093f30dfa41ec0788abb00861a5459f89a1175228f2021c8a12dfe1fac021852f0f32197412f86bc82530bd474041078d1648bc3318abb257d038e56393fb155233b4a7790151dfa241c481897f0172216c42f85c1188e070c5e1831901c61cf462d849d1dfe221c38f40e390be33b480a94ef1206311c0e183190b7e216c48589c31dfa04540eb91d31576221c2c440b9a4265612025c04b00d228840008d35113a1b3c2e58ae5017202bc5708b250f5e324c1118a6f0cde00cc18688cb202a295c56f841b10d628f417a83bd044e097c12c820d28f20bb454e92cc8173))) (q (q (ReplayFast.packedGroup 6 0x34c6b290c7173228f48ff8d5d1d5e1d5c59f40d380122b8205dc86b0175030652a93c114a502ee5108ac7021e340c43683a301760024573832f018e10ec68b84dd0fd65424a078053054a2a5c339884c81770024573832f087601a4563810f00660c6452b886d15521a4462792a316961fac5d4811d176614bc12284870ca615fc05b40a786322b1a029c415077a096402587c9096a149c4bc8556809719945d44023837e2b1a004c00906a221ac2e98a21004600241b48f1327be278c46f82e900120d44a2081991bee02ec2d2874f00d2188437d40238ba62884004836913c6012c0048f1300464f7c1a8805315ce2a5c56393dd021d020e0c78a5280a70c740ab404b80123c4c1b4802327be0d44034804b00a6278a025cae70ac6043c0258ad32c1e4fcc189404b8ed6205c0198a5715522a0c060804a80a71d6c1454023858a0026087810d00a6288469a8817039e014c69a8a210012043417d808300ba21ac56f87091ac629bc1ee8c07164619b43d68aa9147a0ed42df90e905ea323c34c8fd90045020e0a582fb2022043402988c70012288402e8d35113a03dc3e883a306ea09b4017802b115a2b7c31080210736358c110895f14de0f7459183bb271e17945af81a300be05d42e2834b088e112c51a8e210532104a040c66315250026087814b021a03dc0298a211a6a02040c38009152e020c4f140099a6a061c02e8adf152e28f433482f5024222d45418b7100661fa43d680088103052c08680f700a6288402e8d3505f640440ed8adf01022aa451e8a8313c6280c17a809f0026397c38287031dd20ed406980a72a1d02060a582fb021a28840408d0283b7052c17d80531442340c3a7841b0eda201c1ac87688297043c40b82fb0e12014c69a805d144204340a5818b955203a4563414b95922aac33186870b7e34746768ddb0c8e14f48c6410d90d2014a07bc86b00a503a6343875e801319a47ec86bf001102a6766917b24d1014e02985d2810340440c580e9004203da029c05301020434054810f14422b9c40b8a6f07ba2aa45418c07111619bc0d5814b01cd04360868ae6822b43c454b410d944221b4040810c8153020402980a905f6404408a8a20828f151c1ef918c822b043c54b90f114dd04360878a6f2b8a3c32040cae7144205c402980a9102e076c040810f021a073c08782fb0eda358c010881701ee051c3b6819111be1efc08a82df182503de0c888df0616134c07b410d80a6076c040810f02e202a417d88171ac604340a3caa915062b7c0a595f3044104363df9327022a04343c886850a4215f2074c8df0c420c2c0c58199004203dc25f87d505ce224c020408183b610ec0b8805301521b3c17d87090102051c3b68143053a0bcc0fd81c5034207e403785b9181a404c335848b1e3603a418a42f3902e0bcc54b42df8832064446f88390c76118c5d4839e853b1acc0c8892a82871acc0c888df0c1a1bd2040c081021d03a60c4814301d224e2040c17100a602a4040829d13c6448c54b410da64e237c020897105c2059c3f0810c853b237c0cc84bf0d610206054829d0c1a237c5f485e5008225c4170808108c221b41cf429d8c1a237c0c58be90bca25c48bc41db821e02a417d80532022205c0a081cf952e0c7c554414380de404c63e831b092a09f459e890b126e25140c48315039d050630a85ad11be4644378819711ee1f84170877081b3237c66b8ca8815b15247c84091a6a6593a030d4551342437a029c5d315ce28840298061012202b40878adf14de2a5c55483dd27ce222c3d693532a3656e2056c06114de043ca258e80812305c405482fb0f7e2adc8458cf7008101860b8805301521b3c17d870908760244030810f15be280c54b80ad155216dc9f39353241a57cc9098b3d120600a4433893721a60bdc4c18189114628f414e80d915060c540a089e281b3137c45a89e317262dbc24f87030f0d02b60878a9701222b7c21d86cf00ea02b454189e3241a39ccaf980d88283105477840918f7e2adc4b8809119ee4c9a06cc315167a24dca2d40ad8d52237c0cc88a880eb237c35495ca80a7174c573807501520bec05680d9021e12ec51081412022014c2e586cf02862a0c56f89e3140629bcaf98c07164615247c8813b294d050e9c7837503b657ac1a28d2082830c5c06cd01110da183483386a904de0504329814304f64884a0180d90c15014e67b805305be1f8408b86570d565cfa16fc74f19ee36246528c970d0a1aac5d988a100822cac3f582de80a74044029826f062f082425d426f90da089e30686a9067502b603a80ad02ae089c5098a1114324f1ca30888b19d20fd42238549243e05ae137844480a7014c652938e815b01d44368bef144202b408741438fc2050c97a41418c1a1aa49c7833a80eb043c05482fb00ea1f44808802101c612ec46f816b19ee010417081670282105446f87e1062e16ac25a82b3087e17a218bc03104a2179a0b5c5a50d5640f432987e10a3e15f203ac0a905f601d43e8806185d2237c64f87e1032e335c03040758e9e0c5c03a816b115901d63df80748443039c110890286432a641348aaa8267198c34588a11dfa4eec77f8c01120a20fa084c339035e0b8435e40a9958e04240998ae701522b1a179c6690b723034a6640a9821e04240548a9705f630fca158a210ce6) (ReplayFast.packedGroup 6 0x397c396835300dd024643580778ba62b9c03b810f1442042ca258a3c80ef2b9c0878001148601dc4368a2101a600048638a6f152e2aa4448809080ef043c51085cb00ee1b3c00093df10da043408583dd01a6431c6038b230a922aa485681fd11b50436436800127be010c3848009041a042c1ee8c07164653042a48f0d07fa2b848638aa9212e2c6459f89411aae532c6b7410b800229ba03bc5d3021e0024573800127be01dc5108ae1218e57dc0fa8d650d2e0484082d1ff279e28ba03bcae710da043c5108077021a042a03bca2110da2b9c0878077158e041400093df0086503c1f6869104d645e49468e5880ef2b9c436810f00ee4fc2086c00127be04149de90c7021a425c3da8a6b2c9e2a4a03bc07700024f7c7ca8042821b4c4454b410b800200245658a7321fe2a6a082c009020a2ab203bcae7021e28840698001218e041484b8a8314de2b1c9fd80771ff5041600090c7154a299c6b293cf1ab60482051c7c90a4e2adc6cd40a1ad5a052a03cc7c904fd000600085d280d310248a3404b80f2004c02581ad111a04dc09d83548097425c009806900962cf42158b1911464694138404b8d4a012a049caad13ce415c52040798f6e0b24445827d1be901c6892924680d31ed42c788890a8a190a030c4eb114100d6672803480a719ec050404b9f42229201bcd1d111219a45494033946a09a45194015a67e088c59f4001821e00041a8801510d62b9a00ac01500020d445108f1306d2278c4368aa9065e034c21d8009006e0d3c08d8a830066425c52b841500961a6c2df81232261012e03c807115be3f04a85941d1d9e352435291a5232d00de00a800106a22884789836913c621b4554834901a610ec0048069015e2b4c3e883a3006e012c54190970429012e20a86210b96066451086cf097a15d427b830d15be34545d4800b181100de3108199006e052c55b90fd082e23346ce40378b961b3c1868ade800328843e883a30086034c00a86cf087600240008aa9009616fc0298ae71196106c4358a3d05ea024c501874503a621841118d57167a041471f80370d322cfc03084a30586137c10988230906326a01bce3f11f225dc499890714060bd42df810d006e1044b648335014607cc085847d0c9d043659e8a030e8a0bd459f806109460b0c7748fcd0426028c7b7410592061fac6af9479117a34e43428adf0fde1c143818779167e23ac082864e812700543e8805315ce21ac51e841b1196012c00080d305ea2aa42df82231aae431c59e836513c64f2404f923b0bf23ba47ac406fa2d217ac445405380960004554869b1142034c000804b0fa20e8c0378053147901be3f987f5155216fc21d832f137221fa025c0011a6a12ec43a87d100022aa41d180d3002a10ec004832f082a01c40258a030e8a228484b88a30d4a2f2c14c8293283a2b7c55b8041023a2ea2025c009002a010c3e88875082a01c40008aa901a6228434286a50d46012c863806f07ca35240a68ade8097105429b93e700962a5ca7581e1165e095493f8d0680df083443a841500e21b3c21d88f9167a24ec4ac89970312024ca3a8743069e15bc2ca89e304ea035c412806f0f363bb454b4093841a21d420a80711a6a10ec13a941d10462b7c3cd8ab7105657b4293804a80e3542469c814a80c32c6416181cc8003034c000886d147a21a4573805385ea088c99f8d57218e47fca2a8b3e800321b42f687d101a6005436780091a6a1aa451e8ae705ea014c5018745169e515486f83ed029a34d45738adf1f820004488405390da28f417a8d3515ce17b402180d3002a1b3c21d820d00a603dc4f18071152e01bc1f283e300c21034205889102ae23fc49b842b28b6043406b87430031014e106886d147a34d457387d10086034c00a843b00120e4430c807900a6542456f8a97012600049068d331505055e8638891241a2cf20a5ccf7156e010207bd01104dd01e61c881991b4a01e483140938722066404940a78d4a102445240938eaa20ba029c6a9033209ec67b86f30ca6105c2b88040802b043c5638a210126005402980a7017734d451e89e321b623a2053c0d318fe052c5734093958e029c0498d350cc6288444e801500a631fc0218009147a278c16982f50f361edc3cf87b51d7635942c58243152e067c59f8eed1a76046c8858a82814f024c69a801500a6002452089e721b627c2049ca21158e2b9c0298d6501a6431c5cc8a3d23fe357407b405390d6288400a865515ce21b45638009087600cc19780a700862aa49fd8a57189e09a495187eb00a62a5a00ac10f158e10ec06380150176055c5108d350126198c0698a3d14060bd46ab822303a621a455482431c6a2f720abcae7158e288404980d3029728f450182f5169e355c0e98d5d02432e6407bd005167d02ee435801501763c4c51040bb958e2b9c05d886d087603dc0df8a9681ef002443680c70876345c0218aa927f6313c95187eb00a502eea158015821e2b1c0b883a301ee288469a80bb06a2010c384820d018e002421d866301a6358c68e8ddb111a34fc2c587b5005223e44838983132624cc480801502962a5c0908f950236338453e86871c6632820a5c5b91cfa0c3c2ea90c908e21462090c7090b96184c5bf811b19c22a0a07bc10f144203dc563410d967a23c46d4882681ef02ec57380c70876)) (q (ReplayFast.packedGroup 6 0x20141bb88df0fc209fc437868511421fac427872706520a3602f828ba21a2a5a13fc001043a1f840e681db100a061c43785570d0a143c32382758cd22a5a0edc001100a0ddc6d5874d034600740ed802d25fa520c2538df7099e141a139c065097609c600088df06ee20146fd87e1043a12d410f85e90aae003c28e8df708c6402c230426b80de28e20a2c00106ee37ec1d440238222008c25d40458002065c04581450bd247dc022425784e60002011c0010222019401188df100a091412787e103b621bc34286ab0d5e22846fb80410fd60b8415b82b30575093e00088df06ee00b40cb948319ae37da0edc0011b56068c00e81db0e9a201446f87e1043a1dc44cf84b105c22e542ab857910290916000880506ee37ec3f0821d096a087c2ab8e2f0bd1008e0328111087605040114243800207cc10e402380462a5a0b0c74d034618cc00e8c550002068c00e874d06ee0874a0a92fd094e14342b981610e55076e00083770e9a4a143e58f1d0fa600c425392f6834700041bb874d197d050600083771bf61f8410e84b519622202088ca5700ca04440d1814102363f2454b866910da076c593888910322b820a0c001034604440328dab029e05040e6421391ae2b820f0c3d51206463434e93da829f2a0c3a48a028223295c08881a300d2053c436958b0d3e076c17e8405164e4234a858a97121e1dac1d78c0083b73b64520414f8002068c08885ed14ae019438488171b560734367886d029e007454b8fed0cd2443c8e685b907aa076c3cd81e10baa53342a3918d167a1dbc4c389971506280c34f833683c3237c3a686150b5a1dc44cf850b05c253220edc8170e121dac2a085d4829f205c03485ed018e053ca668a32839b10ec0ba41a38bda068c367886d0229068e000811114ae01940f0886d2b161a1454b8193051a068c016802b04264e9c3cd8dab003a07340ed821589061caa109c00123ee07f60478656839b00040168b8f00564c1c297852d00fe245419594ab0c0218248cd972a8347068c298833a8347000483181a30962087c0f941a3800200c43e58c3b0cae13bc27d94f48327000411d8387226e068c015808503264e9490341a38346418c0e641f580020ddc015919f0406481a0f9c02f20c6149c98341e18222295c40b886d158e2a5cb7b8a3d2006429461f869505fa2c9c846890f01ce30020edd4870c7e12da0e9c7bf039a5ba20e7c02b2c0d053e202814e839b149cac486bd0ca5068e904800082e30c940004161908a0582088ca5700ca05c40888189033f3b645704189800218347729369005e08740f288df0fc20b9c93f829103720cac12788f716d62fa4b4d833e822321b40884175958e01be004806e82e301940488a571f9209bc4f18a83158e05c45708ff9204e2e645ac8f6082e3295c03280911f9209bc56390a52006205c0ab96f7147a1a5417e8405164e42347d98c010eba2cfa0abc00101220ddc6fd87e1188901960878ae715a6019452b8a6f2b7a0f34223888b029a05f48c98444829b0fd490f406580ca043a05cc3d5111d01f6000861d13650196032807c812b4fecb7b407d80fa12ea032cad3000210ec03e8a5715ce2aa40328a9727ce09a42db8ac717363fc47f680a71cc2033446b88a511460a4c3fc8ae10d0a2b7c46f88050de21bdc437903d03220d7c020406580020ddc21d8dfb012a02e49908b8d0ac6411c01780cf00c902e60008aa906ee3b6491981aa812b00041bb8dfb1552025439a80af2642158c17490470b5200bc29b80cf158e4fec6278ced0fd63fc40538efd10a62cfc3e18762812b00042e5837724663fc456f80950d9e04dc5708c930f5e222c0ce94150a8a54ca04ac00106ee48cc56f8aa9014e3fc46fd8ac727f6313c80194ef173e3bf44818b3f07da048405c856b15c2311c2fd8d73034602540698347208e43da09bc001156e37dc1bb8dfb1ae6520c069c0010a4e378a03ec10f15a62b9c06986cf10da01f42f68a57152e04547f8810d1db2533208aca57147a101417e96f7211a2e8c08a411d8012443c43d910c81a72b4c573886d00fa295c5638a3d152e3fc433990031aba53bc77f82fd01a504568668918821b16e4334910d0c52018c5ba40978002201446f8377011a1e6cb07932710a901f60878ae710da045408685ed00fa295c76c8069140628f4b7b87c505fa2c9c9458e710d3e423460081f3012e2c6475188ee80fb0004990860d0d5217942f08489023a194c5bc8fe90a5e195c03e89b3289a076412b8f8e822b045408741338002077c0ea8e6c82475abc000411595ce21b40868a57022a3b645698a3d02460bf420283cd186a0b42091c0010c1a3b9453796f715c20e1446f86852a8e539a08ac001021a568c52b8115015e02ac2b1411595ce18342f084890d9e17b408e8115079a39e4a608cad07ea11142b6829b12310476b0795ae822b00043548b79208e29ba086c86d021e295c5738ad31fe22b1c51e96f729de400c85282fd211a56d2085c3cd158e2c245c8404380862b4a069d08d167d02469ca800080ef002456e8ac500df198c635406582662b1a021d5bf0001002618480018ba6043c000810b00ee288408a8d348003043c03b8a21012228f417a80d302160f740008065008634d40048223111a45a4b8b8d570cc606f402f8ac71646419c5ed879b1552) (ReplayFast.packedGroup 6 0x34a16dc74d1a1d0b4e4ff837113bd0b262d1880110a50a86b07900303ce222c15088b10cee0f5485282c885a30f0400042c9920639849ed40cd8b6e0332086c001021a1c948da409381262bd2162c7b50f562ba2161c009111a21ec2ee41038cde040a10ac009115e583c77b880d1e625ac410a42bba08e00020aad60f1116338c0aa83cd14c629b43bd8a6482ab295437e83b281eb000446f838702aa066417082e719ae118c020816d0d5e03d4437808521a10a669eb873d2c75099ead88a9481cb0004306939520ce03942f04263949629346e08a5481872a840618397156502063348080842b12646c141f78f5e098a0e3c2b70f5e278455390db1475068e62c8000804f47fc013410d95420434526411595ce01bc5298ed91595043676c8a9a81f3237c0c886af117503a60e390ae8183000452c89f314aa1cfc91940bb83ee34745354033948e00cc51c4023821e008c05d81a2817300045268a4f0cd24a2462e4023800203a405d80b9004634d444e80c110d22fec54b8669221a1754444805f09121e6c9d28214818303a438480bb0172008c69a84df10d603040868ff9152e19a44488fed01f1043621d8a4d053203be33487b7111103a605d80b9004634d407492af0cd20ac45268a952b622a6a074c0e9017202ec0118d35021a03bc54b410d95ae2a6c6e08a8681d302ec0118d3501d2030452b8ff915a6278c0868a96817702ec05c80231a6a21ac0cf8ae10446295c7fc886913c628f455483b505fa534404f86991dd22cfc487866f234503e6483897f147a2a5c17e85b90baa11c424f40df84ce1d0455640c181722b8205dc02301822b1c43580ba8183043c06f82bb0182031c05c80231a6a10ec07c8483022a00dc3cd82af04461edc14c82c3152619a42dc8db08587198c8018a830b26212436f868d1c690abea668a9a8533296c526825d9122047208ac001017203e40608483070e0aec0118d35158e00049428d1d0f36325c15740f98002045401140c1800202e40118d35058603040f1822d01f21e6c399848904ba47cc14c40c1a55e03043318acb14d656c456242c382ae0aee05c802304fe34d215bc5fd159509fe5698ae111722b1a0a6c8c70b5a18aca008145a4061bc205cc0b9021d042e0a2816081d3045400040b9821602e415b80e904fe053c122814d1be10ade05c810b01d2053415b82451be10ade074814d04fe008c02e80b901be1b3c0858709102e34d40d185cb14ae2b7c50189e315522a0cb4789fd002619b43378b3d120e265c4bf914f1ace12842cc86991f99068e01181a31a69097612e8fd714990a76b83800081d3000401180e9018e205c69a95a30537533454b429994ca1b34549428399fe000213fc0b90216008c69a80e92022068e52b8a6f25be2a5a06fc02305b634d206dc0010346004205cc001021636ac21d802300ba34d452b8adf1406037c4f180e90d9e21ac51e82fd01b62a0c00980b9152e06245549183076a027ca6884010d320e3a05cc6690b723f6488b87ad0171036e000886b147a037c4f18dab1a6a1d3480885ad152e21a40c386691552027c6338489184e036a074c02300ba2b7c69a8ac701d2053455440df800223241c3827f0332108406f84672906480c5fa88311afa20dc395427f818e017456f88171a6a2b1c0748aa9299a024454b426fa99a276211cc239239a293211cc88923e20ac20cfd5a3000105aeb0788890cc629ac2fb8a52829b21a4011411590d60042085c02300ba2b7c5698a571a6a21ac51e82fd10d2212c554410387ae223a032cfcf215d008e0878ae70046067c032402395ce0194011810b17de295c5378a3d05fa0f3408a8adf111a222c4fe866d0205045640b876b05a1042e0328023047101965738065004605ac14140a5abae1bda032cae700ca008c0b58a5714de2a5c51e80a515be042c554960127ce1ad43fb87f9029a27f459f410b82d6042c36785ed0229029652b816b147a0bf40328a9700462fbc08586cf102e1dac08a8cf5174602920b5c0650046295c53795bd152e0f344368aa927ce111c0a680a702d50916101800082170194011810b2c422982056cbc900010196573800100460914ad18065202209bc2e580ad040637c2056c0230d9e295c53795bd14065a3c8f8814d058e02b2122cae70217008c52b810b14dd008e087802315cd0866000860d1dca4e4c7e4848282af36ac0004045848a055c0a04023808a008c0cfc19f14ad044625a802f0f92033c10c40458222011425d41f3805a07ca022c001004601941bb8045005a00ac8da928501532bf403f80a90a5e2fe2054c3b1254501e6000852f1bc50116000806514ae044401180a9008a087429b807904e607ce0f9852704fe418caf6427f807a1aac90a865c84e7046c5708a972546542c7fc8fed1cc24d4c0fec2ef23d501e62d38079008a00049518685269e07f48da404580021b3c2e59011008a087429b84b504321e6c444888b07aa067210cc00121ce181439940a98222295c21d940f080a08640ba80010222008c11d806506ee07d410e80b120c607cc293879126c255ac6e3944d0cb9008e0888a5700ca1c2440b8023039a09cc0c3827f00d202a454b86691fda473488785d507aa151c8c687f703c109fe00081cd11be20140ed827f000200b401581970a2d09fe00081cd03b6)))) (q (q (q (ReplayFast.packedGroup 6 0x4dc04a8023033e0ee2086c537003a04340f98ae704e6295a09bc0010406007452b8137014f2a5c43680a7155104de0878ae7000200740579047012a008c1a48dfb005e033c2128a57026e007c52e88d90c1a2aa42e586cf02c254249f9824d15a62df46dd917b025905863b581611db206aa0b0c001208e149c32981ed00f21b949cf4137800221b4ad18aa9022b2a5c053cae7021e4d4c05382128207345c1ae826a812b008c04a83b90002080c0008095022a007400f8ae708762b1c2128a5d10da2aa42d7810f04d2040c54b411580020074573843b158e04544368aa90d224a8c0878269152e411c257852703a10456037810e812b04dc08a809515cd04560008137003a2b9c0b0822d02c6045415e9062822b000400e805b026e0584116843b15ce043c08a958b0d0a078c399948702ca55ac32e944d2749059600e8ae70f22058e89b828882c300740488276826f0004101886d15ce2b1c0c2810e8067074c68480fb00660d6ca1a410391b20aea07ed529000103ee0d0835b046503e6119835d03f503d6a66806f152501a60d0837103f5007600e80690046038e7158a6e816708ac1ab823280d30074034802314060db45374069821e0074011808d000221b40598069003a008c1a480c701f60a0c2b1800914ae2b9c5698a83152e2aa453795bd079a32b47f896b10b6e4d4cb228ce9167e18a457c829f2295030600095a30c3a26cc77281ff03aa033c1728234816b1e443c981eb0a4e14b427c939880d3007403481c903ae091c4368b9f038502ce00e800120c202ca034c069003a5602059c023011b29bc1b789e280d30074011886d01a629bc1b789ed13a6277c72e89da803b00740874043a47a000200ec001102e008c034808d003a37e4063923d053500760468069102e008c00e81650535007600080b500d200740a780b3004605040468043102e0d2413880c1246606ac554401d804601a405a801d011a02cc021881701c6059413740e38002237c8cc807d001a377453a942d236902d6000808d018e48f440b829a811b000403480b30086008c0468df90022008404bc001247a03d2046c00100d202cc02180230692201412780b5028202340a780f9012e038c3f094090fd6344443740e38002201446f80c501c503e60118349016a09c406082710b960d2405a86cf026e0b3c9f981e7025a222a046c02300d20d2402180b50166076c07e8097011a0306500837113c1025e00080b5049e0b841738079006203e4020851f29861972046c009264203f446f80230692025c0468889111604f454b84610b9a19ec20e8df700f2081c9f980c114063f3c430862906e20c1457c40fd8002187403e85e10bca12bca1640b58002201446f819924da1bdc03cc6ab086101a601180690772010c0118349118901a6059804300f22b9c0008dab05d2025c43b80011b560ba404b880511be411c29b8a571116040c03483d512065a744b283ed114644c43f590d308a62aaa03cc0430166000440288df016a01e443780fd12c901e600092d311be01e42a789650f2a37da03cc24f00f103f63558df6816b00046d582e9012e1b3c2e590470a6e2224445819d07aa295a059c0010086237c0118349016621b46fc80110c32066401080fd016a1ac41708468828328341b889ec81c7215c90084608167010c40b8023069221b405988c501c60a5c137412394660d744ec40e380022314174860d1dca04cc0918235292e2ebc0c88f69208d02ce436804300460d2435488c501c601d40008043003e058c6d582e911be008c1a486f712ca0644a4b8439175e0ae411a8453037a4fcc54b8ad318be2a0a03cc001044a00c2021c04300f212ea03fc06f15cd01e657381cd15ce00040b980430876205c011834901661c240a0816105a64a140c7807906421d740b281e080f300043df8243064e01e403f41618002010c0b980b30282058431880210e1210ec40b80c700aa087429b8a57158e078680190a505421a4434a959b03c10a86b538332816705cc01180b3052b278c0b2c371140502ce56380d300460d241688165005a00bc3e185271bce377c9938f2901662d820b2c001054214bc19281652c0d05ce5638ae7000236ac174804300460d240c2817305a20b7c016802f0f86149c14a930685bf0004150852f0a5a37dc193845f044a467c9c288e085a3583c61f8a96854300045fc832682e7000415085af02e62202150c001208e12bc2f48c811bd50616004820d065e10ec01180c706e625844b3893d01a6063c8529003030a1d5c59e8ff115a5034e8308000808710ec011886d008637e40638d0903a6345c06941d393fe0d6c51c40d3808621b40118df90122295c80182a10e12031c21d8817214a034c34a81d32d4e22240f087ab2a6e28fa0f0c88903c222320e9c001004637e41a481d285432b1c000804310da008c6fc8011018a02440638a5708762b9c06986850d2a0a8416887eb0ca64c5429380311ae60b9c6c242d1a9fa0b7c451404390da205c01183b9018e010ca66809115ce4aa46d1429786ba28f2021cac7000236ac43680c70086295c21d8ae701a61a5415080010876295c4368043018e2b9c069868500460d2490b8653000214bc118958681a70ccc6e48296808700046d5802306920b442b180d300850b7e34a8af681a700046fd90471ae6) (ReplayFast.packedGroup 6 0x2c40ae402795a60004015805b003a02cc12d8011247a10ec367802715061ddc21d80330cfa0024b588499087600741d18ae10f5e222c77d80e91b05009e3bb8aa1152a02c454d8a3319261ebc4458009004d02ce000802b00b6007491e843b0476025c00880b3017202ec061c009003a0e8c56293d715ae30fc2c9888d1122054436f40bb88762b1c339803281732a1c540963b192502ce004801d074627e454a8a7b1526069454d87470f5e53bc33c90af1115025e0008387082a118419894ea80b7043c000801d247a2a5c015843b018e016c69a841b012e232c1b24097803a0e8c01b82af0f6a1edc08e405b800200ac02d923d152e10ec0638097055e02a633485b9003a0e8c64985d515021254077811c812f0004004802b00b622bc00e923d152e083421d83a3012e41acb0781e71b7619f433d90af042a09f48fc8be315ad025e000805b0056007491e8097152e083454180a91552591406540a980020e1caa38644812f000491e802b152e2b1c61f809595c201563d78ad2806722344448281003a0e8c3dc8499058500ae0878001003a00ac2398817247a0e1c0638055004203cc019819911be12fc23183ed08321ac404b80c3299a44c45474033902e10ec00e83a300ca00cca6680f51541019600481e715fe4f5cb1d813d11621bf47e78c49215d0156000801d00560e1c91e843b0022105412d932100aa35c468a916a80ab002400e83a32c1e079c9f9888b27ae477c09e80648057000400e923d070e031c02d88c5152e00ac0418055039206c411981c503ae0aa439e806705aa3574064823f182a372c61b80e10f520bdc0de8903065a19d4940408385d22e1c20d88c929a9015654b820d0ac6205c02a94cd006501560048aff2c1e079c61f93d70cfa19ec5908d828067007407880c9077e40741f68311114900ae000801d247a0e1c4628a97102e031c08794cd175203c4011d60f274d0076011801d006600ac435825280a337b4000402b804600cc02a800100a200cc01181e300564d2c059402b8002014411681e30056020c000801d1a6a008c1a487250659020e01994570045015602a801c80a3008c028801d006601564358b0a80a3031c0198023005602cc041805500a200040158023006602cc02a817915b21ebc04a4055804600ac01980830166007402e8055000200ac01180330166583c04ad5a3004600cc059801d017634d2041c023006600ac059801d1a6a020c0bc8ad90f5e02540cf8238812b000401180330166007469a96b9006d020e0118033005602cc00e8d3500ba05340b540518066007469a82af04c64abc02882b080ab00cc0aa4051a5be099a019c0230066014494c801c80a300cc00e8023012a020c019801d1a6a008c1a48051005602c42dc866900aa232c0cc80a90baa12244a891130e6502a6011803300a200ac058801d018e02a202ac001004600cc028802b0162004405c801d1a6a19a452b80c70876074c05480551092164c01b888d203e1a343db83d7026102a669a88172999029e9b58ae0810700cc00e80230106025643580fa810700cc00e8d350046014443580b10cd2020c02a8c9329d9020e011803300a2007443580b100d334d402e811e80a3000442380228067000400e8d35004600ac019806901f2048c2dc866900a2078c2ea84891a95014601180690056525400e8d3501f200cc0918669192601448364069821e000400e803300d2078c4348d3501061224399879b10ed020e0c38dbd152d01a6000805b0066007469a802306922a5c94482ac806700040158023006608b41dc40338056008c1dc8033003a34d40cf827f021d00ce015802300660ee2021d231000100ce087801d00ba583c0cf88331a6900ae435801d804600ac04680230056038c069801d014e295a015c023003a0254019816126d6000401980430206008c04a80a9021a020c1a48115250a00740b08df900d205047fc8fed11223b6401581f32a164a8c730909703f902a64fc837113b100ae000821d005602a48da410d8046274c1b889f28207008c01980952c91020e011801d012a00cc0b08df900d20504021843b05a621b404190031ff242948138120817327dc1ad8a3081630b5c4fc405594820d6c50340338002025400e80b10022008401180fb1a1204540218349026e120c0198163000206643e592850c3201542199063247d00ce04a801d0162008c07d8d0914ae0454021843b03a600cc08181928163043c573811502e602c4021886d021a00740118349031e061476c80b8830b169c0c2418f822a05cc058804310da04342d380c7003a2a6ca66818583e65424688934e82e700040e7821c8163000408a804308760074573823b03ea0874017886d02e6061404180b120c63b646df4185812a007401f82ed003a08ec57380230692085ca07417395362b2c1348aac822b02540118115052905864f38371140d04560008043012a00740118a57152e0454554886d10fa03ec51e8a8306b605820b2cae7158e2aa454b8269021d010e04a802300860a520b1c01d14ae2b845548a97147a0ebc8138ceb212e243a04ac157012904de00e811b2a122a5cac5950b217e2244a9c879f1a92295c8f5869c812b000404a8137041a00740118a5707722a5c02d8a83021e05867f680cb801202bc5708ad3112212643d780ca812b)) (q (ReplayFast.packedGroup 6 0x5c573401b8002186404494fb04f5005e000801b0196005a00dc001002e004440b80bb01d24e5406e4017802e006c01384bb005b00040cf8011025e028c5378a9700572aa401585b7242500ae5548a9715be16dc5cd89ca804f006c25d801b004e034c54b8ac719122aa2013c01114dd006e004801d0036005c14e8011018e21b45858027033e57145d188a30fd600ac54b8a6f14062a0c90782c7147a2b7c6178e7327ca241c48190cd123e3ae418087bd091621c2015cf9d0c89009e0048011002e0a744368b0b0bda006c3848817018e08dc04895c51746228c3f58027152e29bc5638a031506483c61f8d5b058e4f948c68a3f0546014a013c7bf0169006e00b8817018e3e5401380b9002e006c0138f950e12205c54b80090022031c00e83a30b7219a48e6910f050229bca24920f2b8a2e8c9f2918d1c1a151c29e85db2192011c26340278056007400b807b004d00ae00b8011003a3e5440b80c7005602e400b8f95003a0044015801b102e038a015c001046e5c1c01387bf015203c416d80b504620a14993402780021d343e9971d0062045c04291f72a69006e00087d3025d005e087802b0036005c0168817004e019a015c0012b4600b200bc02d102e005c0cf8026802f00041bd801b002e03cc0168011003a21b4069802b041241aa015c6cf003a00ac104960f111604f4050867b01620004004801d074617345f181bd04fa0cb4857805f222a29f4542935324264f92027c0c5009d00ae015801c818b0074104960f15a64fcc6058a96802f006c40b80c7018a036c07780b909be205c99082751112583c3b58ad300222c2c44680c714de51241f0817d11fe5714501932d002e3fd445140ef800200b431591bc81b702ec062c02d0036031406d40e195ba583c5778dd30b9a1bf41478fd9223a41ca06dc0db00cf00740339321003a01ec569960f27e62a5c2e691df0e361c647e7867d120e1c3c51e40c581b6137c016801b10da2b9c027c01d009e00ae01581e6809f4c8419786cf003a0824b07888b027a028433d8ad300124c84b0793f3003a0e8c38d85cd0e323f3cb328493120e06a44c48307009e2aa49a98b9c80cf01ec0f3402d902e031c033829b0002006c01680c50022034c11b801d1896594c1de816917e622fc1ca4067803600b40798011102e03bc07080230002205c00d802d01e603bc070837b00cd038600880c715ba283453c8e4701c103be0698001272a12ea016c02d15cd038656894ef05822a8415f9069111a483c0be890311fe265c561871703823ae42ea402d902e00b405d80e101d30044071c0c7299a11fa070c0bb0022031c04887d91ac20a9444f96d506c23474b0e86631a2e16fcb3785f4805b004400d80db01c2008e54b802d00450386990800106f6036c033c04900cd036eb5c80008037006c08740cbab46019200dc01b012e019205dc817018e034c14d40b9a99a2a82059cac700461a2c3b583ca80cb205c013c0c70535006e087802700360192058ca6d15aa2a045538ce907be16dc87193e481432a54165812c80cb000400e807b2b46019203dc0f10141006e00080272b46006c3ad862b0b5a3754286848117fe02f46ee865280cb583c9f98ad329b62a5a013c20d0022009c03d809715ce00b4032829903cd0196004960f003a0e8c445806503ce0f841ef93d7186609e41ab83fb11061bf48e991df2b2900b600e802d015303c4890402d803a03c41e196ad077e0fb45d28437114619740b687eb0059025e634800080f70004013838b01a6158c03d886d203901ee024800100cf079c9eb923304f1016e00081d50cc1012600e802b81e243f40104027804e00440158023006700740789121005f007407883c32d5a0efc5d284370cba05b43c7802d8a5e1e3407e8d9480570004b5c8a96804f0004b5c886d11562a5c00480c7004e2acc56e82c117f60afcb2287bb211231742e7890700924742013c0230043007407883bf07da10a445280410d0a041a008c001003a0e1c008971500f65c1c193802d0462008469a8473170e106c00583bd031a0cc422f4021821e00041c3832700be48f4010828b00020e1c00e8011064e01ec1188027033233dc0f4897114360102013c001070e0074008832700f608c4b8a85232e0e00bc19284ab090e2b9c11d920709fe06349b2804108c213548934021800248f4063881705360004008801d01b60e1cb8a832700f608c42558523090e008425d86030ca50086000807b070e0c9cb8a802f046212ac291848710da53ac3c084da8023000400e923d070e00ac02d8033004e06840d881ef03f2072403385b9012e066412d8011046600840e282a9203e3184ac8805f0e7247fc07f8b3d0c3234dc0e140978002019c00e802b00b600cc01381c9247a07e40f783a303ae08ec0cd80970465019e000801d247a00ac02d8033004e07e40d881a10eee0e1c033819904b6004416c81c5055202a492e8f18815307140f781f90e721b3c00e80a92d9604ecac89115054e1e6c0a586190d522de412f857681531ec42c7820f0aa9019e000801d0056016c0198027039248f40fc81ef03620e1c11d809709fe08cc0ad83c900cd00ce00083871a6a2e1c20d83bd2ca60cc4196845f010a063460f4027800200ac02d801d247a10ec06380b304b6004401382af015200244fc8aa1152a) (ReplayFast.packedGroup 6 0x5340d481a710c216fc3208785155500f600a8073003e00b4106805d10d62b4c0088d3504a62224337866d007a2aa44f18ae114de28f4a688ff7071100f669a88890cde19b438d8fcf029a06a40f8401580e6007c016820d002a4fcc01e8053012900f69f985cb1112222c09e8ad323be3f3c38d814d0352218401e86cf045204b201ec88927e62b1c33b8c5300372224445813d0b9600447e781d10e36535c483814d0b5e25fc00284df09390056039801f005a0834008801b13c62aa41208889111604f404b8a6f0b7e198c33683df158e241c481894316f600f451e809320ae005456e403d80220074029805b0322037403e808b039a00c42548525090e136c01e8de10b3a4bcc37b4097803a12ec029805b0322037405f808b039a35e401884a90a4a378424380b700fa136a00dc76b003e205c048801a80e70214016807327e602560218ad280e7007415d8085033201cc0e684a901ea007c0168525090e015425d8d35170e002c01e84db2d4a20ca02ac01d010a03d40b98011082a2ea489f91570436118422f8d0d0dde04ca00fc869012e0254108809527e6025c0168011003a02140cc82bb02e601cc0de81cd10da015475685230362305c00f8425044e194c0768b070d790256569802d10da222444580c5027a083404a801d07925ab412f8bf30f32071432880be818b066415d8073001e06c42ef85250bfe121a04bc02d012e4fcc0628ad31112535c33180c78c1a2b1a062d3f30bda00b42e5820d11122b4c051c88b027a1c6c7e791df029a23e47b181a910c1025e016820d003a005c4458ad3111219bc04ac66d03a212242f0860d106501560d8860d0e360522023c2bb0f86011a016c0552c1e00b402e8ae080e705440cd402d95c200b4b07876b00e6024655481ab15cd01ceb07801d005a1e6c023886d14de28f457383fb2446228c56387eb0c1a496c58b819c808f00740918011010a0ba40cc82bb03360734436908b09521494243820b0b3613444b8801f034a371411e402dac1e2b8400dc01d002201ec091812b01e20aec01883bf01163e6200bc0f12d5a0f22008c011021d005644583df06ae2674430909920f6471c92c40118022006c00a40118036004404a4015802e21da008ca97002a2aa40088874804f06a40a64011802e0044445909b0b6e29bc90993cf07be219a00bc01501220314013802d030e005c04b879f0f6a1edc4468073018a2a5a016c0c5004e02543db8875002a0044afb8a971552591435285b7020a219a013c0c5008e04bc29b8027002e1e7c3db8a970cd200540c380731119005e00b80c7055d009e023812f002a009c00b8d35014600b4a3840c58122011c01380171f2a120c04a879f15be05ac1ba4095802e2b82048c29d008f005c04a401b833e009a00ac01d002e009c00a80910036004444482750c3234d43548047017a195c12086f50a9e045c0be803101d6032c0714091818e00740088017004e00543cd886d008e006c15787b50f3e024404b888d05022a5c2dc8072812f004458580270d9e005c06386690cda19bc1588887153627e43db82cd11f224ec0bd4091853a0052023cd3504821aa430c80bd0cae33dc37a86f1022e152c2b8817d0062010407580cb04a205041484015808e024443b8869002e5d140238091002e2a5c334886d147a00440638a6f07f60d5c90f888d0502512415791ff0029011e00e8011002e009c0438889002e009c4368d35147a024454b80af00220904354801d0c3219f405e8cf70dea1bc40ca95170a9615c4018804104a20ef49d582ab008e025c8ea80e10b09025e05f8089818a44ca023c04701724b72043cd350f3609343228259167101960fb93d6804f005c063802700ca021c0408187006e0abc44687b50f3e1edc54b8073818e175c09c8029120e264c48f8b3100e5021e69a801115ce01940138a97158e2aa46448a6e80cb009c069809700ca021c56380171f2a120c04486631a3a1e6c64b818d024d021e00b802701a609fc032cd350975009e048802710d2020400b8011018e2b9c5638a6f0d1622945dc82af277600dc1fe87b70029009e04885ed002234d45738a97158e29bc33993bb1dfe3a04063835707f6228c0dd85bc802f043c00b8027033e019469a4027802e01740138d3503162b7a004c00902b90006043800083a300246c141cf843e00020e6cdeb0001072665a8000825f04bc00041c584920002076c0ed0001070e5e380008377002415141b191b200020d2c965000106864d98000833b0a1c000419b94d200020ccc1bb0001064e10e800083230894000418fa36a00020c6d1f70001061600489ac82fb5c540004179a5fa00020b9cb81000105b6a0a800082d71f2c0004163a7260002007c00f00010586772800082b700248f64155a1ce00020a8d0ed000105360049594828353cc0004137ae3e0002098c009215d048e9768000823f551c000411591020002086cd190001041e9a5800082071ffc00040ff80124c7a07dd1b7000103e6004890c81eb37ec00040f393620002077cb83000103a61bb80008117022c000408981120002071c32b00010376193800080e7002403940db86460002065c1e5000103160ec80008177077400040b983be000205ac1e3000102c60ea8000810b0e14000405386f20002023c38b0001009e4348017821e))) (q (q (ReplayFast.packedGroup 6 0xe8c9dd8eff15be28f473982f701fe26540bf81b2805f010c00e843b102e00bc02ac01d074619a42dc910f299a22247eb93e90097151c07f404380062a5c021804500962b9c00881250769013e03785008097000c21d8a9700860114138804e808b011425d40438006010c54b818910da012a027c07f158d012e0018fc9158e0126541803515ce000c0ab8a0315be28f4009875d182a357446e82f701ce240c4458a5112c5010e54b800300920624021404982ae12ec023c01d02a600440b680e9082a2ea40da913f068d010e0018ae7158e1efc00e843b074604a40378109097500d600889e2804f16e42a6400791be054c04280068007000c087402580ba011c02a84ba802f5ab403c8656802b09040524009956e13840a540058302240a001c0031a6a0014004960f27e621ac4448669152e005402b8102802b0094004c009000634d43b5801510ee009c51b40158012000c69a80050b96005400b8889111619b43378029037a2b4c0088a6f07be241c4bf8cf909be2f32014c86b0205005e569800927d900560028011001200740018d35170e106c0a980291a2a35c40cd82ed0116003c0058869153a037c0e388328013000c02e960f000a004443593f3002e10ec1d08094800700741d180092c1e4fcc0018ad31b76222409e8fcf0e32477c59e81311206263457395092546542c02192ff07fe0ff45b1809d15d1000e00180092c1e00d400a8889111619b433783df12062b9c021c18115bd00d6001843b00124fccb07801d0746222c0f3866d0cde024a001cae7006a00140018043009e019a021c009003500d6004800300360024b07800300222b4c444888b27e61b3c05594db0141006eb0794b48007007400493f32c1e001400883a30b9600d4444888b027a00541ef8ad30e321c6c02191df025a012424483a1120e242c3678115065e25fc00d84df0382127400180f908e101262f6888b07be004409e85cb0e32535c02191df025a028c244860f07422cf42f4832f124e017c02489ed0a522a32024c0111ab6278c541801306d5005600a8a6c806b0024012c43b002f2b4c00ad3f32c1e00741d1888911163f3c8ef813d026100263b58035002e00d400889e30ed60024537801515522b9c00cd4d10b7e00741d1887f22721a6c6a88b9b07fa026436384751c3a25cc28c80250cda1cea00ac015000a004400485e3003a0064306816110da0ad4072807d0112033a004cae7002a00d40028011003a00a46fc85cb15c2280c0048ad2806b2b9c00a801d000a00d4024801113c62aa42f180190d9e29bc5708a0315a61ebc84b804b1239012601484ba806b004400a801d000a00f42f180190c8a1aa412c8b39079246a405f401994de00444f18ac715ce060c6ad920b175a24949e78ae0802b1dac00a8017003a01ec00c801d005f03c40d783bf00471a14a3b401995ce00540248022802f009c54b4015902e00743b580050032005404880f107860efcb298103067a05c200ac019003a005c30681611ae621b42f0801504c2422c0b44017803a005c00c886d177a001400e88890f36469c0b4965302050066002801d0052006425d402da16210642f94019800a0074014843b019200bc444888d0f3600b401a860f003100d60088df9006a00741d1888900ee1ee407f807f13be072c53f4035941a01bc4ff402f803a032433180c7003100b60a1806b11be0462014d4eb2ca605b200cc01d0bc217940458d73002a37a413090b1264d00560d881a1006209643cb4005802a001400c8d3527e60834434960f03ce01cc7244019800a34d43b58019004f16e4334801d074600b444685d507c20f7c88688890a8e00a447c89931266432423780348033005454b4005800a4fccb078015041a22244458ad3152e04f42e685cf1f9e1c6c0138860800b006400a820d0022001401789e31552023454b85b72c8a0194334867b00c628f404f856914de021c44583df120e240c4a19041133a2b4a043c01113c65d1444383fb02ee2b82032ca972c8a16dc00e83a311122234ba2840301fe0a045cd951b019a40245704063803a016c0298673017e2b1c342814b18de109c1008cfa805f0064002876b003a205c04880a9005e012457340058ed6006400a8011003a0e8c04b89e3152e21b403286690b724434016910f11123f5c9f4806307be5d142a3802911f2571422e899312662e8c00286f880cb21b400c8097002a2a5c00e8065111219cc1e48ac704be1aa40e280be80cb28f400889e3003a5d140438a6f07f62b1c03288a303062b8440d86de812f1dac00a8817012e21b454b86690b72443c4448281299a00b48868fd7241e018c2a3918d16ea422417f8a3c812f007400c80a910da00ba00cc01508762a5c04b801d02a6005400c8a97087600b40a58164805b19a40168888803310ec00a8a970032025e9f9960f003a0e8c444867d0cf6222c049c1311f9e2b4a003c0ef05d2001c0cb8d730605006600a8a970032473401ec01d02a60f2200cc015152e10ec00c802d8b7219a400e83a3111a1754140801f8a8e047200cc01d0f36007c4368015152e10ec106801107460324ba289e3147a0ee432282b700ca2b848ec8b99192622343da91ff1226030c07f8901003206b200fc0b905c6538200ac0151a6a007c016820d007a4fcc4448ad300e719bc336871b1f9e) (ReplayFast.packedGroup 6 0x2c07980230031000e087800d0012001469a80030022005414681c8802b21ac002400d802a0074002802910d60024008803b007234d400181c9005e022c05a82f1007a10bc216943f25e6480c01f800d157213646c783c3006212d42ce81cf0dee2d74459403f81160144007800b209100f6014800900760074002886b0072000c008802f006a34d45379149016a072404583bd077e06e40808aa90b7e4b8ca688ae11c1a1a647fb8b3d16320a4c01e95eb006212d40e7879b163a2b7a01ecd6d00a10056002802910d60024008803b0072005469a403b80060124017c01d0006001443580110742018c69a81c90206022c05d802f183a233c02c402f9a6a0ef41df826500b200ec0054029801200140018011003a0174017886b0392022c088816320c600c4065825900c60a441178028805f0024002805d10d234d4008886b002b037c24b8ff70446452447c8933002a00bc71180051a6a00446398204805f001469a801104a6088c24b91491fee23e449980151206000c51a8aa500c2198c0c1858b0c3d0056008801d0746276c4ef866302dd002600e80051a6a000c0088b8708360ef401f8057011e0634086800919ce00f443488cb030e22f4342964a8013000c01f8015003a055c002841b077a00bc19881530012232c4044009800a34d421d802f0012088c00e805700220e8c01b80810f6e223407f811d026a04e44ec8a3301a221a468d403f800600740ab800508360ef40178331170e34d401e88cb153a119409f8ab90016003c0869173006100f601c801d000a2e1c0808d3515520be4563403990d20012017c01d000a106c1de8b870006004402e8869119200bc047818d01c6043467381b7117a00fc17084bf07261b9c0b387e12bf500be00288c900ba007420d83bd170e34d40018011004204fc0af8d0d0fc22ae4005842305660994007810c8043119425f82e7036e038c0458dee800b001408740158022055c02b8df8800b00140018015000600442f1824504a5005600e83490022055c0b88df9082a21b45d494eb008e44fca0681b68027004c01c8a988027060411080e72489002602a8a9a800b002457384bb002600240028003003a0e8ca8583ed2b8a10ec00a803500422a5c88791cd004e0b1407f40218006007400280090026542cae2815707da00549a18ac708760e8c306806502c209b47e4848302aa1e6c444888b0cde19b40984015803a00440ab83bd077e0cc408b801501ee023c0d1810d176600c429180bc802b08eca8c401395ce002425d876b00120014001870900260054afb86a10d3e00840178a731536483c01cc669221e47340a38fd68043004c0028009002a57dc34f86a10d16000c010802f844629bc8a493cf2b8a4b6c59f4021803a4c5c56588a300ca1fac6c64015802600741d1843b002a2a5c88791cd0502097402a40158006055c21d8013000a08640ba4013801200140018011003a005401e95f70d0a2b84010801307da29bc7328ba3279e278c51e80611631008629387c91b7e46b432e91b91765005601e8a970006004400e80150392469c0459062802b0f2400e4009800a21b40048ae70b96015c5548a6f15c2483c9a993e719d24f3c7fb8b3e80132b9c002886d00122aa454b80030022007495195090d0a45ec01093fb2022195c32995170029008607d818f02da064c5d480bb00b200662918652801300245734013877e0ef408b96628013000c43680130ed60014008801d14de278c5548ae1003233a49e78ff700124fec5638ced0241004e0ab8046800b00840098005005e2b9c2e5802b805629ba010c00515ce12ec3b58005102e024400187bf003a422c0104005802600bc0018039000a2b9a030c01100c100162f6881700060044002886d14de00d456f8ec72b8a28f45d180671d8e30fc6ad81830f5a2492033d0df00c3026c021c05f0391001600187090cd2443c8e6828100aa483c7eb8547000a463201cc011003a21b401c8725039100e63df908b0791004e54b806109762b9c197800300920184021802f0022019c8088a6f13c6280c56f8aa915063b1c674801300721fdc6bf403980722424487894b12423a1c035921f02b6039c221888a80d710f4220888d01ae04ec0ad406794de00d456f8ac727f63054763875d1ab6060c676920b167d0186021802f000600444368a9700920e84031806500c22b9a032c60d02c226d2031c0cb02e101860018049002257dc5378ac71ab61a544f195c514062b7c0c182c71d8e2492024c0b5015a1f8404580e28087010c54b84bb0086000c3b5802f102e007404880f100f608dc58983bf08524c9a021c043152e000c3df81c3005e007443682b5026e01240308ae6809318340b080490bc9018600e823702b22c4c51c87eb17a9012602880cb1369010e537802f95ce10ec0018157008600bc00880350092172c02b806111be1b3c5018adf155228f4b2293530d6a027c83882f70d0a24d4a2d915501aa017c00988bb01ba2a0c0cb84590fc21dc2030cac7037e2b9a02bc01d002223b40c74049902e10ec021800302ae00bc01a80550bda21b402486cf00ea2a0c573805514062b7c51e80131ce601c402b87f700c1015e17b89950b323db44c5898911f626ac3538efc80932b1c021802f006a21b433980491112223457384df0ce60074436843b102e)) (q (ReplayFast.packedGroup 5 0xbac0f580fd1b264a4200bc01d00062a5c0a780050ce62b1c03d801701c6063460e811717661f8416d40178022005c00e4019801a001c002801100322a5c2dc86690036007e02185d6803709140024019800a001c00ac015016a004400e80e3002f023c00b4015800e001405a80030e6a2a5c00a80e30daa1cc200ac0072d4500360038003000a00740ab814f014e003400a8a970cd216e421d83a30bae00d40368fd7111a012c4444015803a004467b80150fc2068c16d8bb3002d00560cb80d8801b00140038057001a000c00e8157152e053c053843b07462b1c339888d11120a043cd82db002a007c7eb4015803a003e007818d01c62ecc0659534801f0074008808f001e30740b8400f80061cd402f80db009900360018005003a055c0a780a70e6a054c0b582b50f7e1f4c09b82db006205e4016811300820efc22682c8800f001400180070012003408d82f1014d003600280030e6a01240a784b30bd2002e04582568013001400187350022058c04581c9048a029c7a5814e800f0014001843b02ae029c0a790111f922b1c0858045009e00d2002c003015e043c0028a9700d2043c0038ae70006001454b8009015e2e3400585630022583c8e680ab0055002e001801d0ed601ec33494cd1fae443c8e680270a8e1c44140918c8013043c0018005152e2e3412581e7111a22243b5800905022aa49f38c672c8a1c448c6400995ce001c001810f000a2a5c5c680af10da02cc01940078006158c99080af003a001c23c8082800f000c99080af05d2158c39a80070012237c68091c30349002608780050035001e21d8003021e001454b9321015e00741d18007049600245548c67111a22242a381848013043c002801d00064c840578007152e092c21d80c91fae00dc3888076800b000c2b19321015e1cd40028d3500ba583c41988c70b5a187466c8144800b00140018563015e004400e8009001a2aa400580150b5a18744f18ae7147a57dc82b86851a16005a005c0030ac602bc00e932100a6047c004960f000a0034060888b01ba022c018853703ce04f408380b1001e2aa460e8c17001600645738ad30d0a02dc5378ce91dfa1564b378b3e801b002400280030ac64c8405787350c1e21b400a85ad02c22a24067813301c6003c00e8255001900565698ae715be2b1c53795f71d8e53bcb37966a801300140018563264202bc00484bb000602bc9908563003a048c029805b01ba022c0078d7300621294292966c80130074091886d00120984006c1c502d1002630782dc800b000c0579321004a00742b1808501ea05440cc80cf0106004415d819b001e05cca9a8c171a1a) (q (ReplayFast.packedGroup 3 0x404468680208013001c69a8005016a00340048013152d0026001811b000a055c00482f0801b001c69a800d0cd216e40028157002221ac00f400d800a012454b4007821e00140018007001a029c54b80b5001e004e2dc866916a2038a007c007001a00140018015014d00360068007000a1c2400188170032053c54b8a6f001e19a400b8ae7111a0f84009401780061cd4008801d02d61efc3e982db21161cb4175803101760b24089817900820efc21483a0801f00340018019000e053c0028017003600740018a97029e0014444879b05b6003a00dc01d00061cd40b587bf01e202a403d87d305b6422c11b83bf0062) (ReplayFast.packedGroup 2 0x174c087801d000e000c0088009014e0174435800d00020024001800d0022001c053886b000a1cd400581c8801b001c00180a700ba053c00e80050e6a00445c3841b10d223241de800d011e038c0c6810d036e339c170859f1a020e4a006c011003a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h44 h51 h58 h61 h64 h94 h110 h115 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z4041,Z929,Z929⟩,Z1545,(R u123 Z2206 123)⟩,⟨⟨Z454,Z3098,Z454,Z454⟩,⟨(R u6 Z1077 6),Z4106,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2353⟩,⟨⟨Z580,Z3353,Z580,Z580⟩,(R u57 Z1232 57),Z1842,(R u57 Z2497 57)⟩,⟨⟨Z755,Z3639,Z755,Z755⟩,Z1408,(R u71 Z2003 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z2880 u64 64) u184 184),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z984,(R (R Z4057 u51 51) u115 115),Z984,Z984⟩,Z1567,Z2262⟩,⟨⟨Z487,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z487,Z487⟩,⟨(R u7 Z1127 7),Z4122,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1718 u2 2),Z2398⟩,⟨⟨(R Z627 u69 69),Z3417,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1295 u58 58) u154 154),Z1881,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z790 u72 72),Z3742,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1426,Z2042,Z2756⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2899,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1004,Z4073,Z1004,Z1004⟩,Z1595,Z2281⟩,⟨⟨(R Z524 u67 67),Z3292,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1168,Z4138,Z1168,Z1168⟩,Z1746,Z2424⟩,⟨⟨(R u70 Z664 70),Z3489,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 Z1358 123),(R u6 Z1920 6),Z2663⟩,⟨⟨Z849,Z3823,Z849,Z849⟩,(R (R Z1478 u94 94) u125 125),(R u57 Z2078 57),Z2781⟩⟩,⟨⟨⟨Z424,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z424,Z424⟩,⟨Z1048,Z4089,Z1048,Z1048⟩,(R Z1635 u94 94),Z2331⟩,⟨⟨Z558,Z3311,Z558,Z558⟩,⟨Z1198,(R (R Z4154 u51 51) u115 115),Z1198,Z1198⟩,Z1800,Z2466⟩,⟨⟨(R u71 Z717 71),Z3582,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1387,(R u7 Z1968 7),(R Z2695 u115 115)⟩,⟨⟨Z884,Z4025,Z884,Z884⟩,Z1497,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2846,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z949 u67 67) u115 115),Z4045,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1550,(R u123 Z2216 123)⟩,⟨⟨Z463,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z463,Z463⟩,⟨(R u70 Z1093 70),Z4110,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,Z2384⟩,⟨⟨Z599,Z3376,Z599,Z599⟩,Z1269,Z1849,Z2541⟩,⟨⟨(R Z763 u8 8),Z3645,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1414,Z2016,Z2729⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z2885 u64 64) u184 184),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z990,Z4061,Z990,Z990⟩,Z1572,Z2266⟩,⟨⟨(R Z496 u3 3),(R (R (R Z3237 u59 59) u61 61) u191 191),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1142 71),(R (R Z4126 u51 51) u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2409⟩,⟨⟨Z633,Z3425,Z633,Z633⟩,(R (R Z1319 u89 89) u122 122),Z1889,Z2586⟩,⟨⟨(R u1 Z800 1),Z3752,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1433,Z2049,Z2760⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2903,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z4077,Z1022,Z1022⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z528,Z3299,Z528,Z528⟩,⟨Z1176,Z4142,Z1176,Z1176⟩,(R (R Z1769 u3 3) u51 51),Z2432⟩,⟨⟨(R u7 Z688 7),Z3501,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1375,(R u6 Z1925 6),Z2667⟩,⟨⟨Z860,Z3866,Z860,Z860⟩,Z1483,Z2086,Z2785⟩⟩,⟨⟨⟨Z431,(R u123 (R u121 Z3037 121) 123),Z431,Z431⟩,⟨(R Z1055 u69 69),Z4093,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1639 u94 94),Z2335⟩,⟨⟨Z564,Z3316,Z564,Z564⟩,⟨Z1207,Z4158,Z1207,Z1207⟩,(R (R Z1823 u44 44) u164 164),Z2471⟩,⟨⟨(R u71 Z726 71),Z3598,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1391,(R u7 Z1976 7),Z2699⟩,⟨⟨(R Z894 u66 66),Z4029,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1505,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2805⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z2855 u115 115),Z141,Z141⟩,⟨(R Z972 u148 148),Z4049,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1558,Z2252⟩,⟨⟨(R Z471 u66 66),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R Z1105 u94 94),Z4114,(R Z1105 u94 94),(R Z1105 u94 94)⟩,Z1699,Z2388⟩,⟨⟨Z610,Z3384,Z610,Z610⟩,Z1277,Z1860,Z2553⟩,⟨⟨Z775,Z3665,Z775,Z775⟩,Z1418,Z2025,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2889,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z996,Z4065,Z996,Z996⟩,Z1578,Z2270⟩,⟨⟨Z504,Z3245,Z504,Z504⟩,⟨(R u71 Z1150 71),Z4130,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,Z2413⟩,⟨⟨(R u6 Z642 6),Z3445,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1334,(R Z1900 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z808 1),Z3757,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1450 u61 61) u157 157),(R Z2060 u72 72),Z2765⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2907,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1620,Z2317⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3303,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R Z1186 u8 8),Z4146,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1774,Z2437⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1379,(R u70 Z1944 70),Z2687⟩,⟨⟨(R Z870 u2 2),Z4017,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1487,Z2126,Z2790⟩⟩,⟨⟨⟨Z440,Z3052,Z440,Z440⟩,⟨(R u6 Z1063 6),Z4097,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2340⟩,⟨⟨Z569,Z3320,Z569,Z569⟩,⟨(R Z1214 u72 72),Z4162,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1831,(R Z2482 u110 110)⟩,⟨⟨(R u71 Z732 71),Z3603,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1395,(R u71 Z1988 71),Z2704⟩,⟨⟨Z899,Z4033,Z899,Z899⟩,Z1536,Z2185,Z2810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2860,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u148 148),Z4053,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1563,Z2256⟩,⟨⟨Z478,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z478,Z478⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,Z2393⟩,⟨⟨Z618,Z3390,Z618,Z618⟩,(R (R Z1291 u58 58) u154 154),(R Z1875 u5 5),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z784,Z3691,Z784,Z784⟩,Z1422,(R Z2035 u8 8),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2895,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1000,Z4069,Z1000,Z1000⟩,Z1586,Z2275⟩,⟨⟨Z512,(R u123 Z3255 123),Z512,Z512⟩,⟨(R u71 Z1156 71),(R (R Z4134 u51 51) u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1742 u66 66),Z2419⟩,⟨⟨(R u6 Z650 6),Z3471,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1912 6),Z2659⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2070 57),Z2770⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2911,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4085,Z1039,Z1039⟩,Z1630,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z554,Z3307,Z554,Z554⟩,⟨Z1191,Z4150,Z1191,Z1191⟩,(R (R Z1796 u67 67) u115 115),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z704 7),Z3546,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1383,Z1958,Z2691⟩,⟨⟨Z876,Z4021,Z876,Z876⟩,Z1492,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨Z448,(R u123 Z3086 123),Z448,Z448⟩,⟨(R u6 Z1071 6),Z4101,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1656 1),Z2345⟩,⟨⟨Z576,Z3327,Z576,Z576⟩,⟨(R u57 Z1225 57),Z4166,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1837,Z2486⟩,⟨⟨Z746,Z3613,Z746,Z746⟩,Z1403,(R u71 Z1997 71),Z2712⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4037,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1540,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2836,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R (R Z4042 u51 51) u115 115),Z935,Z935⟩,Z1546,(R u123 Z2213 123)⟩,⟨⟨Z457,(R Z3104 u122 122),Z457,Z457⟩,⟨(R Z1079 u150 150),(R (R Z4107 u51 51) u115 115),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1673 65),Z2355⟩,⟨⟨Z590,Z3372,Z590,Z590⟩,(R u57 Z1234 57),Z1846,(R u57 Z2505 57)⟩,⟨⟨Z758,Z3641,Z758,Z758⟩,Z1409,(R u71 Z2004 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2881 u64 64) u184 184),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z4058,Z985,Z985⟩,Z1569,Z2263⟩,⟨⟨Z490,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z490,Z490⟩,⟨(R u7 Z1129 7),Z4123,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1720,Z2399⟩,⟨⟨(R Z628 u69 69),Z3420,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1309,Z1883,Z2579⟩,⟨⟨Z792,Z3743,Z792,Z792⟩,Z1428,Z2043,Z2757⟩⟩,⟨⟨⟨Z368,Z2900,Z368,Z368⟩,⟨Z1008,Z4074,Z1008,Z1008⟩,Z1601,Z2283⟩,⟨⟨(R Z525 u67 67),Z3293,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1170,Z4139,Z1170,Z1170⟩,Z1748,Z2429⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,(R u6 Z1921 6),Z2664⟩,⟨⟨Z854,Z3824,Z854,Z854⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u57 Z2080 57),Z2782⟩⟩,⟨⟨⟨Z425,(R u123 (R u121 Z3026 121) 123),Z425,Z425⟩,⟨(R Z1051 u69 69),Z4090,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1636 u94 94),Z2332⟩,⟨⟨Z560,Z3312,Z560,Z560⟩,⟨Z1200,(R (R Z4155 u51 51) u115 115),Z1200,Z1200⟩,Z1806,Z2467⟩,⟨⟨(R u71 Z720 71),Z3583,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1388,(R u7 Z1971 7),(R Z2696 u115 115)⟩,⟨⟨Z886,(R (R Z4026 u51 51) u115 115),Z886,Z886⟩,Z1499,(R (R Z2165 u105 105) u110 110),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z950 u67 67) u115 115),Z4046,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1552,(R Z2218 u105 105)⟩,⟨⟨Z466,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z466,Z466⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1695,Z2385⟩,⟨⟨(R Z601 u5 5),Z3378,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1272,Z1850,Z2547⟩,⟨⟨Z768,Z3651,Z768,Z768⟩,Z1415,Z2019,Z2730⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2886,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4062,Z992,Z992⟩,Z1573,Z2267⟩,⟨⟨(R Z500 u3 3),(R u123 Z3242 123),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2410⟩,⟨⟨(R u6 Z635 6),Z3427,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),Z1890,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z802 1),Z3753,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1434,Z2051,Z2761⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2904,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z4078,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z529,Z3300,Z529,Z529⟩,⟨Z1178,Z4143,Z1178,Z1178⟩,(R (R Z1771 u3 3) u51 51),Z2433⟩,⟨⟨(R u7 Z691 7),Z3505,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1376,(R u70 Z1935 70),Z2684⟩,⟨⟨Z863,Z3868,Z863,Z863⟩,Z1484,Z2117,Z2786⟩⟩,⟨⟨⟨Z433,(R u123 (R u121 Z3038 121) 123),Z433,Z433⟩,⟨(R Z1056 u69 69),Z4094,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,Z2336⟩,⟨⟨Z565,Z3317,Z565,Z565⟩,⟨(R Z1210 u72 72),Z4159,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R (R Z1824 u44 44) u164 164),Z2478⟩,⟨⟨(R u71 Z727 71),Z3599,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1392,(R u7 Z1977 7),Z2700⟩,⟨⟨(R Z895 u66 66),Z4030,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1506,(R (R Z2169 u110 110) u122 122),Z2806⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z2857 u115 115),Z161,Z161⟩,⟨(R Z973 u148 148),Z4050,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1560,Z2253⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1701,Z2389⟩,⟨⟨Z612,Z3385,Z612,Z612⟩,Z1280,Z1863,Z2554⟩,⟨⟨Z777,Z3670,Z777,Z777⟩,Z1419,Z2028,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2890,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z997,Z4066,Z997,Z997⟩,Z1581,Z2272⟩,⟨⟨Z506,Z3246,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4131,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1733,Z2415⟩,⟨⟨(R u6 Z644 6),Z3446,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1339,(R Z1901 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3767,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1451 u61 61) u157 157),(R Z2061 u72 72),Z2766⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2908,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z4082,Z1034,Z1034⟩,Z1621,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3304,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R Z1187 u8 8),(R (R Z4147 u51 51) u115 115),(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1777,Z2439⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1380,(R u70 Z1947 70),Z2688⟩,⟨⟨Z872,Z4018,Z872,Z872⟩,Z1488,Z2135,Z2791⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u123 Z3083 123),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1065 6),Z4098,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1650 1),Z2341⟩,⟨⟨Z570,Z3321,Z570,Z570⟩,⟨(R Z1215 u72 72),Z4163,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1833,(R Z2483 u110 110)⟩,⟨⟨Z735,Z3606,Z735,Z735⟩,Z1396,(R u71 Z1991 71),Z2706⟩,⟨⟨Z900,Z4034,Z900,Z900⟩,Z1537,Z2188,Z2814⟩⟩⟩,⟨⟨⟨⟨Z187,Z2862,Z187,Z187⟩,⟨Z978,Z4054,Z978,Z978⟩,Z1564,Z2258⟩,⟨⟨Z480,(R (R (R Z3210 u94 94) u110 110) u122 122),Z480,Z480⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,Z2394⟩,⟨⟨Z619,Z3412,Z619,Z619⟩,(R (R Z1292 u58 58) u154 154),(R Z1876 u5 5),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z786 u72 72),Z3696,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1423,Z2038,Z2753⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2896,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4070,Z1001,Z1001⟩,Z1587,Z2276⟩,⟨⟨Z516,(R u123 Z3256 123),Z516,Z516⟩,⟨Z1158,Z4135,Z1158,Z1158⟩,(R Z1743 u66 66),Z2420⟩,⟨⟨(R u6 Z651 6),Z3472,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1914 6),Z2660⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3817,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1468,(R u57 Z2072 57),Z2771⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2926 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z4086,Z1041,Z1041⟩,Z1632,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z555,Z3308,Z555,Z555⟩,⟨Z1193,Z4151,Z1193,Z1193⟩,(R (R Z1797 u67 67) u115 115),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3550,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1384,(R u7 Z1962 7),Z2692⟩,⟨⟨Z878,Z4022,Z878,Z878⟩,Z1493,(R (R Z2142 u58 58) u170 170),Z2796⟩⟩,⟨⟨⟨Z450,(R u123 Z3087 123),Z450,Z450⟩,⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1658 1),Z2346⟩,⟨⟨Z577,Z3328,Z577,Z577⟩,⟨(R u57 Z1226 57),Z4167,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1839,(R Z2487 u110 110)⟩,⟨⟨Z749,Z3632,Z749,Z749⟩,Z1404,(R u71 Z1999 71),Z2713⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4038,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1541,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2829 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z947 u67 67) u115 115),Z4043,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1547,Z2214⟩,⟨⟨Z459,Z3158,Z459,Z459⟩,⟨(R u70 Z1086 70),Z4108,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z593,Z3373,Z593,Z593⟩,(R u57 Z1235 57),Z1847,(R u57 Z2506 57)⟩,⟨⟨(R Z760 u8 8),Z3642,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1412,Z2005,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2883 u64 64) u184 184),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z4059,Z986,Z986⟩,Z1570,Z2264⟩,⟨⟨Z493,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z493,Z493⟩,⟨(R u7 Z1130 7),Z4124,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1721,Z2401⟩,⟨⟨(R Z631 u69 69),Z3422,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),Z1884,Z2580⟩,⟨⟨(R u1 Z795 1),Z3746,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1430,Z2045,Z2758⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2901,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1009,Z4075,Z1009,Z1009⟩,(R (R Z1609 u64 64) u160 160),Z2287⟩,⟨⟨(R Z526 u67 67),Z3294,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1172,Z4140,Z1172,Z1172⟩,Z1751,Z2430⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z3495,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,(R u123 Z1366 123),(R u6 Z1923 6),Z2665⟩,⟨⟨Z856,Z3825,Z856,Z856⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2081 57),Z2783⟩⟩,⟨⟨⟨Z427,(R u123 (R u121 Z3028 121) 123),Z427,Z427⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1637 u94 94),Z2333⟩,⟨⟨Z562,Z3313,Z562,Z562⟩,⟨Z1202,(R (R Z4156 u51 51) u115 115),Z1202,Z1202⟩,Z1812,Z2468⟩,⟨⟨(R u71 Z721 71),Z3585,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1389,(R u7 Z1973 7),(R Z2697 u115 115)⟩,⟨⟨Z889,Z4027,Z889,Z889⟩,Z1500,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2853 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4047,Z951,Z951⟩,Z1553,Z2250⟩,⟨⟨(R Z468 u66 66),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1099 70),Z4112,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,Z2386⟩,⟨⟨(R Z602 u5 5),Z3380,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,Z1851,Z2548⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,Z1416,Z2022,Z2736⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2887,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4063,Z994,Z994⟩,Z1575,Z2268⟩,⟨⟨Z501,(R u123 Z3243 123),Z501,Z501⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,Z2411⟩,⟨⟨(R u6 Z638 6),Z3441,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1321 u94 94) u122 122),Z1892,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z804 1),Z3754,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1436,Z2054,Z2762⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2905,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z532,Z3301,Z532,Z532⟩,⟨Z1181,Z4144,Z1181,Z1181⟩,(R (R Z1772 u3 3) u51 51),Z2434⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1377,(R u70 Z1938 70),Z2685⟩,⟨⟨(R Z866 u2 2),Z4015,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1485,Z2122,Z2787⟩⟩,⟨⟨⟨Z434,(R u123 (R u121 Z3041 121) 123),Z434,Z434⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨Z566,Z3318,Z566,Z566⟩,⟨(R Z1212 u72 72),Z4160,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R (R Z1825 u44 44) u164 164),Z2479⟩,⟨⟨(R u71 Z729 71),Z3601,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1393,(R u7 Z1978 7),Z2701⟩,⟨⟨(R Z896 u66 66),Z4031,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1534,Z2170,Z2808⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z2858 u115 115),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z975 u148 148),Z4051,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1561,Z2254⟩,⟨⟨Z474,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),Z474,Z474⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1704,Z2390⟩,⟨⟨Z613,Z3386,Z613,Z613⟩,Z1283,Z1869,Z2557⟩,⟨⟨Z778,Z3689,Z778,Z778⟩,Z1420,(R Z2033 u8 8),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2891,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4067,Z998,Z998⟩,Z1584,Z2273⟩,⟨⟨Z507,Z3247,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4132,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1736,Z2416⟩,⟨⟨(R u6 Z647 6),Z3469,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1344 u59 59) u155 155),(R Z1902 u69 69),Z2647⟩,⟨⟨(R u65 Z821 65),Z3773,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1452 u61 61) u157 157),(R Z2063 u72 72),Z2767⟩⟩,⟨⟨⟨(R Z391 u137 137),Z2909,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1035,Z4083,Z1035,Z1035⟩,Z1622,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3305,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R Z1189 u8 8),Z4148,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1783,Z2444⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1381,(R u70 Z1950 70),Z2689⟩,⟨⟨Z873,Z4019,Z873,Z873⟩,Z1490,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2792⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u123 Z3084 123),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1067 6),Z4099,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨Z574,Z3323,Z574,Z574⟩,⟨(R u57 Z1220 57),Z4164,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1835,(R Z2484 u110 110)⟩,⟨⟨Z739,Z3608,Z739,Z739⟩,Z1400,(R u71 Z1993 71),Z2707⟩,⟨⟨Z903,Z4035,Z903,Z903⟩,Z1538,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2863,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z981,Z4055,Z981,Z981⟩,Z1565,Z2260⟩,⟨⟨Z481,Z3211,Z481,Z481⟩,⟨(R u7 Z1124 7),Z4120,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1715 u2 2),Z2395⟩,⟨⟨Z622,Z3413,Z622,Z622⟩,(R (R Z1293 u58 58) u154 154),Z1879,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z787 u72 72),Z3699,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1424,Z2039,Z2754⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2897,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,(R (R Z4071 u51 51) u115 115),Z1002,Z1002⟩,Z1589,Z2278⟩,⟨⟨(R Z521 u67 67),(R Z3261 u125 125),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1163,Z4136,Z1163,Z1163⟩,(R Z1744 u66 66),Z2421⟩,⟨⟨(R u6 Z653 6),Z3473,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u123 Z1355 123),(R u6 Z1915 6),Z2661⟩,⟨⟨Z845,Z3818,Z845,Z845⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u57 Z2074 57),Z2776⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2927 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1043,Z4087,Z1043,Z1043⟩,Z1633,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z556,Z3309,Z556,Z556⟩,⟨Z1194,Z4152,Z1194,Z1194⟩,(R (R Z1798 u67 67) u115 115),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z709 u143 143),Z3559,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1385,(R u7 Z1965 7),Z2693⟩,⟨⟨Z880,Z4023,Z880,Z880⟩,Z1494,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2797⟩⟩,⟨⟨⟨Z451,(R u123 Z3088 123),Z451,Z451⟩,⟨(R u6 Z1074 6),Z4103,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1659 1),Z2348⟩,⟨⟨Z578,Z3351,Z578,Z578⟩,(R u57 Z1229 57),Z1840,(R u57 Z2493 57)⟩,⟨⟨Z751,Z3633,Z751,Z751⟩,Z1406,(R u71 Z2000 71),Z2719⟩,⟨⟨Z925,Z4039,Z925,Z925⟩,Z1543,(R u123 Z2202 123),(R Z2832 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2841,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z948 u67 67) u115 115),Z4044,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1549,(R u123 Z2215 123)⟩,⟨⟨Z460,Z3178,Z460,Z460⟩,⟨(R u70 Z1089 70),Z4109,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),Z2383⟩,⟨⟨Z596,Z3375,Z596,Z596⟩,Z1237,Z1848,(R Z2511 u51 51)⟩,⟨⟨(R Z761 u8 8),Z3644,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1413,Z2011,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2884 u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z4060,Z987,Z987⟩,Z1571,Z2265⟩,⟨⟨(R Z495 u3 3),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2404⟩,⟨⟨(R Z632 u69 69),Z3424,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z1886,Z2583⟩,⟨⟨(R u1 Z798 1),Z3749,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1431,Z2048,Z2759⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2902,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z4076,Z1019,Z1019⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z527,Z3298,Z527,Z527⟩,⟨Z1174,(R (R Z4141 u51 51) u115 115),Z1174,Z1174⟩,Z1757,Z2431⟩,⟨⟨Z686,Z3500,Z686,Z686⟩,(R Z1369 u89 89),(R u6 Z1924 6),Z2666⟩,⟨⟨Z858,Z3854,Z858,Z858⟩,Z1482,(R u57 Z2083 57),Z2784⟩⟩,⟨⟨⟨Z428,(R u123 (R u121 Z3029 121) 123),Z428,Z428⟩,⟨(R Z1054 u69 69),Z4092,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1638,Z2334⟩,⟨⟨Z563,Z3315,Z563,Z563⟩,⟨Z1204,(R (R Z4157 u51 51) u115 115),Z1204,Z1204⟩,(R (R Z1820 u44 44) u164 164),Z2470⟩,⟨⟨(R u71 Z723 71),Z3586,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1390,(R u7 Z1974 7),(R Z2698 u115 115)⟩,⟨⟨(R Z892 u66 66),Z4028,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1502,(R (R Z2167 u105 105) u122 122),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2854 u115 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z963,Z4048,Z963,Z963⟩,Z1555,Z2251⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1102 70),Z4113,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,Z2387⟩,⟨⟨Z609,Z3382,Z609,Z609⟩,Z1275,Z1852,Z2551⟩,⟨⟨Z772,Z3663,Z772,Z772⟩,Z1417,Z2023,Z2742⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2888,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4064,Z995,Z995⟩,Z1576,Z2269⟩,⟨⟨Z503,(R u123 Z3244 123),Z503,Z503⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1730,Z2412⟩,⟨⟨(R u6 Z641 6),Z3443,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1322,Z1895,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z806 1),Z3756,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1449 u157 157),(R Z2059 u72 72),Z2764⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2906,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1031,Z4080,Z1031,Z1031⟩,Z1619,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z538,Z3302,Z538,Z538⟩,⟨(R Z1184 u8 8),Z4145,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1773,Z2435⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1378,(R u70 Z1941 70),Z2686⟩,⟨⟨(R Z868 u2 2),Z4016,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1486,Z2124,Z2788⟩⟩,⟨⟨⟨Z437,(R u123 (R Z3050 u115 115) 123),Z437,Z437⟩,⟨(R u6 Z1060 6),(R (R Z4096 u51 51) u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨Z567,Z3319,Z567,Z567⟩,⟨(R Z1213 u72 72),Z4161,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1828,Z2480⟩,⟨⟨(R u71 Z730 71),Z3602,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1394,(R Z1979 u167 167),Z2703⟩,⟨⟨Z898,Z4032,Z898,Z898⟩,Z1535,Z2183,Z2809⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2859,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z976 u148 148),Z4052,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1562,Z2255⟩,⟨⟨Z477,(R (R (R Z3208 u94 94) u110 110) u125 125),Z477,Z477⟩,⟨(R u7 Z1116 7),(R (R Z4117 u51 51) u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,Z2392⟩,⟨⟨Z616,Z3388,Z616,Z616⟩,Z1286,(R Z1874 u5 5),Z2560⟩,⟨⟨Z781,Z3690,Z781,Z781⟩,Z1421,(R Z2034 u8 8),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2892,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4068,Z999,Z999⟩,Z1585,Z2274⟩,⟨⟨Z510,(R u123 Z3254 123),Z510,Z510⟩,⟨(R u71 Z1155 71),Z4133,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1741 u66 66),Z2418⟩,⟨⟨(R u6 Z648 6),Z3470,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1345 u59 59) u155 155),Z1905,Z2658⟩,⟨⟨(R u65 Z824 65),Z3774,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2067 57),Z2768⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2910,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,(R (R Z4084 u51 51) u115 115),Z1037,Z1037⟩,Z1623,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3306,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1190,Z4149,Z1190,Z1190⟩,(R (R Z1795 u67 67) u115 115),Z2450⟩,⟨⟨(R u7 Z703 7),Z3545,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1382,(R Z1952 u110 110),Z2690⟩,⟨⟨Z875,Z4020,Z875,Z875⟩,Z1491,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2793⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u123 Z3085 123),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1655 1),Z2343⟩,⟨⟨Z575,Z3325,Z575,Z575⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1836,(R Z2485 u110 110)⟩,⟨⟨Z745,Z3610,Z745,Z745⟩,Z1402,(R u71 Z1994 71),Z2710⟩,⟨⟨Z909,Z4036,Z909,Z909⟩,Z1539,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2869,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z982,Z4056,Z982,Z982⟩,Z1566,Z2261⟩,⟨⟨Z484,Z3231,Z484,Z484⟩,⟨(R u7 Z1126 7),Z4121,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1716 u2 2),Z2396⟩,⟨⟨Z625,Z3415,Z625,Z625⟩,(R (R Z1294 u58 58) u154 154),Z1880,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z789 u72 72),Z3703,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1425,Z2040,Z2755⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2898,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4072,Z1003,Z1003⟩,Z1590,Z2280⟩,⟨⟨(R Z522 u67 67),Z3291,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1165,Z4137,Z1165,Z1165⟩,(R Z1745 u66 66),Z2422⟩,⟨⟨(R u70 Z661 70),Z3488,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u123 Z1357 123),(R u6 Z1918 6),Z2662⟩,⟨⟨Z847,Z3820,Z847,Z847⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u57 Z2076 57),Z2780⟩⟩,⟨⟨⟨Z421,(R u57 Z2928 57),Z421,Z421⟩,⟨Z1045,Z4088,Z1045,Z1045⟩,(R Z1634 u94 94),Z2330⟩,⟨⟨Z557,Z3310,Z557,Z557⟩,⟨Z1196,(R (R Z4153 u51 51) u115 115),Z1196,Z1196⟩,Z1799,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3560,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1386,(R u7 Z1967 7),(R Z2694 u115 115)⟩,⟨⟨Z882,Z4024,Z882,Z882⟩,Z1496,Z2158,Z2800⟩⟩,⟨⟨⟨Z453,Z3096,Z453,Z453⟩,⟨(R u6 Z1076 6),Z4105,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1661 u161 161),Z2351⟩,⟨⟨Z579,Z3352,Z579,Z579⟩,(R u57 Z1231 57),Z1841,(R u57 Z2496 57)⟩,⟨⟨Z752,Z3635,Z752,Z752⟩,Z1407,(R u71 Z2002 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z926,Z4040,Z926,Z926⟩,Z1544,(R u123 Z2204 123),Z2834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
