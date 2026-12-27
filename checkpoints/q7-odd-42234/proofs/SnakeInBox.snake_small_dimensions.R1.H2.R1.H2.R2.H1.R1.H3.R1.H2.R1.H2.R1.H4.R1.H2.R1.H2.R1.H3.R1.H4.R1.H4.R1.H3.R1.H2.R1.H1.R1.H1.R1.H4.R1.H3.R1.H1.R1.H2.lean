import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2474796 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 131952670539816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1597507) (lf 130307497435301)) (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 136353804124246) (lf 15906349229) (lf 15906349229)) (lf 1044949476249747652) (lf 8855486620552901755048)) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 62127843418185) (lf 69826438291535)) (node (node (lf 12953329821) (lf 16107233392) (lf 12953329821) (lf 12953329821)) (lf 11584825526706189451290) (lf 68725718605901) (lf 2072765))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 139650057355316) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 5570224147) (lf 3195235) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 15906726059)) (node (node (lf 10404368998033204142098) (lf 12482723845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 14832672917) (lf 9372026984762366017710)) (node (node (lf 93469629776035) (lf 12483436602) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 52232909938767) (lf 2072817))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 57731273269289)) (node (node (lf 12147925139) (lf 3457387) (lf 12147925139) (lf 12147925139)) (lf 106114751783085) (lf 14832738507) (lf 68726792429645)) (node (node (lf 10805813403) (lf 16107217008) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 47834326425623) (lf 16175194289)) (node (node (lf 125906229436579) (lf 16107315312) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 122610245099727) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 3162439) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 16913006716) (lf 7315234859) (lf 7315234859)) (lf 8486466157489704943750) (lf 132506789404873)) (node (node (lf 100615582834835) (lf 3375481) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 6375858207) (lf 12482723847) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 189124053631000) (lf 2072811)) (node (node (lf 56628003266595) (lf 126454038577176) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866551) (lf 7181492323) (lf 3260687)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 129757741613220)) (node (node (lf 401425) (lf 3293529) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 1044949476249731208) (lf 1925227)) (node (node (lf 828750302635278484) (lf 3539327) (lf 828750302635278484) (lf 828750302635278484)) (lf 103366241058964) (lf 14027448521) (lf 132507192090855)) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 1810651) (lf 210015244632126))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 117659958689846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13758931139) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 139653412798566) (lf 16040452267) (lf 16040452267)) (lf 1053962173263995074) (lf 62129722712165)) (node (node (lf 102815008776339) (lf 13422862408) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 1605780) (lf 62129856946257)) (node (node (lf 55528894275619) (lf 13422960712) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138589) (lf 69825364451359) (lf 16712081601))) (node (node (node (lf 237585) (lf 3178813) (lf 237585) (lf 237585)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 66527500738633)) (node (node (lf 12147990677) (lf 3342703) (lf 12147990677) (lf 12147990677)) (lf 106114751766697) (lf 15906480325) (lf 132507057873101)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 122060220711062) (lf 16175145137)) (node (node (lf 125906229502117) (lf 16912621692) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 9371950412022486253726) (lf 3383707))) (node (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 4094009381) (lf 125357748158536) (lf 4094009381) (lf 4094009381)) (lf 5436416071) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 3473785) (lf 118209782161559) (lf 118209782161559)) (lf 31339638579237) (lf 14027448519) (lf 69826572574827)) (node (node (lf 10671579287) (lf 13422878792) (lf 10671579287) (lf 10671579287)) (lf 7084382990303170461848) (lf 52233044189211) (lf 2089179)) (node (node (lf 88859811084653856798556166) (lf 138548666662936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548574) (lf 7181459491) (lf 3490067)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 117659824472116) (lf 26940786647049) (lf 26940786647049)) (lf 13356277955) (lf 61029942616103)) (node (node (lf 1450129) (lf 3490139) (lf 1450129) (lf 1450129)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 59930565173323)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 16174948557) (lf 132507192058063)) (node (node (lf 2886000675) (lf 10201735192) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 1810637) (lf 17114718399))) (node (node (node (lf 319495) (lf 3522869) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369576645) (lf 62129454243941)) (node (node (lf 29138736029715) (lf 3408231) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 139653681234026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 59930565189677)) (node (node (lf 981886983952629915) (lf 14630821978) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813337) (lf 6376054867) (lf 13577312605488510992464)) (node (node (lf 55528894341157) (lf 14630920282) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 14967070935) (lf 3162371))) (node (node (node (lf 630813) (lf 3162431) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 13423345736) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486189767) (lf 66528037642281)) (node (node (lf 30238650343447) (lf 3457393) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 5436465227) (lf 130307900350637)) (node (node (lf 14832607389) (lf 10200743943) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 122060220711062) (lf 679987)) (node (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405495) (lf 1810641) (lf 3195149))) (node (node (node (lf 1302673) (lf 3457357) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 136352864600136) (lf 11611234469) (lf 11611234469)) (lf 99135754491495030974873608) (lf 136904835899593)) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (lf 31339638464533) (lf 14966972619) (lf 62129856897103)) (node (node (lf 14966579351) (lf 14630838362) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 12765570287955625001034) (lf 1794235)) (node (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (lf 12953575613) (lf 13134568226422340206660) (lf 3211543)))) (node (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 128654940913716) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 13208364209916567142438)) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 13355938164705535475754)) (node (node (lf 50029859659795) (lf 12080021509) (lf 50029859659795) (lf 50029859659795)) (lf 11437233557518980268054) (lf 5839151171) (lf 140203773485231)) (node (node (lf 87650737709102135901454371) (lf 12080783412) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658617006051033448476) (lf 16980353181) (lf 2089201))) (node (node (node (lf 1368199) (lf 3473719) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 139650191573046) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 43435608825923) (lf 62129454243913)) (node (node (lf 86321931657363) (lf 3539303) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 138555109113976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 62129722662989)) (node (node (lf 6241361947) (lf 15436128358) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 6376054807) (lf 13577312605488242360368)) (node (node (lf 99517145063587) (lf 15436226662) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 17114587351) (lf 3227907))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 15436611686) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 136904835916005)) (node (node (lf 84022336846697872777953286) (lf 3391859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 5302214727) (lf 139104127590605)) (node (node (lf 4228112411) (lf 12080021511) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 8120770585) (lf 206716307046456)) (node (node (lf 56627600613411) (lf 109961363914776) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 6913040483) (lf 3326221))) (node (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 125358687682646) (lf 12685025453) (lf 12685025453)) (lf 128107132035271) (lf 132506789159081)) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 16040845519) (lf 69826438324327)) (node (node (lf 10805829785) (lf 15436144742) (lf 10805829785) (lf 10805829785)) (lf 33539064487979) (lf 14832853147) (lf 208915598770268)) (node (node (lf 100617059360931) (lf 119858042454056) (lf 100617059360931) (lf 100617059360931)) (lf 12953559201) (lf 13134568226422339960868) (lf 3195163))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 136350717116456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4765294659) (lf 129757943210180)) (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936859236700815496) (lf 9150634525732254580904)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 103366442524836) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 12953329817) (lf 16643981319) (lf 12953329817) (lf 12953329817)) (lf 11584834533905444192282) (lf 68725718605853) (lf 2089087))) (node (node (node (lf 565253) (lf 3244337) (lf 565253) (lf 565253)) (node (lf 92919941079177) (lf 102266795671606) (lf 92919941079177) (lf 92919941079177)) (lf 11953832472922519257092) (lf 131407143297191)) (node (node (lf 5570256915) (lf 3260771) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 981897982156300482) (lf 16040943819)) (node (node (lf 87421711769747) (lf 1572869) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168998) (lf 1802436) (lf 9372026984762365821102)) (node (node (lf 1351717) (lf 1572881) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 69825364451415) (lf 16980517057))) (node (node (node (lf 6198790635083801870468) (lf 3440955) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 125356808634426) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 66528037642341)) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 14027432133) (lf 68726792429613)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 11511308765289750265880) (lf 12617996332616565440534) (lf 16175177961)) (node (node (lf 99517413531813) (lf 16643981329) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 122610245099679) (lf 3449251))) (node (node (node (lf 253969) (lf 3211591) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 17047224446) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 132506789404841)) (node (node (lf 118207768879251) (lf 3408249) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 7449862223) (lf 9298240007367613317292)) (node (node (lf 10805829787) (lf 1572871) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 1794139) (lf 2072795)) (node (node (lf 56628540137507) (lf 128653061865496) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 6913024067) (lf 3293455)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 5570617411) (lf 1062977070777794724)) (node (node (lf 663569) (lf 3342681) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 61030211084387)) (node (node (lf 828746454143238280) (lf 1105925) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163456660) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 2885984291) (lf 17046683655) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 14832853197) (lf 210015244501054))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369543875) (lf 127558852591782)) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 131957099724906) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 14362001413) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 14765555860) (lf 62129856946225)) (node (node (lf 29140078370853) (lf 14362001425) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 69825364418639) (lf 2040001))) (node (node (node (lf 368657) (lf 3195197) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 136351925076026) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 66527500738601)) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833321) (lf 15906611405) (lf 132507057873069)) (node (node (lf 12684894365) (lf 17046683653) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 14899929238) (lf 8892402629997261095088)) (node (node (lf 6641602578041397330052) (lf 17046683665) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732412989545260630046) (lf 1827037) (lf 3178761))) (node (node (node (lf 647199) (lf 3162443) (lf 647199) (lf 647199)) (node (lf 7315234853) (lf 126457259802696) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 136905372803301)) (node (node (lf 100615985488019) (lf 3539321) (lf 100615985488019) (lf 100615985488019)) (lf 33538661834789) (lf 14966989007) (lf 62129856929871)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 51133398278219) (lf 2089147)) (node (node (lf 88859811120685952352403462) (lf 139648178307096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751483038) (lf 106993846205060452603936802) (lf 3195157)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 119858847760436) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 13208364209916567371846)) (node (node (lf 1712273) (lf 3178845) (lf 1712273) (lf 1712273)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 50033081278531) (lf 59930565173291)) (node (node (lf 17044376608787) (lf 10201636888) (lf 17044376608787) (lf 17044376608787)) (lf 34638307680295) (lf 16174948553) (lf 132507192058031)) (node (node (lf 6644097059) (lf 11274616849) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 2072797) (lf 17114587327))) (node (node (node (lf 581639) (lf 3359031) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369609413) (lf 66527500755045)) (node (node (lf 29139004465171) (lf 3424615) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 68726792478797)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 5839151175) (lf 13577312605488510992432)) (node (node (lf 88253503491431971867082756) (lf 15301640209) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697948) (lf 14967070927) (lf 3187075))) (node (node (node (lf 630829) (lf 3211583) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 14362869846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023060679) (lf 62129453998121)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320592) (lf 5436465223) (lf 139104396091621)) (node (node (lf 8117414157133615939732) (lf 10201653272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 8120885321) (lf 203416228479026)) (node (node (lf 8412526040113757855876) (lf 100065759117336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 1810593) (lf 3244301))) (node (node (node (lf 1433745) (lf 3490125) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 138551887888456) (lf 12684992683) (lf 12684992683)) (lf 114912455614661) (lf 136904835899561)) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464596172608782372) (lf 16040714443) (lf 62129856897071)) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 12765570287955625000986) (lf 1144052859522465978)) (node (node (lf 100617059377319) (lf 12886278184) (lf 100617059377319) (lf 100617059377319)) (lf 12953575585) (lf 13134568226422340206628) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 131953475846196) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 42336097181763) (lf 13208364209366475784230)) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 136354743648356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 113813212455107) (lf 13355929156955920744490)) (node (node (lf 50031738740763) (lf 12080685108) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 5839151123) (lf 140203773452495)) (node (node (lf 11208532131) (lf 12214255633) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 16980353229) (lf 2089153))) (node (node (node (lf 1630343) (lf 3522871) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 12886425658) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56629748359235) (lf 62129454243881)) (node (node (lf 99516071190675) (lf 3359083) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 139654620758136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315628109) (lf 62129722662957)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 5839052823) (lf 13577312604388730732592)) (node (node (lf 125905424130211) (lf 15704342545) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 14967038111) (lf 3293443))) (node (node (node (lf 1417373) (lf 3195205) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 15705047146) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 128108608659657)) (node (node (lf 84023517438318590189256710) (lf 3424627) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 6375989323) (lf 139104127590573)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 189124053745736) (lf 16712016057)) (node (node (lf 30239724216359) (lf 117657945423896) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 7181475939) (lf 3162383))) (node (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 126458199326806) (lf 15906250925) (lf 15906250925)) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 3825410071) (lf 3506557) (lf 3825410071) (lf 3825410071)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 12953329823) (lf 15704342535) (lf 12953329823) (lf 12953329823)) (lf 34638576115739) (lf 14967070923) (lf 208915598770236)) (node (node (lf 127005338427555) (lf 125355600674856) (lf 127005338427555) (lf 127005338427555)) (lf 12953526433) (lf 130307766132933) (lf 3277083))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 8486322024707362447494) (lf 138549740404776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5033730115) (lf 129757943210148)) (node (node (lf 1187857) (lf 3178841) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (lf 1044945627757707400) (lf 9150666052579047833768)) (node (node (lf 101715631349911) (lf 3441023) (lf 101715631349911) (lf 101715631349911)) (lf 103366442524820) (lf 114912858317001) (lf 110620845065368920025317422)) (node (node (lf 7084274890716363292816) (lf 16644104312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12819325083) (lf 1567303803656044572) (lf 69826438225983))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 12886392886) (lf 101716168335497) (lf 101716168335497)) (lf 13490495683) (lf 130857454854342)) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 1572997) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 14765555860) (lf 1974385)) (node (node (lf 29139809902627) (lf 1573009) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 52232909938719) (lf 2072769))) (node (node (node (lf 7379382255801213173892) (lf 3506491) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 98530627489893313900199942) (lf 62129454227529)) (node (node (lf 10537345173) (lf 3285391) (lf 10537345173) (lf 10537345173)) (lf 106114751783081) (lf 15906513101) (lf 110016382146554406048989228)) (node (node (lf 12684861595) (lf 16644087928) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 122609976533143) (lf 16175177937)) (node (node (lf 125905692598437) (lf 16644186232) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 140202699579599) (lf 3482023))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 117661166649416) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 136904835915977)) (node (node (lf 100615985504407) (lf 3424633) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 100949364644900102929465414) (lf 1957999)) (node (node (lf 10805829783) (lf 1572999) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 52233044189267) (lf 2072763)) (node (node (lf 56628540203047) (lf 131951596797976) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 6913024035) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 12886376500) (lf 31339370061863) (lf 31339370061863)) (lf 6644359235) (lf 1892455)) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (lf 50033081294923) (lf 61030211084363)) (node (node (lf 828750302635278472) (lf 1187845) (lf 828750302635278472) (lf 828750302635278472)) (lf 1499191) (lf 16174948559) (lf 132507192090799)) (node (node (lf 3422855203) (lf 17046757502) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 14832853197) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3424565) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758963909) (lf 130857387475110)) (node (node (lf 84672462880915) (lf 3539301) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 136355146301546) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 62129722712141)) (node (node (lf 837756402579759250) (lf 14362386518) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 14765555860) (lf 62129722695761)) (node (node (lf 55528357437477) (lf 14362484822) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 69825364418591) (lf 1974465))) (node (node (node (lf 630801) (lf 3277117) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 138550948364346) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 57731139051561)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 8707854109071898132676) (lf 139104127639781)) (node (node (lf 12684861589) (lf 17046741118) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 14430027926) (lf 811091)) (node (node (lf 8412490009117514285188) (lf 17046839422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732696719070832541726) (lf 1827025) (lf 3227913))) (node (node (node (lf 647215) (lf 3195211) (lf 647215) (lf 647215)) (node (lf 7315365933) (lf 128656283091016) (lf 7315365933) (lf 7315365933)) (lf 5436416069) (lf 132506789388489)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (lf 33538930286629) (lf 16040730831) (lf 62129856929839)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 51133398278171) (lf 1925339)) (node (node (lf 96218610196643) (lf 98967321215016) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 1876069) (lf 3227925)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 125356405981236) (lf 57728185999397) (lf 57728185999397)) (lf 13624729795) (lf 13208364209916567371814)) (node (node (lf 1204243) (lf 3195229) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 61030076801067)) (node (node (lf 50029725442067) (lf 11274616837) (lf 50029725442067) (lf 50029725442067)) (lf 11437260579666835947558) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 3422904355) (lf 11275477032) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 1810589) (lf 2089213))) (node (node (node (lf 1122439) (lf 3408183) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 8412634141899923931268) (lf 57731273498665)) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688745) (lf 138554572243056) (lf 62125695688745) (lf 62125695688745)) (lf 6241787981) (lf 68726792478765)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 5839151127) (lf 111225344864161882050265136)) (node (node (lf 88255274378863047984037892) (lf 15302008932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401632412) (lf 14967070879) (lf 3195139))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064430763) (lf 14631305306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393151171) (lf 66527500509225)) (node (node (lf 47832446984211) (lf 3539313) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827363070096) (lf 6376005711) (lf 132507057823949)) (node (node (lf 1302559) (lf 11274616839) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 5839069209) (lf 2039929)) (node (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 1712289) (lf 3260685))) (node (node (node (lf 1695889) (lf 3457359) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 139651399532616) (lf 15906218155) (lf 15906218155)) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608782356) (lf 14966972615) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 15301927012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 12765561280206010400794) (lf 2072701)) (node (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (lf 12953559225) (lf 13134550210374361710628) (lf 3277079)))) (node (node (node (node (lf 73733) (lf 3457327) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 136351522422836) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530236715075) (lf 131407277777095)) (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 120410416455883) (lf 13355938164155175485482)) (node (node (lf 50031738707987) (lf 12214255621) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 6107586627) (lf 140203773452463)) (node (node (lf 11476967587) (lf 12215001142) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 16980353181) (lf 16980582641))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 109963645616186) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 56630151028807) (lf 66527500755017)) (node (node (lf 10268876947) (lf 3391851) (lf 10268876947) (lf 10268876947)) (node (lf 11216124826914660876304) (lf 139654889193596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 100344827939109294114947140) (lf 68727060930637)) (node (node (lf 6241361941) (lf 15704563818) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 52232641470535) (lf 16175194349)) (node (node (lf 99517413499043) (lf 15704662122) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 17114587343) (lf 3326211))) (node (node (node (lf 1679517) (lf 3227973) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 16107700336) (lf 3020251173) (lf 3020251173)) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 84023517546408279848181766) (lf 3473779) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 3557187603) (lf 7449731147) (lf 9298240007368016167116)) (node (node (lf 4228112407) (lf 12214255623) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 189121771929624) (lf 16712007864)) (node (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309487) (lf 6778806339) (lf 3211535))) (node (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 128657222615126) (lf 12684992677) (lf 12684992677)) (lf 114912455598217) (lf 9150666052579048063176)) (node (node (lf 1677893641) (lf 3539325) (lf 1677893641) (lf 1677893641)) (lf 103916265447573) (lf 1712209) (lf 69826438324303)) (node (node (lf 106113677893785) (lf 15704580202) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455804051498) (lf 999920078253801626) (lf 208915598639164)) (node (node (lf 127005875298467) (lf 126455112319016) (lf 127005875298467) (lf 127005875298467)) (lf 12953460897) (lf 130307766132901) (lf 3457315))))) (node (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 139649252048936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644342851) (lf 127558718357668)) (node (node (lf 139273) (lf 3227993) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 1044949476249747592) (lf 9150666052578913616040)) (node (node (lf 720660063086346376) (lf 3473791) (lf 720660063086346376) (lf 720660063086346376)) (lf 101167217803412) (lf 14027448525) (lf 110621361574202983892762670)) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 1567320846287601692) (lf 210015244632158))) (node (node (node (lf 1220741) (lf 3326257) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 109963377180726) (lf 128105521160359) (lf 128105521160359)) (lf 125907571876035) (lf 130857454854310)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 120407060603027) (lf 13422362629) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 1802388) (lf 62129856946281)) (node (node (lf 55528088969251) (lf 13422362641) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 69825364451407) (lf 2040049))) (node (node (node (lf 7379454313395251101828) (lf 3522875) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 98531217785703672605851654) (lf 62129454227497)) (node (node (lf 12147957909) (lf 3309935) (lf 12147957909) (lf 12147957909)) (lf 132503030849705) (lf 14832738501) (lf 132507057873125)) (node (node (lf 14832345243) (lf 16912449541) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 14899929286) (lf 16175145169)) (node (node (lf 125906229469349) (lf 16912449553) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 119860189937736) (lf 7315267629) (lf 7315267629)) (lf 4899528773) (lf 136904835915945)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 33538930286643) (lf 14027448523) (lf 62129856929895)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 52233044189259) (lf 2089195)) (node (node (lf 88858040197222780681601030) (lf 136349643374616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548590) (lf 7181459523) (lf 3473683)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 109963242962996) (lf 31339370061861) (lf 31339370061861)) (lf 6644392003) (lf 57731273482279)) (node (node (lf 1319057) (lf 3391835) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (lf 50032947060803) (lf 61030211084331)) (node (node (lf 828750302635262088) (lf 1187973) (lf 828750302635262088) (lf 828750302635262088)) (lf 34638441930791) (lf 14027432137) (lf 140203907735783)) (node (node (lf 6644080675) (lf 10200743953) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 14832853149) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 1908841)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 138554169589866) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 14630469637) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 1761367) (lf 62129722499121)) (node (node (lf 55528894308389) (lf 14630469649) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 12913148743045081579550) (lf 1144052860462170304))) (node (node (node (lf 368669) (lf 3309885) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (lf 118211393167559) (lf 66528037642313)) (node (node (lf 30238247673875) (lf 3441009) (lf 30238247673875) (lf 30238247673875)) (lf 7084346957107568115856) (lf 1695823) (lf 130307900350669)) (node (node (lf 14832345237) (lf 1187975) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 122060220711062) (lf 811059)) (node (node (lf 8412526037914533249156) (lf 92369177608216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11732696719070832476190) (lf 1826977) (lf 3178765))) (node (node (node (lf 9961593105864873607174) (lf 3342667) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 131954818023496) (lf 11879686315) (lf 11879686315)) (lf 44535120437257) (lf 132506789388457)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (lf 33538930286613) (lf 13893198023) (lf 69826572574823)) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 52232909905947) (lf 1925307)) (node (node (lf 100616656707747) (lf 100066832859176) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 59930162520101) (lf 3277077)))) (node (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 126455917625396) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 111063963566275) (lf 13208337187768711561254)) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 13355938164705535475786)) (node (node (lf 50031738724379) (lf 11275378728) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947542) (lf 6107619411) (lf 131407411994799)) (node (node (lf 6644129827) (lf 12080021521) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 16980353229) (lf 2089209))) (node (node (node (lf 1237127) (lf 3424567) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 138550679928886) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 66528037642343)) (node (node (lf 10182728842672787832836) (lf 3506535) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 68727060930661)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 6376054855) (lf 13577312605488510795824)) (node (node (lf 95119098552483) (lf 15435874321) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 14967038159) (lf 3219847))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 1053944578930204834) (lf 15302393956) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486173379) (lf 132506789404901)) (node (node (lf 47832447049751) (lf 3359091) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 7449747535) (lf 132507057823917)) (node (node (lf 2080595991) (lf 11275395112) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 8120885273) (lf 8121032761)) (node (node (lf 30239321546787) (lf 12886147096) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 122060556337312) (lf 3293453))) (node (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363446580124630417428) (lf 16040714439) (lf 69826572574767)) (node (node (lf 106113677910169) (lf 15435874311) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399019) (lf 12765570287405265141786) (lf 68726792364093)) (node (node (lf 127005875314855) (lf 117659019165736) (lf 127005875314855) (lf 127005875314855)) (lf 12953559217) (lf 13134568224772871192612) (lf 3162395)))) (node (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 138550545711156) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505150531) (lf 131407277777063)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 129206509478091) (lf 16040960235)) (node (node (lf 10404224882845128286226) (lf 12214902838) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 6107586579) (lf 9372026984762366017742)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 1826911) (lf 2072825))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 117660227125306) (lf 96218878664867) (lf 96218878664867)) (lf 56630687899719) (lf 66527500754985)) (node (node (lf 10537312403) (lf 3441003) (lf 10537312403) (lf 10537312403)) (lf 97318524526761) (lf 13758980293) (lf 68727060930605)) (node (node (lf 6241624093) (lf 16107044869) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 125905692565667) (lf 16107044881) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 17114587295) (lf 3350935))) (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 16644571256) (lf 4094009387) (lf 4094009387)) (lf 8486430125394151096454) (lf 136905372803303)) (node (node (lf 87421443301523) (lf 3252619) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 6375989319) (lf 9298240007368016167084)) (node (node (lf 6375596055) (lf 12214919222) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 189124053745688) (lf 2089213)) (node (node (lf 56628540153895) (lf 125354526933016) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309471) (lf 6778806307) (lf 3244303))) (node (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 131955757547606) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 9150666052579048063144)) (node (node (lf 3825410069) (lf 3359103) (lf 3825410069) (lf 3825410069)) (lf 101716973625493) (lf 62127843434569) (lf 69826438324271)) (node (node (lf 10805813401) (lf 16107044871) (lf 10805813401) (lf 10805813401)) (lf 11584834534455804051482) (lf 1810525) (lf 2072813)) (node (node (lf 127005875364007) (lf 128654135607336) (lf 127005875364007) (lf 127005875364007)) (lf 7121298999747529801888) (lf 128108474179749) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2474796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c625e9caf90be52f460fe862c979f07f43154bcd8df2184a56acad511512f2e1a5830297931be430a4bc7884217c25e2c5190f612f06357877a977b077c30b4bb98bb61aa432185f08f6b23bc3da47dd8fba01ba59ec0b505e92c7e33489a88f9f1f3c02a4ad795ae239258cc23103ee26723d9c669068226523d8c7b30f6121ae03787050fc6226c46343b391da21aa1d8c3b300b60ec2569c19b063e0c1a3e4c77d11e21f2447f8ae092170d34453c1f7046121a626284c30c0520c638981fb0c4d20ae1a6832290232a6c3928645157e114c53847c78ca618ec538845315490afe22d82be8c9b19343e389f50c8e29a23e3c6530c8a27ea326ca9914de193450047c586c61f060c1810c8e7b11443124729818e04222eac8310f8e1d6229dc1ef064d14e6469886887c316dc227854e8037006c1968b7f01f6244406683e11256154c49385390082245419b833d123a24644918b43018e0fc41824539865a03ec48880cd178a04321f0c01b065a2dfc1f08915067a2f0448c43e1819a15342a584f500360cb45bf80fb1222243448585cf0b76042404180c712320ccc491891d07ae2b4c19442bf8e22189200dcbbd12322dfc07d8911019a2434485801b0e5224ac2a9853b124e0f840208b1f021a042c0a481790baa02f429c89370cd212242438411085a114400c8061010607c415f82308a732dfc0668021003e14e43ac88e111c61f243e088af10560bdc3a782d7177114e63178633091210c449943e196fe1ca44958553124e14e45de8919003624541f0862f0c7e192c3288937126624fc21886070c061cf436b86270336072a1f0cb7f019a008400f801d0eb2238447188e90f921f043e288ff1056204417b8b1d043a0b5c49081d5123a0cac1dd83e116791ca65bf8bbd123203ec48880cd121a242c0118021003a15342a584370b3e13d458c8915163e2d042e785cb0b76252c08680830082249c5e3893703ea2f24313862f0cc619743ac893f1266238447188e90f921f043e288ff114e21a43c385f90e5211c25e4c6e50e261e1c49f88ff0c9e1f244708758978f242c306845f0822148a58fc0fb12220d8c4914b1996fe0334010801f003a2c643ac88e311d21f043e2882b10220bdc58e821d05ae24840ea8b1f12392f160c18922978710c42964bbd977a03ec48880cd018e04242e98526978303ec48880cd121a242c00d80c7021614a42a68477008d2efe0ea8626977b03ec488835912452eee21885289773247430b81d5064d2ede5d98778976b0cb43ae4bb3965a23c25d8c10d0b9e152a5d7c8e710fd21f6480887c975b2c2c4524bab926e2c944994ba980de0f2c42ac7e1118a2152425c8ef10952e9e21f8612974b071c33786c70c092c6631f865516312dd626a8b748f8f1f1c4754b19963224da5d1c2c507fd2e861ce83028fcb22743dfc06f0f7e1f925cfc38f06fd2e765ca87869737104422f4b998e021e1a5cbc2d705ed2e061a5875c81f72e044958b7b128603ec4914b678daa018207dc0cd1682252c2ac892701f61eb449f854d16ce114c377893690271f1c409480f91ce203a5cacb2d11492c96011802116492e4e218860297230f6c5a14b8f95aa20b25c6c6ef171717643094b898bb2185a5c3c5d90dde18c430a4b8587a20c925c1c1f70c4d2e062ab8b7f96f6250a5becb6f10192dee3d5892296f3114c3124b778556020a5bac4d70f0d2dce47a882a96cf15342a584530b3e24dc5b3878696e316c42a54b6f91ea229a598cacf0dde2cc25b6c6f90c352dae2c88b69885a148a3e1c7c311c92d9e5978ace8fef23b43fb4b658cf62cd25b1c78b09c61e223fcc8ef0ff12d8635b863116112d7e37a878696bb23a445a861496b710cc0304b5986960c925abc7c510211b6e36d806096ab06741294b538b3e1e1a5a8c77d169f238c5a6c8f511e52d2e1f88302969316ec2a54b478f8222c25a2c59f0a952d0e1a28324968316e42a54b239646204259fc5c30aa12cf63c5894a96771b943134b398f8e20c259bc8e311ea20ac17b4b3586be1d72599c5930a452cc63c48b2f91c22cb648088fe96571adc4994b2996162382593c8e511ce233a592c5d90be92c8e46988e89013237c4044b2186fa20fe3e4883e963f0cac486890b07be0f740414b1d85b22c6e010801f05ed2c664938b1788a6153258ac43109112c4e229862a90cb237c4324b118862182257bcaf710552c3e1a58326961b0b641c782f2961724044574b098bb217ca583c0c10a4d2c161d38060850f0a1c11c4b038c0e181426486d700c12bee27b8afa9603176c354869895ff176c357869695fb23c445dc90111752bee157808295f3229c57bc8f511c522d646988b495eb23a42f888ab8f8a22aa579c0d3062d2bc60ef831495df02bc29447dd8fba1f4602a87b78f6e1f42576c6e70c291ec63d8800a95d7002c02a87b111da1f3a574c31515cf2384419c90110652b9632185f295c710a42914ae187821e2256fc4530a8d2b760f181e515b7002c03787b511de1f7256cc7dd00dd2b5e3bc8ad58f8623da569c1f301060234047899106a20432568c0e90a992b3e31b8758959b07dc3154acb8c861d62564c0c70a512b1e50b863714352b16513855314512b0e5128ac18666283255fcabf15362a943188ab2957f2afc54a863715312afe31986431545) (ReplayFast.packedGroup 6 0x1f8e45185ea89cb21d427244bd90e212f23f0c87309790a6e40e829a83331ff40cc40a58fd202923ecc7e7014901be3f1806e8fab1f8403740558fb201523e9c7d300a91ef63ea805480171ef400547bb8f76002a3dcc7b9001531d631b862f0c7e28040e3863d14de312e218860697bb18c45ee48558dde21525d6c5d917592b760188adc989317646254b6d8bc22db23e3c34f1891140e32887c681b700bc06d42bb81120aea15ec089057902de00f80b68573022415c41b3804206ca0dac0210369036601780d881bb00bc06e41e9806207a20f3c03103cd07ae01881ea888b00cc22244478066111a211c023084500fe0458502803b007401f4c6984e231d25cdc09119252bee1ab8c688a2b00ec5cd44618076118222ec03b08b9117e01d845e808f00d402340cb81261452013c02701950b4604882d0859f024416742d581220b520c2c08f0309010e01a8042808b00d4022428784b60a1a21ac03b15f503ce01b80f281eb00dc07a420580720812100c039040103de01b80f685a7024416941d38052074a103c039040d080e01c8202805700ac21a41d1805207420e6c0290399073e01481ce839700a40e54c23897e308a621cc471885324e13782d29923017c1dc4c8f88b618b2232c4650e6132360208486991719cc3ae48c191a62302644c59f0bad22f6020810e905b239c41646cb91ea22f2364c6c90d9601823edc7db00dd321e13a825297f310fc5fc4c85872e1df2641c299052e0c52640c0b5072e0bd263fc13d05e91f5e02a889b0fad31f63e1875898f71aac3bd4c6198c21cc263ccbd7176630823dac7b500151ede15c80550f6e208242ec8df10b931de14582890629216e477885a98eb06740e844d789ae1cea639c8ff0e6531c6020810c98df078c2f2861498db143c2eb48558de21bcc0378855079d31ae37c878698d3071c5d04c6780821f12632c41909fa120a603c6b70ef522be60388ae98c71ccc630c77b16cf2d3446646df8dae2d9a36ec6dd00be1b7a430c8ed10c1317e2f985f90bba108a62ec1f70645316e16f83c106fd31665708a2498af07f419543e982de05cc2a543e787d201f41f34c55879216b43c54c5398122b82628c74f163e1e222cccaf705e5165e2cb859900c1313e1fa83f1064531360b983ea989718cc3ac8b290c2d31261ec80e50649311e3b48771149d310e549876b1481236646c8752987f06ec3024b7780722dda61cc027005614a261ac2d905ae288a619c5d90bb62a823edc8ed0fb5308e20984a4975b184c5d685f098370b641794c0f85ae2bca606c6af0ef12f8631885f09153239c4544b1f963e241a5eec6b7171a302c3bc4b4b8bc21be45f5483b90b220ea58fc8b50c2526c621b8546929f162443fc59310fd23ce597878691cb306c2a548b397ca1e1a43fcc371392172c47289b50afe23cc62089c10d6e1de447b88e711660244046864310fe26b460289a5133a1e6c5f089cd0a8e264421b8341171a26542ac89b9163e242a43fc8e5136a024c04788f3188227044e4857f13621adc3bc88f711ce21fc196808d0a2e154c2ab89a91322043408780cd0a42120c21b8543134a168c3cd89cc91e723cc61b490f83e2189a479c8e5136a27242bf8ad71889239661c8593139230cc2e5857f186a271447289b9129e243c4cc8bdd0eb2238c47a88f31885243e2bf85cb121d253e317863d1819243e47289c50f0627244a780750a8e152c48787af1696117c3368b14921f1eb44e0890f1697104422585291352031c61f490f9372243c4a7807508be10c458a85290cea03040638c23132a00644c8834503820d041818acf07122d42472c9c51392151c2a5845308b226a44728b4b1331239662188f711ce23945ee8c0f188b31044e04bdd980a2f744ce4c43982226944d087ad13821dbc61089bc96972d2c620c7ad13492d2e4e287830f5e243c4a78c41188603bc00c81fd03822d2c1914c43811e0234611810f187d31061ac8c3f8ab2264261ec3bb064530ee32c8626986730cc61ccc1f139930ce6198c37938a30d63d589a49867164c4d889ad0b4630cc3c18b15186a18bc33886750cda1e1c4e289950f5e241447388e50eb2304c19e8998986b2c5432d866d13721bbc4e04c338aa626a2618cb2f0eb130be483873911a3234c4684c2d838e19743034c2b8d5230a62ed85f28fbf1f7c0374c278cae180a612cbe7062d2c661a08b191329308e038894f018e03040794c0f8eb22b3c607864f137226b456f89a898431aac3bc4c1f8f36269260ec8e3159d2bbe0d18aef05ed306e0668316983310ac60bc6030c3a105a60ac6a70c09304e047808d0aae26440638359021d30461c7877c981f2b2c3ac8553136a18bc606c9a9162b024c0468b1495af2b2c35b8ad6977b17645de4c0b961623c2604c73111ff23fc603c90111953016047808d065a0ccc19c89991322300e063810e98032ecc3be4bff97661e1a5fecad70eb12fee3738bf98bc2184a5fbc0c106112fd61b580c706e12fce372878697e3082c3994bef8d4e17c25f6c4530cca121a5f5c1df0c292d1e0ef87530c2a2d1c46c4be9862a2f9e482883791ce20da5f2c90517c7239c4594be1811e02345efc0e9069e04325eec08f011a0cb419f899117b703a40864bd990fa23825ebc6e90f0d2f565ca85f296330244046832d0672)) (q (ReplayFast.packedGroup 6 0x354c01384110afa01743b68d6989de12926b3c4310cda359636386029ac72d3c60846d38cae1b4c3024d618fa21f3c56c87b10dea124c2724d5f955a176c54d4ae795ce1d62356c5010d5a1cc26aec573095e15da223c4470a85356e24c85769ab305b40564d5783fe18b26aac1f90645354e0a180a9004d140e2818546871b0b641c64d51999e294a6a7ca33199e29fa63fc65b16f10e361c68c7e9a9b2b646a5c8170475352611d8382967b0b641c68b3c9a8f23a445a8618997f0f141e18ad891b71b0c46d4ca385be32fa4ccc8f711e221642b98571023a0dec26e8ca30ea522464cc800d0022003c4484d45891e15c26a1cb4d1821350647188e110822cb41bf85690f1534fe420809c9a7b0d3c6634d3b8c5e18120abc157013e048269cc57f0a4d34de2ec86350be934d60ac8d1e9a670b64672409d813202741c0887305221a4a590c2d9071e30443bd84bb164234bc09c813d06fe34c617a882d108534be2c287bd112d1f8e25d82d9071e16144498899112e1fdc02a8cc504c21ad44148b39070223ac0908759000a001c051863f0fc61fa2696c00f10ad34ae00788a096430b6459047ed8fda02da694cad50ef51a563ea86950fde001405b4d2783560be2349c69304751a563ea8ad90fde33c405b809d01321d4c34a83809a4b10c42914d23834a2baa690c42b0a45347e16c8cc505ea1ef404c87fb02412c866628261164220a268ec6950475346e45a87e69a3308ec1c04d178bb6286268aca1b0dde285a689ca190dd2286a688c66116f1343e2ef85dd0f6934360cf82509a1720d448183170f1634260668b449a0f1fa445285f29a0b03a458b4d039a0207f42a885c10d3934060fe845b0d3933fe0438089044133f61468297043132ae18b8c831956036a67dc4190c1133e63778a5899ef295c66c866b0dde297267aca990dd22a5a679ca5b0dd22972109c73104261cda34ec011001a00e2258c69909621a72678c7f9102e08ec1c08cef81320482676c6c719d133ae368860899d3195c30245d5835e192c2ea8c1a99cf06bc2fc4ce585ea02bc2934ce38bc6179456d4ce18e12189266fc6e915c1337619e8cc585b2331266dc6ef15c1336652b865914b1335e074810899ab147c3dc4cd3936e25dc3ee4cd18caa29a2667c0e90a9533362f38ccb8a3a21ca0ccc8b505b21784439851f0a3a332c30a86fb0fbe1ee411b81a50331332e0ee81d915b523ce47987589993181c301827f0395331e0748324998b0e2c0d582f29987088410f818903d5330628f851d02362b6a65fc3c1062d32f62f086f9197721cc65cc9030f0d32de27b845c996b10ac20b4cb3878a0f0c3ee4cb1823a2baa3f6c7ed0fa532be04f8576995b0b644394ca5994a047a655c7f30fbd32a64ab8ca790e6240a651c5dd194532963fc8ad89947177c56d4ca193e60cf45064c9f993e0cdc19e8a08993f27b419989ee993b0b7c18a4c9b89d613d42434c9993e6191c52e4c9781920ea41824c95992a27bc1a089d2992b0ce419b89ce992728c43578a2c98d30d0401e822097932a7c3258a06977b1b7c03084330c112e6e15482ad03412e360fd862c931b00ec01b854c931313d423049858bc22f224bec97d147526061e08a2492fb255c512496992d225e655886af153d25d64ab897194662f5c518496d8dce1a5a4b4cab112b62a7a4b2cc3312bf1abc2f8495b8bb617c249ac93515561abc54c495787821e2a4a9ca9f140e2aa45de8a38929b05c407a4945885a120a4a0c425090524f63238651153524e60468046926b1aac35b8a969263280c5258a1d12362a6a47aca2d11ea2822496c529029e148a494c0ef064923be00988ee923f30443bc86b71429246e1c786b711ea2e3c3bd4913807600e431645418a820c6246ec19d11b92406328875891eb06bc58648ef818223b6183830504fa0732473c6650eb9237e338875c91bb09c40e548db835a2c2246cc631171900664a0801891af24b446c48d3924a235a462c91f11a5228e4a488c491432514451489f929a228244dc93d113d2256494889a9123246c44a488f92262242446c939111d222649a888c90af245c44440359262215a012c025006900a60148c6881070a745cd4047804a011a021c025008501160128044803b021c016801c80230044041400f801e020a006c00d010500664c0801891b325b400c48d792ca0062469c95f003123164c480189147261400c48a1931a006244fc97d0031226e4b48018912b256c00c489192a60062447c979003122364ba80189113255c00c485792e2006203cc079003101de03b8018807700ec00c40398072006201ac035003101ee03d8018806f00dc00c405590ae0152005c8570015209e42b882680df226c03747bb91361eea443c89b11111f8e46287e28fab23143ea47bd918a1ef23dcc8df0f71220e46f88869007237c40147f391be1fca3f6c8df0fd91f3646f87cc8bd723bc2f5487591de2252436c8ef10d9205e4778816900323bc40047eb91de1faa428c8ed10a1205647688148ea7239c3a9487391ea2362438c8f5111d210647a88408fd324043f4485992022232423c859108d1f8644f87e0814b227c052481d913e22423fec89f1105139646984e4897b234c25e429b91a60a6a0ccc8d303311d4e46d87528fd3235c3a947e791ba1d4a2f5c8a10bd5) (q (ReplayFast.packedGroup 6 0x10e419e89c31306250c04e882916722cb447e878717ae30446ca86f5155a36fc5ec409d88720cf419d89e71386260c4e28943065a0e3c16c8dbb151e0e2c4818907169a21044688c110ef636542c085830d4e1adc6df87cf0f7a2a6c37a88150fde17ac17c80b7000a02722f5c1a3042a083c3048739086213fc538438b8a2e0f0c1e2878717ae1bbc37a87df11060e2c057810f008e118c2b0438b997e0e3c16c838b05f206940d78dbf182223dc478875310b217ac20785709b7f16042c18cb29b770cf46dd8903169a36f63bd86ab1b7136ee5eb8db98eda2ab221ccd390871358e42388fc9a730e3c4148b39165a23f4475878b0f0e2f5c608877b1b2a240437a8aad0d7a250c4c189c31966160c5ecc76d151d10e61c782d905ea02bc61584390f16246e481881d969a34e221cc2d9071e0bd40578b0d034a331458d8375103a241448189070f862d344808c110ef6260c4e18931151e15fc1c685810a5a1f3c3de8431102a1fbc5388d3f087202da40ec3c307822c340d28cc505b20e3c17a891b0f0e2f5c37786f51b72358c28b881d100e07ac6dd8cbf006600bc4c1854317b224026ddc0870112270c422c65112022c8c10f481d8fd6205c11d8db50702210c4228753103a17ac20785769b6b047408b80b69ac72c340d28cc505b20e3c17a8a8f1b6a24041c68d629b731e1c37a8bd707860f1458681a5198a0b641c782f5163632040588db50a2e36e447b88f10f862164480898313861f7c65987b90b0235126dcc2d9071e0bd40578d399a7230426dbc07f01e936d61e183c5151e25bc4d78901197e238c4208cf09b6336c45594cd7869e335a6d8c33d071e175454c82d91b6236ce17a80af0a4e14a42bf8431182229bc47b865518f936c619e8b3911fa23ac60887590afe19546928a6e9b5f176c3a94dab8f5636aa6d6c4751b5310440154c2b8b12149a3f2c647185516be3f285ae833306646d48dab8f3e29826d4c7ab033130ae0d78c2a833306644f981990f4a28126d3c5bb0b6e1a726cecbb9172a2f5a3f3c8ab0fcd366e016803112e606bc10e4d6f8116022439c4d5187861b6e37b87888db31b6436d4cdd99fe06bc4d94bdf86760cbc4f387cb14692f6e45485f291cb164c29347cb83062f7a00ec7cb00391f362f08872852f1aa42f8419983320a5c3d78aef0f9a29745ed8a5f0b3e0b6448088e11066354452889d70aa6294c66788e514492f6e2a78a5e8f9b2bbc52e8a5f120223845968d9a8a9f1564528429792720b643d28987138e2ae455a8d9d14e60cf447188e116e621044198b2d198a153c2ac89e903061f345418bdf146e0f0418b8c9d15c2075c5b1815f052e1ba40378cab1036027c6a447cd8aa629ca2a7cd9d11c22cb45398ab91272255c51b855913d2060c1a7854f17b62a0a2a7ca730aa62ae20ccc7cd03321ebc2a78aef867a297a2a7ca5d15de35442cf8cdd1b521b943778da711c220cc4eb8a5914a6114c316854f03aa03a46b74da98f1224143e18da79202297a6a8c59f1302275c6a88cdd8b463372577caef14b9369652c8da395be294a6cbc5931a4933763b18a5495df0cec2cf8a5f0ca21d6447488b50aae294c2c98adf0a8e2964692843711b2295a4a4c5a31b422a320ccc59f0f4a2ae455a8d9d067a238c47488e110662cb40cc87890dca1ba43778aa71b4627a44a48a8308a618b42a781d501d2327451b4949955e168c3b68a90833323442cf83c1146e06644f48949199e2a0a4a4c3c1146e27a41a781830f0a0eec328833d0b3e168c54885891b42175c54e84fd0baa1ce41c4889d85660ffa0ccc3c3078a2dcc66e88b516de194419e89c9128e25244e3898705b22cf46d18aa71b4a32fc3df8cb3113a12ac6cb8a9d0aae16bc0cc8aaf08622bbc49680609b4b169c26f8a9111b2368454e4da38b3e155c6cf4da18b1234926cfcadf15051f363e6878b120a1f0c6ce87a514be0cf46cf47cd8f9a24143e18d9d0f4a297c6508d9f920229726cecab9156a0cf448047cd8f9a298452e8d9b97ae36663b08a5a8f9b1e1c37283c307820f141dd846305b21e944c389c715722ad451b833d0ca21bbc37a8759154e32fc3ef88e311d21f344048b7316ae36644f4801d03060d3c66182b307fe0e242ea82f5153a02bc32d81090c4e189407081fd089a228a6cccb7316de194419e8947138e261c16c8d271b2e2a742ab8c7f1505365e0d786b905ee17cc0588d0e985f1bdc15a8c2e9b2b0e446c9c6bf0ef52fc65c386b717e22c22617cc2f0f1107662f281d90c2936462918d8f882612fc0154d8d90b61f440d68c5e9b17196c5c94cfb834633ea6c4c0af0a552bbe2188aef19d53586145821e8d27065c3494d3185b215fc2b4852706fe02bc6984d358fae206c1c782d91a6910e61e183c5071e0b6419d8d2719022c3417a8cbf1a5e1f4c0d280b109fe1ee421c8d609a972b643748d4a9b0f28045eb8d858eda27fa5c7cb8f182135d65c782f49a6b2c3469a8d74963f1c0421e8b1f1731360e3b68a7c9b030adc35f87329aff007c01082f89afb18bc3ae4d7b8ca61cc26a7cd4f13c935ae2a58527014e35aa6bccbaf0a8535de37b823b10361f5c3b689ba9aeb0e040d2823a9ae71b042114d71815e34e26b7cc9d1449349e19d8b3d198a1f421c5c2d90716349a6b6c9d71aa231626b5c5270a46) (ReplayFast.packedGroup 6 0x6940578c2b042615842d385a3197e1f6c442848f1a4e1af4203448f8f5635b2203c0b10f6a123c28e87530ab6101c28084bc8ac31eac52a4213998a2c343c2838d103a1af425a821289cb0e2c2818b7b0786167c1c782d918221dec6ca857f0d7a1aac40e81330b060e3409c8829107e0e0427285ab197e205c11d81970a621fa2272c4930a4e152c0538027199e1eac4c044939b0629da206c843120a1a3a09ac38f182234c459040fd871e0b6421c80fd0f1624144818907105a2d3442088d11afe30443bd8d9506fa0dfc35386bd0d6e1aac1c5840d0a0604e41c587cf17c60b6409a8d2f0c761bbc0ec8492881b20b416c838f05ea2c340d281a3027235fc40787bd0fae1f443f7881b10f208ec034806d0dee0ad41478d1f1b6a10343178739043e00f401f440d8c0a103210ac6b70e7503f621c821511e22cb43c386f50dde2f5c47c88d101fa0cec1e183c1078a0e3c09a86470d6e140c272808b01121cea272c8f71152191c0d785f30bba1d34673882d05b20be46bf88f110b220fc47c88d115b213943f5886d133236d425c8d5a89cb22a432381af0be617742ef8ce7105a0b6417c8d7f101e2b643ef885b1a1e202405981eb0d2a014c15b84230e7611bc10d421581fa0cb41e1838f05b230443bd8d950d7a1adc355850316f60e2c10a85831b7e1f5c3e786f510361e1c6be8135120a240c5f1884103b208ec1c08493823a15b43d885e30ea508561c7877b0d6e1aac35e8d95182203f41e183c5042910363d58a56842b0e2c5bd8503065a0b64697813d027235f409a86ef0f0e2414481882d17c6210417c81d9070208546a64135865a04d210ac20f034a085419d875505b21bd43c38903120e210446883810e7208ec27f881b110e158209ac75d0f56336207ec3c3078a0e3c16c850316f60e2c07e88f711e220b441f8859165a2c3417a8cc50f0e2f5c0d286f515b2205c11d8381026a02643e88cf10f6a16046608d4487171eac4d140fd871e1dec35586bd182236541e08b7b0a060f0c16c838b19661ef43e987d70dea1fbc404881b0f0e24144818907101e20b44208b0d05ea34d40d28d3f0f7202dc28e84930ea610342f184e503d61cb439780fd043d140e3d5896287170f0c1e083c505b20e3409c882f10522d5c41f8b2d07021e1c37786f50e561c9c281823b103620641c5806e8a0706940c8821888731eac52e40478332011c21c87e10b3e140c441833b065e279c51a88970b46333c540489788721f84547889711e22cb43c486e91b71225e547838f1b79220e28184390fc2270c4c18943071e0b6444185a70b52211c47b88f1105a20fc5968b0d198a0df46a88789034a352a423c5a90b4e0e3c16c8c111b2a15a42c0858306fe1f444238ad912123542441c4390fc20e3c16c8a8f110623dc41682f5015e30aa441c4390fc2270c4a18b208a0710e43f0859f078228d4281833b13ce333c54085a308721f8419d89e7110623e44688a5f03061e142cf8a8f0b12175c27e8897153624f447ec6b70e61225e3b68da1155a29c43558d7a9107270c4c18943071e220a281c4390fc2270c4c18943071e0dd44988503167223f4441cc110ef636543558db9151e169c6df45038fc20f0451a87851386260c2cf838f05b20bd4057888311f2234444b85a70b4632fc54089c31286333c28189e70a52349c21886bd14e21404398489785b20bd40578c2b151d220e66289c31306250c1c78c110ef60e3435e881d8f7a32cc44b85a70b091f861c782d9067a194448088e311d223845a68b73108223445968c110ef636546bf82f31aa20e3435e86ab034a1f841be837f0f1235040ad8d1f1aee26ba3f0c38d05b20e3c6bf87851ade1f3c69a88150ad23462347c37d0d1e1e222f5c8e3169a30441c7877b09762dcc19e838d108217541e28cb30b4e1f8a21ccab3067a26fc49f838f05b210e42f58829167220fc47e837f182215a459045eb95660cf41c785d515320b646d94439867a0e3c2ea8a990b3e10e459c88eb0eb2195431f8a6f1546252456f8a7e88730cf416c838f05ea02bc1e085d51532167c6158a8d0b46353c29484310837156453740478332011c5778a5d1a72297c4d1890111c22cb43c584390f0d02760c18cd6808f06641c782d91b62027420d878b120a240c407882d0f862d344208c110ef636541be837f0d4e1af435b86ab0bd60cf419d832f138a2a0454d89e7146a2f7c0c1804719ae02bc17c81a3162117ae09c82d9071e35fc1ba8b0d05ea24040d181a5138624c43e887cf0f7a21e440a87ef0c0a08ec317806900da0ad4617828f1a3e00fc10f803d1b69106e1dd83c108360cb419e833b150228d466389e688370e3c16c8d3905ea02bc48d82d9071e34e417a80af0f0e106c4e18901103a238a20dc6f50dde1b9416c838f05ea02bc58681a516360f041ba8439130624c45408a35154a32fc63f893914e21f2c4f380b11a4e1ed435e8501083630ac3bd8527151e23ec2bf848f0fc110e637a86ef198a0b6458d83c307820e3c328890111c623a45a68b5718221dec1c686bd0e561f4c659838b901200b4661409d833236c41c782d908720cf419d832f1286260c4e189e7030602743c5890512062d344208c110ef636541be837f0d7a04e43e887cf0fe234bc5d78517023604743a980d9032e150c20687b0813b)))) (q (q (ReplayFast.packedGroup 6 0x1e2a68fc6c119ce346625c877899ef026408f4cf1872a364a66bc3c9198b034418b484d87361ef44264cc3880a125a660c7bd109a0e62625c759187b1fa44704b5d83be0cdc5ae8900985f1cc42348612968f1b9c2f08b46985307d416282b0984f07cc1eb8328982b0f1c641878897e31c246884bdf8a2612225eec64b035e2f4e5e9875897b317742ef87b0970f1bbc6314b7b887e2fea5adc67b0eb92c963f488f0964306c46144b1f8da21b3c0304b1183be178c18c80d50f712c161b08af7818e0c12577c44108862b6a1d7c3ad075e0182576c513090d2666208846092931cc45938758851f0a3c0c882389263071c30249258ab617c248dcb6f1199245e01f8d8d10f12456454882d121317cc3a782f28fcf1f9c2f848c3838e1b443678303060e053403048478bbe0b6c3a947eb83aa30f2259c3950d861dea232c5df05b621ca201c6b70bb218c437787eb0f121e1c0b088470806184c5d68bdd11622f8c01184b916de2d344678b090ef635bc3988733027e09a43eb87cf16ea20943ed82b90062083c62485031305100e37787eb0f0e18c42ec86b708ca137c25988cf119a22a45a685f10ef2100c46188630a6e1112461c4b910b6108a44bc34b064512ce37787eb0f0e137c23280330f12211c0b086310bb21adc6b787310fb621dc25985f1115623e43bc8887896a00fa259c4df096600fa3f5c6ef0c62176435b89051206241c4548be3169a234458485f1164a2e1c5f887790ef635bc399826909720a2409f87b688cb1bbc31885d90d6e1fac3c38905120e22a446884650be11fae37788870dde18c435b87eb08d21cc23f5c0330dde18c42ec86b7119e233446588a9169a2cb458485f1164a1de43bd878904d2108409f88470fa21faa443c6310bb21adc6b788cf119a22a4442cb4d0be21de4441c4190afe148a423c6ef0c621adc14a828b170e22bc399481d90661fa418b83150bc6033c0688adc8fe305a407947eb89be1f8e0b08ad88fc30c5c14a83188e5f149c294815116b51cae64b8b048e4f19d402084848d8b1784576468b8c961d622f5c00f002200da2eac5a71731123e3848626833306641c783c501b21c943628aef124a26944d1896314be248c2ea8a570e4e294434a865511c623845a68b7310822cb4608877b161a33141c687e31b7e1a9c34581a30bd62c7c24747278cda10c4692857f0b2a304436f88f70c1620b40d18b0c8d8b1eb406c46958caa1d62345c4bb0fae207446187870d161b12347c54d09ea14522aec5590aaa2a022adc4190a4513962198c2689a7169c3c344bd83060d3c087448f99d22962203c0a7004d066606c81358f421eb453040d98332011c50080d90269097657b82f4826b04d4109ca030f5627ca0cbc18b04ba08ea09ac955122a264c1c782d9026a1e2c6a8878916c6167c24786e911c627fc0cb88f711e220b441f837d06fe056c3ef8803080e327c19f89cf199e27dc2d18212880f2b2c179818b04ba06d20cbc955122a264c1c7877b108e1adc39389f913f61d646d08ca1193e0cfc25e89ce826b0e3c16c8905120620b45a6884118221dec6ca837d06fe1af435b81390f7a1f5c69787ef100a15b43a98197036a0bcc17c833f1b6903664f987ab140603643c2859f13e60f044f78a01071e04d419f89cf199e27dc2d189f9030628042c485d709fa101c3bd88f911a212f43988da109a3190c4fd440794021aac6c24135871e0b6409a8955122a264c1c78c110ef6365435e86b7103a27ec1c68583167227e44758da10eb2193c4fa418f8b62333a07ec18f036903665018a0101fa0cfc4e7832d13e60f044f783c3078a0eec4aa89151326036447b88f111522cb43c38bd70dde1bd44ff89fd0f7e222c25e8463080e27ec321855d09a2361c4fc85171331134650089fb0d6e25544c987870dea32fc42d89151b0e27e46df85810362317a203c917132a101c6c585950b221b4403044bd927227d43e5855313ed101e6638d2513ee154c4fa40d99406280407e833f139e0cb41e089ef07760e3c608877b1b2a1af435589ff080e331c4fb82130f0e241c468890310e224145d783c307820f144aa89151326160c3e887f110420ae46df85170eae1ce426984d10a8615dc08e80d8880f255448a89930dea36fc109c76d13f103f61c782d901fa04d647b882d0f860bcc3ac8acb034618bc32789fb189627d207ec955122a264c1c782d918221dec6ca86a70d6e27ec07e8787120a20b43e182f30eb2068c69d40fd8d7a1bd43938cb30eb22bdc1c640478332011c07e8439042604d41968b7b0716140c1c782d9091e240c6a8878916c6101c0d786470d6e1dec47b88f1115220b441f85f305f20df41bf81970bba056c04c8ada891f0e3c16c8b4d108230443bd8d95108e0dfc35e81391a5d101e3d58cf70eb904d65bd838b026906960d18c14826b0e3c16c8407026a23dc478882d107e2cb45868cc506fa0dfc6a88789034a056c374823b1036140c03744078b4e2d8c5d98b20842710e407e821307160cec281832d0f0a167c1c782d91afa12f447b88f1105a2cb424785a30ac230ac05782f9041e318c3558406897b2dec1c78c110ef6365435e86ab103a160c2b084078f561db452d421381fa1e141e183c50872167c3aa838f05b22dec281838b09ca23dc47c88f1105a23445968b0d05ea) (ReplayFast.packedGroup 6 0x176c6254e479c86283a722c1df03c606ca721c553142133de2ba857102b633da720c0ed00ed38fe4818ae09c7b0f0416f831a9c77037c03b4e3997fe1de271bc403143538d613782ce9c6707cc4154e3183e208ba717c1ff0c4d38b643989030f1d38ae5ff8c0c9c5316b43c5815d0a85389e37c8bac89bb2cb442c878b0f0e15c414c84dd10d538963d58a0c92bf176c4af4e2394160b7c5044b25964a1de2710ca43035e27c247ac8f513dd387e52486b714853876055812c9c37015c00685ea97c317645f04e1983e60c8a451c057001e004400688a29c2f05bc21a4e15808208ca607c2ad0d3b015c34e419985ca06625a3c63b168d011e104804681b31e0c06c49658d122592590c331181d1c863588b208e3f1c7c0408720922f022c48b4ddd872e37720ccc2090331011e3c180469b9b00846e64b5d8c7e2d72577c03315dd036617280d897bb0cf45ee4cd3926e334a6fcc5db1bf1139636a84e498d319546344bcd8bc22f3246dc63511b5378631c8b7a984f1c4c6f047e381161f8a349c34d184d098613086929a1b0a94686407189de01c26e8c19d1ba11fc605587f09bff121427484889b87015c007800d00222232622c057001e003400888d28e7b1cf460f4c378156370a60fc057001a00440078912980b280c0fb8aa496ef015c5bb469d801e1a72600c34507b60c8a5aac3c119392cee3378930816302c417b40598db6016258cc0e906920c9a4e6c013004d27263e887e2938b0e3c69a49c1818e0d7418349bd871e1dea4dcc1d5167526d632c875c839b06740e649ad818e0c224d4c8ab11d21d624d2c1ef064526861ae80c7117924265b78b731211267616b83189323177c0c485f2929f1c0c3c4829501191ece00a8026812730043c4408f81de02b2046c5d90c29021635785db178217cc1c481a3060501d60cd81cc80e71aec3e74071882a117a02cc6f70e71015e61b808f129e024c4d089a90bae02340388075183e273404285c91a4a26d402b8c05134a26746ff87cb137226443d98b1880af31144d089a9129e023c04985d7183e01d403889cd010a172469289b516aa27242cf808d00e6015c02c872508062b2c37189b911c2114c596894117ae1e1c25189bd0dca1a94316876f1a1926864a78093011e02344d2879b0f561eb44e689c51382193c2ac85530bae26444d6859f0f962674602875911c22cb45eb8957137a1dbc4d04e138b0616043e84e1186aa1d72707c5b90bad383637b83c70f11382e1a68c5c9c131c0c3c44e0789aa138c3984acd8cba2b32042c093011e175c2d880851359381632787589c070cac11383249c031abc2f9468d8ae21a343c34b158d6e2c542f84c41969a308258ac8ab11f21de243fc517194e3632042c87f1372154c4d48b15136a253c042864318892c5632d8b1498270f1c37b878c932b043c08680a701ed242e0d7809090ff1e0c2978093011e01c403a8553135231044da8da10b9221fc2eb40858f0614bc03a8071011e024c2eb85c90ac6167c48588e1165a238c5a68b6f010a2692486c0c70a4d02462fa874f05ed02162ab89910122023c042807300e2243403a8c130f4a1eb444889c913821adc259878b0ef61de41dd8389072e0ffc69783631a3e2652485c52f0122023c046807300e201d43ac832d0aae154c4c889a9021e043406380bd112203dc19e89a5132a19a44854999890e26642444dff8f4a1eb44e48403138137f640581e6988331044e0840313922d563d289a4853b0f441a2805b1bf6050c0a4838707fe1dbc14e8b55060537ee1a283049bf31aa434b45418ea215026fbca23149e2d2c5234d7d864e35f41924def860e0c0c0a68dee9beb0c0c6f9c3a3074a01826f8c30706061814303814d099237be14080608db70a2c36d4ded8cce2cd26f5c7790efa1af41c987ce9bd30d7c1b080428e331c5c38c8a2f080628e26f3c4cb02a2018266ac51d19a937962be877102c605040964de38e2216dc27d4ca58aee15c40ac8139194937863318ddf83ea189a5e3c6c1178d37761c78395079621443e74ddb933a003c0068011118937660b880f29873008c01085f895f32b2c57c8bb8911f26440078011001a223a395cc390e550ebe61c83ae9b4f30e46d345eb987217aa36ccc390db12c7e61c8b1e918730e4461472f98721cba680cc391a011a7661c869c9a0730e46814bbd98722ef203ccc3900f101de61c8076806f30e401b407b987201ea01ccc390071263661c898c807730e401d49139872244a36fcc390dbd165e61c85968d9330e43644b0398722c0a030cc3900c1375e264802a9bab154c44a4dd38b461e1a169c27905a5374613882508b330ccc16b85990eb11f8e26a87e29b9f06440f44dcd835a069c5754dcb869a0f4462e4dc983520b6c17b4dc7869a0ca26e2c0f106492e3e5c78b0c9b8705a407a4dc18b462f5a6dec663170536ee2d4878a9b7303c41954db38b562e626d8c6f90f11364e20e85dd0be936362d1878a9b0f07dc62e82291b0b0a841694d83869e35fe0748b849afb0aac10148af915e1ce26bdc34f03060ffa6bbc17b0bad35b640381e6904720244114d4f8cc6189a6a6c8030369352e26f86129a8b20240f44d238356348a69fc6e90f1134ee333875c9a731e2c5b185ae9a6b35d43bd4d318dd22c02693c4dd0aed057e1e4831702be)) (q (ReplayFast.packedGroup 6 0x3d3c06481bd00c13d765e88e8309e615f27adc14302593d1e3b887691e8e17fc3b6807f01020fbc12a83eb1eb61eac7acc6851d363d641a68327008a04042934f5b810201fc3d683ea9ad735ac2a34f598d0a3a6c1a68eeb83423bac1144255810201fc009876d03fa0684741825500b604b42be84ef09e62f427a3c07f0ee2005c009802b00ba12fc0968f469eaf0b645cf4f55942e284450c8de1141d0fce1f985d69ea7178430a4b5d8bc22d727a8ca3d147e15544ea4f4f9d623d361a283029e9711d42a34f4988f6175a7a3c5b30af93d167a28c331e8722a45f185f51e8539be53a8a0715622af454f8a85155228e44f5843f12ca077c06983351cde22927a2c9050f153d066198f409e872a5c53c8a9514d210fc5e64f418bea259450c81af13fd3cfe64f87589e7b2ab454d895f15713cee1ac8af69e732abc6d88aa69e6f2ab454d8aa5157236c45ca89649e6b2a5c37c8a949e672af455d8a07153e25e45ee8a209c4f24d455b8aa315562a6453f8e27154610fc5374c3398662a5c2f08a949e632adc5558a990bb61e2c797cb950be13cae55a8abd15722abc6ce8a9c9e532a0453c8a7f177229f2793c553141d00d601b803906560eec193807900f601dc4488f271e5623845968f291dda3cbc3728c1f1b8636c444d803b006e1e2c2cf85510eda235c6c680349e5f0eec3c44f2b8eb218bc012803b1e56215c32a88951e5b10c42424f2b80ee00ec03d8079159a0d446e180270c7a053c69288949e5301dc03d807907b63112793c32d06660c9c6ed4f2584ca34ba791c7790e623c8625a8d2e9e3f162428987ad1856338e73085d6903b20743f483c719c53c760b480ab01ed3c6e06585d7094a379278cc6430d52176c3f343b780ba017c1db4f17821e322c49c4f158c660234789cb290eb13c463368b92877b0ef41df8ad88df7077437d86149ddb003c77640c380c23ac40614f0f8986032a786c4c71d613c2e4e9855714513bde0f88ef69e13070c1854f0781ce386a782c65d0c4d32c608b8cb09e07196c7384f01871e26f46b1837e9dff1e6c52c4329869e0ca277ec529125a009a6dcc5cb0a451e4673a85271d92009a38ecdb90e3a0f8c3c88edb0c593a2e16282288e371c6c7454d4f81ca0ca2387c70f1a9d3bee22c803a8e3b36e41958e690e3a3bcc01b4db987ca36e277cc3511272041a77bc65d0c553bd607883d906553b9e22d83d907ae3b9a779c4590c593bc61a68eb49ddf07dc1a686631c2e382a776c00d0022227a775c2c904a93ba61ec8b77068a0f5c70d83269dcf003c76d4ee58e2e1c5470d4ee38e221c4c70d4ee190061f4a76fcb57043d3b761a38c5c9db7116422d800d00753b66008800d001e235a76bc3471d693b560ff8d010aa13b4e32889fc9da30d1c70c4ecf9cea3b24766c0611d9710cc2914ec980ba0524763c0cb0bad1cf631381ff0e790b4613b82d09d8b39d42934ec383820c1a760c3e306451c7638d871d1c353afe0e48def0c113af638682c70e953aee1b1818302113ae614f82d09d6f0d3c5c240c381860c1275ac1f7064d3ace58c80e9198e1f1c1f08b768e931d243a182829d630ea41d380609d5f03140304ead86aa0d4c0214eab868e37ba754c9d706722892753c1ef00713a9613982549d4706ec3034ea18df222cc4c24e1383720c0a65bc627196e18aa6dfc90512061b2c3a983790d31134e47188e1169a2cb46a88e131b7e1bd42694dbf878a36546df87db1bd5384e4708b2d1aa2238c5a68d950f162d8c2d487db15b2384c6f54e9f8b061f72126c24d001d3a764718758987b178461e4e9b83fa07bc3424e998e8e175a74bc50d0bad3a560c285d69d270e841cf806097eb0c0c5fa83089d230f44191486b8f122d8c4354e8f9d1e27ec31f8a949d1f18cc32589fc9bcf2a743258a0480af015c6f34de980ae37a26f7c0571bdd37d602b8df49be3015c6f843af80ae0eba6d3c0571b4d17ae02b85ea8db3015c36c4b1f80ae2c7a461c05711851cbe02b872e9a03015c6804d0380ae340a5dec0571779003e02b800e801b015c006401180ae004236fc0570dbd165e02b85968d93015c3644b0380ae2c0a021c0570085011602b8044886b015c21a406180ae0182574c63f03be2ba43ac4e8d8cc21c44745c4510c51163e2ec86330be1163602b858f0b1a01824d0c05706ba2684063852902fe0c1c29384c70386018261ecc3d159d1cae063872a9c03176c7004e8984fa0742743c351198d3a1613f83089a57015c0088d2a9d0713d427c8bd09d03015c2cb86e09cff015c0e389310c0e13246f74e6f961620cc737874f063137ce02b8df28e57015c57b83070e56054613e8151076939f60618359060934b602b80111a59385e02b83270c56385c3134b6796ce1cc273dc54b1cf3029c0794e77855a080273ac0570b2216540304bd38c862f4a739c2a704a139c602b84311a4a180c303892d099609fc0304e6f83be190430b4e6d89de10542514e6b8cce189a589c669162539a6077832a9ccf06ec5cd4e6580fa020422e8e63802a03d270ec1691c391d163a285d69bc7116c2868de29cc305240c24e5f8d56286272ec6570c4d396e6ce8a189cb316dc6674e578f5a286a72ac5b71ca7113c2a34e518df22862727ca1d1422154c0c18a0f00822652726c7ad1419392e19c8a089c93) (q (ReplayFast.packedGroup 6 0x3f5e7eb86ef0dd22a827eccaa314de29fc5fc8aaa9faf2a8c37c8aaa9fab16cc27d4fd394b61aac52e4fd191521f0c2fa87591f9f28b41998a149f9b302c6f04fcb82de386a7e4ca310d5628ca7d1cfa315093f1e19b8ae89f8b286c6108a189f872ddc3164fc18dca18b27dfc347060d3d567aa8a1a9f7b0d241834fb982de3ed60b580ad00ed3eae1c78a0c824f16240934f9b9d620c127becf6d16de2d343bc8296824f1db40934f439be60c2279cc1831889375635b8a56960b2a1446bc55713d5231654d8abb15723df4552489f945a0ce44ef41278ee2049a446c8c5113e226c00c8857111a3e141f9cbe51b6104b66ea88d6824f1d8c7d587ab160a10cc218842b0ed23eac7a185ff025a0eec3178fb507e60fbc15582a100f22fdc093859f1e723d945bd878b12062d346238759065a149c11480bd0089311e5258aad15722acc6238a1c96f72aec7cf8758824f2c142ff8fab086604b421587691e863ed41f983ef00f2020461182a1054e15f40938fbd00c10fce218842b1e860eec31783d707e6167c7dc8f9b1f423dd43c585b3120a00346e18ed917c6006444d8b7b11293ee61eb8fb897ef3ac45fb4fbd87e20a0a206cdb1148a0b641c7840d13793eee5578a37154e2d2c5024f0185b23c027b2cf3f1f613ce647188e1169a2cb43c58e51949e2af45108f9513792e7e7d08f3f11c623a44708841116a2cb47b287891ca230d46fb8b9f1e7137de5228df713e13d965278a3905be3d927dcc5b31f6f1c8c60f4f9b87ae3e6a7d3cfa71499344e6898a209f6b1eb47d54fb39c3a15f27d8ca4b1576036450e4faf9d620c227d5c7631f553eb665087589f573d0c3b483eb025a0a841538b050bfe10ac21980790a4e030405f83b1050601827d4ca4d157a3e9e06c8a1e9f4728fc06c8a109f432aec5568a7115022a946d8843f17ca2f327cacab10d562ada7b8ca3f0aae27527aeca5314a229646f08a5c9e8701fc6118f5c963b2c744904d9d94b636c452c4b058ee21d8c582812d07761da47a18fa11b3a0fbc15582a11f2a16c43d58b078b3e3db420c862f1e623dc42128079160e396c7a24f718c5e10642cf8f6d1e621a1c7d18fa51f4e396e795878b12062d3448288a91e7a3dc449a82ed143a396c50a4fa7921a149c02280c1019208a403c81c3085201827d2ca8514ea154c55d4fa3865a3cf26cecb0508320f5c1f9859f0f563672710ce2114150fce5828f931846139c1f94fa18f5a3d0a728ce51142d3e7e51c833314413e761a288ec9f3717047b3c011001a26327b1c54b0a8e386c077845500753d0e3b48b050776106431783eb01020abc1558f950b3e3d0c2d88f990c5a30cc7b38f63052d3e6623a8f8e9e871e9c582876907d60abc1508f9507760f9c2d8859f055604b47a14f9794a63e062a98a509e87020420c862f1f223cdc79e832d0a4e10643178327014e01e407a842502021a0c7c08f429f2319847c84b0580fe2c127cac08100fa308c7c9cf870af93e463168f8f882211727c6c0ab01e93e2e5578f898df22a9a7c3cf5b0a4d3bb600680189b3b16cc7768011001a34ac44d88891b3a00627c2c1df0d893e0e5618a5e9ec32ac455b8f7b150a2aa453a88a51616378279ecf611ef61e2c48287c30eb23cf27c0c1a304513d1655d8f4514413d6e0548f5a852f2a745578297156924d649a877a9eff1da45314f7d88062aca7bdc96915793cce79b8c3319423ccc3ac88e311c22dbc59687891e6a3d045304f799bca175a7bbc05d00be0ed2096c77102593dce45485f09ecf24d4531878b120a22a42f88a569dd7241445485f914ad04b67758b05001e0a9c5bb812d0bfe06827a3ca71150215544f34e6f94e6154c5414b0582e605ac2be876d184504b63b68769054e0aac03e8eeb002610643178c231ee604b458281a1034639bc33d86770ec63d1c2cf8c3307761e2c48288a90bea3da41eb8a569e8f298c1eb8f669cdf01f415582a7025a06840098eeb18462c1423f8f730ed210647374f45953e2ac455b8a3906662be2737c62f0a4e1d8c0d1859f18660eec79b85b11cde1e2c48288a917c617d45218a95152e29e45e685570a66277c3a980c705b22852737c07d07762a7c54285f50aae3d847b189eb065a0f5c0c18994960b15f47ad8526825b3dcc7758c230ed201f400b8013083200ac22f805d025a15f47a38f770346167c1dd862f160a16c47a24c478d5626f2582c1a30ec601f40098c47153e2ac455e8e010d5e22ac47c8bc1137a0e245318a21160a0f5c0dc80f30a9a39ba7bbc1a30b3e1d8c1dd862f1e6e16c47a1cc331eea1e2c7a189049eeb29d42a98a849ee70abc7b9847517193dce7758c23055e01f400b801300560174096857d171a16c422e4f6d926a3db454e4f71926a17e43bd8a43071e28527b7c24b03413db655786a915693dae75487589ed327ec54a8a97145a36c45f28b4a9ecf281c55e8aa915622adc51c896903be229458586c49ecb281c55d8a21067a281c5548abb15d228e279bcf3715753d8e4528b2d0f16298a7b0c8a511562cb4474878b0eb22aea7a3cf471ebb05cc0b5857c9e8f003c5bb82a703413bae3b887691e8e11fc23a8431085a1db403f808107de0fac040807f0026149c7ad8f5d0b66149c2a38eeb0f561eb433f4eeb802607bc1a683271dd606dc75780f49ebf) (ReplayFast.packedGroup 6 0x17fc31787af08661d1c32e8fa51fae3ccc5628527114206042cf825711e624141998be31ea906064508f931846139c04085d70302060c1fd83fd004e01141148013040d2286758835706051d1e218868508661ebc2ff862f1226292c5568ab915762acc51a80d90dd21aac50e8c5317ee1d1c27e88a10b66003c6118f9917362c2a489cf750866158c4898eb10e8e167c12b890518fa0c0a489c8ef1eca3ea464f8b9f1e4a238c47486e9169a2dcc4688f891ade397a3a3c43317ee3ac47c98f1b09ce175c1fd830284af25d47f68a4684ab060c12b420382221db43b482010bfe049c3a38b3f04061a143d7834d1252371c6aa8f58840717fc093820301de00dc12a8c231f6e2e6c48985451f25080e1018d0306552cfe2d88f4a90573f5c47947478ed2049c3a387af1056149a3a3c76d0ed2080409385ff02223f942198fe11e9e3ec47ba86850e8e2cfc12a8f7d0a4d3c9652480d91435397e3558c7b18421ba43998731027e12d47924b9f948e036450c4b3f8d0a18bc6118f991f6e07fc31683230dca0cb41a788f31f1a167c2be474784060c947db85b30e8e139c7c947478b661d1a055c0ab006d2ca672f8a1a8e8f0fec2eb420383fe0caa088cfe30f5a08047f1866f0cae1da43b6807f18463fbc336845f167e18bc2ff8203022216d42be411180fa0814088812b00ee06847528bf5173e298c799898119421d645948df6840701f432b866f00fe308c7f781270656080c00987470b6a3de27f7c1711fdd3f8e1008fe100fe10c42198fe29e67292c7998fa09fdf05a42be4f379e6e1e1a7f6cbd714913f8e0658fe29fd70314762496585be0cdc4b24dc7806e00e46e34cf999f229727f4c34706053f9e1c68d2e9fcb10c41004fe38b6a35da7f0c7690f5d3f461be81590241099e39c82670e613e461c0837f052208ea7c4cb1b1231307e77081b2971b0b7c51a4913983e2e3448942018ec6080212ec25d0eb13df6053803684031db41004f458aae27427a0c333067e274a79eca4315c228b279bcf310dde28cc4ab8a489e6329144ab8a2e9e3306dc114495f83da06822f5ca3314360ccc17a448b836e068223fca491822286a113c6b7137908061138127040216243b48f6d083218bc2b185eb08ea19a42938c3312be396c23f859f1e56122c7eb8787120a240c48388a9169a3df446885f10ef624cc4d98a43153204fc1c88f2289173db454f8a4f156e2aec5588aa9150a28e416f86e71e3214cc5d6447f8cd230cc216847b08fe3db420c862f1e3e175c2458c230f5e06041fd83f907fa060c04080611d4e3d140138fd71e6e004c103822903463f4445f89050d2e1e247a08a469d4f070c1814e5b8b62151a4afc82b0f5d17ae01584c30cfa363c7b684190c5e3c7c2cf85b50b6616c47958fb71f3207d431686e51d4e3e9479e87870bd6241448188a9169a3ca44af84fb0ef63cc419c85530712396c7ef8f3b14a13dee2a98a749d4f382c3d74e039f12297a61aca2d080628ca415ce031056029c7534b95880629724a6cb9512bd080611381270ed21a1c23d84750cfe10643178c350b1230ac100862d1c463c7c2cf85b11ef60cac19180a702062532100c67f0d0e106431782010b3e16d42d98fb703fe3dee5f98f44840311ec78f85d718461ebc0c083fb0102060c0138013014e0c941004c358d0e10b423d867f0b1230ac06480c100c230d430f8e231e3e16cc39182a900f206f40d04e2389e6308a61ac47b08ea244c58581bd0af6175c3d783fb07f20c0a5cec1bd034209cc1844b0b92262e347bc85b50b66003a574c38f070125e62a680a7131925961e08ae8844f1db411348ef986a388a30bc325064600dc0fc8e1a84af0d6408642278f421e6409384190c5e089c2cf85890b62095c330867911de2fcc6198a9f149e2aec5428abd1ef625e45548a0714720b7c45281df066e1f9c58588330a82185a477c4191c9e167c4778a9b155a2ae455289650df22e72477c5890b6a16c4727859f0f5a10647c4832d194223bc48680f5064931f61968c7c9f131d6452d8a5711c623845b78b2d12ca3e243c34e4f8f5a298a12bc799044e16c42da85890b3e049c20c862f0056017c12b8f910cc63e94560cf370bd60cb4562833306723f7c4868e4f15813f7e4ed8fdb8aa627627c8c5b10b3e18bc7d28bf397e63cf65258a9b155a2ae451a86af12ae2e544ad4bf38bd632544868c9e8bd73cf43ac8c9311c62dbc4af42578b6216cc2da85eb0d06167c3178e031c360b1c0f9882b06460cb41a88f7f129a297c009875904ae23841588b2d17e517ae7c8800d0bd61a741954f918e2607fc7c84f41878228c2799c3c11469324e52683c1146d257e27d83c112bd089e3d6822692bf257c52144fb89f628b24afc95f148d13ee5188c9312b5089e3cc81270b1210643178f7f044e3f6c23d86610cf2175c5308a5f09f63ccc650898114b6295c7a08a0a9fb716246c7802b09863c7a710ca43148e38842ed85f49e3f15f42eb81631f25089e3178419044e11ec33086790bae297c27d8ca114b61d644718b6f14ae259453044fb8a4e03044868de51fb63c7a113cd8f005615f402e84c31c3a0cac19282270d06315c310861f03fe00e427d812b00193cde5258a3507823cda7eec1af143d3f6e03f8c229e833d0435788ab11d223e43ac89bd1495))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec38f50139ede2cfc4f48557201540462ec87431eba231433e9011201e400a808c4030bb218bc7f88759201e2cfc80585370a62155c30989e511623dbc5a6887314360b9c3b68934a01f1db47eb4b3f967e1c7a7f8c5d91fe1093e12781a0a01b1d0c3d7414b8292052c182500b94fe100c54150098ab229d2803c2d90fd1371e1a689a51252371a802ca3f05b22842801c787120a22a45f74ad58e422b54259500187463a9a7ffc6c307221dea7fec1b7048e0a0a7fdc7010886184a7fcc3d307aa34aa7fbc3df07ba34aa3a1c7431bc934b60068d2c99fb33f43c4828b052a086230bc345089e112c77489290c2d3fd625d85f09fe71eb44d14d19969a2dbc3608d190b1d3fc64718fed96de2fbe38f862f08322fbc01a41cd84e207327f2c437019a1522661c4db198502165b78b4d010905060b1814103093f8e42f84229e1f06bc7004dbf920636fc7874f77954626145554ebf80be3afa755ceab1eee3fa27f0ca4915c228ca7efc8c1120d0dde5a686cb06ee31ea461c1c7118618227eec0e1006d3f562fe86cf1bdd3eee2f186129f6f381c26f88cf17c62f327d9ca45149227c45238b5d14453e862348bcc9f1b283c1998a269f130e3c16c837c962317945884f87867a0d044e84f7f8ab227426b0c1dd1ac13de62ac89ea9edf162448644b18ab227a21bbc39107260ddc2588cb29ed317ec01a4f65871e1f227b0cfd70f113d766f285fb0e3d2ede5db87889ea7060c2eb4f498afe1de2795caaf17f62ad2787cb4d18f50fe61fc85d681870d640614d2b801a34aa096c00f002204b2194c3d106513b1e0e48f429c331f6c40f82ba9bcb00d438fc5890a451a0e13e83b888eb2604531441393ee29ec53e8a2903be3d4a12bc03b006e1522093c2a9054a18b201ac589006a095c3b181270f4e104c3b880151bca109421484eb0bad049e12b87970ee21a0c01a876d04ae049c5f984250856106431785b10eb61eac38f866708e91c7e7bf859f0ac61a0438f8f59120a240c48388a9169a2344530862f14b6021449989b31cbe2a6238fc59f0e3d380e27c872297e716cc2da8010960f3d7452d4ac19582256c50c4ac192b6339c4ff46838f4e095e01a82570d0600542098de51e92104c2be8771002a37947c3807f1e1e175a4a6c07f1d8d1a0e01a80150826095c6f28e9884af1d8c3b88035024e1a0c21285b50b660044208842b0cfa1a1c0fa862d05461da42d8876d002e1ebc33e868703ea10642cf8f2b0c5e38cc7d28257129a2c1a341c035084a1da401a87710eda10ac208812708321eb47bf85b30b6a00442d8859f0c5e1a0c3318bf28d0718bc3418e0315820cb470c4bf38b3e16cc00887131aae2fca7acca5b17ae29727aaca251ea30cdc4f94f4b8aa6294a799c7ab18893c6e7eb87869dd710cc0304e9597ae1ba46394e27912e07ec0074e21848a06826fbcfdd140936de55a86e91579340e3658698806b1dc401a4ce3873a3cea5deca570d5e296a5cfc1a30bf12c2e00781f9112f3dbc0074747916a2d2a2bdca6b0aa629ea038c55314fd00d601a879f00e1080e2018a4280e300d40388bbd024e106431785890406199432f86671b1e00ac261876d1e3e1d1c2cf85b30b6a3e647db857b0f561c7e32f876d1eda199c3178f7f0e3e25f45cf8905115238844ad80d914291c7e3ad867b83fe0c8a2bdcc2b0eda3c7c2d985b51f6e167c7b6889701821eac58580791736068c7bf8eeb12f9080e01a87a7006a01c42c48bbd083218bc1018d8f0056130c3a387ab08eb1db47b08a5714c229642018e26840700d43d58bbd006a19ec10180350f5600d461580c100e21624486867b08f611d45de8127083218bc3ad8a630eda3db438f8c331fae15ec7ea8f1f0b3e16d43c38617120a22a45f18df70be228b41e08f68912f017c1a588970f5601d47bb830280e31624038488d8dde1862038c0350f5601c23a3c5b11e3d01c603880350ce619ac5de82038406298a2bdcc230af601fc2738ce280e300d43d580350ce219642ff8bbd024e01c43a3876d0ce21964293890d0192223468185c30b8239e422f854c911b19ac3388433111a13ae065807f09d63e4a446c4330a4e032403080c1121a196433586710ce617fc3178f790b3e1d6c7a8830314c62604139888d034207546aacd5514b51d1e3b68c2300fe13c42738527121a032474a407196b20d2c18380c701821db40388fef0e8e03d2038c76d0af601c461185471b6d35567508a589a073ecc2a54c7d8aaa275a5dec797006925d62a38437179925967d58a3a806b162401a474981ca386a206cfd30ef1080e51d820181b2283201ac7630069060651e8553147d044667c8786806b1da4100862f0eda04440c0866d0cae19bc01a87471f4a3ccc7d28913121a3cfc47188e911c21f0c5a688b5165a37dc7dd8203154228bc50b83c10819080e1018db107822b121d8c0d31945080e52389ff12ca28c201ac1110eda1d1c3b4820103021db4093862f0bfe19b432b866f086625d47d282030cda17fc21989750f5a19b41d889130bfe149c06280bd177a00d4081819f0e91040e1918103065525d67a78a5f121a244e7ef855d0aae2992101ca4b14063e840cc8a1c825b0034096418182221db43b4820104061d1c0c048a189ea117a3a3c5b11f26308c277854687fb1aac39941818862) (ReplayFast.packedGroup 6 0x29ac3278aa2a1cf3a3c3ac471b83ee1c6a872c1f5008208b2161c2c30cf207b40db822a99bb265c66e8992a1c7192c5004e8580ae3a12870ca9d17162a9a751c6751d45392e7a08e4b13a1437e0e2822a98e30d8c6384b37966e1d6257ec69715fa24d286ecab514360e3c52450c3a186291286dc2b307f9436655785db1539435e2268416a1ab286c3218a14a1a7286450d8c7b143d4346334822aa19f072467550cd8c6e18f453741a59ada069458650cb837e1812864c6330c7a29a2860c63721810c2e063830aa18f0b2c119827f0e9543161ae8e7ea187285c1c78aa6a183193c53550bf9db6189285eca9d143e2f7450250bb8c9e29a2322c645153542e655a8643153942de650825ca16b1b2c85a8a5b15fe295a85acab5155e37e454e50b3873e0b041ff50b18c92192c4fa50af83ea3c12856c1f50c5142ae5e287ce9bbf1c5c6ef445d88ba13ca850d09108a2142485050a989de105427950a786c2239a418c831001d429627a84f90c490a7e151829f0c4d0aa615282a90c4d428e5428a2114722c844f550a1890e08943ae509f94de1ba45364cf599ea2a7a239c4730bad1cfe39f822c99230174648445788ae105a84ec4f316ee10d4313509b855e1c8a84cc6e90d52176c7efc6971fbe1e2201cc039007618aa5d9cbb318f5425e22d8546a12b285416b8a2ca12718ac31282ad0e4513ce3158c0f0c4913be27984ef0c49424631384f70c55423e84089e8a11b178434c4b95972a29621dcd05b0771422e3c5908997661dea843c0d313ad421600b8cc8a107290c5228a4f1492100c526500ba01629ea840c9e113ca100c4ef5053a0a62962082c1050bad41fe31c83f2a0fb181c13f8602a0f728e461a8a2e99170d9c645447f923e11fa71bca171442287c71b8a1486b70d6c3ae493b927625ec4dd87dca0f324cc4b989b30fb941de26586e0a0eb074c5cd507381d20d5482e8cc6a0e30b1c0f98230a0df077c4f9506d97ce25f2835c0f11c3541a61b3875ca0cf0d843ae5051994628ea5acc67306be4142587cb0f16ee2d6281fd03f154627f43298a6a87e70fcc5e6506585ae2742831ca5918d6296a830ca5913e6296c0ef8ea0a0bf071430243b985020ee229dc0e90a7541765bb832697d32fa43c44d759aea1df282dc05d00b61b8282cc05b03922c0a82bc609006a18127ddc4411f7541561a98c8aa017402c53c4c35986a28da829cb9514ad32a616f8ca8a0a3071c81e8233045e0a7c103504f82ae316a826c35f1915412e4f98f85144941265d98956912b0034008800f1129411e16481c51c2932362898c8c9b7f1aac6df4deb9b2a37aa73ec3a91cf93e1631d8f84a0571c94815429d874a0a7248bcc39122d317e61c8c5e83331e0c0cc4c438c62310a70cc0891c313c7e2c48f1e9d93053c7644f1791be3c5a822c633129d011e172804683c317940f046fb8bc21bea759c3491d653be677c8108938b0b644e2502b8c1a40aa574c2d915d13a062658e809a0307fc6804cc3895a330a821c2e51f05244e3aa891280af0a0402b4e1586c638520f0c6f303c21852378c6f115b1410604c8f90a07f40fc3208639140140fe537863b13e93fa60e38fe8978b146c5e2503d838237c281dc6f90f9a240c3c448d59026235281cc55514a140de0b28184a06b0cc44eb5033942a036454f44eb89d63c7a68dcd1b174d3c967928ab6a0632ad43778abca05f2a643778a9ea05b132c3714f3d9e7a2a7a815cfd70dce2ac2776c00f1dd940a63d58a62a04f09dc13c830896cf2d9c3bc50258406293a786c00d1e19080e1018a48a04723dc3bd5021802a03ca80fca850df229f280ec32f1439406e0e28282a0331e6c52f501383921822807c1c71f7d3fd625c8ff4a01b13dc279841700f5400e0bf85d69f6707146754c0b9f66291452486e7148d230e1ab88c292db17844b6408d981602327f8c16702de04327f6ca570ef21adc52e4f079e0e152a7cdc35703720c2a7b7c3571f353c8e16483fe9e1b003c00888889adb3eac3bd4cb981c600da12bc25701c6152a621c8b511a21bcc04682890e652dee505833f13a92cfe6568cb88e8709f413c822888f703146154153818a054a0c7c76308f62af43a18ab71eba2a7c55488c50cfe082431785631e1a1d6459f8a2116f60cfc19989eb031e2a1479188b10d6e17644c5894b188623dc4548b6103520ba43a985330a3614645c486130f6a1bcc6b64c43937a310a791ca9f155217647f64b3f8e863d7433e88c508f63dbc4f58557167e2a12786c47b1eba2a7c7f88aa89cbf2b244868f0d1e7511ee3a18f5d0c5e158c791893313662a6454a8a9d0dde11ec3c389031cbe241a23dcf231eba1d0c33e88c5201a2a7454c89b3126618bc2b19003142a11ec4ef833f0eb2238c4748e5f969a234472f876d152d11ee0c1859f0b1211ea801cf231eba1d0c33e88c5167e29e47b7855713bd3c8e80687431eba231433e862f0ac6400c4db893715462a9c35b90132032285c80787871206241c5a688d10ef21dec259813f1e4540667ae8743200619f44628b3f1ede405e4f0855714f540562bf89070bae234427e8730a027167c59f8a7b0aae162480a89e0a02313f42eb50038e8617648088ab50dde400c3a19011201a3d74462867d0c5e167c2c48ff10eb2404c50f833f13d240560c1847b8bae)) (q (ReplayFast.packedGroup 6 0x156452b89f313ae2e4c0d28a0c81bf3114512829914aa1da43b88a6301be14d4298906d20a1037e512829914aa1dc451d82df0ed244d43b68a5b14c6037c81d860f10e50a6606f8a250a2e0a64531876b0ece28ec52d82df10e61f34307c5db14b2268452b42998a2e037c4388a251346258c49185a30c1e0dd43b78a5b11a624146c68c551ba6418c14c86fd0fbe251443990f913433c0c7c0494585c20b8c3dc84951949234e6228a250f86155c3ac89d70c5e154c5288e7114ae1a2c2ed89f310e62684387c2d71419183e2d187830a2e31145128a3b12fa32a448288370f8644cc3ac860f0c5e154c52c894514a23c0c38490f881bf311447189030eb218bc2ab855313ae29447388a570d1618cc4f98a59184e3234020844d08a200340bc80df11a61c3c0f88a630c4e1b9462c8dd30ee22952632cd091945009602080248297052c0c24b938c5e2e4a622cac31d52031c5128f51138327040e18ec4972719248628a568fdb031c472472b921a2b24263872a8627296431e8a63144a1d644708b2d10660c4c6ce878b1b1a1dbc2cf8a531476328c066854a8627296431e8a630eb223a445a8a25226a1dbc52d898506261fb2576c55913ad1fb631e86f90bc2226c4ba8a528e3706a40028dc905e604ec3f643e587c60f9438d800c931b43bc01c81f7159a10d40b78326928b28ec531874f12fa11d451291371209171e2e385c50019242e0178031133a257214cc78705321e2a451c6751725226e28b8d1a912b28e46e98a289123168c6e0913c80f719c446f84311bd212242e88d2480f30f94006407780f601e403b800c911f132429148898c963c3a42bc6b5072a1dea426c1990f1109b617b82f3027609b442647c1866e077c5aa469d97321c0426f8618825b1d443a6863f17d61e147e3401d91c220cc0ef833711d222d431f86150e9e0c6418a815d0bc618640ec8b570aa6034c06a8aef0f6200746b0403b84de08b2012c5130cf2121a00ccb6718ca2c52006cf3300190046062817f020d003e2878944801b003c0068011131a34ac3e0800f001a004444a80190d3a00ec0128e1b1db204b42ab888f11122244622875915da060c47188e91a5a04340838b6f16e622d41a780af018a376c42b82d7090a120c17b850f034606bc0308f0d0cb633ac6e18f8511352226008800f001a2434063857f0b2614a4451843115ae222242bc4190862242c44447c1988a003c008800d0076386c3e088570a9a2bb6008800f001a009470d8ed90aae1f1444747c1865a003c008800d004a386c1a087c1111d2256695800f0022003401d8e1b112a15348a34895912a34ac0078011001a00ec0128aed1a6e26340964d378a26120a576c00f00220034576888f0aae263476c4aed9b862bb40078011001a009470d85211e72041a576c4190022003c006890d11222bb4096866d0cf22224696833d035e34dc45588e922912bb60078f66912b34ac0078011001a00ec70d88950a9a04b244ac00f0022003401d8aec8d3b003c008800d00760094317869d1b862254695863d0c6e3bb244ac69d1b8618bc0078011001a00ec01287a7003218c431c8f0d1e5a2252576c02515d91a76006869d001e004401d862f0c5545263ac862f001e0044006803b004a2b3c31e8eed9dda2bb444a5147801e0044006803b004a04b42898661090d408e8118528a28b114c2a44c6d8b2231b206fc0bd01be041a156c2ad1b4d450e07380e3106200da8a0c54502e213ca73bd0a509e605c42a64e699cee18aa4bac75911e623a42cf88b512e900e6566845903ee197484890ef1cd200e462b8e6720d52d465a88758a27f0d5c8005023898e149a48ac915204544f64be913b8ede296a89cce8d1c3544de41b8bbea1f343e452d513588ea28ea899c475193935660768d590a9541761aa8ccf198e03a456884f507d24172898c9c51475009e02e805f004e004c0e8512f9dfa39e2896c1711cf1316662c8a3aa2573a9c030468f8d1e152a77ec07f02e214542a340a78a523bf405380152253152c450854c80e71ae4039512794722aa40ef899ca24b07240305123833632da890c1f7162510f621d843d15b5447e216852ca23b33d479e511b89de129288ccb83159a0f6421a4e1586c6010470a823082fb05f445e511795662a943628aaca22b11242414f6f818e14a448684c71edd063e3b4818ea22707d41628230a223020403e82c504622ddc1ff4f099d623c24030510fa0162a12886c1b903de08ba885cc5d03ee385a058c33f05ba02c2390cb6f1c0206a43908b4d0bb630345e08ff505d60e5c43987d319aa34ba884c0c91047016c762418983120a2413181e910460ae2883ca23137a2822797c5db0d523cbc5eb510599e6298a881c1c90c093bb60088eeca203197449850ff919a1cea44dc011001a003c44d50fd93e60d044eb4bbf977e0c5287dc03f0572209c43d50f98bb6295a87bc2750dc143d636b874a8e1f07c438743818242062c1c04e159c2a066c10350f394520ccc50850f194660ccc50d427184e2094a877c1f71e09438e327865113e924f62688ab321c62a62268c93d09a2280a85dc64515662a643248a6e8c8b42ec3228a70a177190c85d48019606071403041b3900206ca876c6671bbd43268648a6b0c922a52875cc9914ad43a63f28a56a15b19a485650cda19a) (q (ReplayFast.packedGroup 6 0x612653c5271d0a3a02646c6050c06072477547f59e061fd403b81c1207a181c2198c650c4a189c22d81fd03e207ec00680cb06e216ec7d7817b0a42175a632cb9b1c061c8c27b85468feb005c21587f498b327ac37489e297731e6c1b84b938cb62d1685284f295eb197473f47118e222a1a4d0cc39126526060f881a092eb1c54475c71700190f561ea800c91a7168c54147f59df6189480690928ebf189c84887228e7f27ac19c8a388e2728cc19c89e48e23190c54646ed8dd22aca166c663059a08aa375cee91db91a463468575899215d2346c357192e3ac489545758996148a29ac7a50db912a63bc85a3209111d60fb8663091d0ef6389871100190c4e6d38550855b11b4398429986a634ea076c349198d037e2918527085a032403040db988a036c52e80ed14a2037c51d876f0eca296c53082ad18420a642bf8a570ab62be2156c0df14761dc452a876f14b61dac53180ed14a2036c52e8c4511ee23c43e18b2d159e3d646e08a590b3e368a14cca61184206962bf8d2481bf289416f80ed14a2036c52e8c45034a29843b0875f14b6298c23a86e901be2fa45658acf1202075452b8a5913e62c4c4d08a52834b03b452880db14ba31140d28acb159e1d644808a5714b218bc4f989a114a62de42298b131dee0ab42a341a5944a0b7c0768a5101b629744d1892311c6037c5b78b4d14c636543b4876714aa296c2068ccd0afe160c2c0805510be34942118bb914ad03b606d8a5d188a28944d189631246193c0768a630ed21d7c3b5876714aa298451d8a5b11a60b7c355875911c623a45a688d11b2a10346b6857f0b06160448687d113ae0a6437586ed03490a6616f87310e6613fc63b81a5877a331456c40ed81b629743278c45144a268c4b189231c0a238c47488e101be2d344688b2d14761dbc3b2877114b633cc7ac8a6114aa1aac35687330b4e16a470687790ef6099474f40df9302036c52e89a312c6248c4708b2d1a7e296c3b0876d14c2134c52a40db988a289406f8a5301b603b452a87690eda1d8c3b88a6314b6298451d913505be40ec52c84a914a2234c89981d5034a316437286271cba18bc7248a56834b289462280df14a603b452a87690ee244d45318a3b05be1db452d876314c2036c81d8a59095229444828903105a1f0c5a681a481db036c06f8a53188a289414c8a610ec21d943af8a5b147644d453182df01da294418984a99a22114c33086e50c5607545f440ed944a0a64530876514760b7c3af8a63226a1d8452d80db01da0c4e52c8d9d0bc2329a076ca25053229843b28a3b0ebe298c06f8a53188a03b437287130e222b840068905106e328c0668b4881db0a64530875f14c61d9451d80df14a6311451283130d2a27cc6138663057e189c312800d03aa07c48998efb106e03b44828b4512f90c4e512829914c21d9451d875f14c6037c5298c4511c22cb44198c6512f90a663928c45144a268c4b1829914b61d9c3b78a63147644d416f84a914a20c4c469860d0e1244cc0ea8e5d14ae189c32486630eb227cc47081db165a057c43544a98532296c06f8a5309522fc452c44a9944a0a6452d876f14760b7c06d8c450952295c2ec8633189512a614c8d6714b50a6606f8c4509520a6447b87c30eb218bc529853514a2195431e855913e629644eb8c27057e1bfc07145358c5e14d452944a98d12158c06f8a53188a15fc29184190aea2944692842d084a295c25486af0d1a296447589a90b1d1a3658b8adf0cc2378c8a045758d121dd42b1857f0f321dcc2918419188a0c4c2ba8a570bb619243578af50eb115d606f8a530a4e02bc5128657057e15d48a085bb0a9a003484e8831184e0aa477d89f3018202a432a8a0d070e0b5c1c490b68aeb195c06f8a5301c62bb214cc0db188a28944d18963124630343be877914ae1a9c35a86b30532298c3b58a3b05be3eac59d89f31e22294432a875911c621c44398ccd0bd21a44658857485331a9c14c8f1114a10a663c180db01be294c62283130cae0afc2ac89d701c6167c2dd8299001a1a5461389f281c70afc2a3854b01c6039c4188efa8533238459688e310e21a3206dcc45053228ec3b2877114aa1dac06f8a630ede296c530897514a20c4c529874d0a3a147c5c982bf0e7e152c06d865513e6309c37fc5bb0019036e06f8a53188a1d3414c8a3b0ed6298c3b78a5b0eca29843b88a550a3a147c4ba8a5106262e4c39f854b0b3e1d4451289a312c61d6447988e10dca1bf437f8b2d1066189c0af81d50faa0c643fa855901b52e4e4d189630c5e198c32b875913e6295c47186af16de2d343bc85f3178e160c6e6473f988a0a6451d877114aa1dac06f8a630ede296c4ba8a510626294c51289a312c6248c15f91410a8e2e4c324865514ae27cc613800d01ce03b40228efb03e206ec313873f19d12e4e06687510eb22384596883302be1f8418c81d50c4e1b9477188f301da169c77d87df030e33524baca5312ea29646d28b170cc242948a049758df225d4475c62f0c6639c452b429985321e6453148d3988a20d441d8b4d16e623ac0d2c1a50eb10a6606f8a53188a289414c88e10c1f2cb44198c6512ad0a664c0875101be294c6228a250eb218bc685829914a214d67388a570c6629646d28b17057e450214ccb73169a06943d08a60834b18bc62286490caa) (ReplayFast.packedGroup 6 0x1dbc5568771151e29c41dd8ed5078e0f2455c86ab0dd2250c4c189c3030e392476687310b6e16ec27f800d1c4e1f7c125895f0b96068c0e08cd51406149c50e8945015e0cbc17b4ee39d9e16dc2dd800d0b96148c29384331a5a02a474980611db309041c34ecf8a8e152c22d8ece9dab167c2a3854b08b611647668ecf81563df47208527001a164473a82411d260e1a766c54708b6152c75c85230a4e10cc7648061019606fc6888e269d73164473a8e93037e09141c381691c4d39263b7876b156618bc3298a03037607c45cd875e96231dac3b288c508a61dbc3178afda126429456f43778dd20dda0ccc68915f904be3a78b1081831d540cc4077818201da091c12300ed04a6094807681df03bc03b40b9817201da05ec0bd00ed02ee05d8076815302a403b4095812a01da00ac015025d004e009812e81e7004c07940f5802603d207bc01301ed380e0dd8229045619d40224bc3959e1d6431f8a00896312c45394791818a16545e146cd8d9a19cc7018b1f0f22392483480a720aa1a3c2ca912f0a4d39263688b1f1fd61b343c887ab14a640e44eb47918ce639c2366ce6b0f561b3453086c7163e1db43cb8e490ede1eac7518e030da21a9c75c8e511d9a1e4275ccfa31d72168c50980d914811e4600985950a4e41742a38791029213a42eb4ecd8d8e1dbc3d58ea31c061a9c2cf8eb992ca42240884ea38f2e40a2724c7ab0f2e1b1c7018e490ede44d2724ca6319f2296450689f3144a0b5c1978e4888c3005c2304e6b8ce239c2728c5951a6d388e0e081a09c0b168c5294e03a2122c7a494c929134a01da639cd51056a31ca4afc1bb12bd376655c8d79943a2aec5258a3507820e3c8454d6b8d224402694cd7912092fce0638fbc975b24e41b0890d0ba6300a318c45909e10d561aa8ccf15a22eb44948630975b2b4422d8ccf02e641ca59ad09d2122429459a4b5b9dce0f643158b45166b0c8476a46319df6151462b435f82e64272095c7a70f3e1b746f2812a86a731ac4d88bcc82571e7c7b6812b0ed21d74196835f06ca0d4c71b907b05ae30ac38f8b35015e106488786310ee244c2318cf6d18662af45578a9d156a3e2c55386311e5e2eb429e87e6966b16242d89069166a35aa4d8c59f1361117669485f885472d6c512412b82561b943338d3b06a60d94196879f1bda0d9c3b48c2b0e3e16243d380af1aa6388c2be87710b3e429470185b50b622d1489a88ef03ea0a8c7c784771bb208b472881a31eb2241441682f7141904ae69d866708ba39ac5f9800d0c4e18940f8844d00ee04ac2c485b51c092fce2288629044a1424243445d97e61174735c1f51cd52fce6f683670b6216246b5445d8cce37b41b38c2b0e3e16246a98d8f0afa2fcc85285b508b931366268b78968f116431242ab941a0b5c5a34205855608125a3c9f3168e296a74fd05314c13a0684789ea9cef275c506833b13e52d6e81a8a0c96b319cc8348b5906be2d6a589c1f1162502b605680769a2f345c50a40eb949e0b64510403781d600da626c66508a62b7c27c84f097b72f6c4674bb387ee1d2a137c9ed19420cb464f833f0f4a28143d68a010f36281c06c89f1189a273c66389f7030603841c487710ede27e44ff8bb31b8103861ff8e7700b609bc1c387710f8e3adc070812e9cef3ae41914c4d87b60f4450380d913e12536626894d07d539a63748c529cbb39a43124e4983be2fa270dcbe517d516fe13b82ce8b7b16f42df800c9c0b148c611857c9bc713d40b8800c9a9f07dc3318e1718b9208e1a88d4e817f180c3028433085607140dd806100ee02fc411470da12218ac65b8f8f21091c2e385870d0019059e0b381650655376e2ec85df03d1107e3da841f0fa1376647b88f1106e2cb43c790a2991f1c546474dcd869a2e126e1c45b214a151a6d1c07f01020faa6bbca6f14e629a42018a6a96b72d6c022436786ce34ea6acc6ef1ba534de26585271a4234b605f80768e071c0c1e187889a571db473686a49997178c665448b88623a8a01dc1b70076122a675c44d090310942404cc593ca155c53f4ca9801a07ec126871705612fde2dd8d76973707ec5cd8626977311643face770a8d17f602f82451be60e1a278c54d2282151a18fc9131e8d00d601a84e50cae4164047d10900c100d601a89e71e0629c4884855d0996017c0e4808f063e14a430386090e3e0304278431f806a279c7818a710aba023c88484cb0392017c215831f191a329c13a8def01821fd403b81a103fa07c45dc431f885600d44f38f0314e2157404791090996072402f865d1ed20c7a047d1090996072402f876d0ede2c7c6759101011e181201acca90cb6197448991090996017c0e480350eda1dbc675808f885617f40608bf71ab20c1c1b88131011d17f603b82471989132e73a8ecc806b132c654865b1226197402f81c90c1200d4215831f8bfa23947d78f43060e0c243b9837104e62d0418f81a10e3917f602f80c10a4201dc662819f047e17f422d80cb1a370034688c5bb0a9634260b285d68bfb151c31685b91c05132e654865b122617ec2fe8ca70a461c7c0608e81099613c613a8cc500ee3bec20b8547094f13c42534cc5834207f4310854d1bb2151a654cf03122644246468b1f194e03043fa85b91682151c77d845b03823b3c303805f0a42032c2eb81650f36)))) (q (q (ReplayFast.packedGroup 6 0x417c265447d956629c43298a030c722a9485d862f1706044c01c84f7213510ee3178639154a194c50182871bbe10ec2a6854b0b763b6a21dc43b1dca42fa21dc07f0c623902143c1bb03e2181435081a0832b18bc0ca8aad050e2a047388abf162e2b7c5bc82e382e23b92143c62f1ce20a1a01bc037024602b2143c195155a1db454785a30ec22ae43c1862f00320dd45598a9b157e134435b8a5f046e28d46ec84a90d1a15fc5b44237869a442a0cac7830c5e00641ba8ab30d1208dc54081950b3e168c5478e7118561c7c2c48abf09a210b4212911b14be3c7c7c9857d0d1a11f47f787c51aa508de3178ab31ce22afc4088afc832b18bc0ca8a351ce218bc5598abf09a2442c1a68a5e832b2acc5eb89030d962d3448286e90c5e00644a1898313860b7c0ca8a8f0ec62ae43558287153638e46ca877b0bb634c457f83930ea608dc25790aa832b2f5c48281951ce22a6a0cac51705be36ba00cc94313062acc4e18a4b0eca1dac3b7877115722aec5568a8f0dd21aac00c8a810a2e37042d1890512062d343658617146a10ec317888314e239c454d8e390ef6176c6988aff0b06160412f8753092a1f4c17181950f71220e21d8a4b0ede2ab45598771151e1dac55d8019150237044828be30b461d9455c86ab0dd2118c6f090bb154a392418f8ab91c721e362bf85e98a4e348405e443b8f1a292c3b78aad15661dc4547876b157600645408dc1120e2344374876515721aac39885a31d2a185c51a8905175e10ec7818a710d5a13fc2f48a031b020ad423485a30a2e2ae44a189831386150c06b8ad90fa2160c71c45e994961dbc5568ab30ee22a3c3b58abb00322a046e0890711a21ba43c687650b4610ec7818a710d5a2ae435587310c2e28d44818b4d120a2ebc28b89431306270c32e88830aaa150c4f380d5218a287416b88571c721d4c66685830bd22baa441cf0308d229c23c6c617146a292c3b78aad15661dc4547876b157600645408dc1120a2f8c3b28aa5118a2fec21f8f8514e2280c34cc6751ce1185e525876f155a2acc3b88a8f0ed62aec00c8a811b82240c5a685a30eca2ae4355861714e21a6421d8f491a491a665598a4b0032185c538876b0eca18bc73888c509a2372c52f46178ede2ab43b88a8f0ed62aec5408dc1120e23444828be3175e168c28b876515721aac37484631bc22a9418f86170c5e194c50183512215185e39884690a86033475b8a5e82272a943178653180a18aa00cca4b022600645598b1114e242ec31c86530f1a2a9200cc113061a2acc525876515721dbc55686ab0ed62aec3748771151e260c4e1801914e2185c55288c512be1ccc39882b309fe297c34c857f18f2167c2d48547086e0fcc1458ba88d330f443b787650a46149c69084331d2635ec34c868511060d146a9838711ba43dc3024883864a0ffc07781491ebe273234cc3d11b9a0d344d280ee8c2f2acc525876515721dac55d876f155a006408986ab0dd2185c34c8a9b0dba1de42ed8b1511ee23e420c88a911a223042918e010e6634c42c88e7503460acc11a82831d26297a34cc76f0ee2129c52f83d11dc61a6462b8ecd0a4616dc75c478d8c1a1dbc3b58a03180a197401c83dd0ebd185e00c811314961d943b58ab30afe148c30b86990f5d13a606584e90b6e151a34cc76f0ee2129c3b583d11dc607f462b8ecd1d063bd42a290930bfe2c2a30bc57f0a4610642938a4b0eca2ae43b88a8f0b02160c3b78aad0d561dac55d86e91286270c54d895b0bb6220c45288ab16de2cb445d88f9119a1e3434c877b0e661cc41dd823504b60e2466082b309fa0e1c52f82e51a22050c00a80a91af6273200cc1131566292c3b28ab90ede2ab4355876b15761ba430b8a9b118a176c58b8adf08a6448468280f1008600642bf85230a4e16dc007842512f23fdc0068a5f04963d7c7498d53070d185e3b28ab90ede2ab43b58abb08623494294892d0afe297c63c859f199e152c2a380f10896185c4e680ee8227292c3b78aad0ed62aec3b28ab3146a044c4a28bd7120a2f8c588843b1e0639c455286751f0a280a21dcab908762a6a588c62f1ce22c424a2c11314961dac3b28ab30b3e2b7c55288c5179a0a1e3178e708227292c3b58abb146a2acc3b28ab90ede2ab435586e90ee22a3c4c18a7102262a944a28a9b2176176c21d859f0a8e11644418779176e2d9c47c83bb14be0f1c3f188d111823b3c40b87330d32061c14348838bb615fc2b3852315fe10647b988be88771ba479788831c55044e525876b157628d43b28ab90ede2ab435586e90ee22a3c4a18983138618e44af87330e621ab427f8bcd17ae3a84482890303ca078c5f188710d962fec846843b050e096c40d8819102a1f3c03787bb19aa160c0898572979b292c3b78aad0ed62aec3b28ab90d561dc4547859f0a8e10dc5e688b1169a1b2c76ac96d0ace1de24afc8cf11962f8c5968bfb13622f5a4a2ca4b0ed62aec559876f155a1ba44a28789120a20b451a8a5f0ede1dc4253895f0a8e116c7fc8ecd1dc5257e3b78771094e16dc2dd8ff9001a3b8c125895f03f6172c7138a031c46149c0d18a1d015e0cbc5cb494594961dac55d8a350ee21dbc5568ab30776297c76a8bd7120a240c483882d10e223444a28ee3094f11646908cb50a8e164425349459566292c3b2876b1576) (ReplayFast.packedGroup 6 0x6bc17b82d712e108464e2821114410aae88481fb008a0aac2a3854d0b6e16ec2e58db9001a149c73c834b17020ac434081ff0cf6341431642b183e63b441508229038606e4030842901dd0aae3cf87ab0f2e0d54155875d1772116c15885230a4e00ac17f807709862e6c68d42b197722e043cf91090f5607ec3cb857f0b12172c2c88e750a9600ac06681690a5201dc73d83e90bfa220c5318a2514c218c47f642ab8f3e44240fd80450f2e1d6c1558db90a521c7c291854b1cea05a416a8d4b07ce1a0484b84590c420034158807707ba2bfa1f3cea70e8607cc0f78f6285ab1c7c884854b02d21e7c3cb87ab1cf60fa41aa82b19cea1e7c3cb84590c4201dc2fe8afe855718bc3cf87ab03f61e5c20c8dad0822017c2c884c30992149c6f280770556167c2db85bb0a8a117c0068b0f0cce187431082d507ce1dbc12588971eda0ac40d183bb14ae17e44528b2d0f163a8a1f3c3e719521dca155d1090f56152c81b85d683f707ec1b09067121a2b2406385d30b96164478b8dad0a8d07ee3cf81050f2e07ec3d582ab1073199c1aace9f14c50aae08287970556220c7d48a63065f036410842ab83f6041434083550c5e10e45308839144a295c52889f3141a1adc197876f055520e63cb8a628557268c491896313e628346798a5b035e0b5c56a87e5107224520fdc7ab0f3e29843cb81050f561e7c3ae8e11087241a40fd8a57065a298c512864d14a2283415582d71346248c4b189f30ede06bc6798a5b122a380456a8839872e22945b78b2d119a342c7ac87310d5a0f1c4e442ab9baa29820fdc32d0872220c47791351f5207ec6b686b7206507ee47b8b4d105a23d46858a62820b10e43cb8c8b10721eac3cf8e1105561fd45dc845b128a04142bf85cb1cea152c0738cb9001a432c0df81fb0d4e389c61d91350dca298c5db8a60820b1e7c3ae8bb90fea116c19687ab0a4e041405780c5017a16ec26590cb037e1a9c7138a0d22622982082c1050a950aae3cf87ab0f2e38ac3b8903f14c21dbc5318a5914aa296c8258a2520c20aac4588565188120e664589390f561d6c5d880cd01d220e2498c275070d20e63cb8a630c5e196450685ed19f233644f98a2503be0cbc16b83191c9220e42cf88b51262151a715ce2b110539260888905106e0c648378a589c5708045314e258b061f4a379c6cb0ad625b2378c6f30de134161578fca928b21a4065488594161dbc32386b70e4a17b44cb89190f06344c68b8885198223346c04211942a286c35b8e251ada1eac50d8e25142a1adc3bd8393123e35b47ff87831c6e27b4323899712b2246450e8211128a284c26987591e7e34147c3421193da191c49c8a0f04221d6479f87cb1f0d084632386b7132e256448c88e311d2134c5b788d10a72284c6978e5b0972140421b85f90e7608442384e2591ee1f0c50a8a1b13da191c3c18e371c4a28743ac8f3f1f5a3e1c6ecc0e90f962c5c49c4daf91061eac1004d7991fe374a442cb6f1109120622584809ac70d2457b410b817a042a642c5831909352e0788b4886430c8431646ff8b6e1bfa65ac17902190a963ba82a48a17142c2434ca78cc2114c5e78b1701e20ef45a380ee968b15342a380e71689327622c845b2285311e1de874a98330e9c758842d0a590a9615287ad1ed92ef61eb83d900190a965de8a60833f0e7414e834507a22e141918169070e0a940cf8271174105a660c81690025306605581690029305e3e78073036217e2263c4c700552e665cc87011a95301670b832297db19740c74bcd86660b5c0af4bcb883236225afc7ad14750bae2ec8b6f169a21cc5b082eb0ef50d961b28d3a9643429c5d64b1185fe0724300852d9cea14b2585c605191a07240e08e5095ff1c7c73a8773037a091c0d04afd82de03d2575c5f903462f2a4c0cd010655257e2d58b5e928b114c72d4931886e186245dc68f0a51220e3d58a3a90232fb422985cd0a8d1f7668c90450fb91c8e2cf85451f821e1a351c65d2232382a20fcd0f0be617c40d4841e8d432c7c646458d8c0a32340e480c90a4e16742c687728c6323dc4788837165a2b844dc8e3c88fb06ec4c0443b9cea148a111c9bd1ac63e220cac6911261006600c90191575044e22987f480331e0c3178ab3032a29c485d86390ca62a94501843b00322e0c6028113221613dc65b83511f1e105460b869f0ebe426c732832a80332a0400c8375156628d416f83c108fa10dc1118aad0dd21e244828903106e2d343188763188e39fc862832d0762279a318c783150229c43b9855513ce18ae47286178b26031469086d9050f132c86580bc844728d43c18a810ec21db41438ab9151e145c2d18d8d120a20dc5d78543019a0c7c8628617143a35e47828bbf0d4e410c30282230f8911f600c83c105be1e0c540862b0c4a3bdc0ea86e517d22b841968905120639fc41b8b4d143a38f459080cd13ce11f430bc69f0d46181460c81c5017a3b1223ec01906ea424c623807f09de1d8c65a80bd0a4e02b42ce813088772acc0ca8a710ca6280c31c8aa521761e0c317843b08fa28d43fa8ab3155a1ba400c8ae112062d34482883707821e0c22d84590c2e3c1485781d503e2003464e8e41065a152c73f816d143a02b419880bd13cd185e3918e670c2e24c403b8ca68c2f1c8c733801906ea311c4728d2d0db2)) (q (ReplayFast.packedGroup 6 0x298c19780fd01fe1eb455b40ff81fe1a4c0ac82e51942336207fc693169a0e3c6a181590efa26f435380ff10822dcc16c8209024204e41c6858306fe2ba4196833f208629541dd818b13ae258c6638a53161a11ec52b4121969a05644de838f0efa12ec07f826b00420a1c42082d90f7a35b43fd887310060f144b18819024200141c04803969a0e3c3be80ff10823e247ab818b0ada0482349cd4302b2297a2f5cd010c4d05662f58d4301fa1eb4559412181fe2d344de826b071e1df425d828700421f5c40d87d310061ef43fd884105b206d45e08f91014604840348159114517ae3d68adb01fa25fc023881901fa2a344bf8375065e0b947928b4d137a0e3c3be84bb01fe09ac3538021050e21045b982d91a5e04f409c85eb15d21a4c0c58b0d153211ee23d8c2a961b09ac0108841169a2f042f78f9110e6206c28d85190f752b6e07e8d430f5a2acc4bf89e5008e20645a689bd071e1df425d80ff04d600841438b7305b20cfc6408d2e903303fc5a689bd04d60e3c3be84bb00420a1c56d8e24886b0ccc3d68a2481ff2dcc16c838f05f22d346b8877c81fb0a1c4208b73169a0e3c16c89bd0efa31ec67884bb1032160c07e8c1b05f2007c3de87d70fde206c07f843481fb20644208b4d071e0cbc3928c7b19e21df44de84bb050e160c01087d7103636b42b688050afe2dcc16c887301fa08240238c4119c920665a6838f0efa26f425d8cf1050e2dcc6a68b0d0042206419e8fe6903335345868b4d137a1adc1c7877d19e231ec42088189a9b2d346a189bd0d4e1adc1c7877d0afe2dcc16c8a8f153611ec29348199af204e45748dad0316353440c4d7980422d344de86b7071e1df425d8cf118f60a1c42082d90f7a1f5c6b687fb100a206c43981b51b5a028c0c58fd0961b2d341c7877d137a12ec6788c7b050e21045b982d918360be419f801f027a1ef43eb87ef103610d256dcb4d071e1df42c189bd09760a1c42082d91af236a2451c1971f110cbe3cc879b14ba2d341c787990f361df45b98adb065e0e3414382d9163626f425d8b0d04d61f5c40d87bd0fde0bd4057884118f61adc21a8559114536b61c782d906fe2ba414881969147295c5dd8a50865f0e3c3be857f137a1a9c1728ca1067e29744eb86b714ae0cbc4518f969b5335b44394adb9a8640624a1c98312862b6a6c7ce751b1135e62b68cd503162ba26b6c26b1dc203f21afd0a506bd350e7518d338f561e9c5b98b4d071e0b9452e89bd0efa1adc353857f14ae348469980d90ce6415430282a303762bfa699c2e5161a068c302867304010a1e14389a29a631e9c4e14287850e346e3d589c2850f268c026804900ca019c0258063050e41e45a689bd1a0b1adc5f6c7ad137d2b562a989a688f702bc17c81a320ad0a1e5a6838f15aa1df42bf89bd0d4e26bc3aa8cd9067a0cfc4c9898f17da348423d8287185533665a6838f0efa15fc5b98d3295ab2d344de86a71a8615fc7f98cd9134626fc044806700ca018c02680490116012c19e8333067e264c4cd898f1146269c32786a319a61e6c4e586ef15aa18c44d54cd996e60e3c6994c918aa626aa07ec5ef01f931362c18b50988340a4503833d157530ee29084c897632b7c58b817101e52e6e593873a9707180c83e86e08e9319ec3a48324891b177408e8cb11a1e123456c4b718f0e381452a4b498a1e10bc24446658cca3132167c2cf00be34aa59cc1bf00c12c3e06384c895ff02f42934ad59af21ce22e4c08100fa17221f2c3e51db92b0e303819b199127365cd800c93932a343748a8a938b02f408349718f561e5c88248f5a0562aa2453d031154d22162a3854d0b76408241cc6590c051d0e04081ed112d1cbe3748df88d2718c453f4681977a003479181f30e85193633488a68c6303a46a58ccf0d2616dc006459d8c7e18f431b89f314a229742188d25125a1b7c30581c51ce9165e2ab89d68a77155c52944c9860e07243978304886b02dc0029040875b19a45c143558dea169c479432f865a24342938d21158614ec05e42b1855238d43a542438b2e0eb42cb81c904860c22155c42b0c11090e2cb81c90b3a1b64290860884232c5c0738b930a8d049e48287c31ed502560e2822c8107090c352402783f60aac01385cb0b2216542a58547080e36a4294402785561e7c3d581fb008a1e5c2918527015e354c09384110056017402f8027192227347be854b0d1e2d242cf8edb012a199c14c90ed03ea0a8c7b6822d1b0a020c1c3888304223d644818b4d1ada2982108cabd138a288204ac523024e104429381fb055600ac02e89cd1efa1a3c5a48edb0f2e02542558dd71b1e1eac3268a630f5628343d58e770a96167c5a48b710a4e02bc3cf879704220ac41978fa88563149c057852308320dd43b782b0865f0cbc44142118f561e7c680832b07ba10d41538a6111061a9415289c4824f07ec15585270f3e1eac3cb85470a9a0f9c2db85bb029a003473c812709e20d52093c8391aa602bc73b86811aae049c38b909b070e29847b6821111050f9e3d989cd12f10b5655a8d31155d0ac67b682d505622a7455a8f2f155d0b564fd8a011e5e27fa158c797056226cc4b98933142a42545438a9719ea34d41cb8787120a240c4168ccd1a460bda158cac1114a22b44558b2d167223e43bc8935027e0ac44428a1a8563) (q (ReplayFast.packedGroup 6 0x39410b838b094239d434085092229128605d89930082319c0c1810f018a085c291438b842e3df40f7838b00c231b4287800f091219a44c4438b85923c6210bc42d084a01847be82c903de3c6205dc38b138602ec19e83370682265c4cd89a3131e085c4d585531032269c1adcc191ac5085e1c589c301760d044c789a3066e266c19e89970942027205dcff3042e018c032804b00ce012402680bb19a60e2c4e1863f041226fc3778d6f119e1f0c5e1421b8c7e1d6210bc9cb0f36268a0e9cb5711d22f0a0e7c4250a45066e2ac89a68187116444240bb8096019c02680650092018c0cd893b0112022c0e781a3017641e42ed80c31386192c0e989bf0d522b945b790fe83a7074c4e387a31345074e025804d00c601940338049017641e406189c30c96073c0d1819b1276022404384bd1c02265c45288ad165a204c67f821b065a0cdc1a081d51336268c4c783231632074c1dd83db1356272c69f8553137e3a344d340c38336012c026806300ca019c02480bb20f2073c0d180c3042e191c3d389be842f012c033804d00ca0124031893b0112022c67f880d101e2dbc4678e01138e1e744df89710d521cd2061c04b00ce0134032804900c6066c49d80bb20f2176c0e781a30112022c5da862f0cbe26fc4b886a917b61cd205dc1cf0346066c78189a70176270c32c80c3137e25c43298217176a33fa061cd3101773c0c4d38655039e068c45180bb13963c0c4d3833d066e0d044cb899b1346263c5c880e9192102ee78189a70caa073c0d1804b00ce0134032804900c6066c49d8089010e02ec4df86e91ade233c465880f165a33fc10d8d3f065a0cdc0ea83bb0646266a05dcf03134e19540e781a31146195c0e7832d067a0cdc1a089971336268c4c781c903821f1c06183bd10d21b543128bb30c060c1420880ba842f23546b741d38112021c67f821b065a0cdc0ea899b042e268a0e7c04b00ce0134032804900c6066c49d835b132e0e2c4e181cf138e12f40e989b2897b0cf40d7864b11122df467f41d38096019c02680650092018c0cd893b0716270c1ad8997067a073c4e381d3137e195c67486070096019c02680650092018c0cd893b0716270c1ad8997067a073c4e381d3137e12f421889a6897b156409c898e83a7022404586510d56074a0e7c38b13860d6c4cb833d039e18bc25e89bf0096019c02680650092018c0cd893b0eb2238459687950eca272c4cf86e91099073e0e789bf097b0cf40258067009a019402480630da641e40d7864b11450d6e586835b065a0cdc1a0899b1346263c18384a190320eac4d58eb3134d0d6e4d1835b103226ac1d589a708a60824063804315be2c5c00785bb1e9e39e21d5c55910050d6e3aa835b0c5e192c4d980350d2637c21adc19b06b6271c1d5830886b7012c033804d00ca0124031893b0eb2238c5a6830907122f043bd8c7b13661a9c67489be83370824250819b13460d6c25e48398112022c37287090e7226fa25ec9c3097a269c49c8559131e1ea61ac86018306300a25ec9c3022626ac40c8557131e0d6460c8af6842f2ef419141d3973624020cdc19b137e265c250838b1386073e19e86511202073c47481d511a226bc31341cf8112021c19e88448337066c0e78ced1365073e4cb89a30942123c0ea81d316ae23a40e7833d0d15074e0d78089010e085c19e8d30839f1ea44e1419b932e1284104806700ca018c02680490096068c46e860120f2073c0e9819b00be09fc25e89bf0e1234ac31444bd8976271c250808901161adc32384bd1386189c3728735119a350c3b7899e897f1b1c25f8d648c03082446e89970942180441c8d65137d20e64cb820911ba18040d184a1097a270c41c8ac30d3e189a300c1a30c02128425f89bf097a270c10487670ede40a406c899e897b0cf425e44bf8e121db435284bf1cda338225ec651097a2402451c759097b2c8c67f44bb8f4a268a250c761138e228c025804d00c601940338049097641e4104838b13860d0419b833d1346263c4cd89971cfa34143e3862f0112022c5d088f911a21cec4df866115b61b2449c84a109792e863bd83891ac5228e4518b0d8716270a10ac215138d26be3728d6e914712ec31782090112021c3aa89af11d22d5c66e821f19fe228c0ea81a313362b6c3438b0d1356155c40c8fbd131d2c36229862d0a9a2ba60788ee495b719844d385530ab226ac58c898e935f012c026806300ca019c02484bb0d1641e2451c4bb0c5e082466e8cff0346228c317830907121dbc3b3899f0eda1d844e582df135e271c1e087591a822d42171c4590c5a151c171854c91470c3431784bb0412337440c89ab018e263c2ac89a7162e44b456f48198aae200e063898e87570eac4d144bb8976196c32c89c30c5e200c4cb833d134e270c04480870aa626ac2a3854d0b763b943ac862d11d2075476f48038cb200d406384c90d270d644d1461f8c5a3b9419344a18c3e07f40ff80bb001a1284352876f1a1a374402f8f4e8977188421b865b134e195c32c862f138612ec1a08337067a263c4cd89971632324225dc9bf13860224043808b0d2a23a44688b570a721cec67f84710d4e33ea23dc96f1ba625aa1c6c6db05710e06090833d1d390dfe03b8526865f0d5c5d0426b9c9e2ada0acce7516d2018209cc6df0dae3faa090c32f01fe) (ReplayFast.packedGroup 6 0x238c4708121106625846e5890a8cff258c281898306660cfc4ae863112a119b60d7847a8c5700bc4bb85398b6e425a25dc1a3037607044aa895908f7140c4c18031005a195419e821d16461a52238c02f1e0625da1edc9730a06260c3258d9a859b140c4c180e9042f154c4b541d38a06155c4c140bb805e44844bb4087869a2632032c5b915bd00ce3348453168900be032896b006200bc281898303a625644b18089042e25cc3cd898b0dde00cc05d88b9116a0cb441d89070f121e1c1dd859f010e255457d89611c7a25745a18ed1134a0a1e0788f62810f0d0419b8086842f02244b187a50f36261c201898a842b15644a841d392c6074c3cd898a83a7140c4c1806512d6258c0e9832d067e0ccc4a8895d1afe25843d28987024222c40768033806200cc31b888c83a7258c05d80ed8f5a25fa05dc503130600c401986370dde351c567408792a203b44ae4065810e262c3cb8087131601944c1863703a5021e032808712de145c018802f0066168c2a18881116a2db44bd80bb130618dc31e863312fe259c6b38972817700cc043896f0a2e00bc2d18543175e2414297821508f50196043896f0a2e00c4017803300ca260c05d8543110222d430c87971316085637787a712fd066e6948d5880cb021c4b78517005e00cc2a9855712ce25440cd88b1116e22d43fe88e90a86168c4c5806512e6176410a8795130e2d343ac832d0ef621cc1c482e715ee256210ac2150f2a261a10ac9730d6e074e3cc897e80cb0194738419b80ca00c40198b891ce225ca043c087130e05de3d28962810f021c044c08b12fd021e28189830ed2262c20189731b42021a032c031006618bc04489730bb22e244588b6f00ca2fbc4b7406580ca260c01980310c5e02244b98b89116e1ff401785170a8602ee2d18ea2811301944c1866b12fe18bc018802f00661e5c81486ef0c3222dc3fe8f5d12de145c2d1854280cb18bc3068031005e00cc3aa818f12de145c0328973171222dc3fe85430b46262c033c79b12c501962ab89510aa6259c04489590cda19d4218806500cd022630687550aae254404483ab0cfe022e3d689628113155c4a8855312ce10c4564406780ce19d4043c55312cd019e4bf860d0eaa18bc4aa8685067a10c42ab89510f2218240198b1f12f63c4c5fd40658c5e068c0328ac912b101964aa8031005a0cf40e9821c80c71be41f984091fbd01360bb8e3b18e1012e1fb8231046607c474440499346346c025804d00c601940338049010e41e4044864301150226044808b9fe626fa044c21700960134031806500ce012404390790eb223a4468808901161cec35b84bb138d021e10b806700ca018c026804900963fcc4df80bb19a618dc04389bb159e23a44688d6f0dde1d9c4e540879fe626fc03180650096019c024804d0176334c31b808703aa022404586e7115e1b1205dc19b1fe626fc04381d507b6266c10b80bb132607d40f89101132e0b5c10a89a70c9e1d644708833063203342a989ab1b4e152a10acd8b03373fcc4df82150c9e269c0cd8f03136d08462298210842b1a9c7f989bf042e02240458b9b0eb1066e3538ff3137e085c044808b0c6e2e6c5674087842e02ec4c9808900ce0194031804d0092022c02586811346021c31786630cba26fc83c8acb11d223443d28214810f1cd44d5819b131e268c34080bb13262ee440188e311c22cb404389b31e0a18ac3728195138e265c143899f0ed61dbc4e587890f0e0eec7f9859f1d9e06ec6324087900623a429c86810e6a26ac0cd898f168a10dc36989a7010e022c32484710832189c1668b33138d0b3636989a70c9223a446888e316de02ec4c989a30336263c1b1868100ce0194031804d0092012c37288390f4624ec4df8e0103460b32401c9a30da6269c10b87590c9e2fb20cdc6d303351a064d1806300ca012c0338049009a1a0466947358da62b52121c2430a5610cc1d783088da71b4c4db8ff3137e1cd437287a31e0626ca3d1c2170c862b2c5938d6e8f3b190c35489488e6b02ec4c986d3136e19a431346d393461a0610b808901161eb44df8637159e23a446887390dde1e6c4e5465f838e0c0a25ecec50943031426543db87b6268a0a7c183069a19d46338041117a411c0728b4900c205340a79111001a142464d8f5287b70f6c4d584a10176264c2ab8553131e269c3c88675208e132a1edc06300ca012c0338049009a128405d8993069a263466986d3042e0eec1ed868113951286025804d00c60194033804920f202ec4c9834d097a1eb44df86d31356155c2a9898f134e197c4e3859309411b4e05d8993064a0c8c4d280f10d2707cc6d38f62897b012c026806300ca019c024821707760f6c4e584bd19a61a065988bec897b0f6c4e583bb00960134031806500ce012483c82170176264c77789bf097a1d6432f88e1138e2cb469f87611375197e10b8089011612f456586b71735191e1a386751cfd12f605d89930c8618dc4d986a3136d0eae06389c0842f268c19680bb1326085c4d584bd134e15644c7863113360ccc4cb83ab121a44242c88f08897b02ec4c984bd13360ccc19c89971ede263a25ec217135602ec4c984bd131e01043e544bd8176264c19f899707172dac3464217865a02ec4c9852f0aae154c4c789a71ede01040c18c67132e043c19980c51336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c73f43e3a24a3d3a03cc3e300f12116064901300c1136631f89f4841b0afc1de8e2f0019000e31b83e90bc21bbc10684d917ae000c45f86cb17c6233461744d98c6e24144838be311a230ba1f4c5e10dde3edc3c3890512062f8c365861309b225b2106c6370dde211442a8bd70006230436588f9119a1de44438730800718dc1f4884d02c2140c40484bb10de18ac377896d211a000c47b88f917c61f0c46889850eb21ccc1878191041a079a001c77b0ef204fc12f84af0ace0d6c001849690ab18dc4818907169a1b2c468877912da1cc4257803e908b18dc1f486ef10ee21ec42288270f0e23cc7508e95120608345a686cb05721dec12f908c909b18dc1f485e10dde1e245db83f316623f7c4828903120e12bc26c8be3169a1b2c46889850ef64234399873104be083423490fa908b178443084e302c216b41f9806308890fa62f086ef108a241c69f86db05220fa41fe48458dde234445a873305122612275c6ef11d223844688b2d0db61cca252ca0f137a28f21fdc58909d61294273807f0bae0fec73044eb8b1213aa310c9710c411b56040834d177a2e8a305c6d50c1506ae0d583950b3120ee0dc832e9073277c40ec55714f11e4e09f86f88e3b2ab450c833314611bb67478bfc8d6b0a943bc46b395762a7c78a8aa88c431bb455645798d6a1acc16643e99a0623321c2c86f07260152121cc9f1406407451a412388b61164310845b08b20fa438e909d0cb2197409180ef197213242948371086617fc7d7412388b20fa438e80ad070a048c29581470af204c2091c3e908b61164219812304851c767208fb487d3116c1f4462180ee0fa61f4800d16ee0a9c711424380c2072422c830706123d0c1218faf04e60a048808c8d20ae1964310861d173a34ac3b9871d0f26095c1b84123815a051409183090bfe427240cc66d0599204e27182cc891b176443f40498092250a016c02d00921232406c0491e41200e0248c168ffb00b40248d388de300b402486f0883f0124016841e8fc700b40248ba88fbb012401687dc80e70124039471b80921c6a3efc049005a348a21ec02d009210f200ec02d00920072390c049005a1c82136c04904d91f6e0248c1e8faf00b45e247b780921eda3eac04919811f4e0168e188b5f012401685ae86ef012401683768fa30124016886a8f9f00b40248cb08f7f00b45ec47bd805a012440e44d3809200b426944dd805a012426e47bb805a012465247b9805a33523dac0491bb91ec60248dea8f5300b43f1412f805a04ba3d1c04915dd1e460168d0e8eab00b40248cbe8e6b01240168cb28df3012469746e7805a012465546d3805a1eea005c02d00151a0601687b48cff00b43dc466d805a1ec2315c02d00922b62281c02d00921f7a271c049005a1f6a25dc02d00921efa253c02d00921f52037c02d009201ba23dc0490f7911c602487d680ab012402a43db80921f4a1adc0490fa10b3602487ce843b00b40248854842f012456e421593fa27ec2018a0083a71eac5124177a16233444fd41578d4a130469541378cc2044a076c32715fa0c8a06fce7501bd02ee5c68a4a813f3cc4554408b991e23aa044c63f1545019e024802d10820b7c57089570782328c60a815f09c632ac03780a1013e206c4398c5b0706097c68e403186fa0e0c09b8156805f1e6c83d402d805a0cb403389630a06260c0178977006225ac2ab8951030602244ac833d066625544ae8669117a07dc70b81028113140c4c1803112d6155c4a8802d00ce258c0638f6f12aa0cdc1ad895c806300b403389630a06260c25d89591cbe25441a0833912aa02ec4ae402d80ce11c4016897302ee261c4b186b701d900b604488e916ae022c4aa83db12b2238c5a68177130e00b44a88f49121900b6045895512e602244748b57005a00c428189830c9608740d183db12b2019c4b1802f12ee03e402181d312d6114c58b8adf001e16ec7588f4f1cf20c22045c06712c6140c4c1802f12ee19a4045897f042a25cc321847b12b23dbc4a882170aae25aa10bc067005e044c4bb421588e2019a044c0670a06260c01789770112022c4bf86431e0625ca044c5030eb2260a033c08912ce019c4ac821712aa08541668950842f140c4c1864f08f612ec10b447b8a06260c0bb898712c600bc3408976859b140c4c18177130e258c327833d070224044b088e11066242c1668eb680cf259c03389630d2224e410a87a912a1085628185591305019e4b385031306085c4b3808900ce262c23d8959042a259c04480671316129c1968503130611ec4ac910912c616442ac89510306031c6018f091271188e0e48c3b0c11129e281898302ee261c23d8959042a15fc56b84a712e508562818983121a0852253d10912c6140c017897709960e9c79d803488f7140c4c1862b005e25dc32787250cda25cc23d86e509761d6447988e10b3e20cc2a58547121611643118d4b094e03ba25dc50313060cf433f8954894f00bc4bb84bb112e18144b0865d01b111ee33689730c5600bc4bb87250da616c42dd800d08f642bc25380d90ede2582369c503130600bc4bb864f0a96151c22c847b1a96039c7a08ae7121511ee3368973005e25dc315872512c60034857895501b211ec4b081a31c4e0f4c771466d8a06260c0bb89870c9e258c01789770cda255433f86818eb2) (ReplayFast.packedGroup 6 0x2a245468561151e1d6432789cb0e21086e1e983d481eb03d44e1419f8d820d6a07ac19f01ea28ac2b08a8f13ba1e6c549833704362a24217875911c220cc1ba8ca30de603341ac81830e51067e3cd8a9313ba086c544842f05ca29043b78561151e0cdc3ac88e911a2238c5a68725125e2a2c4e486ab18f630841fe8949027e099425a87d481eb03d40cf8a4081eb158454789dd0f362a4c19b821b151210bc3ac88e1165a1c944fc87890f161b944e480f50b5a29dc4bf83d7177a3b9c6478bd106420c4a07ac7250f362a4c4ee8561151e086c54489f9066e10bc3ac88e1165a1e244e486e51aa20dd43fe852f0b7a3b7437586911dae1a341d583d9093e03d402f8e730d4910be3928561151e10bc38849f9877625fe76e85bc843727743cd8a930ac22a3c19b892f159e100c37786370f862a1c10d8a2b0b7a191c4618a6712fe2a2a10dc561151e1e6c54989dd066e2b3c4708b2d08062a1c66d821b148110be2b08a8f0ca2193c4fc8a6706ae10ba4eec7a51521270656f8b170a4e16ec73c46f3948220cc5968561151e1bcc16f8c14833f1dbc0cf45bd868a325c19b8561151e16f457b8dfb13ba27047af83e300ee2a1c5718a67084a148c2bf8ad713852b8e2b08559151d27062c889dd0ac2270454745bd868a158454783a71d6239d42de89dd1383148c216855914cd16f61d38e751d62060c0638c030a4a10b449c43378ac22a3c19685bd14aa27044fc8341066e277451580c7161e2fcc6fd827d00ea313a4e0c5bd14aa158454789c114560ce47b789dc938316f452a832d07561a342c88adb107606e40f783031382230c7018e23058a3a924e0c5bd0ac22a3c52a868d0b222b6c0f78c0115260eac4ee89c1151a2a1c2018a890aae15643758a771caa299a56dcae306fd0c06180852695ab17645cc87dc8b7b284c2b08a8f067e27741998a2b067a27e452a863114ee2b6c2b08a8f14aa0ccc515832d067a27e419f89dd0b7a048452083d118ba2a243d68a8d0c6e2d345b7814f15aa2a1c35b8ae58be61726176877a8b7b18c44818ae50b7a1e6c2e44ae58c6229dc2b08a8f15ca2a242a98a67029e1eb45438a8d08062b62572c63114ee158454781f715b62b760c180410cd205f4636896100c116f62cf85bd15261e1c3c583bb0f5a2a343778e0b151126466a2850285c32644170831484372bec4fc821b19c6277210dc561151e156410d8a6711c610c46928b4d2212132c2bf90cf18422a2a56dc55314cd2b663cd8a9295ab176434c8a869407193c4e5cf0314cd271e2f2867e93871eb454649c18f5a29524dfca870ed22a7a4ddc3870552094a078c65b08a603c407784272152105a4dbc1bb0cba38c24d9c7090e9526be0b88d089357148c293842d1a5a01824d3c041045a43940f8800d134702f40834195832a0d74754499f8c7a2fe24cdc7ab06a50bfe3ae80a70a520bfc30346178c2e149a46fcc37070d086e1a0821a9133238c07e84d314251bce4ee8a4106720ec41e082df19ae1ff22c3c0551132161a366c06f1049186e3cd8aa88a3b23844198b2d11c62d540eb806686a71dd43cb90290a3a1e9c74f88df14a21e5c8148a590f4e14743ba8e9f20aa036444187710ede296c52e89f30c76158436686ab19f2118c58383530c361cc2366c8b517c6241c45f8f1a8c373e84814451d8f4e289430d82d70f2e40a406c88830ee215843b7851c8c37289416b879720520b943ba87a714ba3a7c64586cd0546296c355851d0ac230ac3b880af2261147652d8cf914ba2964491861b0b461474529461b8d563c6c65e8e390de6240a28ec5e10b3e16a42d388bf0a8e2f8c3a984370c36147428f82168d9b19cc36680be932f025c18b4993a13a0aa41c3410d82f20394086498f9b5e40a24c6cbe3117d197e4b88bff0d6910be32f8c2d085e3ac24c5c3930e691e3e3cb90290a8e15342cf80cd184a1e3a0edc6f703b62fa2211c4230be921ee01f805510f5261e0b98b76930744241a584cb110e10ac75f490b837e432c13a81a091bf237c756890a93031eac530497f919e23dc1fe86ad184231ec132879292f7205c31548bf8d5622fc47b8ed492ef1604166497391ee3082185c359061505f6062817c92c7258c2c987a10ec21e94291841914ba295c57c8a5a92df2a7c5588af9156d25ae41c8cc515f229f42ab89e292cf34546e949639b2e1e947cb400b8e9e0b6c16e85f500163f8a4aec33d12b905f61b1817c8a171144285495d8c9606bc59b410b80820d444ae80611bfe10944b081ef1fba042a4b0c22f04ee08c24aec42d0a0a12224acc3511179255637b8c7292a31bd431548af8a4622bc293494398ee1eda485c671086212242e8852283cf140c40481e6820f05e471d810691d7448c30244bf8cae12fa461c8c308661a3246ac33507622f9c66f48b9830a383c3d748b787562eb2457d12f0d1d22b627a8e7a9147370c0f881f51b4e0034446ce410a950f9e00683dd1aa60f9c696814d04960e1a1f3c3e7080e260422f4889869607246fa4353919e232c5f18b2d06a5221e0778d7c910b3bf4347488186c22c3a437c6a914ad17162e28e5290d706e47df486990da18aa1aec0c706ba071c183460b8866182a320c54b1d92101a13dca650c8229ea04ac27b0129218602d90f504ee2c0a264c0c70692132242ac66f109b)) (q (ReplayFast.packedGroup 6 0x3a7a05fc07b0f2e40a46d580a7110602fc08282991a760d9c0e9913511de0cb4061876d025502fe03d8797205236ac053888320aa322c0e9913511de0a8c05f80c381ea36344828903106e34cc57989d0817f41540e98c8b0ce636ac3ba879720521c7c6d08433008a1db44b88be903aa0fb405f407b80f6030c07a407b93e62974091807b0f2e40a405388831eba050c52980d9141a22048848b8113ae1a840e988d514b5050e7ae875d0e3e10cc2c48d211856029c0fd85b10eda0fea061c07b14a2048c0538dab0eea1e5c81485630286294c06187728287029c4418201110231f2091c07b0f2e40a40538883004e294c5288201175a31f203dcdab0eea1e5c814807b02460cb40a1412380f636ac3ba87972052048c0a1c8e71d3d048e09180a711061e5c814834b06c2074c21c814314a627cc4eb88d50762296c41b89051122052e3b680f48287048c6f4807b1b561dd43cb902910223a7a091c797014e263a082cdab0eea1e5c1a98e3680f736ac03d8f030245030e3d3802703f6030c88484cb00be13a408286a1219e1964457875b1875041688484cb0392352c1a58b81136a3f540a589830c46091c0d085d703f21bfa061c0a711061e5c1009028814f029c061899b1b55029e06187971b5640a43ba87ab141a04140538881116e0d843ae86771d3d04166d587ab141a1dd43cb902901861e9c8268e9e814f1eac4eb8a0d018629640538a530f2e40a418e876f03a627cc0ef877101ea168c2aa8d5514a218d403d8a5681e7067413840d392f608e2054c27b13ed029e3d387ab0186029c3cb8dab20a640a2053c0a7002e10ac05488811916332433881048153029c21580c3125a14a43d98e6b05fe348473a875b1d7d029e061831d01a639ac0538b59175a44a4079807f02e2117c2a340a781a639ac061831d0152029c347888501e502a60698143037e38841228e6b0152030c18e8c8b040a0e1c1408605020b19ac08241438996034c061831d1cd6016c496868f110a3fac07940d381a63df4293859501a63df481180611d8e030c3b289810f56048e1a98a0c81a7030c2a5854d09ea1bec22f40a98186034c05480ab177622ea069c1430ee205a4009816d0a95030e3b880f5063a074c3cb90290ede1e9c4b88dab01a6030c0918f030cb21eac4da832d06d2041421c870d16e227740ea89050afe16042c1882d106e149c0578a530a2e283416b899d16360bdc3a989f314b603542f387de8247265c3b8879720521dbc3d3897101a6030c3d58b71087224144548a0d13e643a452d40d38ede1e7c4c0812301a60d963b880f482471a9c15286591615034e3cb90290f561e7c3d3876f12e22604172837501a63d644818b4d1c7216042c181230cb226d45858b110c0e10cc370877b04b2248c3ea41238f2e40a41ba876f01860b943cf89810f4e1eac4b880d31eb2240c5a6890711a238e42c0858314b6295c5e089f3124629748758d810fa9034e3cb90290f5618342cf85a31b4a1eac52987a7063a030c590854b0a8e009c88487f10cb2132c0918b0b074624c2061cded06ca1e7c06986650cce0d9c3b7831d008a1e9c01380c3114602fc2ba83ed812a1b82069c79f06ce0c7415186670ede074c3cb87a7205225c43b88b71120a20dc0698f03017e011482d84cb012a075438784f881a70c743cb90290ede1e9c4b8877116e2240c5a6879f13020a943bd83890d6a15fc4828baf106e03d41b382a30cce074c29385231aa6294c28b85a301a639841f684110c4a13b427940d380fe01f4849875f086e07542a184f901a641921f6c66707da02044c943ed8f4e1e5c333876f063a1d7c00683ed03e242844dd805f0055103e207867e89f30c648438a5289db13e427685d6863b1dc43cb831c877302f4084431d863a36aa0a3c76f1e35050e0a181470a4d0c7607a87ab0cbe222452b87ab0eea1e9c14c90291e0619644da8e1117021dbc485870d03fe07f418e8ac308560ee4293857f13ba29721dccd53077234b434186048773321c1dc83868d072374341838693bb296c52985a318f1242e32c8b811e0638446a5853917721fd459a83e71a023b14195890b01dd22263d5835313ba28341a588891cea34dc76180c90995222602f888893bb1eac52b865f8f5603d4814876f0cbe1e9c5ca465f8bda1eac81482990f4e32644cb8a5312e217b415285a31ba6197c48289030afe22a45a685230ef610641c48aeb1581265e3d38665004d206623485428f47220c5254495a0522aea248c49509222062379c7a305ba1bca04dc09b132d1b9e5b182df00ce001437342218ca208824e5c57f1219272616e867e938706bc67e49ab9b9e00c24bfc1f7191e2ef470544458c2a18642f18444925f0a543f14899878e3822394c345064503f607e8c1c8bcb18642f281e6839f073c4d54711839e0dfa2e6c5cd0e951bee2e58d2481eb03d452a46f38a3621ca2dec6bd1c0d15861a78748885f017426543d580be132a10bcca319ae033c10b433785ae305207ac0f513850c8631f86fb0bc22e645a58db118d60c4e0b087e281eb27743cd8a93064203d4497831311321dbc520432181ea284c5458ad90626238c5a68cf118f60e5c54586ab0ac22a3c19b8725125e0c4c4e4800311c623a45448b4d11a23084406879d0e62280c54343138ac22a3c19b8725159e) (q (ReplayFast.packedGroup 6 0xec22dfc67b20d60c922dccccf0cb2149c6a58d210a8e398474b845e87cf1e842d885b70dfe16ec2dc86590a4e148c69085150cd625e40fc84a3112e07041f3416b95fe0c7a07ac4a30b6a15f407a8e1d02d60caa286c3bd1b7a38bc006850d0b7e1d2a3b9cd4b0ee51e7600683bd1aad1dce32b820c8edb0054055421f807a0cd410f47638f5a0ec23afc3310545105620a8d688e4f16c42a5468f87621eb41c687a506a519ae56888a1199d19160fb875e81a70a4406946038856180a2e3c65d20bd170e1a28c971d960f8a2e0c5c30b82003219dc33b054515b63dc83da8ac715b471644f794ba21bc52d44b789920c7a224d0e314021954537438d86de1aac1b042c788da1e7215ec79b14190a1e2a98d25141d07462e38286836f0b9419f868f024227a20c7c661180903de0fe8c04804b1ccc25b87388023294c1d885571e06144c4eb802500820eac244842d020e39d4030817f002203144ac85d702e2378c07b82c703a21db2083c02508a201042898ceb0596269c13f81b70e9602f408383bc821b28343118ca1067e275c0c78623194219ac506833f13ae0434196852f0aa6294433c8041004a144c4cc84f708922624863810b1cea400a086ca0d067e275c6508623021a063e32f8a52821b3e04506833f13ae3284311866b065a0af40c7810d14a61bfc667410d8082043400685630c8a10c41c646a991b22f946ac46458a2e01ec2188a630e363a7a2b1c509091219d41c685170b12148a1c6ca5914ae176452e838d14c61dac3ca8a3b14c2401c35b83f391e226f21c6ca5914ae176452e8e9f11b222c4656876514750af63118a0d067e275c1968ca1008204343358a5d086e2b445298533071a120c3938509001a0fcc3b382bc871b19ac52c843114ae176420c8a0d14ba0e345f088a5115623e48038a3b0eca29843f482e70ef50e3652e86b70d52366453042bd8c8a298a08dc38d057900b608d802c80030b6c00040e187a2038214bc6b3052d065632e819480071aac00144a38ac61dca009c563002500562b180148263158c25141258ac604c207ac12501e9170e2e180f48b6b16d407a45b38b6603d22d8c5b101e9162e2c580f48b13162407a45c18b8203d224ec49d01e91c6e3b180f4883f005c22c8e5c8003000438d433786660cda0edc3c703b50fd600b88ea80970fd4025434f9872107a070c34f01c10a5e86c8296832b21340ca47978722262a23fc37508fd12c625883528f1f42f41a947758cee254a3b8c66f10011db633490e48ed300843ed43d787ae38ca2b0cbbd0ac1142e330850a87cb19a41f242378cd208da3a1c07d0e851d761a3910c8eb7197488c471f87a642ca333c3510ccd1c7641c82388b37166c5b4470fa02e09ea386c6d122051bee86a82fe8da743cc18e46b3a1720d4a347cb7b0f451a1e7c6834a8d0b3f3c11c46839f3e12522bdc57b04f519f66f383528cef2f2424a4671958a0d9a246cac705fd036e06d83b084df09bc1094427884e1c9a0c7c6231942283419f89d714ba197c52981f3008219ac52c8637065a3b045318cf906460eec1508c510462063c33a80f5091a295a322c5230b263a7a1f9cca10c4607cc506833f13ae19c421b83f30c8a294a1f9c66b14b218dc52d8bfb116a241c4588ca10c4607cc142832d1d8219ac52c8a5b0bc22834311830d07e519c63358a5914b617841428637141a0cfc4eb8ca10c460c341968ad114a619dc5fd88b1116a241c33883f394c60fcc6358db302c214c465687e28cef19ac52c86370c463284506833f13ae2b445298a5b050a19ac52c892304120c34196867114c614dc75084410a6614dc65e82dd05b619ce3698dfc8ce307cc760466b941a0cfc4eb8ca10c460cb4326866b14a11936020810d0c9919ae19686231942283419f89d70cce3d2a326c1f700821932333c0e91d69199674389870c8915f62be80f48c9b19a475a864d20e244e2326c1f70c9a25846c28c5c8cbf333c37f81f30c8919667888431125a1b7a322c0e906a20c9a31ac6370c2903fe4ab80ff1205009e013871c8c47009c7c14243804e090a303c0271279179e01386b28b1f009c45c40bb804e02ea024c027009115760138d5e8033009c00c454d804e42ea18fc027063d00d6013803489f3009c88b44f5804e1912268c02709a1063e013818e89e7009c46244c7804e2fd225dc0271f6110e60138fa487f7009c79443ed804e3a6a1b8c02706e10dce01383728763009c52f436f804e2ab21b6c02706d90dae013836a86d3009c1b74367804e28d21b0c02715650d4e0138ab88697009c538431d804e2a0217fc02714390a8e01389e68533009c342427b804e2a92138c0270cf908e60138a9a8417009c3434205804e2afa100c5230832163a0fdc07706fe131c29441d3804e3aa452f419d804e2f8c3e18759222d06263cd8a6082d3057410e414389762322095c1d5049d048e01387ae820b009c2ae40c38712068c7a640bf9b221a92053c20b0311009e3d58026805b177c016407b8ed203d2013c7a7014e220c6d58797205201ec05f80c3004e415464581d3226a23bc1518a531a1634cc506402780f602fc06180a70f2e041414c8d3b0cce074c89a88ef065a294c013845316f21b943c740c39b561dd43cb8ded16ca4134013910e817f36ac3ba8797205201ec05f904d1bda) (ReplayFast.packedGroup 6 0x90c1048155026605cc1c4877b11ee23c441b8b2d07861b3c58f8e93028a1e8c1e082230f16354466d8b630b3e140c0ba8809019a373c18d43c3902219d434186a706a605cc1c4877b11e22cb41408057005e0bfc19882a30c46060c1b080270dc22f5c2628c8882e7188c121802f02120bfc19882a310221a0c1b0867506a604cc0c1832d1e4605cc58f83c283db32245eb41738c460cb401782ff06620a8c0c182430212204434183610cea0d4c09983ff056607b482d413382aa0b5c35383bb043605cc3d18121071e26f478082231206422c47b8d3f0f122d8c6a88cdb105a0dbc37284a70c5609ec58f87fb102e01340998197063a0be42d18cee886b131406541098c461e6c3418801005e090c31181091c960ccc87887a5143e09cc58f80270d32000c3438a1707e314e4721427380b63faa084c6831002020401782430c460cb417f8331054609cc58f802707e209ec58f86210db20d4c0c183610d4e1a641a58639099615d416481090bf602e4291857f176d042613d818300be0b2486f80b9021207542cf8ea087e31a0c4008b1f0c421b641a98623005e0bfc19882a303061a9c121832d0cba0fc402f82c921be02e40f8878d176d0fc658f86d910020f0e0309077111d09ce02d82728337168c28b843f033509ce01782ff066212f415142078cba116c5a241ed86c21a9c3b7814b0d3e00643d183c102420e3c481908b170e36342cf827b009a0c72084c1831c2a09ec1a586390dde1e2480a8bb681730eec1e083ff1d261e8a017c367005e11e4519402f8c4602e408481ed0f121b94377802f145d013632e8b471e0a07c412b402f805e01341b38e4b048642bc10341ed8cea28dc1b38e4b0c46060c026802f14120cb44818121144612f438f8207145e000c0f641098c461e9451b83bb0e4a04241b38e4b0c46060c0178a0904860cb43cd84bd0d06017c7918e930502288c2e3812112063cda084c3671c96188c0c18a37077601343438725005e17b4504833f04860824196859f02c2154c369879b0d0612f412c805f038a3c8c1c48e93050209cc4778a230b8e0aac1e18a2f0006009c7d982f10afe16242908c110b4e042447b88f100de129c65c882d107e201440d87ef030e06d47c88db505f10bc62eb80cb09ce13b435240a5873e0e84265402f809a0d9c72582430c460cb4017848b1022060c05283bb07fe1e94162907b040f081c33840a58c461e941b38e4b0c46060c24590f110221a0c017804d0d0e1a143248a09065a28dc83d86b7014a1e2c8458671120a241c176838f115223442fc8a230a7211b410d889d0e7502961b3848b21e21a1451b86b7009a1a1c3248a09123a02944818b4d220e1c840f6c76f004d02961b3848b21e21a1451b86b710221a0c5048d3f004e02940ad8f01022b1dbc51140a586ce122c87888110d061e2437b8b63141201343438685146e1adc08a891d0486082427180a5119a2d342a981ed0ef21ff41cb8976822b0d9c324825909660e540d888f708ba22a441684190be61d3c73a80dd9b120be2052c7890dee2d8c28187f309c6207c31586b70c920cfc08d873b0a020d6c1cb877b11ee23ec45485530ffa037423685f108ba1d343a7879105e20454052402f86ce28240178435146500be31187a50c4600bc026872504e20d9c1c486870d0a192451b81ed11ee23e445488d10f361a0c1f8802709f61ba41fbc46d11f90fc6392804d0c460d9c343838903da154c3698e4b0f361a0c29c88f1165a28dc121846107e2032c3b783b687e314e41fc8bf70dfe0fdc1f881f50e3232a47798723017a3aea230c0571cea09cc2e585470c3a055a017c62308c2122c01786758f4a188a245c36708f310d450444618d0a0d9c1218623065a118416281f50456068c01487ad21e2188c1218389009a1a1c1b386490f4a0fc451b8c290d6e1b9422e846d18c11186026868706ce392c2a982318da6081e37f85391e0d07b66038a36821f1ba4399404d86ce392c311804d01731e6c51c404d86ce02e428488010486010431187c5065a1e0c026810f0066039c517800d058a08c2087c783009a20041218623065a1e940208183021e1f140f6820720f619d4213822f03763df2103c0410f8a060c4ca817115b907b61218041065a188c0c183670172143c087847912c23aba026c2430c460cb41b3880101721e9428480410f8a060c0f6800d01ce01342438461040d013612180410c461f141b380b90a120cb40c188010f4a07b4006848b0cd207c424284250099122e12180410c461f14196818310021e9424581ed808201f40fa81ed132a41ec4408cb88173392c40082430082188c3e28183065a204434180b910de01f40fa81ed132a28bc65c87a5186a2206225842690df01043e2818310de05c437f899490df01040c1810f10de1e94243848b840e122c83d44878306010401981f1089a01344ca40b980821f1405c8a2f0cd2444c2438de315b920463cd8622817301040c1810f04620b243d28c350cea2d24243822f091201840dd8411017108c61188675102121be0208f530a42120a408c7a5186920063d686228c7718ec31b82128fbf162469247db95461aac55347b385ca0cf413740fd955603f452347af863a0cfc4ed47ab91ea2ada335c66b06a51e9e877909b00711e7e03b91091c4608fc265466b8f4a)))) (q (q (ReplayFast.packedGroup 6 0x200404986751c6d024e02b80930172088e7f58060817310bc049c243005e0ccc15e80810712012402b8623065a0b240e282830126009c7fe8249055602f40c183ff054e0fbc0b78eba812700bc19982bd144220048788a17000602e2040c22301260204121802f06660af451080570c460cb40c187ad1a2a091c020817d18ce00cc025c99502e205bc636806100963c8a123c243005e0ccc15e8a210c46020411187ad1a26345402b86870aa61b4c29c8ddf0211088e31187ad01261a14040802f0666246412182bd1442188c8788d131a2a1bdc37a86690d0e1e9450f86b70ef623dc4788b2d107e154c3b788ef14160f0462d895702b7056c31587fd023a15bc3c8875282131bfc78340938102090c0178333057a2884049866f0cba3452049c081005e0ccc12182bd1442012402b8603187e02f44008d150b8e3b12040c757100243c433a8243005e0ccc15e8a1f00ae188c196818301260204343804118ce34943428e370d6e00cc630899509fa26ba040c32d0c46090c01783330cea287c02b81830126200487884630aa61b4c08486ff04e60202049c2bd144239d416480928213015c31181830092175c27e8c610d6e2ca434284bd1a42149c02f80bd048e0bc2049c57f1cea1f240498a0b07760e7c1ff408180ae188c0c1802f06660af45108675143e0cb4040857f1cea1f2438f8a0a810300bc19982bd144219d450f85530da6118c02b862303062004878832d0102017c25e86850d6e1dec06ecc6111e213f4065cb2d16a6175a040c2850102246403080cb04b21c7c2eb88ef1416167c2d883c112ae1f2484585830b02240c1668841102a316c1be82610ac502e633a8a1e811717c42fc85df04d21da2024c62300ae1eb40244057805e392c3af82fe8093042431185350c46090c02b881100921a0c084808b06960bfc342802f01ba106423687a509e60d4c297854d06c203e43538209065a02e429c855f0e9a10d444581b3104e2334481873b0446046c12c902c81bb0424045868501ba1d342ec828104f50b8e5b782e287a7241448188a905c72d342e485f88503012440886830212022c17f8685005e090c311832d01731e941a981830d1202e41b040dd8092204408480570a9a022c01782ff05ae0d8434286a70486188c19681830f4a0d4c27987e70a7210d406e42238a72060c5fb85d70a4a00342cf82c503ea1e2c17183bb195202f206ec74d0be22c54455857f11f22fdc113877b001a1e8c1c482c504360ffa05cc539017215d437140b98d4e096402f82c905020ffc05c821b0f4604841c782271e02088c481908b11ee38345b1815b108e25ec11d40b389fe1bd4604895e8093188c04588110d06090c104802f02121a1417f8057063a1e942a6834b05ae0d845bf86a706a61b7420183b907a62cb4419887d18aa257c70684e30a0618ac40f880901660bb40d481b10ef607a408d88f711f2318c468873b01ba1d4c28c851b009103763a6879101aa0c6c3c2881881670d844af84e3103e18ac1a9854d06962dfc35380b308ba17e41ca839716de046c1ad88cd0a021cea059c4e311260d4c2a6834b0d4e1064210841d0166013c2c280dc8167138c5bf82cd072e1dec47b88a9105a17cc17c85df16fe138c02480b30599037635383530ef223dc4168259072a40b406e43d3914a23c425987790ef60bb42fc84210f250f0e37b82b887730d4c1b08b7f074216042c183b9114a23c446584b30ef60bb42fc83f70dee1edc236873a8773168c28b8b2d10fa363462a895f18260c442718543059a119c1ca81b108b90e861a984a906631dbc3d140578c461e6c121808b0212188c19687a500ae13ca13fc5d90dde32ea0d9cb6f169a2b92045c109005e188c121832d06660af404586751c6e015e01980410306319c4ca8ff102e206cc02b8f23205906ce33485d70096143c79186e2811719d4196862304860424878802f06660af45108a1f0df6060c13f83311c6e1b7404587870f122b842cf83bb1416175c26286e31d263c8a045c02f0666188c12186a702121a1c50f8903120e2d3446885530e621b4c27e853903662fdc607808a86631a9c2bf8057205a2edc1dd8f2284ff188c01783330486042415e8687143e060c71b86dd065a1b942a986d30a7210d40d988f1165a0cc402b902d04fe09d479185cb0a8e152c22c816f19722ddc0d04331857a28842eb859f12ae07b63b78a0a836714e435387790afe2fdc00681f51de6375c291414584ca1edc08d8bc7084220842ef81b30bf104ce02088bd18e226dc7be844d084d042631187ad048600bc0998333028a009c72581090c460cb487887a503060af45108a1f20b6000c50b865d09960b2414090df20fa0ffc0f8842b16ee05bc1dc41458266392c1398b1e8267188c3d6867506a620441b08683005e0bfc19882a302121a9c1218623065a060c099800d058a05cc48181ed07fe0eec0a241ed865a188c35382ff0cea20441a9802f06620a8c0c181090266003412182c502e6240c1b0868303da1e8c1e0814483db204433a86830d4e0d4c02b832d0c460bfc01783310546060c0848133001a090c162817312060d841d08e93163e13140f6802682e72d34090877b0f460e241e983fe828b1e2437286ef215e09ea099c02f05fe0cc41518623030619d41a9881106c21a0c16b81090d4e) (ReplayFast.packedGroup 6 0x7f40818da321362f447cc86268543164c2918419024e1d84086896a847f0ec415080db0b261d9418f8d2111ca185c29180bd018a17fc21983ed0996068411f810307d605e44a642a18b26148c20c871b0ec20a8448281b314c50a864548f8107f5090e1218d8d166229ea144ca2112ce2842099cc3302650a0e7b5871d0c863312140c0d3160109ce0d68c5e84c7181c1f2820484c33ddc55b425793b636344f54243956e363453f422b9ef229d2093c7810ec2049a0f9c9a90bf1049e3ca87ed024e23920b8c633153d049e06481f30456166c03085930e2206f43b281271a96395400681f9047e0682093c7a102e20ec40f98d970b26148c20c896f138244d410281271ec108ae1d8817112c507ce2c987610f2a07cc3b280db1ac60ec40b887a111ca08ac0648d4b0a46061420c877f045e175c2cf86ff048608cc4b742439fd234842c6879f00ee07f414c423398623d62117c4c309d108ae317854d109a11220f9c0db1ac60c7a0d9ca5b14a6370452e417391c62dbc4924125818e447a056c1b902e5017602e886b0a5610a40778929015a3ee409241718fda08ac2c983010466017402f832d02e20ec487e8159008a08ac3d08d870996011413881b3045e07cc169422b8b2608cc1d88171065a358c181822b21f908ce1d88171065a0ebc6b183050606032403081c321f908ae0dc8ada83670114138823281db07bc076418795b601820b9c1ef134a0c9c114816f05420faa0b8c7ed03a5056e45487c30ea617cc1748758816f07f4076409b813602da099ca5709ee17c203fc07f1159047e3a8837b0ae5037684d8fc28197154c51e4069873a0e1c009836480af08a411586790089012e70980768093168c07f40278c461eb40134029824238fa013c029004e204424a4027805219d401380570486188c1968783009213cc019c17d006619a402081830096319a024c0270d32090a013c6230f4a009a017cc6f005e178c33f402f98de185430981e50879009e408802906a60d8401782ff05ae2dfc024805704861a0c01386210dde1bdc37a827b019601a434286b701ba14bc3b787a3078204841c782271e02240c845815b11ed0376104834b06a60d8435b831d0772052a065c54d00d302e42e38e74804f00a41a583610092015c12180270afe01a431c854d04f602e629385c7094101a6013857f00ae188c0c1868300520d4c1a5836105fe02e4034839519e21afc06e406980ae188c341802906a60bfc024824302e2240c483812111a21e8c034811f0e6101a6014835305fe1a0c0b8890302421e8c48388d1120a20dc2bf80570c46060c024802f04860cb427e84ff0a02032c0998d210bae01a408fc68f012612f2034c59f16fe11ec3fd83db024221c40c182d704121ccc15987b702e601a41e382890dfe0c6c18e80cd0a2e035443f8ebb023e02f42bb8187081d04ce0148b7f0df1032e10483970266032a0b8c57f00ae188c0c1802906a60bfc0178243065a38343c3878915c2167c1e487a320220eec12b8b7f036605c212bc18309563a4c127cf23097906ce1cb813318c105c61ad862b0b4e1be205cc02700ae188c0c1868300520d4c1a58361005e0bfc16b8b7f0486082434286b70172318439882ef05da0e541cb88cf119a232c46888a905c606cc5968d9308421d342ef87870f121e4c1ed856906221f6433f40b986a61adc2bf834b16fe13f427f85010172032c1cb835b01ce11b41e940e79c1a1e1c3d4878881971dec63188f1165a38343c4811b07921b3205cc35319e2032c47840278d0600a41a9834b06c200bc17f82d716fe090c10480e709fe1404013868509ea1adc3bc8bb711ee23e41e383c9115220b4468806f09c61ccc41282b9009e09641ca826310060be420c8d8e804f00a41a9868306c2012402b8243049e009c31786390e5a09ec71c8c3f02e1009e01483610d060d4c01782ff004e31e405c836e804f00a4341824f005e0bfc05c802906a60d8402b802f04860cb4013868f18422edc47b88f9061e2f8c46884f90e6619740b882b3048d093e014802f05fe0d4c7b2824986ca1e8a073c029005e0bfc1a986831eca1e8c02b862303060d8419680e70a9a02e4013868f18422edc47c83bb11a21cdc15980a507fd091e0dd81f1045502e605c8352846306ec0f8824e82e3167c2d1831d1772095a099c76f0d1d039e5b3868f01733d94198409385920e7c124901a81033f9430c404d8dee2542014c0290d0e00bc199804d1416024c04083890486015c311832d030602e41ff82c5046200a42a9868681730fc410d4029805e0ccc0268a0b0486024c040838900ae188c19680410cd200cc0c18c67011602e44ca8f1d070e00a411781f1090e38ec2128484817301040198ff11329022e0c18132809b2004017824306660af451083c1012602041c4804900ae188c045878912ae1b94689859f009a28446c6814a809b00cc29c804d0a8e152c084845901ce32e41628ffd049a39d405f408b80ae00bc1998623030643c40408675143e0e4c1218093071208241968905120622a45a680b9006614e434381090c9e0b140fa83ff055e42bc7798685123e1adc2bf8523083200ac255808a817320dc02b802f0666188c0c182df04860af451083c101260cb450885530d0e01046338995019a05c418d81d515b9024e0178333057a)) (q (ReplayFast.packedGroup 6 0x8c52e83e5055e10bc4918a5114b61924390442f8cc62ee43848ce11bbe243c76d86ff11190f967cb82d38cc60042011c2fb028a0004471812100461eb4524854d1b960b4c1f2402391c604845b98b6f00461c843d68a4908431dbc55543e594fe154c5378cc506c600ca17dc0dd056e2982157c6630a2633ac5898435055d0006000821885271eb452b421994ae07ae3d68a98800300041354099883236244ae4001828a086414980010c0e192c3d689f28003183400081eb13e500065fe85830eb2238c5b78c390b022d3425983db10ba11c4412880b059a0d6c4708833165a23a45ab887116e606bc5ee800119fa1d343df8bcd172e18ac04c85a71a4e23ca149c0dd0432051455a867d140a37dc3c7875903e61d343a790d90bb6177c2ee88e308322574438890905f60374057867d0eb2238459688e31082281414980c085f7037425c84ad084215c453985a317e22a0a149c2590a59030606e813b128e11c4166881b109e19b41cd809901820e0c3c48293047508660a282fb07ca0864211c64b13e50866306875911c62dbc5b980230d861b043ac88e3169a32141ed885d08e2209440588e110662cb44748b5716e62dbc4f98001066e08621f2c0dd05f6298209ec0dd128e04f42c342fb828a18341cc875905f6238c47488e116de2dcc5ab8b2d1066008c15b83e5043207aa15dce4102e90866361875911c62d3464286c108e2209415d83db10ba202c1ad86af11c220cc59688e916ae2dcc5b781af000208642cc8bcd03ae1ddc31587b90b4e13721ccc7ad0c0d0bee18681450c1a1d6447188e911c22dbc5a68b7316ae2cb401182b7190a1b0c360847107b6202c412885d000207ae3d68a00800306bc67e82bb043207ac00480010bbe31a421142b781ba1eb455a42238cc22f7a09ec13d027e0bea0a2c0dd0c1a287c48c8a15144205145048399041210bc0f48ad70d6e2b2c4718b4d0ef623845968e0d106623a4468884116de190c15b41e995ae1adc56588e3169a1dec09f864306aa16040f48ad70b022b2c4708b2d1c1a20cc47488d111c621c45b786b70c8609a41328e0117a61ccc3a6874f0bba057c212850310da1e4440484991bb60c5418c8785195d041e28986630082041c244842d044510d658b8e41077907a63ac88e110662cb44718b6f06b61f5440382df07822d5460a82e103d10e660a28a09142a10bc06e8a1f15ae27b434588e3169a1adc3bd8919144208844708b2d1c1a20cc47488d110822dbc32582b7827e1adc213874f0bb6177c0af84250ff2205c42588750b0a014c11d8399078200c4651414581ba288450a8a1f085e1adc56b8acb11c623a44708b6f169a2344596877b056e10d40a2836512c9051606e8a1f0d6e1dec32180dd1b96282c6a88a1f0722082409f86b71232203439d8237028a283a21ac0dd1232287c2698a0b1b96283215bca21085e037450f8919142a27b41108ad70d6e2b2c4718b4d0ef62dbc32184271a2e037450f89190296088656b86b71596238c5a6877b027e190c1aa84d30b021f5456588e916ae23444718b6f0c8609a415b85f90e7608842378916885f395c50642b18a2619841584427827e17cc7fa82690df11096315804d16ea23f2207c95d0932102604c85a90aed101e03686db00490fde01382370f65027675d809d019a0c5c1b343f185b20b5c3d18d8306cd0fbe1ca81b112290fb61cb8b51027a09721f2c337138627ba1e9c7ad02190d461a887ad0c990ee62d88ade81bb1e9406e43af834e08621cfc5e103b2124434b437d8bbe17ca1bdc79b15090dce5de85be86a729ac5138cdb14790cc628187b90b5d0ca65de8748864f03340ea83288647336c5aa8ca305be0f044d542a79f0e09ba045c3630115011e02382a716a90c6e169854c862314e456f8640861f332c4e38872835b1d1c47440918bb61ac40d685f28047008c00f802101222462180c5b1199d0bc64f8865f13a90bbe0b0892e85b716c42a342ab85560b6c38b86fe85c7114c31642db85562ba48a242ab88a6355c15542d38c5e044c10242c58cd2442a153c19303d1009601282a6824f14f409342af88a642b4155c6ff15bd0a9e43d873885430c544398bbf1bb60824105414382861c1201cc65d21de00e4157864485032f5c69f86e91c0e058414041f9902a0b32099c2db1391049e23286f28223001c20487ba8207198c0f8862881bb1e543d080db0b2604cc4728d4b0a4603745688e590822003405e81f902060a9c08884bd037e0682088c0db0266037407485930a462b442088d4b1cb2003447280bd03f20c9c196810307ba333c3328127022212ec1508a6282231454105909c81bb04cc47285930a46036c6a581271cc204446cb8d21045e175c3b0859f0dfe16dc06e845f12f21dfc1d882ab14c6043441542ab8c5e30fc22442339efe283a06ec1ff0f4e0dcc19383230a8a0372088c13311ca036c6a58e61024e164c29182331caa109400682c50b3e0ec4531810d0542101c077805b0556081408842c588e6151a155c453162641d45e842a1962e152c102859f02231d6459781108467036c09988e51a9639842c98523045e175c2cf83b10a9a049c531810d0ec208ca11fccc515961c72099c3b10ec208fc2c98523084a239406d8d970eca106453182a1017a1c6c0d9890511520aac10281328557) (q (ReplayFast.packedGroup 6 0x298c319875911c60454506812106ca28ea08ac6330eb2238c0728a0d14761c8489d40f58f5a000452c40e78d861dec13485f281cb18cc3ac88e1165a23a445a88e301ca0e4c62640e5969a3ffc31985d9173234643ee87351b7503065b987cd190215b204cc3d70279004606e8001143e298406e8aa70c661d6455e88e9116a00443d68ab5114e23644d888f28023037455386330bb21d644708b2d157a23a445a894f11c6251c54187ad156a229c46c8b3111e605840934001802200043cd8a568023000415e80111596238c04c81210f36029e3b58a3a81330134000407381ba39ba026c0dd0311004600087990f362972000c0dd0c1a05140008011157a2a7c32186b715ae2b2c53188e311d223845b78b4d024223444198cf10ef6293c1cb804d096a12e468f8ff511fa1cec2fc8a070e9e0a340538dcb057228e440f8315133a21440ae83ce809b037455e8acb11c604845278b4d19e2238441988e911a22dbc4a586430e422b5c2bf8a630d6e18340268a071b9628e416b807312861cca039c471118e320c3db84d70e0d0136673809917b90046008814b00e6013400880010e4a0514060893319ea039c27a83b901ea24143e180e481eb05140008011009a01cc06089330e4a33d407384f506ca03d2072c0e514ad03d652b82372239039e06e87251eda1d645fe894911c612d45a68cf10f2624d2060c0dd0e4a3db4104864315ae2b2c47188e911c22dbc5a6812111a22cb441989a119e224d421387930e421d3c25a8a5b11fa1cec07a86f70dea046c0af86cc80e701340088001028a052c06e84d10eb2238c5a68cf116de1c947b689350d6a26841cb8793101a12e44a48ac119e9013606e800100222a7456588e316de1b2c4708b2d0047052c06e8a9d0e4a2abc14b82d50e5e2f5c69f829109b6330c0b08868802300043928145004615343ac88e300e604840268a6914861dbc00840b581ce1ce2026c0c10412000439280230a9a01cc11f81450eb2238c5a68cf1190a04844708833165a23a44688b6f0d6e02d461c87210aa60d6c410811b0e6601345e68115227628ea08ac0f504da25fc08a426d947e372c51440f5948e372c51840c180e6000439280230a9a051410580f500021c94011820b0a9a01cc11f81450eb2238c5a68cf1190a23844198b2d06aa24cc4fd8a6900220b342a98a790a7213c40608a2d212a076c0af84e2847f1af42c08bfc8023037449988e1165a23a446888e3169a1c9454b8f6d19ea24d40088bd71a7e1ab41fe85a90db61ed207ac75911c62d346788c8511c220cc59688e911a22dbc1aa86b715ae02d461c85810e420d6c166882101ea154c11f811b13ee1ccc29c84f1009a03045e689ee847f0ecc3ac88e316de30e44708b2d11d22d5c43881af17ba33f46c9874d0e9e1efc20784e281eb1d644718b4d190a2dbc61c82cd0766238459688e916ae21c44ff8ac1035e2f7420e8cfd0e9a1d3c3df8499127610244ae407381ba298406e80010e4a008c2a6875914e604ec07a88e10aa62a0c4bf8a370c1e01ca09ec6ff0a8d04ee06e8a9d11c62dbc3928aaf052e1ba416340f581ba008c54e80010e4a15343ac88e316de05145028fa70fca1dbc55740c19a9625d42f540238002051401180c108c602d452b40c1828a00042318023016a0304334803313be044c40e40b58c8603d2011c2b701ba000454e8acb11c22cb40838aaf1066238c5b787250d660d54060866904120514306803313d208dc51b82d71c1a2f3428184e3004608fc039c76f1499008e06e887116e62dbc4a38073167a02d40118dc90bde1ee4439410781ba2f5c6e0859f1b3d030623180010e4a051426880d9018203d4521875911c62d346788c8506aa118c3b780dd1266238459688e911a21c9454b8f6d19ea2f5c69f8011080e16a43f140f58eb2238c5a68cf1190a23a44688b6f06aa1adc56b8c390b0211c41ad83db104a21e442e803f18be23f439d81af0785030606e8a9d000213443ac88e316de051450287e5155e37dc4708b2d10e221045b9872501b2008c3c78ce712121d343a785df0bba10644ae80af027614942bf8e7504b20e6c0608849095a1fdc67b402381ba251c23186b90d7609b409e874f0ea20b5c00585f5146e101415588d30ae10006135802314ae00040118a5c80030bec011800106360d944b280f502960a943bd88f70f861d643248a5081eb198c083851301ea44d40a0859f0b6a16cc845800d0d4e3af415241418b12175c0a0857d029613bc611852281eb162406e81f71d1a11d41d68523077a308c07a431b80460ada17dc02314ae008c0008145056e0b84211875917fa238c5b78b4d187212cc3bd89f31a3e1e4a170c14b054902663a78098856f0374530417d81ba12c2011c023000205f40a2423f87822d545b182e1132105f615b87ad047e0ee42a6817d0eb108fe3d682b701ca05f6471812102170d9452440e58eb208fc31780330a99008e3d6800106ca3c92000c00114ae00040f5401181ba2a7447188e1169a2cb44198c850ef2215c19b8bcd0b0241e42d386fd0f0d00060728a5d01ca008c3ac8649000200441578a508023039401187590c92294407280230eb218bc008800081cb008c00087590c5e1eb42a68033063608fa019c36302fa319c020803322260394085800c80470bec000814511c6) (ReplayFast.packedGroup 6 0x29bc3188070816311c41ed8805036a02c433f40d183c631bc18c80d10de105fe235873882cb2a8c5248a010c7e0e0205ac35b0f6e02d20aacf8706760bfa054c76307a602a20a6c0270f6618c408641398272151c1eb85c08273112c2278bbd1b8d02a63cc80a881c70ef439e40a982721eb41f781551e0602a40a6893906d60c7c07184e50cae0ef44ca817f0dbe018486588610ba217a20a6c3ef02aa3c0c27280a90ee2165426141398f5a0fbc0aa80a902723c0c18f41398cae3c0c09c860319d20fd47ee850d017a05e477c40e39e06195c49c8139097a180c86589a281530fbc0aa80a90f5a038a079c3df1b89038e32b82bf09ca3c0c5dc80e300fa16ec6a581090a9601141b6816f02ca39044db84b5035603cc0df8e751d8a0184251814d072d06ae32b8ce909b61d12071c65717720afc1de800d213a20c461384b50946038c0d586df0dae34b476241ab8cae0aa414f8c2719d21d2c0e5827d0ba20e5a071c657057e003414f83bd0272173407141558ec61eb40aa84d51f2d05563d68a630f5a28343d68a59035a352c26a87ad01521c9412e8149056e0dac3ac88e1165a17540a4875911c220cc59688e916ae24e40aa8a51144a27cc0d581df11321f4c4ce821f019a32d44eb44e789ba0b1a17ac6a717f906b63d68a630f5a296412e84d50f5a0bd405483ef09ae139c3b78a5113e6289452d863d035a1a52273cccf0b960f9a12ec4d50f5a097226ec5590635097612e84d78a9e275a12ec3ef04ba16442ca877085eb1d8c1f782f515520b545108a4f0242238c3ac863d0cb229d217ac7ad056e1eb45068b5f0f5a0bd426a84d71a963e5a26bca59083b0484471841d0eb10bd63b181351c9a135417a857f07de1eb44b28b510c5e135c5c781a309b7165458144d7948a18f451e441d8c7a107217ac4d505ea135a26cc553058d135e3d68f9685eb1eb450684d505ea2aa416a8a4f14ea048431e8e9c85eb1eb415b87ad09aa259405483ef0a4e02bc1f388ef226a0bd46ba8829165a20fc4be85691eae28ea1f3c5230866348429385b90b6e0f9c28a81310d8e1c2c352824d12f1135632c83ee818b155c18d40a989aa02a41f780c5063e3c0c1f740c589ca162409c852719d217a40628b3889ab02a41f7865709aa16c43b98bb90e4e13942c487f10afa052c88d44d58fea327439344d18242240c41a82d9078200a40af8c830ff9131647188e911c2048445a8b2d148a27c41908a4681531eb41d883650151052631f863d13e902a63d683ef0cb2052426280a91c8e01cc4718121147513162c483ef0cb2130e18f825d827213142f441498f5a16241f786590a4e16c405785b911de44d42618149098a097450b89ed1f8e282212ec2b712ca23bc12e82f50c5e2dcc86588e3097a294434a8559139d13163378c3e82931b7c0a487448987162469085b10a4e3df42a540a98eb202a42bd855309b112fe2bc82cd0b021de225ac4bf11ba33b2259c321139d10762598a2685df36c463582ef130903ee07d891087df00443b141af835e00441d8409981320f4420e84551b8d0e5e1c38d530a4d06be008849505fe08e43358b7f035e0c741cb868f06de0fbc39088cd12061eb41b086211b822f5c4af87330b5a1b6c271881f023608241b284ba872f1dbc1cb4447965a21f44af8446872f0044335823905fe12540d787ad06c21adc1f78689063a2dfc3d182d9044e04841c788f711e2240c48a883f12be06a40a585171b1a1d4c3aa8791102e0a2e08e8f90835f004424a82ff047219ac5bf84b50d1e0dbc1f78721119a240c3d68361081e18845eb8d3f0e6623f42cf84d502c20a2c3d48adf09c60d2c40f86ad02360d6c0d78397122912d600882390f5a103c3b78361092a0bfc33587a30976089c4bf88f10c1e0d9a259c121106a00a43088b54883b37341eb906a874322a45e385f30be20f6c0d4841d0f7204cc3a940dd81ba0e82258c0dd0fb5128e06e84a2836f03740db44ad81ba420a254c0dd0b1d128606e8b8282a303740a8449181ba36da245c0dd114d121e06e8e80890b0374395447981ba35da23ac0dd221d11ce06e8f2a88df0374861446d81ba4372233c0dd21a5119606e90e088c30374805445d81ba1aca21ec0dd216910d606e907a885f037471b442381ba3aaa207c0dd09e5102606e8f6c880b037464943e581ba3ea21dbc0dd076d0f0e06e86e0876b03744a3412381ba048a1d6c0dd155d0e6e06e8a36866f037450f431b81ba27a217dc0dd15690bae06e8aa685ab037455e42c781ba29ca14bc0dd15050a4e06e83b48523037454e428d81ba1b720f2c0dd1409067e06e8a4c831331ac7508903051e340a0a2c6c3033d00460088a570f36004450a8001028a037454a8a99153e2a745678003152e238c090876f148505160088292827b320c0f285e6824f360c4f540f58a823122008c00100220af477f863301ea049c3ac88e316de2eac09e814514b904f606e8a61024f1e6c00840f58f32004606e8001002203d41028e370eb2238c5b78bab024e051409e8ab6828b17643ac88e3169a12cc5b786b715ae0bac5b0877b1fea06a409f856d0f2504f606e8127040a1d644718b6f17561c84090908308061082093c0dd040a1d644718b6f17561c840909083022b1dbc55040f5802200043d680f50c661d644718b6f1756))))) (q (q (q (ReplayFast.packedGroup 6 0xb341ed80d10766026c28b8fbb02660c3c61e887300d6025c002812f0f362252002c005003e0f6c099847b0fde11c4402835b10a627bc0da80b101aa00845cb4097800a007c1ed813308f61fbc238880506b6214c1ba85ed041206d405882f7012e154c0108699144d026e1ba80b506f5008604d87e1079d007e00f8021172e2472068c16901fa016400480110bda0dd405a837b02322b3c4718b4d190a18dc11f8cf111c220cc1ad86f101a21e6c51c8a0701ae449a08cc0110bda0dd405a8acf11c62d346428637047e33c4470887d11d222d44688871061a1e6c542894b0a2e0d6c16683db10a620541d980d1140e07847dd81d9026619fc61e823d00d60f3408c85a10c560ad40ee829a8233145c4a586370aa6046422185570c32150c19389ea823318ac15a802480d7145c03585a50232356a0f0c76f20550346008879b01a105fe0a78f7a81a3154c060c69914e902d656788e3169a321431b823f19e2238459688e9116a2d5c468887116e6000c3778b311ab20d543c3816112560d6c166847107b6214c31587f70766201470684eb03c20a5410187b90c6a06d43a785e305e60bdc24c877719ed016600480c102d21e6c02c8a2f155201b4769800902d201640608a2f0f362aa403690c10d320042036c2d70eb208fc1aa83ed11c623845a68b2d106633c47068bcd19a5016607e879b02d203042978375001218dc567823f11c623a44708b4d11a22d5c45a883319e2321402c80b5140e449c4a58a3903be0d6c16b831510a6218c0ae83cf043a01b463b8d610c3205fc22240b5959e238c5a68c8519e223845968b730c6e08fc37783550f0e16a405a82d711322c6c40940b5959e238459688e9116a2d5c468891d13de0d6c429820280b32b3c4718b4d190a33c4470883311d222d45b98637047e1e6c00885ed041201644a58a3905ae332c06889eb014a02d2068c2d706b618dc06880b0816b08242f680f9043e1e6c1dd894b147211c423d82d7100a1fbc18a809b03c606d45cb405984122b3c4718b4d190a33c44708b2d11d222d44688b730c6e08fc1ba85ed00061bbc59883550f0e167c2d480b514621f8c14384eb00b2060c35384fd0bae024c73a40b5959e238c5a68cf111c22cb447488d116e602d2143c637123a274c3f181e1052a02c42f18634843f060c1b1824e816b0b5c58d80b4818303f41ba800901520c343cd80c115520d9404c876f037e27f47eb8aa111d2238432888f30962234459683550b521ccc7b082b50fc5030607e8d8300221e6c18683750bda002431b8acf11c623a45a688b519e202640b48c85047e087c50389eb0ede252c36580a90f563e5455881d9073e0b74060421f959e238459688e9116a2d5c46888e316e618dc3778b310baa23cc2d487e303c20a5431a874f0bc62c6c1668851040602c44e7416986ca03f209cc589050d03f607e8009142e0af45108003143202a424687591232282c269814a81fb002407e821f037e238c4708b73024220cc58e8a4513e228fc09c88ef1446077c7e3801d02d2267209cc30d0271087e07e80110012087c56788e3024228fc130c5530d3228f210fc0110d3215ea09cc79b027105962bd814f0e1d04e631b8acf11c623a44708b4d16e6048446888b5165a33c458e8a3f149e257c3778b3111e616b43f186db052a18d430c874f087e0fb401240fd801203f40df88e311d223845a68b73024223445ab88b5165a20cc6788b1d148a27c431b8139190a08fc1ad816511de288c0ef8fc70f362674527815d0baa076c31541658c6e08fc1ad8853061a0594101c6370dde2cc447985a9079601640ee84071ac211ac30c4139827206fe4808acf13f904e603d88e30242293c0a584c481fb0044004820901fa04e40df88ef0c6e2b3c11f83ed11c623a44708b4d16e604844688b2d19e22c745118165016b18dc3778e0d016904e607e8011001204e40dfca450242238c3ac81ad8d32430209cc637159e08fc4718b4d0242321409c81658f36293a09ccacf11c62dcc58e8b4d19e20d6c41088e1165a23a445a88d1024218dc10480110bda1bbc598811b11e60eec39c82f11b8e1ea420081e1016103f6104852f001201ec07e8139155228bc2688a44827323bc03d80a90c6e2b3c1f688e311d223845a68b7302422344596883319e22c745118a4f1c1a3cdc5e686ef0b5e16f405a40fd8b62333c07e89e10ab204e453540fd80f600240548acf11c604845278003029603f2004c0a9037e02a45518a1b00121ecc5e188e1165a23a445a816506ea28041908420828b060c038c0a501c100263cd80a9035a009c50d833f13ca01c40a68a7f15462a642ec893f156e002428b81450406097443982e7043d09762d18903028d087e0548b4d0ede24d20a2c5170b46176416c8b3f10fe1d4c380875511ee26f46428144801302a450d81ad067e27940c1802700e2053453f855314de2564057875706660d940548ab715462a642ec8a1b095a11b416c81211162240c7fd90450396140c42e821f001206a417c882f115617cc6b985f4843f08240f3814b04c1072e2d683c50f1506b605481ad037f1e6c55b41ab94fe154c0d541ad815200440d6807106c6060c50d8aa30d3212f4866841d00be016c164875914923a4c1ff88e107762cb47b08b1f012506b64f2855903571a645374071829e) (ReplayFast.packedGroup 6 0x40438081012e028c48c8a2113da240432888e311d22d3446880b109a608fc505876f123202a46898fc508ce36042c187d481630ee411940a38146001400080970102021c0548f030a7211246a58759001a238c1428b4d024233c464280b10ab202a453a8927147a001c3b785a9213e23ca058c91113d62754003876f0b52316447940a3800a000404b809b8b6202a42c483110a4d025e0438dd881030014000808701523c946c1806d93ca3c0c20d406b8c1e0d940cf402598fe0094372859f11e5010619f8fdb0f5d0096229865b179e03c42a8400985ae04841e08d0a800f0d5411f8812800b1e6c002804103ca02a417d82eb066e001c18d833f159e238459688e9116a18dc1da848b05aa23cc3c48161004a00241cd402590662cb419f82d703be04b434e899d019e1ef2004c00505aa02a417d82eb066e001c18d833f159e122c31b88f3001223a445a82fb05d618dc3b7802500d50026002804101520022035c2d506ea238459688e9116a0bec1758637061a01b2020c005066e001c18d833f00221a6400ec559058d001e3cd804106ea02a400282fb066e001c3d981bf11c220cc59688e9116a07941758637076a122c16a88f30b3e01ac14b895f003a01b6177805880d7360c1cd81df01022672020c0a9000a001c004c79b07c9001e3cd80070152001417d82eb0c6e122c16a8041052e002401388f300a3168c1b24009800a010414b8051001101663b783ac8083001416a80a90012001c17d82eb0c62009c59883bb0015009626f84728017029410f4009800a0cdc008814d052e136400280a905f60cdc008814d052e001c3cd848b05aa009414882eb0c6e0ed400488b11206119429b87868013118c2ec8b6f10e60ba42f986b906ca002c22086a8800f00140038005033e0104004829701520bec1758051004e10145984051829e1362020c00500120a5c3cd82eb0522176419b82d901520bec24582d5004a09fc656853711622362012c29105d614cc29888b311b10026054800505f60bac318802707362b3c4708b2d19b6001e3cd82d4800b009430d8025000a009c50b87b3067e27843188165004a00140138a170f660cfc4f080090152081454a8007008218c453d8a17126e02a412e872102290106318830d02960dd435b8a7b126e2a847eb8721119a240c399895f028e3d8436d85ad0fc5001e0048025152a1adc0028a17067e27840548205004e1ecc3188a7b03060cf4522846f05b2048411388cd120623dc478855312be35440e588a9105a20fc2bd84e300de140c3158c6712b2207c43b881b10ca033405782f9036206a408d873b0e6600fc37480511f22065c1a780a31f12001c3c28446804b001401380a9004a0af42178059008228442ab89d1030601c450882bd015210bc0a78f268083009c6c18041054d016601282bd015210bc0048a211a2a246431b8a0b00d6284402c89ed00da0a242d18517120a240c2a98be3169a21c45078fbb03b206943d88573023a19b2036c2bd015204e421740599422154c02c406b804a0af4054842f000a009c02082a70f9603a449c83e1177a34f2020c65f0d3208ca012c009000a009c3d9833f00d601b401280410f362a1428b809701622a7a04bc6370bb21adc0ad88f70ef60b9c1768d0680831e6c0934025800a009c036833f0f660cb404b80250082276c2a9869913b101061e88183014a093a012c0090c6e00143d9833f00d601b404b84030dde009c1e880a9210211844998dd30b46145c2a989051206241c23c8baf169a2344633804119e232140668543086e110c00780251d260acc6bd4097800a0264013406d800a0cfc3d9802700da025c04d879b016327ac0bf8a8481370024002802700da025c03580a90136145c3cd8a4f01d62a7c2ec86b70fd20fca04dc79b08e9025e3d98631067e1e6c4f5406d80d6001419f833d0f66002431b8027061a1bbc036809b016222c446689030f0e35642ea85a90f5e28fc0a7870314ca138c40f80b508d2025a05ac26702361ce2058c7b3024206dc0a7818081371bbc31b830d05e2048445889030f0e1c0c2ea859f0b52151c21b809680db100c3c1833f067a009c18680a913be053404d406b86ca01ec002833f067a1ecc0048637004e0c340358a4f01d6252c4f5812111620c045428553018226fc2ec86b7137a23dc47c88a90ea6310c5b085330a32146c0d48673171101ae03d8005067a1ecc0048637004e0c3405480030dde01ac04d8493016216b42d58537016a22c448186190c261e2414a806c816b1ecc0138121036e053c06540b18dde1e1c481812104c1026e3778637204a11d409088b112061e1c38181cb12be14dc04bc6190c2601b60c981e680d70cfc01385b1199e052c4f140218d7e1ccc132877a800b001450b8009057a288401080fc80b31a64507402180061dbc50c4005800a186c0b48059000a29ec00485a300d6008476988f280d705a402c800514f6168c3c18517126e03f41ba800901521bdc37a806b037e27f447188e10ca22d344388b2d10fa08fc6788c8504860154669815d10ce38a42a98111088d01ae002800900b205a4054801100d61a6451790cd00d901ae0b28010804300440d688f2800b016407e8375002217b40048637159e238c47488e1169a2dcc43888b5165a20cc6788169047e321405a8119003e)) (q (ReplayFast.packedGroup 6 0x2945f18d7b119e436a016c00b0979009624a80a906c209ec377840f05fe19ac25d87a304121a640908029069622c44818639087e2e9c0e58d5112be179200fc001015209ec24a836105fe2dfc335800506ea0094109863b06ca1dbc1c6836f005a0b5c0ef801f033a25ca016c0a900020d843358495081e09ec00280a5004a084c016876f071a18ec1b783e906ca0a8c1ba86ef06ce352c1e8802f06960a6401e80330afe308463c8bb711ee16a43f1880f1ac100ce1e880a50152148c1cb843311ba181413a83c2805f2eec6928e551aa639d476c800c805b02a4000836104f6009431d8213000a14bc24a86ef05fe19ac1f88d8306ce077c0ed8be907921dbc1c6836f033a0fa475088bf0b5d00960028375000202a4207849506c209ec37782ff16fe19ac34c809906960d9c31c82d706ca1dbc1c6836f0bc20fa400f8c211c722edc59288f70b520f1c28f8be3005e140a00fc5e10dde15fc2c185810a4e02bc69a8395059a20540c485650ea622fa005c6d10125002604c8367014a060c1b184bd043e0b240e2871f0776086c37f878917d224140ea88370452027408085491c42115405e4005800202a4207849506c209ec37782ff0cd612ec3d18699024200a448183670f0e1e24318834d0b3e0eec2a3892908aa10ac320852880031e6c0028009066e0004196802707ee01b403940018012002c14b8005003e0002005c0a900120bec00581e51202238416a802507360f9400280011e060b1c035801309b9009600280a900120bec00581e50ca20b5400080970636009400e400b800a00040058009052e001400fcf0309b1002e054800905f6001400080ab058e193c3ac88e105aa1a8c1cd865d0a722ee44a2860f033e0d943b7821b014a002c1d6801f092223cc73a859f0b8e09d423e8ece801300140048049005a288454283f71ef500b60248027001201045088033000a00b47818f26805b3c9c50a82a7030609bc0548a1b12320014013832d005a282c5c28e910ac203840fe8e931fba10b424d90d6805b0014196802700e2168c28b84630d6e19444aa803f119a240c4af81cb1b1a109442d805511ee23c4454885900a600b42c181170ae5014e0298272805b0d6c2c08d5d023e2c94016857080ab02a423f877b0b021e5a01fc005065a009c03884630d6e19440548b6f169a3ffc23f85830b020d6c02a832910f2217c267803f18be1cd41078d8d11fe1cea038c589065216cc2848f528067001450886a31e4e001433480331e8901060248027001202a400283f70f66372c0208183012a01c4040809b0296168c2a98dcb14d228f435b838f21160eec705409b8aa602a42048a69147a1294536812105b223c42ed89030fd214c45eb4081815200146e580710a9a0c34495826d200a299453c8121071e1adc11388cd120623dc4788d51115220b441f80810d12052c0458425102e02c404d81171f2206a41be40b184b206c473a82f9179617e204dc81711520e3c1d0834f0bbe0a2a045c3c51b75020653e83fb0dd20ab2038c08b14fd012604d8049001202a404080711232286c5108a1113da168c480865111e6134c0f68d1280e301c400480b880e3020402480050002002406080711e0602a422480b080e302a402480d90012060c002800101523c0c0388180818300140008009015229fc781808b8aa629ba040c009010228440458f268103002404080b9950a022c7bd40818152012406c800500120d9404081808093012404dc009063e022e00280819e060002024c005000200240458e47000a0024000808b1eea001400480010306022c04a808101360124002800101160d8c0c180a9014a02d403e857f1cea171c79186a707762ff45db864f213d01f603e80b5846217a473a86d10b8d02c60038670809301243278007123a02c2024ca2714ca012451e40b18eb2001c2698a228137001404d800081473f240878a3081370d8c32e85890bd2091c16484bc812b19740548dcb03ee43bc3ad8acd104632dc848841112ea003425083b70da902060028001015206aa03ec5e90a4602e40f881bb1c4210cc1e1400980120cb4013806d800a016e29c8372801301b40048005000202ac119400980fa01b402d8081000a000400489eb1e064022004c005000202a4004809b000e3c0c2244009800a0004054865d014602ac02280070c9e14e45dc8009128a28f4052821b0ede29b484f86ab003e15fc73a8e390b8e167c04a81f11d9d007e002853904362fdc1cb82a90019001e16b875907da238c4708b4d16e62cb44198cf1003e001a055cadf08a616ec5c940a38002026e4e98f030ab2289a03ec06d01360012036c05b000a0004036821100fa24645108a0f0c9e1d64269800b141501f60028001042201b402d808100fa29d4327875911c60484527800b8a72004c10d800a800f38345e6800680fb001400080a91e0614e425e810904b20a1403e80130892036451188ef12421d641f688e1000e2cb4419815e80fb0b041b1865d03ea437a036c183000a02a41dc85b10b12148c11785d680b7001400080a900da02a40408a33156e028c002800101623c94009c1831e0614e425e80a51272086c084805b048201f41c38013002a02ac4e240b1815228cc50d800500020d8c1038183097a0024084871f1491028e0548a1b0a5e13440854081800a) (q (ReplayFast.packedGroup 6 0x1e1a008c0091d1e1d6447188e911c22dbc5ab88b510662eac0138011155228e45278a9f140e1dd401282df0bb2077c46d8af1027a0c645f58873077e138420580a10fa6140c1d7867e8023009c0048e8f0eb2238c5b788e1165a00a40178e8f0b12148c20c8011147500a601380091d1e1d644718b6f175623844198b2d0a5e00b400f84d3011600a44fe8a2f013e147416f8ae116aa328c2d38c150286075c067862b199a1a02016c8e1165a238c5b78e8f0b12148c20c8011003d009e0048e8f0eb2238c5b7802d0016009c017c02f1475009e00580091d1e1d644718b6f1756007c26980191d1e1d644718b6f1756134c07281ea803f1eb4256400b8b12149c00585228013002417582d505221764319819f076a14bc3ac88e311d2238445a8b2d10661c0c5cc801f07360b7c4ab8b5502be21cc0f18330803f0a44319875911c22cb447186cb16de0adc3d6802700460bea009c001038606e473a81868013000400480132212007c864815900be1a340178171155100be4918a5901ca295a00fc75911c62dbc00f802d95522a7c135802595ae1adc2bf8200803f1d644718b6f175623844198b2d004a0024009852f09a6007c014c08b01ca17545168f3d05be0f045aa86e71996085a012c0010012004c8848d4b068e009c012862f040a43240ac85131caa070c240800d1f7e0b0c03b40258eb2238c5b78bab004a298a013c001068e352c1eb868d0dfe00342c8805d0a8e141c22a83f900950096269801f01ca086200fca5900331eb45514013800244242c485b1121a149c29180090016004c10290c90a26001c2eb868d1a220612009c5890a4610643ac88e311c22dbc5968013029625a2009c5890a461064008c14b054a30cc27d85f11e6a2b82005c5b11a960b6c7ad857d0296308c24e841480132d7c25640078b162da2002c2e5000300041d8800500022832002c00500020ada002c0a900020434008800514ba001c3278f0314a1001e000810d01521d64471812114762974004800b144a001c3b58a62801700040868011000a3c0c7cb8001021a02a43ac88e3024228ec008876b14c60c3452e8009047e238459688e911a22d3449180050ede33cc01c8a5b0f121e1c4f98c7b07fa058415a87b480130004054807b0245001600083b10002001415e810d01520adc52c8a5d159e238c09080a6800b0004054812280031e6c0028009004e0004005801302aa1a8c10940138016000405480050012009c35181450975002e000800b000a0024013801302aa084c11b831e802702a40048027000a0cb400080f90306004c25d80e10ac23a445c28e9303fa3f74214849b08ad004e000866b01520d8411c86b700160c7424a80050012009c18682ff0412372c11b83430f460d2c2a6883d024202cc4818d510396138a005c009004e0014196805a800b1e6c000800900260554109800b0002002400981550426009c04c8004802702a4000827b0012009c1b0866b030600641a58013063a007c25d80e107121dbc1c6836f1f9a1dea00fc00b002702a40048027000218c40094019800202a424a80190012009c0a784bb1b0600b200cc00101521e6c20740139b0612ea004c79b004a000424a8013063a168c00482130052006400f80a906c20bfc5bf866b1e060d2c329802f1ba624144818837169a33c4642876f071a0dbc0598e95097e0ad4271831f028a0d9c16b80d707920c5a009c001001200a40128019003e125401780a900020d841098f030696194c335853900261dbc052821b071a0dbc019830d06d200f42cf83110a8e152c76284590fe23b3c1228386807b02a400083610cd631e474a857f0566149c1ff85cf062100ce29c821b014a0dd4054800106c219ac1b38d4b001a0a140ff832b006615fc5b38bb718f213fc18940338a4e34841cb824b1ef900be0008495015200a43b78620801300a40128019003e02a4000849506c219ac004831d1e060d2c0178dd312062d3408282a300fa02d42bf8c2106dd00be0548621016a0c7a004c001092a02a400f801900520bfc3b7836f0066167c0178dcb06ce0b5c29c8009062202942a5821b1d8a1fc449885c6806702a4000865d06c219ac63c857f00fa14e429380a504360c441cb82a90dfd00be32e86e5168e189448790af08b63b6c37f821b02f604a415d4029804a006400f80a90002125417f866b09761e8c090890300520c742d18dd301fe1b948778366805319ac09088350cba021c1b3802913722d52012c01f003200040548495004a18841b280a90002125417f866b09761e8c01486a306cd00963b78001004a0c7400c801f0c1a02a424a836105fe19ac25d87a304120b6409088351206072c6a8895f00de129c40587fb0d460d9c07f8ca3008e0c8c29f87531085009600c801f0152000424a82ff0cd614bc3b784bb0f46021c2688366803300040548019035d007e0008495003e0c74012800b005b02a4000836104f618ec109831d0dde0bfc5bf866b06ca356428b890512062f8c5a686cb19e232143b7838d06de1f3416e839e8017000418e80250152103c1b082ff0d320d2c00585550545002e13d8639063a1254377802d06ce0b5c005836f0bc2226c1b2400b887e18e43778365001635640cd8e75120a03346908be31d7602f430c81bb025500b631c86ef0cd60f44016836f1bc2) (ReplayFast.packedGroup 6 0x20c251808300123c0c1528093004a027400385890a4610644b5400780023c0c5d880070e221a342bf809f8c0e2ff204ec0010106002478182a5012600941a2800b016e02743038bfd0afe006204ec0010dd61a3424e842d0a0a162c266409b89a63dc2041c14b0136024c01280091e06027402186070eb22384419800f160a33147b8802f09a603ec651401b805e134c00d8ca2801f00042298adf162e395400786ff0b7644240ac902102621c5c041409d8716000204dc093012b0004004823700860d1478182ab016e00647ce80770a4211342e884828127397c000408f9c3e1adc2698a9e80eb00041ac832908a21f1c7b78f031e762fcc3038389074e01d430f806c804b1e640124087a0b2000203fc5130cc21c244d98ce105620a7c1674071800239d40928060804b00243d6802500e201fc25180868117023c00040378a26198478180890e961b941de81790126022c2bf80368117000400c85d7037a167c04589ac812700040bc8e75024a175c030859f02da054c045c3892116298a044c001018e409c76240878002144c330858922120064486852302b206f41b88141085a131c6f785b504f2311a03fc0010a26198403f89b301be09e413b84c680ff000488486c880e30024157807080770004330801903e2040c5b58523011e11dc01d40718f5a0b4c00440258f5a0094004403797fa2edc33b402580ce009401b80430a16128c038407d8a26198400c81fd1062059c4d785d706be315a038c5130cc216240a080190b6a20c2033c00103ee0d1c0c740378002144c3308ceb091e038c0fe801900ee00dc73a86c9204e26ca012c0011e0619841a880c7069203dc476400980120134033800900e2009403e90cd0eb2238c5a6807f063e02060008b412212132c02f84e90ece10342bf89af095101fe000802506ba019c038807d219a1d644718b4d121a01542bf840c80fb009403380710d3210c403e81bf11c62d3469280010afe39d4867840c80fb019c0388a5c804b019c03882050eb201f452c88e316de009452b407d80ce297203dc001068e03b2039c90d000101c63cd800880db1d645a7893480d700040638ad31f39019e3cc8008808f00045218085148d01060008359090900760028a4301ce1f52008c6590039002600881230022298c0048041008e291451780010cb229ac2a9855913c20d744fe851d0d29011e0008011008244d40048a3b144a0b7c7e389f3174a19bc6ce89050f8616743ac4041801219640008011001229442648aec8023000400882eb0f5a122c16a819f001201041cd840505be2fa40ef81e50d320d742734041801201043d6805d09450106000801100121f7c2c482c7121a1372014c299008100460048011149e00a43d6804715522adc31b803f00ab000488486a100aa00b414c405d80020d1464b805507c5011e5548ab7159e238c3658b4d0c6e3e5455887ab0ef21dec846896d0bc20de42b58c4a8053004400480010fbe162448680470871007e12a800080230004004801100521eb400f805d00ce1d6472f8c750e1d019e470802f165a0f04121405d805200240008345192e0f8c02f8159096d0156219805f0d9e0564029401f8f5a00a4008800900aa1f7c0a590cd1fae1d6447488e1116a2cb400f8fd915c20d4c517899f14610156014800900021f7c25b40538002323430481c7053100e60008345007100a6014862f00121eb473890cc80930224500403d829229ac32a89fc805f24742698a32805300043ac8011001200bc88484cb04b2017c1f187ad005a00a4551893709a500a63ac88e1165a022c019883311d22344471852f0e061754271881f005201242ac803c805b00042188d25005a2eea024cb2d041200fc15c8fd70c1e028c7f0402f801200cc01780478b62002c2c48d210a4e151c03f845e808300041a28c97207a0f8c443858b1a4100fe4618000807b27d43e08a268073325c1f1858b0b8500460088008806700041ac8b0e805f00042188d251776001c016c8450afe0bd2008c0012212132c02f81c9074e0f8c18589d50ab228f432c84310d32433c605400980220adc004801114c500260088a570022296400080110c661d644708b2d0bb223a445a88e316de2d340738bab001200b452981cb15aa0e4c5a8857f121a165a016ca3b0023004414882eb0c66002414b82d50eb22384596802d1ba61eb4245402d8002002400882970b1224340624011802200b454a8a9f148628b41e08b3103d500b60028011001200b4554894b150a293c51c85d90c660b7c3ac88e311c22dbc5a688731066039c28b80f503c61f5c3ff8e4505c22c22016c001001200b453d85571cbe278200fc0271451006638880008023002400c801f00222a7c54a8a790b4623cc3d6902e803f000400480190b12243438e40198012007c0178aa9000200cc01c89370eb2134c00c4033800200cc01cce8f07561c3a019c001126e1d644718b6f169a3ffc3d68aa315ae1adc3bd83890f263d3425c8b9e805f000401686330eb2238c5b78b4d0f5a2adc35b8b6101861dea016c01f00120004319875911c62dbc5d580e50806162448687ad1989009e1e082df165a20cc4ab8c1516c6009a014c9d300ce078c5aa402782be16ba008c7ad040900260048e8f00220a443ac813511c22cb447488b505aa0bac2458b8b1362)))) (q (q (ReplayFast.packedGroup 6 0x23c459680091e15005e00087790ef615fc1c480191f36005c0254009800e015c037873f00120f0419c805300ea007c389878904ae052c62c4075800201bc4e085910d19015e00080531dba0f643758ef1000e0cb429c806f192e1a340768e6300be16440ac816a80130024003405380ae007c003832d00de014c00081c7060e0324265805f0d1901be7b7800080af000402b8fe91d620ea400f8699009d015e0008007003e00c41968c970d1a017c2c8815904e201143ae8ada80a710d419c8486809f10cc2ba8052803f001c3d6801f188900ae1cd83390635007e00387ad065a007c6a7802a809b07941a0831a803f001c3d6801f188900c61d58000803f1eb4003801f005743f4011c001018e358c5f9827d1d89007e3d682b700021eb442a8a59003e18cc52b401f8f5a29640008007065a007c42a83ab063e1c740328023002619e428981590afe0c0c21182cb0712015c3a5877d03aa1b94046402380020eac18f80650e22056400981ef0596015a00fc0010756352c884801306060a4c165805703de1a4a00ec0010b1200642918527085a3d7a005ca07068227aa004c9d50672288a003c009000e0132004c007033e002416a801d05f600ac005802307361014163864f05aa30c4163864f0eb21e2437288e110662d5465181d51e0a24e415b8001019a007c01a40238016001c0158009056e000425b8001012e00d2005c007003a0bec01582c70c9e0b540cf83b500120a443ac88e311c2210459688331aa2002c1cd840505be337c4ab8ae116aa328c0af8b630dca129c03785030ff6202c40d8023054215bc3dc81910705008e16f8031032208ec12f804f209d002e00382b7000e0b5400e82fb00560b1c327875911c22cb4011813b001201ac14b800b1b1901ae04e897f0415011e000834703ee3b5c3338ef3008a02b4077402b80123c0c003801d05f60b540cf800905222b2c4708b2d1066008c015839b080a2b845aa8d8d0dca07541718296805700040048023000e007417d82911596238459682d5020e0eb41558095052e0adc6c683bb16861ca403580c48047001c00e82fb05222b2c47186cb05aa23845968b6f004500760038134801700041dd84051c161ca45a1806b02f9001e00080750016001c0048047010e01d4015801d0016001c3bc857f1f2e00044868080810f01d4015801d0ece3f4a017c02f000100ae01580758012002c2728657010e022a032d1090001011e47b87c30eb21124017c35d006900ae00e8122804f35ac000401d8002002c03a800880370004867843a8017000400d82a5003a002c003854d17fa15fc5288559121a275a005c799001500763cd800b80360a94003800b0a9a01b43ac8bfd027e238c47488e116de2d344688b2d134200745318a5b14ba1ba45eb843d00421cc42b3880c803b009c003802f0016006c003854d00da1d644718b6f169a00741c882a513422ff42bf800901061e4c1058bb90a4612ac015400b8036128c003800b005f000418f80258b122432005c0010f5a006c15280070a5e00bc0bb875917fa238c2bf890d00160dc40128046805f00043d680070012198c5dc8589121a16c429181410a2200aa012c7ad00360a943ac88e3169a1dec5fe8725004a298a013c01b0945009600d82a50eb2238c5b789a111c220cc59680090c1a00940178027145900be3ac88e316de176c2134025804a28c200ec2a513421ad43bd813f148e290c2ed8ff50039006e3b3802f0036048a017c01b005e0192047c57f00e60c7a032c0071f2d00be00d80db000e002400087090a7244246a586c90f3a11640fd824d02ae02fa00dc7670002006c00387ad0a9a1d644708833165a238c5b7814b0d1200bc03280a5011e2ff42bf809b121a2c1204dc001000e15343ac88e316de02940478bfd0afe243404d40a596562682017c0010f5a001c017820b003600241a280f71f3a031c18f402f8f360004004801b0146082400387ad0a9a1d644708833165a052c3448065005e2a7c58289cb15ad00be003854d0eb2238459680a5005e134c1e08d8d1255029600280090c1a248452181e91445028e00086910dd60f5c346871500be127c3528dd104a22fcc03d401b8f36006a04ec001068a03dc5ad8b430b7e028c077401b801202743d68007041615343ac88e110662cb40a5868900820294032822b000a001c2a6875900362484521822113e10296000834501ee2d6c7ce85bf00ee028e38a8b4680372384419801a813b1d9c00387ad0a9a1d644708833165a00244bf814b0d120194041857f15ae2ff4499808e8107000488480130a720d5c4868523008a08bc5fb800d03ea3a2a032c0090c1a2adc5248a33004b0b7c1e08c1502be1f42003c0091e0602741528025000e01943038a570eb22ff44718a5b0afe2dbc2ad895a80cb000403280a3013a002401280070cd20eac14188e3169a1b2c7f68a5d0afe296c38881f10372243c0d086e5046a2c0438e40658106019400440a380020274041802504c601b41c48d63000e020c0048065014314ec4eb409d8ece020a04ac001068e0b12041c0250246001e3cd80010012001c03ace5f0069001e00080751cbe020c00386a7004a002434886070eb22ff4471857f16de27044d08b050136331203ac009004a001c14680750129020e003802500123c0c0a5828c800f) (q (ReplayFast.packedGroup 6 0x48c0008007016a002402a400394b2296c0018a5c80a3001c05880c1006e132a004c00900461eb43ac88e9116a000400f80070016016403088d70eb22384596800700a2418a030ca7b203e104a02cc0010012196408540098f5a000400f80070012002c1b88057806e013603284ca806f017c04680be8017021c33781110c161b7c05780ca80131eb4000800706ca19646a5806507ce1b7c2658591011a032c290810e800b238459688e9116a007c003837513d6278425989e28003000415b879b000a0204000800905f6007c00382d5022e0794026890111c22cb43b783ad0276041c16340058f3600040408009000e0b5424580ad000a0162004c00102690016000801f009a07941758291000e0dd487388f31e2a23a447085a703be22d459682ee8003045401b801f000e0dd401182a50102015c000806900123254002875917fa01b454f894b1562238c2c185810bb603545b78b4d01cd002600f8007013602c407a83d1170a073446f400180ae020401182a5006e002c00f800706ea01a403d8c950eb22ff403688e30afe160c2c08b6f0012035412c85391382148c032821b041608bc0308d11020a0034154800080f7026c06080b101ea0f445c280f3039a0e1c000876c80af020401182a5006e002c00f820900ae01ec04c81d305062ff447188e116de2d343658b2d0366295c55885db0141026602b801f000e01fc07180bd023101ee00f800700e6031c062807b07be398c03b80cd014e027400940578016001c02b8069806e048a02bc09b00fe03fc07280a700ee10a422c841709820412002c0370016183400f8c950eb2238c5b78009198a20e400f8c95000a01a44f74037803e00dc18f803700460a943d6801f00ae43f45fe875911c62dbc4708b2d0afe002c291841912d2036c0328539003e001c6a5879d041a00340c284591a023a641ee81090e46315a01bc023054a1eb400f805721fa1d644718b4d0ef60e245fe857f0086002c111850b083201f401b80c880af008c15287ad0016007c02b80451226019e3318bb900ca042400981f1121e1d041164057803e001c03381d31ed62ff4471857f169a00643bd808303e20e24025c0a91c4202bc0ac400b822a012c003837500460a9461980e10132002c03686ed21ce04fc4718b6f169a2eac0738ff501a9002e00f8057001503860118c33054a012c00f87ad21fa03dc52b40a18b0616042f980e701c206340c587e90a2e15ac34d8a7c8097046c02580a08237001c03f80bd01c6012c00f811982b2244a08bc0ad000d012e02581158ed6001a04cca99152a2a7c0018a968097012c00f8099004630cc52b811503a603da08ac07314c6296c52c80851162240c4c287eb1b6103de5fe87590afe05ca04cc04b003e001c07f80e501ee068c0118c330132045444f85f31156041447c8f48822b2ff42bf8104815b01fc07b80bd0025028600f80a0813f16a41e4878a80970a94011c76f000d007e011801f056d00de0d181f314ad008e00380370045012602580488047008c00380ad0062149c762857f014a03bc04f876f0811027e00f80231eaa027a011c79900450016002822080d300140f4400180d20002088cb3b0001043e4228000821b3fa4000410b896e0002084c1fb0001041656d800082070dfc000410195ea000207fc83b000103f61f1800081f737ec00040f98c8e000207bc32f000103d67a6800081e31c3400040df81be0002077cd63000101de03b800081db2fcc00040eb8bfa0002074d101000100d601a800081cb1a3400040e3a27e0002070c0050ed10366807800081af3a1400040d5800a1f52042c085000103468008000819f338c00040cd9f7e0002065cf43000103262638000818f3b5c00040c59dba0002061cdf30001030614e8000817f37d400040bd992e000205cc8ed000102d657d800081630d1400040af81920002056c0c7000102ae17e800081530c2400040a7860a0002052c3a3000102761d2800081370e740004097874e0002046c1c90001022e0de8000811307040004087838e0002041c1b9000101fe1ab800080e70d1c0004023800e008c01bc001018e2b2425e84331d8d008e00f82b70002007c018803702ee008c7aa875911c62d340038087121900960128000806f0004018801f0106031c0458001018e00c400f80831eaa144c0038661011233ac0398e750b223a147a1807f0e9606f415283bd0ba6172c01b81291c760eec0ba408b9eaa001c87388e3169a149c043c57f0ede1ad2041c00700022fcc6b1827d074a01c2040c365000d01e64708b2d11d222d4003837514ea27d4535832114d9007e0008ce3000d0026052893e800f007c04084d7000e007c04081d321fa0cb400480790102007c05040798002171403c89a51da207441924081800200c4003801f1eaa2fcc6b1815100e5007e3cd80098012007c091407580022fcc6b181510a45012e31b8ed2801300040048007065a012c64a8c9700ea0f541f1407580020024003804b192a010c005801f065a015c02d80b71f3a01dc489806f803211342e8894080af013484083410429012e0048007065a012c49c80538c020002025c0011e7639f41d380708013014c00f8007065a01bc0048913005700040418e75074e3a9a004c001000e015c037802b003e1c4c0298195113e1adc1968075002e) (ReplayFast.packedGroup 6 0x188460689350b06160406a80211236039a00ac0010016000c00a8011002e004c3d18239092a02b41098607003223dc47c88f1115223444608b2d012238040d382808033003c00580030012001c0008011002a005c00987a3000a125400680ad0c0e033c2ae8239181a24d42bf85830b02270406a831d04d22f546e040138016000400780150006005c008855d047200340028367092a188466f83c11b7e2edc2b59098801b002c09180090032004c006401980021e8c005800f000600240008017000e004400a84950c4200141b383c119be240c5a68c7b072636545db800d1e06009c1a582130ca62034629400d800209240078003000e00540088001002e002c11c800506ce12543108cdf0782240c5db9099169a12bc49a8fff07261be2002c00b0246003c0058009003600340028018801b00041d88019003600240588b8507a2026c6e580cf001a03d200dc3650033003c2518019000200e41d8401980021e8c1d8800f0002004400380090006002c00b80150aba08e424a86210162006418e801d0696153405980850b1200944668903016e1ab469f87550f2e21b40cc81030802125a00cc0090162016a00bc00f00020dba00ac00f0006002c000838c8027033c01a400f80020ec4004800f006600d2007c001002a1dbc00083b10022000c000814b0026003c49c849504721adc00b831d00320d9c04780dc803302c4029831e802f0044000800300160024009800f04161e8c24a82390d6e181c109806b083e0d9c02082a3066a14e43078109114a23c43bc857f0a46106411785f917ee068c4e6400f80020ec4008800b0002000c003814b0f46125411c86b70026181c1098689002e0d9c05d83c112aa003c18e85a301ba363443f908b0b06160448185dd0bbe0e4416688410f9e20546a4400f8012004c56f8b17012616ec02189c101be39e406b800e802f002400982ab016202f400b80b7008602e40378076802f03b4077827d00e1004e0008013002b1e6c1d84013801200bc0098001015a0ec2009c009001600043d18495002a0d9c1e083b100fe004c018802b063d004e00080090cd2052c24a801302260c72009c00300fe004c6c68903169a005a00ac009012a031c06281f700e605bc30f8975002a368c1f580471f1e01d473240158012002c04a806b0145004e00880030012000435386b701d208e2004c00107621e6c00580010022000c13d8495081e1bbc009834b0c72006400a836700360e341b785e1003e02d40048212803f000400880030bc20d9c37787a301760f0481d8bb70ad63f7a00dc00b0002103c009803f053203c402640158002002c20780b10032005402b84a2803300040018011000e09ec009834b0c721254377814b06de0064109801b06ce2d2c4588be3169a233c6c086ad18421e4c63d401b8002052c009834b04f6125400f831d0036092200fc00b0002103c00980290033002c00080110006001c13d80130696052c1b78495071a18e41f485e10dde103c05a87a300320d9c7348cdb0782140448180631fbe2d3424b8c7b1b2a0e1200dc00b0002000c0088007071a18e41b783e90bc210fc6f0907f06ee22c200cc10d012e0132009c00b00020044001827b092a1bbc207801300320d9c00d836f0bc21a64109863b00132d2c4c680088037002c000840f0862006a00cc00b0002103c05880bd01fa017c0ac40158016000402e840e8027002c00087df081d0046005800106c100360e6807b11bd002e00087628013386c3c3400780022dfa001c66b0003007c00080090006001c01a845c800f007c00480350006007c18d800900020a4432482c70aae04dc14b40038012007c01a8003000205dc303801f008600243178007001600341b88513044633ac21680c3017e029c057807701160562006c003003e002c01182a5000205dc30380430012001c65382230a161064216807d018615fc2908779015223dc38e81a31152296c2ed85f68017000c1cc800080070454004801f006a002c091800100061532005c00b0012007c01a400b8012007c00680450015003600480010c5e001c2898ceb001a00442ca8e75002602a403b81f11c4100460068009000e006404181f10095003600480070186029404e842d0b22004c29281cf007602ac0f8874121a1002e033831e80130024000800b219a1a64024400b80120004003800b0cb200f2004c0090002007c38e86330e1d002600090c91d1e081431780070a26019424081590026017c06880cb00ee09140d087431caa089400684890a423442001c00701c601fc05e81588003045400f8001006a0024091801f00060c6c00880008013000c0008007016a079417587ad05f6122c004839b00462d741d6400980a20002001c003065a000400f80070012020400a8101192a43f40118004802b0024001832d0002007c003801521fa074c04380f901b202fc057804e802b000c000801f000e02d40288c948013000c000801f000e002c3d690fc8007000400f803500050016013809b01620f4406080fb01ea00dc5c2867b01120b447be825307fe0e1c0b180148007000c02a80090eb223a445a88d111c61b2c5a6800706ea252c5548f9515622adc3d58bfd0ef61b14846896d004204fc14784af03f1000e0008007001201543ac8003016a0014026805f005a156403c40558012))) (q (ReplayFast.packedGroup 2 0x3400a837518f6308409f858101aa09640264015801e128c006401380020ec400780010016000c00b8011002608e4006800506ce125431080150696153400c88f711f223c445488d111822cb470088fd07fa2c0404f8789031613fc12d80d28033000400b800f0016001c00880030026157411c800d092a) (q (ReplayFast.packedGroup 1 0x2c0078011002e00040048013000a1254310800d006600546e0878917ae0c741dd859f009a151c2a584590fe203ac7674003800e005c00180110026) (ReplayFast.packedGroup 0 0x107621e6c00083b1000a240c5a68002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474796 : (runProg 6 (evenMask 217) (s2474796,get4 s2474796 0) p2474796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h105 h106 h112 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474796 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z4044,Z945,Z945⟩,Z1640,Z2586⟩,⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4129,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1846 u108 108),Z2696⟩,⟨⟨Z555,Z3881,Z555,Z555⟩,Z1312,Z2023,Z2823⟩,⟨⟨(R u112 Z781 112),Z3972,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1453 u61 61),Z2337,(R u128 (R u125 Z3188 125) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z4062,Z977,Z977⟩,Z1705,Z2630⟩,⟨⟨(R u1 Z383 1),Z3767,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,(R u125 Z2735 125)⟩,⟨⟨(R Z602 u5 5),Z3911,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u106 Z2161 106),Z2854⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3988,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,Z2393,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨Z187,Z3591,Z187,Z187⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1760,Z2657⟩,⟨⟨(R u106 Z457 106),Z3806,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1191,(R u70 Z1940 70),Z2770⟩,⟨⟨(R u70 Z661 70),Z3932,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,Z2185,(R u128 Z2894 128)⟩,⟨⟨Z880,Z4008,Z880,Z880⟩,Z1547,Z2419,Z3331⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3642,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),(R Z4100 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1798,Z2679⟩,⟨⟨Z503,Z3858,Z503,Z503⟩,(R u57 Z1231 57),(R u7 Z1977 7),Z2803⟩,⟨⟨(R u7 Z706 7),Z3951,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R (R u44 (R Z2249 u42 42) 44) u48 48),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z911,Z4026,Z911,Z911⟩,Z1573,(R u57 Z2499 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4048,Z951,Z951⟩,(R u1 Z1653 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3730,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1851 u108 108),Z2700⟩,⟨⟨(R Z576 u108 108),Z3886,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1320 u89 89) u122 122),(R u112 Z2042 112),Z2833⟩,⟨⟨(R u1 Z795 1),Z3976,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R u112 (R u106 Z2356 106) 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,Z4067,Z998,Z998⟩,(R u106 Z1724 106),(R Z2643 u113 113)⟩,⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4157,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1903 u69 69),Z2754⟩,⟨⟨Z618,Z3916,Z618,Z618⟩,(R Z1373 u123 123),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2862⟩,⟨⟨Z854,Z3992,Z854,Z854⟩,Z1519,Z2398,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3598,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1039,Z4086,Z1039,Z1039⟩,Z1773,Z2661⟩,⟨⟨(R u106 Z466 106),Z3825,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1200,(R u70 Z1950 70),Z2782⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R (R Z2218 u105 105) u108 108),(R u128 Z2903 128)⟩,⟨⟨Z889,Z4012,Z889,Z889⟩,Z1553,Z2434,Z3341⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1074 6),Z4106,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u44 Z1804 44),Z2683⟩,⟨⟨Z510,Z3862,Z510,Z510⟩,Z1271,(R u71 Z1991 71),Z2808⟩,⟨⟨(R u71 Z723 71),Z3956,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1422,Z2280,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z921,Z4030,Z921,Z921⟩,Z1583,(R u57 Z2506 57),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z4053,Z963,Z963⟩,(R u65 Z1670 65),Z2601⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3739,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2706⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1328,(R u112 Z2051 112),Z2838⟩,⟨⟨(R u1 Z804 1),Z3980,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R u112 (R u106 Z2366 106) 112),(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3570,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,(R u106 Z1733 106),Z2648⟩,⟨⟨Z424,Z3786,Z424,Z424⟩,⟨Z1158,Z4161,Z1158,Z1158⟩,(R u6 Z1915 6),Z2760⟩,⟨⟨(R Z630 u69 69),Z3922,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1378,(R u44 Z2171 44),(R Z2880 u64 64)⟩,⟨⟨Z863,Z3998,Z863,Z863⟩,Z1529,(R u112 Z2409 112),Z3317⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3606,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),(R Z4090 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1778,Z2665⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,Z1212,(R u7 Z1962 7),Z2786⟩,⟨⟨(R u70 Z679 70),Z3943,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z896,Z4016,Z896,Z896⟩,Z1561,(R u128 (R u112 Z2475 112) 128),Z3373⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3675,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4110,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1822,Z2687⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,Z1283,(R u71 Z1999 71),Z2812⟩,⟨⟨(R u71 Z730 71),Z3962,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,(R Z2297 u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z928,Z4034,Z928,Z928⟩,(R u128 Z1617 128),(R Z2562 u58 58),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z4058,Z973,Z973⟩,Z1693,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3749,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1130 7),Z4149,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R Z2722 u61 61)⟩,⟨⟨Z593,Z3907,Z593,Z593⟩,(R Z1346 u59 59),(R u57 Z2078 57),Z2847⟩,⟨⟨Z814,Z3984,Z814,Z814⟩,(R Z1502 u32 32),(R u112 Z2371 112),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3577,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z4076,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1747,Z2653⟩,⟨⟨Z448,Z3792,Z448,Z448⟩,⟨(R Z1184 u32 32),Z4165,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1923 6),Z2765⟩,⟨⟨(R u6 Z642 6),Z3928,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u44 Z2177 44),(R Z2884 u64 64)⟩,⟨⟨Z873,Z4004,Z873,Z873⟩,Z1533,(R u112 Z2414 112),Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,(R Z4096 u32 32),Z1057,Z1057⟩,Z1786,Z2675⟩,⟨⟨Z495,Z3835,Z495,Z495⟩,(R u57 Z1223 57),(R u7 Z1971 7),Z2796⟩,⟨⟨(R u7 Z700 7),Z3947,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,(R u44 Z2243 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z4020,Z902,Z902⟩,Z1566,(R u57 Z2490 57),Z3380⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4125,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1831,Z2692⟩,⟨⟨Z527,Z3877,Z527,Z527⟩,(R Z1294 u58 58),(R u71 Z2004 71),Z2817⟩,⟨⟨(R u112 Z772 112),Z3968,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1433,(R u125 Z2312 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z935,Z4039,Z935,Z935⟩,(R u128 Z1629 128),(R Z2567 u58 58),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z4045,Z947,Z947⟩,(R u1 Z1644 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4130,Z1105,Z1105⟩,(R Z1847 u108 108),Z2697⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,(R (R Z1317 u89 89) u122 122),(R Z2033 u48 48),Z2824⟩,⟨⟨(R u112 Z784 112),Z3973,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1454 u61 61),Z2339,Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3547,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z980,Z4063,Z980,Z980⟩,(R Z1715 u42 42),Z2639⟩,⟨⟨(R u1 Z386 1),Z3771,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4154,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1900 u69 69),(R u125 Z2740 125)⟩,⟨⟨Z607,(R Z3913 u32 32),Z607,Z607⟩,(R (R Z1370 u89 89) u123 123),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2856⟩,⟨⟨Z845,(R Z3989 u32 32),Z845,Z845⟩,Z1512,Z2394,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z188,Z3593,Z188,Z188⟩,⟨Z1034,Z4083,Z1034,Z1034⟩,Z1763,Z2658⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,Z1193,(R u70 Z1944 70),Z2771⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1400 u32 32),(R Z2196 u59 59),(R u128 Z2896 128)⟩,⟨⟨Z882,Z4009,Z882,Z882⟩,Z1549,Z2421,Z3333⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3644,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),(R Z4101 u32 32),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,Z2680⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,(R u57 Z1232 57),(R u7 Z1978 7),Z2805⟩,⟨⟨(R u71 Z714 71),(R Z3953 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,Z2276,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z913,Z4027,Z913,Z913⟩,Z1578,(R u57 Z2502 57),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4049,Z952,Z952⟩,(R u1 Z1655 1),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3732,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2701⟩,⟨⟨(R Z577 u108 108),Z3896,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1321 u122 122),Z2043,Z2835⟩,⟨⟨(R u1 Z798 1),Z3977,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R u112 Z2357 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z999,Z4068,Z999,Z999⟩,(R u106 Z1727 106),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3780,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4158,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2755⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2863⟩,⟨⟨Z856,Z3995,Z856,Z856⟩,Z1520,Z2399,(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3599,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z4087,Z1041,Z1041⟩,Z1774,Z2662⟩,⟨⟨Z468,Z3826,Z468,Z468⟩,Z1202,(R u70 Z1951 70),Z2783⟩,⟨⟨(R u70 Z673 70),Z3937,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2908⟩,⟨⟨Z892,Z4013,Z892,Z892⟩,(R Z1555 u32 32),(R u128 (R u112 Z2464 112) 128),Z3351⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3661,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1076 6),Z4107,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,Z2684⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,Z1274,(R u71 Z1993 71),Z2809⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,Z2281,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z924,Z4031,Z924,Z924⟩,Z1584,Z2511,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z4054,Z964,Z964⟩,(R u65 Z1673 65),(R Z2615 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3742,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1863,Z2707⟩,⟨⟨Z581,Z3904,Z581,Z581⟩,Z1333,(R u112 Z2054 112),Z2839⟩,⟨⟨(R u1 Z808 1),Z3981,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R u112 (R u106 Z2367 106) 112),(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3572,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,(R u106 Z1736 106),Z2649⟩,⟨⟨Z427,Z3787,Z427,Z427⟩,⟨Z1163,Z4162,Z1163,Z1163⟩,(R u6 Z1918 6),Z2761⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,Z1379,(R u44 Z2172 44),(R Z2881 u64 64)⟩,⟨⟨Z866,Z4001,Z866,Z866⟩,Z1530,(R u112 Z2410 112),Z3318⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3608,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),(R Z4092 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1780,Z2666⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,Z1213,(R u7 Z1965 7),Z2790⟩,⟨⟨Z682,Z3944,Z682,Z682⟩,Z1410,(R u44 Z2231 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z897,Z4017,Z897,Z897⟩,Z1562,(R u128 (R u112 Z2477 112) 128),Z3375⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3677,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4111,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1826,Z2688⟩,⟨⟨Z521,Z3874,Z521,Z521⟩,(R Z1291 u58 58),(R u71 Z2000 71),Z2813⟩,⟨⟨(R u71 Z732 71),Z3965,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,(R Z2299 u61 61),(R u125 Z3155 125)⟩,⟨⟨Z929,(R Z4035 u32 32),Z929,Z929⟩,(R u128 Z1623 128),(R Z2563 u58 58),Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z974,Z4059,Z974,Z974⟩,Z1694,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1132,Z4150,Z1132,Z1132⟩,Z1879,(R Z2725 u61 61)⟩,⟨⟨Z596,Z3908,Z596,Z596⟩,(R Z1348 u59 59),(R u57 Z2080 57),Z2849⟩,⟨⟨(R u65 Z821 65),Z3985,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),(R u106 Z2372 106),(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4077 u32 32),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1749,Z2654⟩,⟨⟨Z450,Z3801,Z450,Z450⟩,⟨(R Z1187 u32 32),Z4166,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1925 6),Z2766⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u44 Z2179 44),(R Z2885 u64 64)⟩,⟨⟨Z875,Z4005,Z875,Z875⟩,Z1534,(R u112 Z2415 112),Z3325⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3633,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),(R Z4097 u32 32),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,Z2676⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,(R u57 Z1225 57),(R u7 Z1973 7),Z2797⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R (R u44 (R Z2244 u42 42) 44) u48 48),(R u128 Z3096 128)⟩,⟨⟨Z903,Z4022,Z903,Z903⟩,Z1567,(R u57 Z2493 57),Z3382⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4126,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1837,Z2693⟩,⟨⟨(R u44 Z537 44),Z3878,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1295 u58 58),Z2005,Z2819⟩,⟨⟨(R u112 Z775 112),Z3969,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1440,(R u125 Z2316 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z937,Z4041,Z937,Z937⟩,(R u128 Z1632 128),Z2579,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z949,Z4046,Z949,Z949⟩,(R u1 Z1647 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z315,Z3725,Z315,Z315⟩,⟨Z1110,Z4131,Z1110,Z1110⟩,(R Z1849 u108 108),Z2698⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,(R (R Z1318 u89 89) u122 122),Z2038,Z2829⟩,⟨⟨Z786,Z3974,Z786,Z786⟩,(R u125 Z1470 125),(R (R Z2351 u42 42) u48 48),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,(R Z4064 u32 32),Z985,Z985⟩,(R u106 Z1721 106),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z391,Z3775,Z391,Z391⟩,⟨(R u71 Z1148 71),Z4155,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1901 u69 69),(R Z2749 u113 113)⟩,⟨⟨Z610,(R Z3914 u32 32),Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2859⟩,⟨⟨Z847,(R Z3990 u32 32),Z847,Z847⟩,Z1513,Z2395,(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨Z189,Z3595,Z189,Z189⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1768,Z2659⟩,⟨⟨(R u106 Z460 106),Z3823,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1194,(R u70 Z1947 70),Z2776⟩,⟨⟨(R u70 Z667 70),Z3934,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,Z2214,(R u128 Z2899 128)⟩,⟨⟨Z884,Z4010,Z884,Z884⟩,Z1550,Z2425,Z3335⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4103,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2681⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,Z1269,Z1979,Z2806⟩,⟨⟨(R u71 Z717 71),(R Z3954 u32 32),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,Z2277,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z916,Z4028,Z916,Z916⟩,Z1579,(R u57 Z2503 57),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R Z4050 u32 32),Z956,Z956⟩,(R u1 Z1656 1),Z2594⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3733,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),Z4136,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1854,Z2703⟩,⟨⟨(R Z578 u108 108),Z3900,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1322,(R u112 Z2045 112),Z2836⟩,⟨⟨(R u1 Z800 1),Z3978,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,(R u106 Z2360 106),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4070,Z1000,Z1000⟩,(R u106 Z1730 106),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3783,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4159,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2756⟩,⟨⟨(R Z627 u69 69),Z3920,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2871⟩,⟨⟨Z858,Z3996,Z858,Z858⟩,Z1525,Z2401,(R u128 (R u112 Z3310 112) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3602,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z4088,Z1043,Z1043⟩,Z1775,Z2663⟩,⟨⟨Z474,Z3827,Z474,Z474⟩,Z1207,Z1952,Z2784⟩,⟨⟨(R u70 Z676 70),Z3938,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z894,Z4014,Z894,Z894⟩,(R Z1557 u32 32),(R u128 (R u112 Z2469 112) 128),Z3353⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3663,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1077 6),Z4108,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1810 44),Z2685⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,Z1280,(R u71 Z1994 71),Z2810⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,Z2283,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z925,Z4032,Z925,Z925⟩,Z1585,Z2541,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z4056,Z966,Z966⟩,(R u65 Z1679 65),(R Z2616 u59 59)⟩,⟨⟨Z368,Z3743,Z368,Z368⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2713⟩,⟨⟨Z587,Z3905,Z587,Z587⟩,(R Z1344 u59 59),Z2060,Z2844⟩,⟨⟨(R u1 Z809 1),Z3982,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,(R u112 (R u106 Z2368 106) 112),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3574,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,Z1742,Z2651⟩,⟨⟨Z433,Z3789,Z433,Z433⟩,⟨Z1170,Z4163,Z1170,Z1170⟩,(R u6 Z1920 6),Z2762⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u44 Z2174 44),Z2882⟩,⟨⟨Z868,Z4002,Z868,Z868⟩,Z1531,(R u112 Z2412 112),Z3319⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1054 u69 69),(R Z4093 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1783,Z2667⟩,⟨⟨Z490,Z3832,Z490,Z490⟩,Z1215,(R u7 Z1967 7),Z2791⟩,⟨⟨Z686,Z3945,Z686,Z686⟩,Z1411,(R u44 Z2232 44),Z3052⟩,⟨⟨Z898,Z4018,Z898,Z898⟩,Z1563,(R u128 (R u112 Z2481 112) 128),Z3376⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3684,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4112,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1828,Z2689⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2814⟩,⟨⟨Z735,Z3966,Z735,Z735⟩,Z1428,(R Z2301 u61 61),Z3158⟩,⟨⟨Z931,Z4036,Z931,Z931⟩,(R u128 Z1626 128),(R Z2565 u58 58),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3540,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z4060,Z975,Z975⟩,Z1696,Z2626⟩,⟨⟨(R u1 Z377 1),Z3757,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1880,(R Z2726 u61 61)⟩,⟨⟨Z599,Z3909,Z599,Z599⟩,Z1353,(R u57 Z2081 57),Z2850⟩,⟨⟨(R u65 Z824 65),Z3986,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R u106 Z2374 106),(R u128 Z3301 128)⟩⟩,⟨⟨⟨Z161,Z3581,Z161,Z161⟩,⟨(R Z1029 u5 5),Z4078,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1752,Z2655⟩,⟨⟨(R u106 Z451 106),Z3803,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R Z1189 u32 32),Z4167,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1926,Z2767⟩,⟨⟨(R u6 Z651 6),Z3930,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,Z2181,(R u128 Z2887 128)⟩,⟨⟨Z876,Z4006,Z876,Z876⟩,Z1545,(R u112 Z2416 112),Z3327⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3635,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),(R Z4098 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1794,Z2677⟩,⟨⟨Z499,Z3839,Z499,Z499⟩,(R u57 Z1226 57),(R u7 Z1974 7),Z2800⟩,⟨⟨(R u7 Z703 7),Z3949,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R (R u44 (R Z2245 u42 42) 44) u48 48),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z905,Z4023,Z905,Z905⟩,Z1571,(R u57 Z2496 57),Z3384⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4127,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1838,Z2694⟩,⟨⟨(R u44 Z542 44),Z3879,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1307,Z2011,Z2820⟩,⟨⟨Z777,Z3970,Z777,Z777⟩,(R Z1450 u61 61),(R Z2324 u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z939,Z4042,Z939,Z939⟩,(R u128 Z1633 128),Z2580,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,Z4047,Z950,Z950⟩,(R u1 Z1650 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3727,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1850 u108 108),Z2699⟩,⟨⟨(R Z575 u108 108),Z3884,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1319 u89 89) u122 122),(R u112 Z2039 112),Z2832⟩,⟨⟨Z792,Z3975,Z792,Z792⟩,(R Z1475 u89 89),(R (R Z2355 u42 42) u48 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3551,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z4065,Z986,Z986⟩,Z1722,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1902 u69 69),Z2753⟩,⟨⟨Z613,Z3915,Z613,Z613⟩,(R (R Z1372 u89 89) u123 123),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2860⟩,⟨⟨Z849,Z3991,Z849,Z849⟩,Z1518,Z2396,(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨Z190,Z3596,Z190,Z190⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1769,Z2660⟩,⟨⟨(R u106 Z463 106),Z3824,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1196,(R u70 Z1949 70),Z2780⟩,⟨⟨(R u70 Z668 70),Z3935,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u128 Z2902 128)⟩,⟨⟨Z886,Z4011,Z886,Z886⟩,Z1552,Z2427,Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4104,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u44 Z1801 44),Z2682⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,Z1270,(R u71 Z1988 71),Z2807⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2278,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z919,Z4029,Z919,Z919⟩,Z1582,(R u57 Z2505 57),Z3407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z4051,Z962,Z962⟩,(R u1 Z1659 1),Z2598⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3735,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),Z4137,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1857,Z2704⟩,⟨⟨(R Z579 u108 108),Z3902,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1327,(R u112 Z2048 112),Z2837⟩,⟨⟨(R u1 Z802 1),Z3979,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R u106 Z2362 106),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z4071,Z1001,Z1001⟩,Z1731,Z2647⟩,⟨⟨Z421,Z3784,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4160,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2758⟩,⟨⟨(R Z628 u69 69),Z3921,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,Z2170,Z2875⟩,⟨⟨Z860,Z3997,Z860,Z860⟩,Z1526,(R Z2404 u48 48),(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3603,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,Z4089,Z1048,Z1048⟩,Z1777,Z2664⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,Z1210,Z1958,Z2785⟩,⟨⟨(R u70 Z677 70),Z3942,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,(R (R Z2221 u108 108) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z895,Z4015,Z895,Z895⟩,(R Z1558 u32 32),(R u128 (R u112 Z2471 112) 128),Z3372⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3670,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4109,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1812,Z2686⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,Z1281,(R u71 Z1997 71),Z2811⟩,⟨⟨(R u71 Z729 71),Z3961,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,Z2289,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z926,Z4033,Z926,Z926⟩,Z1586,Z2548,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z4057,Z972,Z972⟩,(R (R Z1687 u105 105) u113 113),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),(R Z2721 u61 61)⟩,⟨⟨Z590,Z3906,Z590,Z590⟩,(R Z1345 u59 59),(R u57 Z2076 57),Z2845⟩,⟨⟨(R u1 Z811 1),Z3983,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R u112 Z2369 112),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3575,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z4075,Z1022,Z1022⟩,Z1746,Z2652⟩,⟨⟨(R Z443 u42 42),Z3791,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1176,Z4164,Z1176,Z1176⟩,(R u6 Z1921 6),Z2764⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u44 Z2175 44),(R Z2883 u64 64)⟩,⟨⟨Z872,Z4003,Z872,Z872⟩,Z1532,(R u112 Z2413 112),Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1055 u69 69),(R Z4095 u32 32),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1784,Z2674⟩,⟨⟨Z493,Z3833,Z493,Z493⟩,(R u57 Z1220 57),(R u7 Z1968 7),Z2792⟩,⟨⟨(R u7 Z697 7),Z3946,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,(R u44 Z2233 44),(R u44 Z3072 44)⟩,⟨⟨Z900,(R Z4019 u32 32),Z900,Z900⟩,Z1565,(R u112 (R Z2483 u108 108) 112),Z3378⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1829,Z2690⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2815⟩,⟨⟨Z771,Z3967,Z771,Z771⟩,Z1430,(R Z2302 u61 61),Z3178⟩,⟨⟨Z933,Z4038,Z933,Z933⟩,(R u128 Z1628 128),(R Z2566 u58 58),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,Z4061,Z976,Z976⟩,Z1699,Z2627⟩,⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1881,(R u125 Z2728 125)⟩,⟨⟨(R Z601 u5 5),Z3910,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R u57 Z2083 57),Z2853⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2382,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨Z163,Z3589,Z163,Z163⟩,⟨Z1031,Z4080,Z1031,Z1031⟩,Z1754,Z2656⟩,⟨⟨(R u106 Z454 106),Z3805,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1190,(R u70 Z1938 70),Z2768⟩,⟨⟨(R u6 Z653 6),Z3931,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,Z2183,Z2889⟩,⟨⟨Z878,Z4007,Z878,Z878⟩,Z1546,(R u112 Z2418 112),Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),(R Z4099 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1795,Z2678⟩,⟨⟨Z501,Z3854,Z501,Z501⟩,(R u57 Z1229 57),(R u7 Z1976 7),Z2801⟩,⟨⟨(R u7 Z704 7),Z3950,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R (R u44 (R Z2246 u42 42) 44) u48 48),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z907,Z4025,Z907,Z907⟩,Z1572,(R u57 Z2497 57),Z3385⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4128,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,Z2695⟩,⟨⟨(R u44 Z543 44),Z3880,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1309,Z2017,Z2821⟩,⟨⟨(R u112 Z778 112),Z3971,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1451 u61 61),Z2329,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z942,Z4043,Z942,Z942⟩,Z1634,Z2583,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474796 ok2474796)
