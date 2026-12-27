import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2473943 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 15033171985) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 105015911309487) (lf 8389369885)) (node (node (lf 1433735) (lf 3391803) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 128655075131446) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 7181459523)) (node (node (lf 18143619768341) (lf 3457387) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 131957099724906) (lf 3691405347) (lf 3691405347)) (lf 7315529805) (lf 62129722712165)) (node (node (lf 14832345237) (lf 15033475168) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 6241804357) (lf 141303419347121))) (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 100065759117336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779502624) (lf 6510338135)) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 117660629778496) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 7449927719)) (node (node (lf 119307280490633) (lf 3408249) (lf 119307280490633) (lf 119307280490633)) (lf 34638307581975) (lf 5436465227) (lf 139104127639781)) (node (node (lf 12819112095) (lf 10200743943) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 122060287959238) (lf 1876149))) (node (node (node (lf 1630343) (lf 3244315) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 105564391079976) (lf 2751782949) (lf 2751782949)) (lf 9445602264933327044768) (lf 122610245099679)) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 972891882211819716) (lf 6912811049)) (node (node (lf 87421711769747) (lf 3383707) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 16040714443) (lf 7584211023)) (node (node (lf 53330676293657) (lf 14630838362) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 1117015867454570648) (lf 17249050845))) (node (node (node (lf 1417361) (lf 3195179) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 14631207002) (lf 1400875) (lf 1400875)) (lf 4899512387) (lf 123709890961569)) (node (node (lf 84023517546408279781031942) (lf 3408225) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416622121) (lf 138553095848026) (lf 35737416622121) (lf 35737416622121)) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 4093878299) (lf 11275378728) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 132506252353743) (lf 1080995317913796782)) (node (node (lf 8265006124671624741008) (lf 10201735192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211759) (lf 122060489179290) (lf 141303956250817)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 15435874321) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299262110) (lf 139103053766861)) (node (node (lf 1695919) (lf 3277117) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 105565599039546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687948871) (lf 6778806341)) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11289668611578869858322) (lf 138554572243056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 14027432139) (lf 68726792478797)) (node (node (lf 2214846487) (lf 15436128358) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 186922480205844) (lf 9445818464107209818288))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 117657945423896) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 6376087639)) (node (node (lf 3422740499) (lf 3227975) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 126456722931776) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 15973802150)) (node (node (lf 7969714099905612644488) (lf 3506553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579666835849238) (lf 5302214727) (lf 139104127639725)) (node (node (lf 14966579355) (lf 1474567) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 122060220711062) (lf 17249018073))) (node (node (node (lf 6198790635083801870468) (lf 3211553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670217) (lf 123156577386536) (lf 3288670217) (lf 3288670217)) (lf 5033730115) (lf 1843297)) (node (node (lf 810733704834072708) (lf 3359063) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 972891882211819656) (lf 8121000009)) (node (node (lf 120407060603027) (lf 3506559) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 8781650092566125297862) (lf 7449960495)) (node (node (lf 106113677910173) (lf 15301927012) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138605) (lf 52232909905947) (lf 1153060608667254972))) (node (node (node (lf 1679517) (lf 3211569) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 15704948842) (lf 58827831861283) (lf 58827831861283)) (lf 6778593349) (lf 8302034753247350751392)) (node (node (lf 100615985504407) (lf 3375461) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849709) (lf 131956428636256) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 13355938164705535279146)) (node (node (lf 6241394717) (lf 12214902838) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 132506252353737) (lf 1974385)) (node (node (lf 3422855203) (lf 1474705) (lf 3422855203) (lf 3422855203)) (lf 4362592287) (lf 53332555816989) (lf 1157563659344281792)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 16107044881) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356260921) (lf 1008927827197264028)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 123157785346106) (lf 4094009387) (lf 4094009387)) (lf 118210990497987) (lf 13134568224772871192612)) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12685058197) (lf 14027432133) (lf 68727060930605)) (node (node (lf 4228112411) (lf 16107217008) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 52232641470487) (lf 811059))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 126454038577176) (lf 100617059360931) (lf 100617059360931)) (lf 106115557171377) (lf 6376054815)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 138551351017536) (lf 15906349229) (lf 15906349229)) (lf 5436416069) (lf 130857387475110)) (node (node (lf 7969822190145161560200) (lf 3375485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 7449731143) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 12482723847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 136903762043081) (lf 2072701))) (node (node (node (lf 368657) (lf 3522851) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 131952670539816) (lf 92919941079177) (lf 92919941079177)) (lf 6644359235) (lf 12986944728738600452128)) (node (node (lf 47830433718291) (lf 3359067) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 8121098281)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 101553310987325458780586000) (lf 132507192090855)) (node (node (lf 123708011454623) (lf 15704580202) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472861) (lf 12765570287405265141786) (lf 25636356158))) (node (node (node (lf 385041) (lf 3359031) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 9445746396616225063072)) (node (node (lf 118208171532435) (lf 3359079) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 128658162139236) (lf 106114751766697) (lf 106114751766697)) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 10805813403) (lf 12885991488) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 712787) (lf 13577312605488510795824)) (node (node (lf 87650737709102135901454371) (lf 12483436602) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309039) (lf 68725718605901) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 35738222010401) (lf 53332690034775)) (node (node (lf 1319057) (lf 3391811) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 131953878499386) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 129757741613220)) (node (node (lf 88520954929289) (lf 3473779) (lf 88520954929289) (lf 88520954929289)) (lf 31339772796951) (lf 15906480325) (lf 132507057873125)) (node (node (lf 6375858207) (lf 16912523388) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 1540278906820018198) (lf 2040037))) (node (node (node (lf 581639) (lf 3424537) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 138548666662936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 123710025195679)) (node (node (lf 1677893651) (lf 3178833) (lf 1677893651) (lf 1677893651)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 6913040425)) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 14966989007) (lf 9298240007367613317292)) (node (node (lf 53330676293663) (lf 13422362631) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 123709622395033) (lf 208915598639164))) (node (node (node (lf 630813) (lf 3227943) (lf 630813) (lf 630813)) (node (lf 792726454291169416) (lf 12483723322) (lf 792726454291169416) (lf 792726454291169416)) (lf 13624713411) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 3162463) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 1925227)) (node (node (lf 981886983952629915) (lf 1187973) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974313) (lf 123709085573325) (lf 132507192058031)) (node (node (lf 123708011454617) (lf 16644104312) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 122060556427466) (lf 141304224686305))) (node (node (node (lf 1302673) (lf 3522871) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 119858981978166) (lf 102816082649251) (lf 102816082649251)) (lf 1026930679425286276) (lf 6778806307)) (node (node (lf 7895918115861830975622) (lf 3228009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084346957107568115856) (lf 128658296356966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 10805813397) (lf 14362386518) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594024) (lf 6107619411) (lf 141303419363537)) (node (node (lf 93469629776035) (lf 13422960712) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405487) (lf 6510321693) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 15033573472) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 123709890977997)) (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 131953610063926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 7181459491)) (node (node (lf 31337759301653) (lf 3178861) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (lf 6241755205) (lf 68727060930667)) (node (node (lf 14832607389) (lf 15301640197) (lf 14832607389) (lf 14832607389)) (lf 34638710399027) (lf 6241689621) (lf 1153054011731837136))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238511067168) (lf 53332690001951)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 119859653066816) (lf 12684992683) (lf 12684992683)) (lf 7896134315035445444742) (lf 13208364209366475784230)) (node (node (lf 119309428007061) (lf 3424633) (lf 119309428007061) (lf 119309428007061)) (lf 11437260579666835947558) (lf 5436465223) (lf 130307900350669)) (node (node (lf 14966595743) (lf 10201653272) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 122060287959190) (lf 138555109966004))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (lf 9445602263833815416992) (lf 1008928926708908190)) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 8121098341)) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023607) (lf 14966972615) (lf 7584210991)) (node (node (lf 87045020344130017658339344) (lf 15033171975) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021045) (lf 1117012018962432152) (lf 141304224653533))) (node (node (node (lf 1679505) (lf 3309867) (lf 1679505) (lf 1679505)) (node (lf 32438613270563) (lf 15033860192) (lf 32438613270563) (lf 32438613270563)) (lf 5167947843) (lf 141302345474257)) (node (node (lf 87421443301523) (lf 3440993) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 125359358771296) (lf 35737416605737) (lf 35737416605737)) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 6241361947) (lf 1474565) (lf 6241361947) (lf 6241361947)) (lf 136902151184567) (lf 123709085556937) (lf 1080995317913600174)) (node (node (lf 8265006124671490523280) (lf 11274616849) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356211743) (lf 1810525) (lf 141303956119745)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 15436226662) (lf 125905692598437) (lf 125905692598437)) (lf 864796144030826654) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3277119) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 59930162520133)) (node (node (lf 10330428900450345598996) (lf 3342703) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685090997) (lf 138555109113976) (lf 12685090997) (lf 12685090997)) (lf 13758980293) (lf 68726792478765)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 34638576115755) (lf 1531274456344330260) (lf 1153054011731607728))) (node (node (node (lf 1220741) (lf 3178773) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 119856968712216) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 6376087631)) (node (node (lf 5570224147) (lf 3342663) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 128655746220096) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 130857387475110)) (node (node (lf 7969822190145161576596) (lf 3539321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579116744491030) (lf 6375989323) (lf 139104396091621)) (node (node (lf 12819095703) (lf 1474695) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 123709622509769) (lf 17249018041))) (node (node (node (lf 7379382255801213173892) (lf 3244321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 125355600674856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570601027) (lf 53332690051105)) (node (node (lf 810733705035423876) (lf 3408215) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 972891882211803272) (lf 8120999977)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 1712209) (lf 7449927759)) (node (node (lf 123705863954589) (lf 15435874311) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 12765570287955625001034) (lf 7449862207))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 16107602032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6778626117) (lf 9445746397716005191840)) (node (node (lf 118208171548823) (lf 3391845) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 106115288703145) (lf 8265082710607389065360) (lf 7584211053)) (node (node (lf 2886000675) (lf 12214255633) (lf 2886000675) (lf 2886000675)) (lf 4228341815) (lf 6241869901) (lf 1157563659344150720)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 16107315312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260913) (lf 1135028616763637916)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 15906676933)) (node (node (lf 88520954929301) (lf 3359091) (lf 88520954929301) (lf 88520954929301)) (lf 12148056213) (lf 14832771277) (lf 68726792429645)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 47834326425623) (lf 679987))) (node (node (node (lf 73735) (lf 3162391) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 106115557105825) (lf 105784551419033653416149022)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436416009) (lf 7584145509)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 104465954168998) (lf 7449862223) (lf 139104396091565)) (node (node (lf 1318945) (lf 12483354682) (lf 1318945) (lf 1318945)) (lf 11658630518499585654812) (lf 119311441666201) (lf 68726792364093))) (node (node (node (lf 630801) (lf 3195173) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 136350717116456) (lf 101716705222793) (lf 101716705222793)) (lf 6644392003) (lf 1585320401457250336)) (node (node (lf 30238650343447) (lf 3391835) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 138552827412566) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 7583899689)) (node (node (lf 120409073868947) (lf 139269) (lf 120409073868947) (lf 120409073868947)) (lf 11511308769138242404376) (lf 101553901283135817486237712) (lf 132507192090831)) (node (node (lf 106113677893785) (lf 16107044871) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 122610379350171) (lf 210014103650366))) (node (node (node (lf 647185) (lf 3408183) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 105565330604086) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 118209782145171) (lf 3408231) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 131956697071716) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 131407411765419)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 745555) (lf 141303419363565)) (node (node (lf 11208532131) (lf 12885426193) (lf 11208532131) (lf 11208532131)) (lf 4228309023) (lf 68725718605853) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 96716463925156082222497824) (lf 6510338139)) (node (node (lf 1450129) (lf 3424579) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 136351925076026) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 1892455)) (node (node (lf 119307817394327) (lf 3506547) (lf 119307817394327) (lf 119307817394327)) (lf 34638441930775) (lf 15906611405) (lf 139104396091627)) (node (node (lf 86441664369572614550798358) (lf 1187847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637210) (lf 1540282755446259734) (lf 2039989))) (node (node (node (lf 1122439) (lf 3490073) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 12080971816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 123710025162959)) (node (node (lf 1946361877) (lf 3211601) (lf 1946361877) (lf 1946361877)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 119311039013063) (lf 8121098343)) (node (node (lf 10404224882845128286226) (lf 3506557) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 16040730831) (lf 1957999)) (node (node (lf 35736342732825) (lf 13422878792) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 136904298930329) (lf 1711436585126035516))) (node (node (node (lf 630829) (lf 3309863) (lf 630829) (lf 630829)) (node (lf 828755251310133384) (lf 12886376512) (lf 828755251310133384) (lf 828755251310133384)) (lf 13624729795) (lf 141302345490649)) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 61030211084387)) (node (node (lf 1286173) (lf 10200743941) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 132505178595533) (lf 131407411994831)) (node (node (lf 7084274890716363292816) (lf 16912449543) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 999920078253801626) (lf 141304224686273))) (node (node (node (lf 1433745) (lf 3178809) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 123157516910646) (lf 129204361715875) (lf 129204361715875)) (lf 1026932878448541828) (lf 7181492323)) (node (node (lf 7896026205551489900678) (lf 3359083) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855234388183685070992) (lf 131956831289446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 129758144315562)) (node (node (lf 12684894365) (lf 14630469637) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433594008) (lf 5839151171) (lf 141303419363505)) (node (node (lf 1351717) (lf 14362001425) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 68725987057741) (lf 3260675))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 15301640209) (lf 125905424130211) (lf 125905424130211)) (lf 864796144299327662) (lf 139103322218715)) (node (node (lf 1433759) (lf 3522875) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 136351656640566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 1876069)) (node (node (lf 31338296188951) (lf 3342701) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 68726792478821)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 186923151409220) (lf 1153054011731837104))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 105563317338136) (lf 96218610196643) (lf 96218610196643)) (lf 11806208974138999439392) (lf 6510338127)) (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 123158187999296) (lf 15906218155) (lf 15906218155)) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (lf 11437260579666835947542) (lf 6376005711) (lf 130307900350637)) (node (node (lf 10671579287) (lf 11274616839) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 118761685827734) (lf 2039929))) (node (node (node (lf 79791760605864921497911300) (lf 3522847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 117659019165736) (lf 3288670247) (lf 3288670247)) (lf 1597507) (lf 1008928926440472734)) (node (node (lf 99516339658901) (lf 3424597) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 119861129461846) (lf 7449468967) (lf 7449468967)) (lf 936859236700815496) (lf 7584129097)) (node (node (lf 120407194837147) (lf 3441023) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 16040714439) (lf 7449960551)) (node (node (lf 87046200935750735069642768) (lf 15033491552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 1117015867454455960) (lf 16980484317))) (node (node (node (lf 1286277) (lf 3457325) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 15302295652) (lf 58827831877675) (lf 58827831877675)) (lf 6778560579) (lf 123709890896033)) (node (node (lf 100615582834835) (lf 3490145) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 126458870415456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 2214830101) (lf 1474693) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 132505178579145) (lf 1080995317645164718)) (node (node (lf 1335331) (lf 11275477032) (lf 1335331) (lf 1335331)) (lf 4362592311) (lf 6510321755) (lf 141303419248833)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 15704342545) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 139103322218701)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 117660227125306) (lf 3288703019) (lf 3288703019)) (lf 98531217785703672605851654) (lf 7315693637)) (node (node (lf 10330428896601853558792) (lf 3408241) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996881045) (lf 14832738507) (lf 68727060930661)) (node (node (lf 6375612447) (lf 15704563818) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 186923151294484) (lf 1153054011597390000))) (node (node (node (lf 1351813) (lf 3195157) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744817) (lf 6376087583)) (node (node (lf 3422773267) (lf 3457353) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 131954281152576) (lf 12684992677) (lf 12684992677)) (lf 4899528773) (lf 15503769766)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 7449731147) (lf 132507057823949)) (node (node (lf 14966579351) (lf 12214255623) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 136904298930391) (lf 16711884985))) (node (node (node (lf 7379454313395251101828) (lf 3277089) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 1585320401457348688)) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 6778593321)) (node (node (lf 102815008776339) (lf 57349) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 53331750395977) (lf 7449927727)) (node (node (lf 106113677910169) (lf 15436144742) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472885) (lf 12765570287955625000986) (lf 25636487262))) (node (node (node (lf 918828892453732484) (lf 3162419) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 16644472952) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681079912863791333380) (lf 9445746397716005126304)) (node (node (lf 118209782161559) (lf 3424613) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 138553498501216) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 6241361941) (lf 12483338298) (lf 6241361941) (lf 6241361941)) (lf 106115288703129) (lf 8855378520966094717072) (lf 62129856716849)) (node (node (lf 6644097059) (lf 12215001142) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 8389369947) (lf 1157563658807279808)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 16643981329) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260897) (lf 1135030266232406172)) (node (node (lf 663569) (lf 3522881) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 126456320278586) (lf 4094042157) (lf 4094042157)) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 84122774184073) (lf 3391859) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 15906513101) (lf 68726792429613)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 1540282755446358086) (lf 203416228479026))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 131951596797976) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728433) (lf 123710025195735)) (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 12101424440460528091144) (lf 8121016421)) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168982) (lf 14027448523) (lf 9298240007368015970476)) (node (node (lf 35736342749209) (lf 12885426183) (lf 35736342749209) (lf 35736342749209)) (lf 11658900734477227884572) (lf 136903762043033) (lf 208915598770268))) (node (node (node (lf 237573) (lf 3227941) (lf 237573) (lf 237573)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 1585320401323032608)) (node (node (lf 47830836387863) (lf 3440987) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 8120770601)) (node (node (lf 837756402579759250) (lf 1187845) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511308769138242289688) (lf 101553901350691461298487312) (lf 132507192090799)) (node (node (lf 123705863938201) (lf 16107233392) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 121510733373595) (lf 210014103650366))) (node (node (node (lf 385055) (lf 3424567) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 109963377180726) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 7181475939)) (node (node (lf 118209782210711) (lf 3424615) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (lf 5436448843) (lf 130857723322570)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 680003) (lf 132507192107217)) (node (node (lf 11476967587) (lf 12886089792) (lf 11476967587) (lf 11476967587)) (lf 96111964126363120197550110) (lf 6510321741) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 92369177608216) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779568176) (lf 53332690034719)) (node (node (lf 1712273) (lf 3178821) (lf 1712273) (lf 1712273)) (node (lf 90673421238059478307651620) (lf 138550948364346) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486173379) (lf 7449927779)) (node (node (lf 88520954912905) (lf 3252619) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 10805829787) (lf 1105937) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 12617996332616565440534) (lf 2072805))) (node (node (node (lf 1237127) (lf 3162395) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 100066832859176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545760) (lf 123710025162911)) (node (node (lf 10182728842672787832836) (lf 3244369) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3154468903) (lf 128656283091016) (lf 3154468903) (lf 3154468903)) (lf 114912455614601) (lf 8121016393)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 13893198023) (lf 7584211051)) (node (node (lf 53328528777241) (lf 14362001415) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 136903761928345) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3457321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173576) (lf 13423247432) (lf 828759099802173576) (lf 828759099802173576)) (lf 111063963566275) (lf 141302345490641)) (node (node (lf 84022336846697872777953286) (lf 3342687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 131956025983066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 61030211084363)) (node (node (lf 2214830107) (lf 10201636888) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 123709085573321) (lf 131407411994799)) (node (node (lf 8264866511433774596240) (lf 16912539772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244535) (lf 122060556427418) (lf 141304224555201))) (node (node (node (lf 1695889) (lf 3211577) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 125356540198966) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878649892996) (lf 6913024067)) (node (node (lf 7896026205551422750854) (lf 3391851) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 136354877866086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448837) (lf 130857655943338)) (node (node (lf 14832378013) (lf 14630821978) (lf 14832378013) (lf 14832378013)) (lf 9150418326558640242840) (lf 5839151123) (lf 132507191877809)) (node (node (lf 55528088969251) (lf 14362484822) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 68725987057693) (lf 3326211))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 15302008932) (lf 125906229436579) (lf 125906229436579)) (lf 864796144299327646) (lf 123709890977949)) (node (node (lf 1695903) (lf 3178813) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 138550679928886) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687883331) (lf 7315693667)) (node (node (lf 31338296188949) (lf 3285391) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959840787) (lf 136355548954736) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 59930565189677)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 186923151409172) (lf 1085498367919390896))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 109961363914776) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421857) (lf 6510338079)) (node (node (lf 1812127763) (lf 3211591) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 125357211287616) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 15973802182)) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437233557518980268054) (lf 7449747535) (lf 139104127639757)) (node (node (lf 12819095707) (lf 11275395112) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 999917878962077846) (lf 25233924152))) (node (node (node (lf 110512261243017) (lf 3178785) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670245) (lf 119858042454056) (lf 3288670245) (lf 3288670245)) (lf 4765294659) (lf 1004422578034032798)) (node (node (lf 702645114753925252) (lf 3490133) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449600047) (lf 123159664394326) (lf 7449600047) (lf 7449600047)) (lf 972888033719779464) (lf 7584129065)) (node (node (lf 102814874558611) (lf 3473791) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 16040845519) (lf 7449960527)) (node (node (lf 87046201075363972919820304) (lf 15301640199) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100906021021) (lf 1794139) (lf 16980484285))) (node (node (node (lf 1417373) (lf 3178801) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 15436513382) (lf 58827831894059) (lf 58827831894059)) (lf 5167980613) (lf 9445746397716005191888)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 4093911069) (lf 12214255621) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 132506252353741) (lf 1076488969238724782)) (node (node (lf 2885984291) (lf 1474577) (lf 2885984291) (lf 2885984291)) (lf 4362592303) (lf 68725987057755) (lf 1157563659344281824)))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 15704662122) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 139103322218653)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 7315693605)) (node (node (lf 10330428900450345598984) (lf 3457393) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12685058213) (lf 15906480331) (lf 68727060930637)) (node (node (lf 2080595991) (lf 16107044869) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 1761367) (lf 811091))) (node (node (node (lf 1613957) (lf 3227925) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744801) (lf 6376054863)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 136352327729216) (lf 15906218149) (lf 15906218149)) (lf 5436416071) (lf 130857387475110)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107859607) (lf 6375989319) (lf 132507057823917)) (node (node (lf 14966841503) (lf 12214919222) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 123709622509721) (lf 140754200232120))) (node (node (node (lf 237585) (lf 3326241) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 1585320401457348640)) (node (node (lf 30238247673875) (lf 3490135) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 8121098313)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 62128917192781) (lf 110620845065368920025317422)) (node (node (lf 123705863954585) (lf 15704342535) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472877) (lf 12765561280206010400794) (lf 25636487230))) (node (node (node (lf 253969) (lf 3195187) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 16912908412) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 3539301) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 6241624093) (lf 12885426181) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 8855446076609906966672) (lf 7584194641)) (node (node (lf 3422904355) (lf 12482723857) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 6241869853) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 1826911)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 128655343566906) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 15369543845)) (node (node (lf 119307280507029) (lf 3424627) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 14832738501) (lf 110016382146554406048989228)) (node (node (lf 6375596055) (lf 16912449541) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 1540282755446358038) (lf 2072825))) (node (node (node (lf 319495) (lf 3277079) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 136349643374616) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728417) (lf 123710025195727)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 123158724870216) (lf 3288719403) (lf 3288719403)) (lf 114912455614661) (lf 6913040457)) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (lf 101167352037526) (lf 14027448519) (lf 9298226494919463764140)) (node (node (lf 53328528793625) (lf 12886007872) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 136904298930377) (lf 208915598770236))) (node (node (node (lf 630789) (lf 3162407) (lf 630789) (lf 630789)) (node (lf 828759099802173604) (lf 12215287862) (lf 828759099802173604) (lf 828759099802173604)) (lf 13356277955) (lf 123710025212121)) (node (node (lf 47832447000599) (lf 3490139) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 13282160192310947151912)) (node (node (lf 981871590655615122) (lf 1089553) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 114912858317001) (lf 132507192058063)) (node (node (lf 123708011454621) (lf 16643981319) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 122610245001371) (lf 141304224751841))) (node (node (node (lf 9961593105864873607174) (lf 3506487) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 117659958689846) (lf 129205167038635) (lf 129205167038635)) (lf 918844288368394372) (lf 6778806339)) (node (node (lf 6715326495144419672198) (lf 3457383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 138553766936676) (lf 132504104607913) (lf 132504104607913)) (lf 5167996997) (lf 130857723322538)) (node (node (lf 14832345243) (lf 14362001413) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 679955) (lf 132507192107185)) (node (node (lf 11476983971) (lf 13422362641) (lf 11476983971) (lf 11476983971)) (lf 106115691405495) (lf 8389402717) (lf 3227907)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 12080840728) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568160) (lf 53332690001999)) (node (node (lf 1204243) (lf 3195205) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 109964048269376) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 7449927751)) (node (node (lf 119307817394325) (lf 3375481) (lf 119307817394325) (lf 119307817394325)) (lf 34638307680279) (lf 1695823) (lf 132507057873069)) (node (node (lf 10805829783) (lf 1187975) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 122609976533143) (lf 2072757))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 122610245099727)) (node (node (lf 86321931657363) (lf 3342673) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (lf 119311039013061) (lf 8121016361)) (node (node (lf 10404369013426366930962) (lf 3359103) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35737953558569) (lf 14966972619) (lf 7584211047)) (node (node (lf 53330676293661) (lf 14362402902) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 1117015867454570696) (lf 17249050861))) (node (node (node (lf 1286289) (lf 3162411) (lf 1286289) (lf 1286289)) (node (lf 828759099802157192) (lf 14362771542) (lf 828759099802157192) (lf 828759099802157192)) (lf 1613893) (lf 141302345474265)) (node (node (lf 84023517438318590189256710) (lf 3375457) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 59930565173323)) (node (node (lf 1946378261) (lf 11274616837) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 132505178595529) (lf 1080995317913796814)) (node (node (lf 8265006124671624773776) (lf 10200743953) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362592315) (lf 120960977551514) (lf 141303956250849))) (node (node (node (lf 1302663) (lf 3359035) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 126456051843126) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 6913024035)) (node (node (lf 1253401) (lf 3441003) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 138553901154406) (lf 3959873587) (lf 3959873587)) (lf 6241787981) (lf 1941613)) (node (node (lf 12684861589) (lf 15033171973) (lf 12684861589) (lf 12684861589)) (lf 9150449853405299277976) (lf 6107586627) (lf 141303419347153)) (node (node (lf 55528357437477) (lf 14630920282) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 8389369933) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2473943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ba088c06100c6027439b878c8087010c0884c1f983e2aec3668a4c983f1adc35c8a42983b168c25d85a89837067c0d5843e9687182c5a14c198a8214d43c54c1786e207640974c138b7219ba608c4970d4d303e17b843a97fb1e34167878297f7080c5f0c22504b52f763ab86a697af0f6c3e84bb5893216925c9c2170d612e3611a833696f718643274b6587d62fba4c7c98b0e0a260a4b9cb81124125be1f287ce92a7085c354494d976625da46cc80b11921652456c7b511172df4498485d901624fc41dc6210ff1201e5fe8690900b0f9420e47f987ca1f422aacbef096b2dbc2ca43f5924a2332125cb450b2901564a088c8800303345b289930002035c4b38bfb00a9015e03b83f5104a241c445405596ca264c00087a7124220044618bb280032d944c9824b12ce015c4b780cd12c60d5c19b800106a22dec4af400196ca264c125896700ae25bc066896317360f6c02a895300460084000894d0f4e247c490892910162004403893f118620ec3e88111032e304407081c7106624b4423405780ae2d944c9834f12ee0334013802300421e9c4908927125220044028807118622b441d8111036607044bf858d17ae2d9c2f185ab12f625cc31a8be080af2d944c9834f12c6092c4b38977019a015c4a9802700460084000894d0f4e247c49089271252202c4008805100e24fc46188ad107604440c481c101c225fc41988350fe21fe445c882310ba261c5eb85ab0cb625cc2d4847f096a21c45da855490e314945ee485d971a0f6c19a83590d7e257a125c963131e092a190c36b1725092e010802316ca264c1a480d310e225bc5ed8111036601544a987a7123e2484493880b1002201449f88c310ba092c3e787d10a6630440e388470fe223645b386328497009401083db06420fac4b583b7087e10f416f836b04952fb649688d897c316a4336847f0a9612d24c7c96312ee303c4c7879f132d2ed624c86cf12e52eae01380231755263e4b1802100462d944c983490f4e24a4403883b0222249c40288ad123e202c49f896f01a6033402a8953004e25345da897f038e1f94423898f0fe2207c5f087cf0f9a0fc403b8b9d0a5e14942d58bec97c3254c4a68be0976b00840118b6513260d243d38929100e20ec08881b312422004461891f101624fc3d886490fce30443e887cd07b60fac39d896b076e30544af86bf18262ed260ac36b05ee10e2609c6bf130e1b5424c89729823009c011864b0b19303e5b280d3132621c61a48027004600843d3891f124224a44058801100e21c449f88c3107604440e0858916ce1e4c4a9894d07ca1f3c3e883230a6618cc162882991ba1ffe03b87ff105130361ed8bee98170f6c19a4c09918624d44704c078c2e16a2602c1530741300e396806c98031c643c34bff8e961f325fecb7d11d12fee1a8895f12c62e0c5bdc22f16f6261a5fcc7310f192fde396878c97a71cc45e94bf5964a23125f9c3f706692fc611786a897df18843e84bed896a25ca5f5c4990d4d2dee35a8b7a97d31f345f3cb7d11bd2f9616b808a97c7200c4714be18e821d0c03b4bdf8c4a194c5eec5270f992f6e41d880712521e9a5ecc5ab0b452f5e5b3897b17ab18d42d148eb926a23aa5e9c73300d92f46473883a979f1cfc3e74bcd8932169a5e5c3a307352f263a286a2978f21c44a0888e978b200c491483d925a20f25e1c923124a224a5e0c1af08152efe3e885330f9d2ef6497883e96c72d8c3d34bbb8e821f325dcc3cd06ae10f25dbc2f708812ed635389868497092c4af43c387860e6a5d9c02700462ec62b88588975f0ea43dc4bad8c7e13a42f04bab8bee16325d4c49f0b512e9e4908ba5926a24ca5d1c80112661ee25d0c22f066d2d9e013802316cd1dae3b587b4973f186c3e84b9d8c2e168a5cdc35706692e662b4866e972f19042d44b8d92a625343d3891f101624fc3e887cf0a662e325cac6170fa12e4e17b844297231cec3e74b8f89d617825c6c74d00ed2e2e5b2899297130bdc12e4b87918620045c2c9210f4d0f3e1e7806c97070d6419b48c7900e231a5c0c93511852dfe48f8b7d928224fa5bdc7a113052de63e78b77927e202c5bac91f0f4d216648e885896e70b143e7487f901621fa5b8c5950a621f325b7c8cd16db24944a248a9923a22a25b0c35716c12d8e5b1891e96d7247c5b4c80b127e1f3a5b3c5730b112d963cd896296c7202c49f87d096c30f342214b5f89321ab2478c94111e12d462a28b5096bb09fc37e4b5b8cea1c043734b598ea21bf25abc6750e0a1b925aac93116a7250447d4b5185b6022a5a7c50f054a01b247bc91111ed087e10e821f16572cac0044b4d82a617725a5c3fb07352d2606b8324968b2d144644b478fe600225a2c80b11812d0e304806c96831bdc37e82b10a1e01b259fc5b30b492cf616b81f89677208440ac05d0fea20523f7c7ef00112ce6004805d0fde24b44094b37923e2cd64a088708e5322bc49688b88e4f1ca4393806c96670edc1cd4b3187d61f3a597c4990b412cb62348ab6965701dc3f9892f10412ca64108076964f1ed4592c803126d2c8e22c86f4964303b42d24b1f89322c7611786ac96370d0c3d34b1994ce2c5e35d8a6a962b29cc589c34d14792c4652b8b0f8686296a586cb0d15ea2bf43598b06961b2c3457786bb15e52c3635a86c315f5) (q (ReplayFast.packedGroup 6 0x33b64918925128a3172675c9e101da27b2674cc530f9d2d1e1ed843f168d339e1f5832499cb1aec5054ce386be110a65cccb90f8232e43ce87c5188f311c5034cb99972017c03186150b56338636789f899ab006424f80f70b51334e1b8843899a324d466a4cb98d9e32e44fc43c38ba6027404c805f00c60f0c6698a070c22184c33787d919a2284c66fc6c3142d33765bf87cc96db1e543e68b6d122d336e04e809b0dfe1c143c38751141d336611486a899af24d437f8cd592661ed2669c05f00c61e743094caf87b60f7c6574cb9813a025c35d8cb90991243e488890e99a31f5c3374ccf826227824b9c9730b0930863ec866e919327941b789e88787174c02f8063199e192432f83c313fa30842d58a170c2627e436488c38f3a281a41fc3df0f9d0f0e02f80630786285c3cb8612904721dc19243c393fe18a41e148218b7227e232cc82300ed0f0e4ff8579133602342f183c30f4e2484491891f126a24944a088c311a624544a288c90b9617343e687d10b2a165c1638531032a113c0538077104224bc41f88b1191e16140af84f70276135c1c686e10f290f0e667865f13fe178c668865913c216e44fc833d0af2026c04c8cd3124a23544a285cd0fa204cc1ed844113ea0d0c4f483c313d9334e46288cd0b0a12b42ca4659869e0d244fa89ed0cb227a2668c05f00c6184a667c05f00c61842666c4af0c99332e39d878899932f9c3274cc786a2315c4f24cc58d7a282a472c8e711c9330e38187b4991300640a98c8899832d543734cbf8af2327a65ec9e5186a282a65dc88b0f7132de3da8ca391161f32405c09d012e1b2465146578c9e1ee45d288e0882b105432745d38cae174c30b8cbb1016284a61fc9e513d2083412f480b90161f3439d87c3813a026c3c587c30f0d202e49f880b123e32c404d80970f4e0cf43ce8a070d921ad436589f91416279424c825d196e30fa65dc6570f3a195c3cb8a170d86281a65cc499141532de04e80970f4e0d2426485b313c132d604e8097093216c42644cb38382193a658c797142d21d6492887491eb249447a4ca59292231c2c24b87970e161a5dcc0ed06c204ba5b0c0ed025d20061a787a68cb3026c04c8b60878702645dc89f50fa20f7c1e189f08caf174c031805f0c2a18d430945d38c2e178c03e80790c8a191c32b86050ba6329418786591436285c4fa8c9d0f4e247c490880b100224fc49987d10f720f6c1ef83a3195f0e6c4f84877919e239c43b4cad919624d448a4cab8ae212142348b458b2a2d142c24c9d8132025c19e834f025e278232cc65913fa0c3c50b8ca50c2e178c64e89e11956026c04b87a7067a0d444f489e518ae097c505820d0d6a281a655c5710136026448f8921101620044648933193e27b44f4835708860e8c1e687b9143532762b8809d0132025c097812906e202dc4f28c8f1182202c464859508fe1b5464e465980fa01e432c4be3869e07043d3864f17c6248a32cc6590c89092e1258c8e994b185c2f18ca513d132a63cd8a16994b03344fe85710b2e232440588c10b0a117c65289f908d2329e3d08a06994b027404b84ca9947132c4fc4ca180aa247a64fc0d70b2d327626489f8993711a42c24c998ae2161264bc09b012e0d9c6194c958e7a1f3262acc550b29324e23f84c4992318843264c8f8ae2161a62bc09b012e0cf41a48c56991b08d43584c8b846a1ab2644c4ef0bc1321e1ef8b9e990b252c44ac41f1013202444a4c838e7a320631087cc98ff0bfc1924b25964a23b263ec09b012e0d9c12f4c7b86ae110a63cc57b0fdd31de2fb87b498eb07041ef841e98e71c143db4c7185fe1e52637c7cd18db1cec3534c6b87b60cea3f9c92f0fe52d1e1f289f48feb1fd42328b4696772cec03b4c6988fe1662633c6ed0dce13ec26a4c658e8a25ba631c0cd0b5131862b88c5f8c421652409c81300b9311e04e809b0d86311a088c1110f3e27a262ec3db0f9d0446624811098b7310c3dc4b27964e248a62cc73b0f0d315e12e8c3f845e27b2088c11111f7285c187c79b13d1044650d8a0f140e1c1403180610e6e23ec50185f7013a026c04c80970f4a1e8c3da8931101624fc08886cb0d86279450987870e761fac3e7836b07b6097c1878c1491f730fc3d48a1711f627f42d58c4b93f23124620c6c9140d23ee6248c3f0f52285c32d8c41141e286c04e809b00c6018450387370d921b0c4fc8a130b721f943c389e113ea1cec1a787a7123e202c47d893f16ae1f3426686290bb227fa61fc09b1896285c3cc8c3e98ab11fc3f8c45f09891fbe3f887ee98a70f6c1d1843e98a312142ca4c4180c6017c30a865f1882312c50b4c4f964e2312626c33d0746110c4fa4c4b822231263d089e8988f1e3450941118136281c0888c458d86284a621c9371007200c49187a69883018c02f809b0f2e1e643d48615187f281c08885b714261b144fc4c3d80ee1d3c41388db121130ee13282690b9a172c09a813909a6133c59c48af925a22ba61cc4590a1611ea61bc7b91262202c49f8b3097ef159c5fb4c3586be30ce117825c879f0f441e74c318eb208cc3544c2f86be0cca616c4a117b930ae28d806d0c1e1cda614c51708ed309e24f8c270d4e16a43ac875701ea022a613c01b093e1a9c35687590471309628b847a98471d643c54c21813202744fe8a030b5a) (ReplayFast.packedGroup 6 0x21140cd4077904e01da40cc82500ed017640e805c902f205c02e47fd90320172004c7fd00111fee3fd80088fef1fdc0044c27802a309a10fc037043d36863d38aea9a1f01046874cd5802a33525e4c67b1791367e1bb8d489a1b01046864d3b86ee34ea67ac36119e9037e01a80de85cb024c17241c38122070a0e3c091038d071604881c48403009410040e1806a038206ec03501b9088e01b8222844300dc110448b8072122a246c039091911b6013846c8aa302542a84553812a154a022c021008902f601180bc9a8b0a846a24d478136367a64dc09d193530a60178c28984b00bc61244a78082129a251c0410945129602084a488f300bc23c404d807601322b5c09d0ad515be04e856e8adb02742b640c78056031a064c02b01910bee04d82fa85f3026c17c41db8132076a0f0c09903c1012601d804883c702640f1404b8076012a0eec09903b92d460208b5081ef00f407b40f9807a03e207dc03d01f508e601f823881fb00f407e4477805e11da065c02b01950bf604d82fc842b00b410a41df8132077a11ec03f047908ee01f823a88f700bc23d447d805e11f2109c02d042508460168210841f00b41074d29813234a2634c02b1a8d231628588c4987300bc61c46af98d21aba6cfc29f05f936760c1861500d60f626cdc61b16c53666023812e9b2f13a437d4d9589421ac26c9c66d0cce07642e14d9183a6110a6c7c5470a721e2a6c6c7850a761e326c5c4e90bb1362602384c8920324444804d739ae61e9a6c3c4990b51361616a83989b070fc43e74d81808e04c26bfc20b04bd35f65bb8c809af705441cd48fd926a23f26bcc24d0d5135de29b86a69aeb11c422e4d73926624826b8c19d073535be0d4839a9adb159c3364d6b8e3a1c7c0364d6984ee0e6240fc81f00ed359e15282829acb0b1c16283229ac70fcc6b0c6270fa1206e02e88db1035357e3148d5d8af216526adc1810cd1356638187b69aaf1e1428a878a9aab32544458cc29aa717ec3da4d5183ae10fa3f9c7f30011228648e88a09a9f09f41cc4d4d8f26327a6a5c8bb113f24bc44f4d498b7a1eba6a3c0b102e603226a2c1f50425350e02381269a8306cc21c4d3f83ee0e6269ec73b08fe1a9a69dc0470b7a04ba69cc5e70f6934de02384ca9a6b222c3db4933926a24cc3db4d338b621692698c5b10f5d34be30d8d2d8e8a1f32695c27f073134a60ce817103b9349e1d187b69a4b1c6438d87a29a471f942b4878a9a430e841cc81751681300e3978c02914b24b44524d1f845e0cca68ec22f185d346e17f83eb0721346659887cf1a2f0f7c5394407846a0cea202c407010a101268ac93711c617f43dc81670c9d344e1f98d118c621f42687c4a30a6e15143c34d0d88062d42685c60d0c1e01b2684c5e50c362f8a1e9c06900d60f4a683c1af081133d61ff80e9066932b654b83a91555326e28a856a98e30bfc1ee8322922b24543ca4be5807e2f9262bc573193531560d585a8924719cc33a8af8919b31c46568c9e903f24b440f48c588b213ba405c795195a16523e1ca0b0f86286c49f8a17140e1f042f188cd140615c436186c90d96284c4fc89e519b61ed449b8925118a248c2c287a708be315c40585b913c1233667a87c3927e285c50387c10786027404b85e30c0a280c2b886c30d92284c4fc87c30e7618843e68945124a23144668c550b09317e23f8c5e9a0b01dc06e8825120e20da680c101191d300638287b4933f1bfc3da493f927e282c2e9805f00c61e5c3cc8615140e267c3ef86b31425267e3cc8a07013a026433785b70d6e27e249fc05f00c624fc3cb861492b3027404d8751180124fe04e809712b2018c49f89f90b6e132426584930f3211ea49fc7c1127e0f0c3028a1b0ae2163c04e809b00c2267c03e80630bc612a46808751142632e467dc70d19f5340e49288c49a031a9c25184eb0dea1e6439c87df0f1533fe3868cfd8ae233ee2348cf9989e161267ac06300be192430a493f8222017c031879719ea24fc3ef861499eb174c04e809900be018c67d493f941e1e5c50d8a130e06018c02f85e30c2a1ed43f1893113ea250439e893f0f9e0f944f68c9713ca1b1c65cc799140d23b649288ec9883233c47389490f992d1e1fa85949073249441c47c191f627f402f80630f822d1c62086150ba6027404d8099012e32e433785ab0b5e27e44f086bd0daa200450589e5186a27d265cccb91426174c32f87e50b4627d4076880113c1310667a833d143632e4509809d0136026402f80630bc624844918935124a24cc4a287b50f721bfc1d186151882110c3c489f50e7610443e74cf599ea017c03186151883174c32f85a113d233e424c87a1188227e267cca0b0d6a329a67aca1b1972284c04e809b0bc61e9c679c921126a24cc67a87b4968f286c65c8a130bc627b46798cf9168e1e9a67dc66f0c292d1e04e809b013224844918935124a24cc4a287b50f721bfc1d187890e762d1c3e74cf999e627b42e9809d0132017c03183490c2a27842d7866e99ef027404d8cf58dfe1e32679c9ed143632e4509809d0136017c03185e319e618543f289f507ca1e9c4908923126a249449989450f6a1f3c37f8c5899e732e4509805f00c60d0c30a87e513e91f063e089fc99e31cec5c94879912e21e23e0ccb91426027404d87c10f8a1e32677c7510221))) (q (ReplayFast.packedGroup 6 0x1d343a4874314ce29a453586f50f0630b45f58e4c9c9f2ca403b881512121c3c38486bf0e9d37ae70c881f1c9e211c2808dea9cbf1bfc2fb89e71352258c1c083db07de0fb459488150e1e1c24280850514d629a432a8585036638bc21f81e505ea0bbc14086f70ea2397635f8a669b93114c327864d038614844238dc90d061fba6e4c5850c9e193427e8dc89b83207c0b28dc0831f063c053813c9cb7004c46b4e598026245272bc93b11ca193a2a6c5fb0a99395659287b69ca702842be85969c9f20547278b289ca31d1457e4e4f8c4a386443885fb1b9a194a086c023004200040864e4d89c615aa725c57d014e165a724c18b0c9d1b8e371826c9c8f16d46f64e458c5e165a5b8c62f16e1390e29885949c8318bc25a8bfe8a4f193c3e6864d0366149c21e8441103e0aa442383d702b6070a70cc6251c31118e40f8463165138fe535873f14cd38f6534873d14d531fe2d985a3019a03b463f8a569bef207c5948df71c7638bc5c34e3b817602e4231c81308c61fca71cc4990d6138de33c86770fe538d61b08335019a03b452f8e338c423842718cae90e7a2b9a717c5750aee1fca716c81f165219643fb88131bee118a715c6a91c5307dc1404b9d90e6250c19287d1019a2e72713c3751c4b16d43d747fb966a21fc5be83230fa21f3c6b182190c4a1fea711c0ed176b16cc5da4e21846a12847054e1f889a22623fdc7fb0fee210c32c813d05820e5270ec3a302660e4270dc81f1652204c6fb846b0b19118e2ba84630b09374e1928d651ba6037a70cc8710c99385e579873d15e1385633a8acc9c2715d434088509c2315c42cb4e0f8ae22142706c1a3087d382e00a8011007d382637384fb0dd9381e51d8a6f0f2e29b4365879d14c938162c2846914b9380e33e867f1655377e2b987a71242247c5c0889716fa16142e685cb0fa21f3409b84f70a5a377a700c7490f9d37fe2f58dc49bfb12646fdc7510d4d37e639e8b309bef17e42fa88149beb15d42bb87ee9be70fbc3e84df19412272c59d4def8daa2ae26f6c0ed0b4515fe2bf88989bd7070c32a454d8a9a19326f4c0ed0669236646c891e9bcf23943264b6d8cf61d145b64de5993e2a0a6f1c5370ad537861f78ddf87da2cea6eec2ff1b9d1c1e0ff83a505c609943834ddb819a0cd26ecc82f102d375e04a80910ca527fe4ff80150022004c468400988da00244514dd5910a2d4c61d86e69b7736ec09d47078e0e0a726e9c8350cb137464db8dcf9132250a6e6c1c31b971ff44264dc98386135c45a884c8a5300e4294848d001222aa6e3c5f51b8b11ac2c24dc38ce622626dcc6771b71370642381c29b7f15cc2f2864d0c9e21c440c884d038605740b285cd0b0e340c46a4dbd8d962a4a6ddcbbd165136e633c8b2a9b6f2ca441680bc9b6b15cc2cb4db394b60d3451d4db194760d1c52b4dad9b5a2b546d7c629158d36b630d8621158936ae17f83229b5314e42a184c89b4f0f746d2c3a90839368e13f8d20897f12fc3c34d4781ae166a6a2cd45147a0d445104d4586920d1c50e4d1795021c1453e49dd85aa0b640fc49d984661ac24eac27f1ad61bda4e8cd6b0de92736044853f0dfa24d414049c9808200f42d240fb835a03ea4e0c543094d26ee4e089ba938b0f7c1f58a7293831f444db8d16937f26dc5418c95150126ee54487f914e126ae4d58b010e0a2bca4dbc3eb0fa126ce0428644935f1b1c3688af4809b025c02649ab8e061c3457849a393461ed24d3c0f30669268e53185e714c1267614f86f693331ed43868a64931b010401f86b08b27164c19349898dea24d439c492f83ea24ba4beca1f129f0da452b494187ba0cfc20e49358dea0a9437e492f8542083a00ec991003924964bc8924923b25c448e491b92d2246a48cc9991231245e4c08916922b265448a4913931a244a488c9751221241e4b2890691f3257447c48e79312239a46dc98511b5235e4b088d691a725b446948d192fa2342467c957119d00ee014803a80632544018488d803e2232496c02d1a89022e1648d46809b00a4026404980520122025c0290095011604780330089005600a808a8027004c04540118022022a00ec9d5003924964df801c923b26dc00e491b935e007248cc9dd0039245e4e2801c922b276400e491393a20072488c9bb0039241e4d5801c91f3268c00e48e7939a007246dc9c90039235e4d3801c91a726cc00e48d193820072467c99d00390206040801c80ff01fc00e40418082007201fc03f003900ee01d801c806300c400e488d929e0072041c083003900f601e801c80bb223402e4009911a0022427c88d109d2046446881080ef236c03b4819920e20623fec9070ff91fee48387fa916b241c45a47f7923a1fda458c91d11f1215648e8854906b247441a482f923a20ba407c91d101d0c264978308913724bc4584861925e2182429c92f10a520b6497882c903b24b440e485f925a217a42bc92d10ad20ce496883290a324944284825924a209244cc9351229115649a8454912f24d44694881926a2202422c941108922164a088d083e3225c0f8419b912e066a437c897110921b647388d690cb239c467429d92220a723cac91b0f29214648b8794908b244c3ca482792321e5222ac89908a9209644d8454861321bc184481d90da0c2214ec865053907c642881f08337) (q (ReplayFast.packedGroup 6 0x118c0778335067a1e9c490891f12522f145d28b7d11ca34542fb8136800f29bc3cb8006874b1acc730421b8382108a003ca3b14da1b5400340e187fe086a003ca6d14de28ec02d80071cda36ca003ca5d14da298c5378a3b00b61e9c48f8b3516fa001c50f80e107be39b452d42498b6637b2070c7d117de185c63f8a5e800f29b453187a7125620244948bd1123e2df44908b8113ce26a44b18a3b00b639c452d83df1a12070463a87d1177e2fbc21183a7074a189c1708df70cb2000c0038305106a1fec0708249021d39c65378a3b1cdb1f6c3688a6a9cd7186c5304e678ae6172a732c80f102d398e2b985849cbf028406f4ce799ce0712715ce2b0d4d39362bd85949c5711fc712c5710b29386e70580ef06691146228848c9c0f16c45974ddf910a237a6e6c3df0fa1372e29e84ee9b7336e42ec41358bd204d26e4cb030cea2bd209ac1350b9936fe26b85d09b7306a42ef4d318386339e40c884c9347194c27f864e90fb08dc358445388a61e9a293c8811121114e49488e51bad0e2613086f680b7016c703429387561edc149838e870b0fbc1f68b2886a7193c32681c30a02372a14ec2ff19cd098e1ef8e6e84370ff423141378fa20fb41f787b90f6a193470c83ab0a022cea02dc9e712c6298c51d85f700b6298430d8573026e29b410d8945128625245d2889711ca268c3dc85cd0b960a6c27d83ad0712017442888b708a61b7c26b85210c99086e530857314c6186c2fb89e71352258c3e887cd07de0fb43cc8a650436268c3dc829b1cc60eb41c288150b9a2ca444288df1c31086e49b8931110a17342e58139071a14b46dc8850826f15cc30d85f713ce26a44b18263043625144a189491a062e9444b88e50f722ebc2e685cb075a04e409b83891b922142131c5730c3617dc1a887a7170e248405d8ba51bbe0eac3dc421b8c361f441ef8a5b07da0fbc4db8a5713ce26a46df88e1174a086a02dca630bee28ec02d852714da0d4c1a28a5704c6250c4a48ba511ca1ee43da8e6d07460eac1d68e4c84c7149c5368a3b00b60d4c531833d10fa24dc49c893b11ca098c5f78d3114bd098e2fb8e191a0623b41a58a5b067a279c4d4896307b60fbc1f68b291b9a386c3cc864f075629940d9810703fe1c54220858705be38bc131829c9b9b0d1452b834b1cce296a43eca3b00b60d4c1a28a5714c6149c5368e2b1cda1f421a9c52714da016c19e8a630bee279c4b18a3b06a6295c19f887d128a250c4a48d0307ea2e9447287b90f6a0eac1d68d3114be18842b88c990b2e193c28280db1b9921f602d8a630a4e0d4c52b83eb143e29b419e8bef1c4a297a1a9ca1f14da17dc4f38963062e397c7328943174a1ee43da8baf07560eb41a98e63102a21f2732cbef0fa2297c30b8e469cbf17dc3d8838107b60fbc1f683df1c5624c449d8b7d11ca3992293c05b067a298c2fb89e712c628ec6d98db1069a0d4450f85271cbe25144a189491a060fd45d288e50f721ed435f86d507560eb45338a5d1c46297c31085711cd5397e50f8a6317de1f4452f861701da168c2d98e3b8daa297271ac7830dea37ae284856a8a4f287c2fb89e713521ec41c083db07de0fb410d893112762df447285270d7e1b543108a6714ba388c52f421b87da0fbc1ed8a1f0bee279c4d489630f721ed41d583ad0436238c4a28dea84370fd471a405b94c617dc4f389a912c628ec72f8a6d00b6086c49b8931127a2e94681887516fa20245f787cf0fa22efc52f86170c4e389c50f8e6f14b638ec52b82ff064a36ac5ce8d65019e08642d88b290cb238bc3fb8a5d08c2161271dca5f1c7628ea737c3a90382107a713ce470b6a295c17f8b9c8437298c51d8e5f14da016c2fb89e71352258c3dc87b507460eac1d68e2704361f444a289491a0621d4472864f0c9a14044098e4d14ae0bfc1928dab020208646fa85869c9b258c4f385f70c9a140440a88bb0c9e06cc5d78a5b06c610f41fe83ff08c6147c3cc8a6513321b342a9446393d2004400a8013120d086e5318a3b1cbe29b471385f70f720eb41d587b500b6279c4d489630c4e18947368a5705fe39343e789451a0621d41928dab019e086410d84629c9b298c3108a5f0c4a189c37f89e71352258c7268b291cc62052736ca630c42297c2fb8baf1c76296a726c73b1c99389e50f85f70f720eb41d58baf0f6a016c4f389631c4e297c310857117de25144a48d0307ea2394735cc990b2e193c28287fd1cd321340c481c29c4f2ebc7138a5a80b717dc4f389a914761ec41c083db07de0fac1f683df14ae38ac49b8931127623b46818b7d11ca399470c881f117239a43268e1b1cc2016c36686c70aa5386e2fb864f037a26a44f38e191c362ca2734c3df14b60fac52b8e678c42297c71dc3631a6339843668d3114b9386e4b188151cc639845948815103e386c23580b91c7638dc0fe86909ccb296c1b189e71352287c7138a5f0c42149a715c3df14b60fac52b836307da0fbc1ed85f713ce26a44b183810f721ed41d183ab075a1bfc21e843b0366398c40a8b290c4a193c46f8b7d0f9a2ffc39d87470e82299c5348a6b0dee0bd41778e2a9cc71c4c730c79914c9397e53185f713ce26a44b187a71242247c4948b81174a2df447287b90f6a2ebc70c83a307560eb437f8a5b1cbe2fbc3e787d114be1cec3138e4f1c9b) (ReplayFast.packedGroup 6 0x34007896512d21e7c48c85ff0c02098c4b883e50f7a255c4a8801f0f4e248448f892b174a2df440487b70f9e2efc3e8841f083a0aec0c6829716753c0e47c8ecf81ae0ca275fc96900560c0418187930f7a2594131897112ae2544007800d003e002c3dc87b507620ebc3cd87a1122a26143d387131242205c5c08e4f8fee376623285848057098c4b8896907ca00ac3dec96504c625c44b483431c9d00ae4b2802b10f224ac3d38e4e8057003c006800b0056224c5e28f03048b1e6c4b240658bda1ee2015c9651c9e25a419280cd12ca098c4b88065005600a4007800d00161e7c3d08919130a09144c087a70bee24845c08ba50f7a376449285a30c2e3afc5f18ece9bb3098c4b8896912ae007c06b80d91dbe3264647846b1bb202f2122c96500160034007879f123225a4192832304c625c412280cd005600a4007800d001606cc09487a711f2248406b8101170224947838bd511a13c1e2b985ed0b0d217642e891e9e0b09f41d04245848a108a781c7a712293c0616d840a848b0b7c10b8029005a091412c896097871e9c5e1841e890718bc24185949dff11943fb4efd8fa22efc4144efb8c32327a77cc26312e20f944b449958fc21eba131c00d0016003c13189950f36241a131c2630056003c006800b005a25941db83150f420dac4c28ef78d96235a77ac73d16b53bce16886a89de31d1c40f4eed87e60c940cb87d09d8f0fcc0698324981f1e9c650859892db186c3e885cd07b604cc1cd430b8fb6303a131c00f001a002c13189190f3e241a131c96d061625941318e4f8f362652131c96912ca098c19e834912ba1e8472785b9130a25d6364897484c70fac17f895712a2007c3d38921123e2e944408b7d166a0a4c3e789b7177e0c941918d65032e01dc40f88630f42261413183ad10261c4c74bc5ff0f69098e1c78c7304c5393e01580291d2d0c2e007800d00162604483896d12d20fac17f895712a200ac007800d003e002c016879b122a17dc776899106160c5419e836b0f4e235c490891f174a22045be8b350f6a35041498d630f9e2efc6b28e4e86171e844c2800f001a002c3cd891506161b2c76389609ddf112426a4eed801e003400589071dd71e8436189849c93188c7244ee981b6165a444c7fd11120eca773c1510bc21bcc1d04ee5908a247a771c3b7073135861f78d609dc318a470844ff89fa13fc64c4edf9dba107c0b48165191d3b760b7816b191d3b6e3a086250f993b661168ed785d60b7276ac22b07fa0ce2593cb270f4d3b4e1f88d650f9d3b4613e86f69d9f04a44ae4ecd974a1ed4765cb8111321a2c2c24ec98aa606f432a4ec7805200b417b825e9d8b18a43fc4ec388d6119459c4ec1908a24c275fc1a303bd3af61a887a68f7b1c541d787bc8e4b1c94391806c9d7701a403387369d73121c2448b2a9d6f052c2ef4eb58ad21322759c457094d3ac60bb839e9d5f0e6c15183a0857b0af40f5826a9d5b0e6c1cf82d31acd3aae1928e9d07c6207a3f6c7b70f6a0ec41d784ff0fd93aa650180130022245a753c5dd0bc2060c286806c9d4b1c543db4e9f8072205474f4ea3966a211419283230cfa033c069821e9d43069407b4e9f8a5e06645944e9d864a0b0c19344818af612042cc4e9b808e131a74cc013002a00f274bc1d902613a563158bfe9d271d443544e9188622fda747c62b0f993a363148ac89d17159c3384e898ae61732743c48d0b313a162b8859719421e9a741c3f50b313a0615482fa9cff25141fa8e109cfb17c42f98de09cf724c444285ca90df21bc49e48c7918e1e525b4cb69111d39e673c8b28905320a43194e799c6e211273bc45b0a7a128a73ac6c3149539ce31e863b1c1539c61f68e618e861f3a2e9ce61013202742e986709cdb19d44224e61813202743374e47807200d42cc4e278e7a1f3a3f6c5510da7017445f43a78b5e37b21a9c6d5157d098e0f5826c80b716ac597400780b628ec531800706a60e9c3f08a5b07be1b4c30b862114be17dc5d7893d174a20241318a1f1c8e389c19f8a568da71f8452d83df14c61b4c3e842638696098a369c943174a17dc5d743a786a6298c51d8a6b074e185c3108a5f0fda1b4c52e4e1b8ff635044098df78bf61c3c3da4d418bfa34061d687b88fdb16c42d08499074b0e9453343a79476298c003835300b61ec43f68a6b0da60e9a3fdc3ab0e221eda1d3ca5d074e1fec3e84c7f87ea340c6808e10874f0f6c1f58a5706c60e9c3e687fb92862e942fb879913310e9e4f489650e761cfc53386a90d4e08d411b8493092e386c01f4353800e1ec45318a3b00b629b43f587e7074e0d4c30b862114be38ec5368a3b0d7e1fec5338db117d631d639d8b7886a70e9c5368a3b0fa225144a18949178a2e9447286d514ba103c53689e712c6298c51d86bf14ce31d43ac875708c606142fb87a70f721ed41a883ab075a0d4a63aca3b14da1afc53387a71b620d4450f86a90d4e08dc24b8cf508c50e9e5368a6307d6295c1d386170c42297c3fdc9e914761b5435f8a5d14ce12646138c8b0b5203cc48343a794da28ec36a83a714b91dee38587b6874f0f6c5368a63074e1cec3bd87cd128a250c4a48bc5174a23942fb87a70f72193c19e83a31a810e9e1f58a57147629b435f8a6707b6279c4d4896312ca298c35486a7046a08dc2498497131a)))) (q (q (ReplayFast.packedGroup 6 0x311e3e089fd013a026462386689efb17b45934c4587521eda461c3af08391f5e62287d71186285a7bdc3e5169132c627585d8988f16ac36489f8988b1e5c50b8c470ba61e740888a070e363112623ccb10f3a311a461c7d9118525be4b789ec918731144614ceb813a026467586689eeb2fc44f24ceb8c6a3dd264ec343193a0d3c6754f79836e193a7bbc29708393dd662589fc9ee71c4c3da46dd8b961b743e64f718da6154a7b7c8bb0aa53db6083864e99f31c0c67c4f6b8bda1ed27b4c02b083d3d9e0e08cc89ecb16b42e94f63913221cc5a44f6181f602d269fcd3f04713d7e04d8097045e0d9412e4ccf97ae2e6a625cccf18953d763d084629eb704c409780af01f93d663da8f578dfe1e1a7aacc6d19b93d4e04e80990c2e18843348a02999f3d44505809d0132025c26484cb08fe117c2b88f53119621945c089290b121e9c05b833d198e333a7a9c5711ea2282c04e8099012e16542cc86170c42033450186690bc616145c089210f4e0cf40978cc713c13d462c7869b013a025c03e86bd13f23ace2648eb309953d3e1fb8f4f02e62cca7a7c7a100ce0fdc1ab831506660e641cd81f702e2084412684389e9b0ea45384f4b85ee1e127a4c7010dc9164e3c985929e8f202420e49418032031a293c3dd05fe2504293838e9e8b09fc37d4e61877e0f040364b3d8c421f342ca853109191bbe37782af167a348215cc2b91cc13d0e3da87b90e1e0eb44094f418a36060c0364f3f82e2055279ec7570c7615226ddc9ed093216ac2b48dbb09922fac61686ad0eb23cdc31e85a701d603c40248229007536ee00d86a70b421ab43ac8e728ba3225c2e58e890fa214b40c880a302be0b1c40c86591652210c3fb8e3702760c1444c41638ba2172c0c881631b753cee11686a89e731f8479c843d039201b279cc7e105ea10ea370c931110a24dc2e685cb071a1b844284f3793da004c008801512353cd63ed8f3385ee1e32621cc430f72192c5e14f318f9e2efc0c682bb16513cbe2b487e50ce13cb635486a7092608d40204f2b92ae0c043fb4f2980ba3c9e482871699e30fac5988cf1064522d626b88b51085153e2a785f519213a9e0df85f90c9d39362238e4c8017002c7534e73801639ca74cc00b1d311c9600587249c43002c7104e0b8016382a4eac00b13a9368e0058da28103002c04049d18016274203fc00b00fd00f6005803c8107002c041403f801600fa4e4c00b139101060058040931b002c4c64c038016300a685c00b1a1534860058d209ad7002c6b54c2b801630aa5e9c00b17a50f3e00583ce9687002c5a14b4f80162d3a036c00b00d92d060058b408e4f002c3934f258c521f32791c73b0d613c8636886c311ae083446d4f1f85420a0277bc00b1ded3c763148cdc9e3705e421f4f1982fa077278bcb77136d3bde39d873f131a239a768c00b007e010435a88e70ea21aaa4c2c569098925964538b29091a03542cc48f981aa18c42cb435d83fe07f459c410b86be0fdc68f402986be0ce200fc0d70215003e07a8334801b1d74768400b801e00340058029003e25941ae891511f226141ac8ef69e2b1c541d787b69e27069407c4f118eea19b2787c5790c523142786c0cd0675090e087824308453c2e0768ded0b5216cc2524f098ae62112781c62d0fa13be607a833a9dd718bc5ff4ecb926e25861fa8e3292bb1d143e7424585be1e1a016c6c3003900a6006800b001e23e44c28245122a007c014802d0d96258412d822f12b93afe2b087829c9f06cc6a14c0b819a302a649c3e91675264631487d09303247c5be8c0c92f315e430c859692eb17dc64c497189d225a63a986f492bb1ad447349518ae2166247cc00f001a002c3d08906912317642a386f4831b062c0c687d08f7b0b3417e426386c203b45f9423b81da16bc5ea402f85ae08ea015cba51121007e4b28e4f001e00340058245122a3be44b487bd12ca098c4b88029005a1e9c48f892b166a202400f841d083e0b7c4a88911005625e447c802f04be085c1b78f0291f3003c006800b048a3bdc48a402b8056098c4b8800f001a002c2d985ab11f207044c04957860615dc44c402f805200b412c401f801e00340058245122a1b244ab826312e2002c006800f12ca1e7c48c83b1003e0ebc4ba8713102a22ec40b882f0f6625a4122891500561ef43d3892911ca24845c08eeb122200bc4c0899112ba16cc4bc8571191e3b2c18180bc932307045f185258caa14942a949758016003400789650f3e246412289150f7a1e9c4908ba50f6a002c006800f12ca1e7c48c8245122a17dc4c08975005f002c006800f1dd626444b48245122a00ac3de802f005216ac2dc856912f223e42b880d71926303a727c7a113092546005800d001e0914364891488ab118459c402b80562604005800d001e25943cf89190f7a1e6c48a87a70bee2e9c75f402b84c625c44b483e500160034007896500561e7c48c87bd0f361e8448a89850f4e248448f8ba516fa1f4430b8eeb1322115478487b888ab2e04005800d001e25944b4879f12320c0418187930f22098c4b8895712a2007c1d883af08aa1ecc3898e4f102d11565d2895712a200bc014800f001a007c00587b50d92178c2f685ff1222234440b8569098617643fb847f099a119422a4eeb801e003400589650f363bac48a4f098016) (q (ReplayFast.packedGroup 6 0x196e08885d30b76285c2dc89f90b5e27f43eb8a1b013a026c30b865b0d9e12b4509878d0b2a1bfc402ccd111951fc604d80991242247c5d28b7d0f72314c3e845d3833627d408887d71436027404c809700f601e403e85d30fc61f9450b8a1318961f043348ceb0c2e27fc2f6876b0b0e02dc09883710da227923b5c8c11a062df449b876b0f99066e3eb8a1b0222203c2d785b913fa27e42b8880512422e941f08b811042066a1f0c3b10c021ee20cdc80512562024088880f0b5e27f42b887d714360c3c50b891f12ca2df41f080ff0c92266c0468955119224fc3fe8815103e21340cd8ebd038a1f3c50582bb08460d341a187f0900b044440785b913f20c3c50b8805198924fe1d7899b011a248448f8ba516fa25943db881f0e2a1c2c38883e7140e283c50987cf12b21d3450548c98222203c2dc89f9061e285c1f087d7143603fc324808d12aa211c40981c511920d341a189e513da1af47af8a0a91930ebc3d38d7312560a5c4048424904317fc2338584901f0c3c50b87d71436103c088809d0132025c03d807900c2017c03e8c4b13fa1f04675866913fe185c2f68573101e20843fc87d113da03b41ad812907b231a465748218fae286c088830f142e312c3e0807900f601f467589ff0bda15cc4078945178a201450586bf1191203e62589fd193a026404b8131016e2e1a1f0c3e90fae286c2078111013a026c03d807900fa20841878a1707c21f444a2894307ea2f145d288051416203c4fe87c10b5e174c67587e913fe17b47ac482180f601e403e8821036a285a410c73b07d21f3c4a28bc5100a282c35a8c49140d203e08885711ea23144410480582221e9c58d834d0fe327b47af89e487c3044403d807900fa18c431689fd0f8227fc2d78cea84870d0c194413f8b961ed42668f84822304fc04e809b0132090c50983e10cda185c08887cd0e761e2a088cc47013a026409f83e10cda185c1218a130ba615c44a28d0307ea2f142cb859508fe1fc42db89f918a2282c6fd81108fe315c44f0858f013a025c50b85c30f4e040c3f8858887c31f5c50d813f13c2026c04c85e3127e285c1f0894512862f145d288010f4e31343dc43e1827e24fc1218a130fae286c1f0813f0ba6311c2c785c3142e090c50989e10136026440087a713ea0cf42208d230f870f6c5c843e18bc6027404d8cf284871f5c50d8c47027e15c44f0809d013202344aa830f142e331c490891f174a2df402a88f913d20f844fa834f1c861f0c30b866d0bc6090c3da87b914161c3c1d888151d791f0e3e685950e761cfc23f86a714150f864f08c470ae20c3c50b8cc7123e04fc04e809907c2185c336824319c90f8602a8b7d013602643e88c9f07b627b41ab844084871a6c3d087c2836b1e6c231413f80f201ec03e84631952278409f834f069227d45b889ec827f1e943eb8a1b027e17fc30085e3188e15c44f0858f1336027404c808d12aa1e9c490891f125224ac5be8b3500aa2f444048cbd13da035c64f85991c8a185c33485c30952201440783af1026205c75587911e56121c0da83e116e60ca20dac08d133625544098eab0602206c42d88151d3e2ca419481b50486088a407c0d71c8a19244cd808d13ea1f9450988f9187e196440c880f109a071c08786d1008930fe3a18d82900b1f5c50d8d73100a30fc4fa48058f4e24ac404891f16fa02344aa8805052e20544cd808d07ca3cc420f4c3f93d21f5c50d87e5187e284a65ecc470f4e247c2b889651979390e1d787111ae532f662387d7143627843d38b7113ea24ac404891f00aa2df43d2807900f601f409f85ed13fe178c2b8858f1336023462588f90cb6170c65e819b1d7a2ca43e78a0b05761cec20e8f2d07522d344f84cbd8fae286c5b889f5027e17fc300808d00f601e44aa807d102a0ebc6b987151eba281a5b8c7e51426026c04b86bb0da232f25a2c5331c85259602a8b7d16e1066e4cd808d07ce0fa4594413f92ca311c2b889e10fae286c0468955168a284c3ef87e5142e27d41a78801170e248448f892b017202ec5c08ba516fa27a42c287b90f6a2ebc282829b0ffa2054421813f03363af45058cdb194d3af64cd808d1dd62ca467dc3e719731d343e7419b81aa18c40c683e903352d1675e8cb913f2311c2b889e1013a025c6638a17127e16dc7a984cb0992117c23f8b44998f1e9c6638ce49973311c2b887d714361b3c67d8cb9142d3af63eb8a1b12422e943da89e9187f1c3465349658b8e0f0c3eb8a1b188e27842c7809d0136026404b807900fa191c3348f650fc61f9450b85c3142612a43618a0712ca1e9c75e833d187d25963148571133602344aa8921123e2e045d2889716fa0154783858500ca1ed42e587cd0176393427b829b0e821d0c39f881512c93d9604c85c707860274623858f00fa01e432386690c521f5c50d857113c227d46248a071eca285c2db87df13f233ec5094f65933602344aa8801069e3dfa623c7d71436027404c807b00f201f44fe87c1188e285c2d686690c6a27fc2f685731eca32e27c2c6ff0de93e0e5fa8f069ecb1f5c50d8f650fbe284c3598a0b196a33ec4fc4c4793c231245038c470d6a331c5054f818e1a3daa623c9fd0fae286c4cd808d00f601e44aa807d188e185c31a89ff0bda15cc3d38f7f970e248448f8b8116fa16143e684650ba1) (ReplayFast.packedGroup 6 0x299453386170ae21adc35986b914ba29ac51d85b70fbe367c3d78a1f06ce0dcc52b8a5b193e0fd44a287f888571e643cd8a6519e629742158dc10b761df469887990f3629946798a5d0eb2118c0e8844106e6307e3668a3a8b77017c3cd879714de10ac3cc8a6519e629742348d210b761eb40258c1f03a219b421e84410bc60e8c17b8c991476340c49b86b90f76299c382875114d1307e52e8dc108c6311c3ac82cf04ba307a690c66f03a234842318dc18eae34c2690c7591a6133ce02f85690b6e2654333837506e6012426584c908ae3092215c79b0f32299416d8d2108c6069c1ff83fb14ae296417f8cf314ba15a42154cf38e761e6c2b8879914ca11a46798a690ea234c635b8a6699e71e6c3cb8a6f0f32299433a8827108a24044608b570b0a13342f68cf29a431d5c29d8a67085633de35b8a5c885716dc4ca842b0cdd33ce2f08a6099e3296417f8a5698bf1e6c52f857110ca317a677c50d09dd33ae30c864c99cb15c4670cec10f69337e2f085d902ee055266dc0670c29334654c870d1525331e0598154998b296c52b8a1f14b20d041ee8e6e997b017c0088e98996b17dc2f68ad4995f144c30a4ca98a6a14242b74ca7987217842ec81770a2e18520f0c22b0665077e0ef81e102f2011c0964c9d80be09f46904c9782fe0f62644c4950b41246602f8013002a004448c4c7d894e314e26384c90a2211ea626c1ab16a1312e023825e9893011c12e4c4785b201ea5ffc0f50b4501ee02f807a97cb0bfc678476186823dea3afc75f01121d825b8c7911e550d76012835c943700e475c4a17812234c2509c9871be1283e33a8f488a53113c29449cd8a8e2732505c7591e75280e1af8ed493ff0b4471448c98a7a23224fec1f51e3d27e60598ea093eb117c26048e780be004c008801511cd247602f80130022005448e49f1982226324f6c0b31e25263602f8011002a004c4c6407d80be2f9203dc0131c1501e67198ad280bf01f403c807b00be118a30fc61f0b2927961f58daa933735046f049558c36179c326445988b211da02fc05f194d23ee076835b066d201600c81548cb716cc26545d38bee313a1cbc5f7164d0c3e30b8bd6822318945ff409d83ea084204dc27f0ded02661138332812f005c064408d803611ea031c0d3021d017e03d807900fa017c231406187563a9202fc79f1436025c50b8111140617dc3618a1300be250c5d286b50f6a336c505405f812e285c0888a030f3e286c2fb86c31426018c02f8615061e27d404c8061076e023460a86cb13c9023604b8a170222280c03d807900fa0f6c3e78bef0fa21cec4fe86170c3627fc2ee8397013a1ed460086ff0dee283a030c1110f3e286c501808d13da026c39d8c8100c1026e04b8a170d6a174c505408d8222280c04b8a1713e235842fb830f13ea026c04c807b00f20c5c5988b65136e103439d89fd0c4a023419e843907461ee404ec937178a196c35a89f917d6282a046c3eb05fe044450185f7012e285c4cd808d12aa1e9c490891f174a220459a87b51a820a4c6b287131675025e18789f50222280c4cd808d013a282c3cb8a1b11f617dc3da8937126224ec4768d0316fa239404b89f9196a27f43108bef1902323c3278e191c920b1c63f8dc0812f026c04b84690b0a1e3c34881fb0d9a27941b9825e813b201404e830f13ea044450186b30bee284c3f08b7106e61ae44f24b7181360264220844307b60e8c503ccbb0f9d027618789f5013a026c39d873f14261f843c5406180c227f2402c7971435109631085710bee20142ca4297852e0a6c21249e98a0e140432a49e1875e20524b7c29505c9256631387f187d21f422e9c6cb1ee90c3e2e9806113fa0c3c50b86cb0d6a1b0c62589e51416284c6778bf080c31a14030895912de285c4f08a0b0d7227941b38c7d0fe2084a4f0c96f142e325c65a89e50d9a27e24b7c6cb0d6a1b244f28a0b163e27e24acc09b012e1e6c50b86cb0d6a27945058359186523ee3868cdb1425174e2e988fa927f179c456893e8fe3026c04b825f03e609723e0c25f04ba07cc10945d38ba6284c3e0873b0f4a1fc249fc61b0ff1232622d84a48fe3103c088809d01361e2c3c387bf0fd51f064f6830f142e0d0c5bb896e8ba70c3c66f43c382d2107a0cdc5f30be22052088c19b0222027404c807b00f201f42b8857313fa1f044ff85af0c6a19a20cdc1110ba616ec2dc8a1713f2196c4908b810222174c2dd8a170b7227e41e185e303361fc2407c7d10faf06542cb419b8fae286c0cd89f50222174c2dd8a170b7227e432d891f16fa16bc04e809b01321f946c986170fa20f6c21f844119ee0e8c19e8d728cb7026c04b807b00f201f43d386c90daa0cf450389e504be083423143c38222174c2dd8a170b7227e42d789fd033627d43eb8a1b013a026c04c809700f601e403e8063191e161405b8469140e196c1e1862913fe232450987e5127e203c3d3493f813a026c04c8921123e2e945be87b50f721bfc1d187890f8610fa464c1110b76285c2dc8ce08787161432d81110ba616e44fc8469140e16bc4fe8c8f016e16ec50b83c30fe31b3c50943c3822216ec50b85b913f216bc0cd89f50fae286c04e809b0132025c03d807900fa018c3f287f11b261e9c1e1880f8d7a1b5419e878d1416279422081270e3230d42068c8901f9))) (q (ReplayFast.packedGroup 6 0x1e6453286750e0a04944a2894310a22e9447e87b518e6178c2ff85ed0c0229842ec84cd0dd62d5c16081ef070e0a44409885f04d5049602f879b0f2e29bc3cc8a650e0a19d41b9857113ce26a41398c0119c224e448081250f9a1f3c5ab86e70c5e18a431884cd057e298459485d910c2181c30186ef06130a2c0364125824a09ce36c830900be178c1b9879b0f2e29bc2f68a610bb213342ee879914ca19d436c86490ae21f3c5ab83db11fe2404428893918e60e8c1c18a5902a2052c0a983990aa2118c27284db010609cc03643098f360dcc534858f0f2e29bc39e874514d6299c35381250bc617b453085d90a7a116c27784a30aca16dc33341258f361d1453386a708fe1d1c3a4879714de1e64532857113ce26a4600893707ea07a40928b2883d318c43e881950b3904963cd879714de1e645328c01126e340c33a87050ae233844b189a9024a0c0c1808998824b017c3cd879914ca0dcc39e8a6b0e8a299c3cb8a6f0cea1c142b88ce1180224dc6818b4f11da295c5f88a3b1c160c240f486910d9a117c52e85b70ad2132c3d7866f024a0122705c0a5191d2d3e2b8896313520c1c18289999bb21fca377c6e70f9e07bc1c5826a8aa31e6c3cb8a6f0f322994534870514c61bbc31789e713520ad4318881f11722ca44b184cd133229ac39e8b57120223f449c890d0d8a1ed463985ff0c02154440a82950ee1266602f84cd0f361e5c537879914ca29a43828675056a0dcc377862f1352279c3188b290c5229842b8896313321aa4533874512ba2d5c47f890110a224e43da8c730bc617fc30083a30706177440a8a590d720ebc1cc814b1476296c5a78f4a93331e6c3cc8a6501120b2c3c58d570ad213bc52e845b0d4e34c2377c0890f360dcc2b886e114c226642f185d9099a09c453486ef1a421f3464a874514d6299c35386a908b60b2c6ab84ee9a431e6c3cb8a6f0f3229943828675128a250c4288ba511fa31cc37583a304c23482377c79b0f2e29bc3cc8a6507b601f43e8894311fa2d5c3a283898d52299a138c2710fa20f6c75e42718db21e6c2b883730dc229844cc85e30bba04cc2ec879714de18042ff82b513ce258c3cc8a6512862e94440827107b60b4c37b86ff0f6e0b9c52c8c450756296c40d83fd10c6295c17f8899072a19e413642e780be13ac271814b02a601b4377808084e3250c4408ba5128a0fd43cd857106e61b8453089990bc617742ec84e304e204cc3cb8a6f193a29641738a5b188a0f7c1d486ff07120e4a173c05f1c1610f421d81d705ce01b2138c05f02ea2d04138806c9c1715c41b1837514ae327c50f49998f361e5c53787991c163ae45348c9d14b23af44a18ba50f6a26645d786ff14d6296c76ac2ef0f093af602f879b193a29644db8dcd14ae296c1b1833305a20b2c21d844102f62d0275cc79b0f2e29bc2b8879914ca19d43828c0119c224dc49883f516fa1f443e6874514ce1aa4353823708fe295c18f859c8dc30ad43cd879714de279c4d485ed1c163a944988b7d110a1f443e685cb0b9a14b4266813303222ca475c8a690e8a1b845338a591de60e8275cc79b0f2e29bc2f689630f3229944d48c9d0dea296437f838d027238dc6704ea58f361e5c53785ed0f3229943da8c010dfe1c345348a6b0dee0b243c24e0b8f361e5c537879914ca0f6c16987d112862e943da8c010dfe262637b8a688b7718dc23143738c2e0dcc3cd85bb14ce1e5c537879914ca1acc53587df13121e2c70587831d72118c0d78ea49d73185c3598a6b13121f7c2a1863714c217b46558a5d0b6e13243d782531d571ae451d4ea580be1e6c3cc8a650c2e0dcc2dd8a670f2e29bc3598a6b0fbe26243c582ab0dfe19cc2b881a30c7206a453085ed19561ed46708a5d126216dc5be88850ce21f442e68f41071a3a861cd8a589c171e6c3cb8a6f0f3229943598a6b05de0b3416482e914b61e0c37f8e0b193a2964737cc451c53222c6e64e0b8dfe1e6c52d879714de1e645348ebb0e8a0f643e68399128629646f8cba5188926262b48cf68b770dcc3cd879914ca1a6c2dd87df0d521a9c23f8543131218e42318a0b059628ec3c58569168f1b3452e49898f361e5c53786170ae2163c4f3879914ca26a453086470bda06140d781a9131229a46008b47126d26262f687690db2175c49887b500ca1bfc1d187850dee0e6c14f89fe8baf2df444287d10f9a172c163852d187916ee3cd879714de0dcc30b85710b1e279c3cc8a65135229ac38685bb14d2175c53085ed0f6a24dc4988d0316fa22143e887cd0b9617341638741099a06444c48b2909e6226c6ec84d68baf1e6c30b86370c72118c2eb893116fa1f441ed8c9d14b237344db8a5b14ae08dc1b183328baf1e6c31b863908c61e5c537879914ca29ac38687b707463bcc37e86f70bae138c275839f0e72296403382af0556311452d8d9f120e1aa43f1879b00fa08dc21f81d901963d826cfc23303f116ee3cd879714de1e64532870d0c2e19d464a8945128621445d288fd0f6e1ed477a83a30bda09841c38a6114b21aa431b863900fa0e621b9c6170f3615c43cb8a6f0f32299439d854706e61f344a28943174a23f42dd85ed14c218e423182d505b61d643ae8a6b135629a477a87b70cea0e8c4288d2187320e1c52c45bb8f6a30043868a690ea229aa1b9c79b0f32) (q (ReplayFast.packedGroup 6 0x2df43e883db02ca297c0928a690c921bbc2b98a610c7e19042318c9d14b20f7c4db800714b6295c5a7c22b185d1bbe3cd879714de328c3da893116fa24ec47289371a0605943778a5e929f02b409d46ef8f36185c3e687d1058e328c4f3879914ca26a43268e190c9e161427e818d08d2207c52e88b917d63b5c2a941658f361e5c5378ca30c2e279c4d4857106e6298c3da8937126224ec68183f516fa25944728c8f1c6632045f7864f1ca6065408082c702ca36da370cc7f0c9d10ae0d7879b024a29a437a86f70a7e0b4c23141e984c21b9a092c79b0f2e29bc3cc8a650e0a1b643778a5f024a298c2fb86210ebe109439d847f169d04963cd86ef14be07a4535842b0dc21e5c537879914ca1f7c2b485b719e604943d786670cde296c39d85e302fa3cac6008a6112622d545be819d0f9e076c1f2894e8ddf10ac37786e10f3607a453585b10b46168424a8463033e34c45318b998fbe2e62698c6e1085616c42d1879b0dde168424a8463034a2cbc53387450f2e29bc3cc8a650bee1d7c5aa8e6a88571e6c3cc8a6514ba34c43cd8a5d1de6298c3cd81e914d61f7c3cc8a650dde1b843cb8a6f0e0a3c7c52f81250856370439d8a5b08c63cac5308b5502a229647a4c83f111631125aac5e10bba13342f18b5716aa3002795c5ed0c521d7a78fc79b03d229ac3ef879914ca11a437786e10db21e5c5378c2d0b5a118c2d185a1034a067c24f866f0cd6159c2f184ef1802178449b8a611e27340c7314ef38f3607a4535879914ca297423486ef0dc21e5c53787050cea1b642fb87b5126e24e44768d0312021a4464c858d0b0a1b340fd8a5f016e15cc51d8c2d14c2118c6028ef3034a17842ee84cd0a1a2d5c277873b08b62d3a779c05f0b4616a43d685b5093e012c0208eab8452096a602c0f1168f053c05a46ef8f3607a4535879914ca1bbc52e86b714ce1b345058a3a8ddf30143cd879714de1e645328705168e298c2fb87b512622df449d8c5f14ce1d143778c810b62297a62fcbeb18be1a9a377c79b180a1e5c537879914ca1c145a38a630bee1ed44988b7d1272240404286e10e8a25745ab8c810ebe0f6c2668a5f0c3616842d18a61092217642f081770166185466f804100d61bba602c79b0f2e29bc3cc8a650e0a2d1c53185f70f6a24c45be8939120224dc47a82b50dc207a4535867513ce258c4d4873b0eb21b9c6408a6714be1adc4ae875f14ba066431285b1165219642d0885908fe2f2435c81eb044238bc18e8ce0968f1e6c0f48a6b0f3229945a3873b059e0b5416d875914ce33dc02f879b03d229ac3ef86e10db21e5c537879914ca15a42db8cf30cce1e3452d85e318560ac46008399126229645be883e968f1e6c0f48a6b0fbe1b843cc8a650db2049452f85ad168e299c35b8a5d0ad2199c02f878b0f060ba46154b478f3607a4535879914ca282c5f58b4714751b863cd81e914d6185c7798eab0e8a299c35486a71c163c4c0428a0b18620b4460283730fbe297c31a8a610ae61b82602c5430f361914321849f000e241c6028a589e271e6c755874514ce3bcc353854319461e5c537879914ca1c14209846314c61ed449b893b1a06317c5f5864114ba315c53044138f360dcc2098a5f0c76118a77ac2370d513bce39d8eab9946185c3cd879714de1e643af8a649c0f0fac690c89912861f52651c79b0f2e29bc2fb8eaa8ebf328c60044138f360dcc31e8a5e83d31b643cd8769082607a42a3875f0ec6021416c8eb90d5a297424c8a5f06e6191267cc2db0f361e5c53785e30bda1fb453089e18a8217740d3846283d31e643cd8a6503d20c263628a5c83d31e6c3cb8a6f0db2104c3b4875f1c0e1cec4f389630f3229944d485b7165e297c2b88cf908fe15142498763056a0b5416d81e90bc617fc30087ed099a13bc5ab8d210a1224043e787cd0cce24e40cc862f0fc631cc59489e114b507a602f879b0ae21e5c5378e0708261cec3cc8a650e0a19d44f389a91802338449b893912620fd44808b7d16ae2d6c3e787cd03d213340f7838b0c5218bc52c8a6116520e641d085d910c205d4301830904d533e63cd86d908261da43af8e070b6e2cbc52f85710f2e29bc35682d90ec6150429d87ed0982117c67c4e0788261da43cc879b14ca1e5c53786d914c617dc3628c0114ba24c45be875f1906381c52f44138f321e6c53284131daf1acc533441388261e6c3cb8a6f0f32299438286a708fe3ae452e8beb14be0dcc2128a629d731e643cd86c514c93aae53185ed06e6298431a8a5e9c1706bc35486a71b3f150c03e44138f361e5c537879914ca1cf42098b57099a1fb4600893112762df43628a5d17d61a9c52f8d9f18be04945314d9f8d4e1e6c39e879914ca1f3c6cf8c5f14b61f8c5314d9f8d8e28ec1f2890d97e2295a3f6c79b0f2e29bc2f185ed0bb22982209c79b0f2e29bc39e879914ca1c144f38963120223f449c8947121a1b146618c7314ba17dc5f58a6314be04943e78c950fc618bc52d87ed08261dc25a7c79b04e626663a28a688ddf09e43cc879b14ca1e5c1cc83d90dde07e46cf82251d56299a377c1f31dae0852173c05f02a6052c0a884e909c613ac231806d120e09ec17386f705b627742cec2ad073115463cd85710f322994232882508fe121c139c6a714cd04963cd879714de0dcc2b889e712c6) (ReplayFast.packedGroup 6 0x29646ee8b3086eb1bfc0b285b10b42124424a879b057229ac0928a690f3215b437b8375125a104c4ca87af0fbe298c344846304fa0b441648a590ee3095c00346898f361e5c53785f714b605942d1812514d203d407889c904fe2964662802b175d15b60b285b10b4212542d180cd0f36049453482b914d61e64532873b16aa1bcc23180eb01ea06940d58a1f14ae0e8452c83eb05fe2cc44a28875064a0cf41a0899514b5104e0b285b10b42124424a85a30f36049453480eb01ce118c13d89c886eb017c3cd812514d21bfc37b879914ca1e5c53787150e2605942d885a1092212542d182b914d619cc4f3896313520cf43d587830f0a1594164829f09da01b4231815b028a03d407881ab1026002c52b89c90736079452c8df507d60bfc44c8b9c86e71e6c533879919ee29921b1c5351bd50c262b98a6085731e6c3cc8a651dae1e6c15c8a5f02ca0d8c597830886c71e6c15c8a5f0b620c2675c8a5c85731e6c3cb8a6f0f322994386876902ca0494534858f0ae20ae42f185f70bda1fb45318a6109d2138c27585dd05ce29643598a6706e616dc20986a708fe0c2452d87e306ea1ebc19e836314ae16642a8c3eb05fe208a184c79b0f2e29bc3cc8a650e1a0ae43598a670bee298c0b287690b1e178c2f68a61024a29a43f684e909c613ac2ee82e706e616dc20983090c6218bc52c8133099a279c4b189a9188a0f7c1d4893712622df443f8e71072219643c88305060e15443fb44138f3605943f6879714de17b4530812514d2178c2ee82e714b213a42fb8a630f32299439d8b5519f2118c693819d14ae19ac59887e3128637c452d43738bba128c2b686ad0826311c0ce866d0f5219a215cc79b0f2e29bc3cc8a6519fe297402f879b0ae20c243cb8a6f0f32299438687b5126e24c468183f516fa16142c380b70c42298c2db86b30c5218bc3188a6714c20ae423f84970b32033434486a906e6295c7968237168e00421b9c79b06121e5c537879914ca1c343da862114c616dc49b8d030ae2161c3598a6707ea161431786310c52298415c847f0b320dd452d893116fa125c06686890d520284232812514d2279c4b189a907ca035c3e78a1f0e860dcc59482d7193a1fcc71b8a59060a33821bac7e30f5e0d8c1ba8a5701ae287a344c1650f360494534879914ca1cec5aa86a50f9e118c1ed8ee7067629641f58a5685731e6c3cb8a6f0f3229943598a6708ca117c38687b512622df449c890f02ca049453489e712c626a435686a709820b6439d875b0a96118c3e7877107b61a2415c8ee719c22ca452c8305014a1fca1d2c3eb05fe0caa1b9c79b14c61e6453286b314ce1a9c24b8463039e34ec3cc879b14ca1b1c51d43098f361e5c537879914ca1c341b983a517aa1ed449b83f5061238ac52f430986e61e6c3cc8a65074a2fac1844ca381c601fa5eac79b0f2e29bc1b98165074a1e64532870d0ed2049453485e30bee17b43f68a6314c213a427185dd09d60b9c52c841317d616dc52f8e6f14b61f8c335827103a2118a209c5dd0ada1a9c25185ad17aa19a40d280b31e7d0e963cd83a486e71e6c3cb8a6f0826296c3cc8a65024a29a45aa873b0e1a05943598a670eb6118c6518a5706e61e6c3cc8a650d66299c3638a3b06ce347a693c1650f360494534879714de178c2f687ed14c2177427581a5029e101c03f4ca38f361e5c53781651a621fe42f185ed128629845d285dd188a054452c44138f361e64532879714de04945348b550e761c340b286b314ce1d6c231841319461eb43d58cb70bc617dc53181d10cd5328e3cd879714de32dc2fb87cd14c6250c3f181d1174a349c21e44138f361cec0b2879714de0dce67c8cb682cb1e6c3cb8a6f0f32299430b8ca302ca1cec1b98a6b0e1a32da1b9c3730f3605942a3879914ca1e5c537812514d22d5423181a9034606bc209873b1946185c3f087cd12862e943dc83a3087e0e6c17b86ef800e29621b9c79b02ca151c3cc8a650f2e29bc0928a6916aa118c0d481af1946185c52d83730ddd34c63da888b0ff12d563ae875514ce25f63598a6a86e71e6c52d81650a8e1e64532837314d61b1c51d83670856311c23182db066510ae0d681af06690dce18b81650a8e1cec65186170f36049453487550826118c53181ad035e0cd43e68f6712f905963cd812514d21e5c537879914ca059437f870d0dea1bdc2158a6b0a7e0dcc23181ad16aa34c452b833506c60d9c3c28db7853e0be2698cb5506e6104c3cd879714de1e6453281650e1a29ac37f8ca30c2e34c452c8007136e250c7a58ba5175e296a698c05f0f36049453481650dfe1bd429f837308c606a4266842b0dee1e5c5378ca30c2e0e6c13b83a30f7224c45be88850ff2296c1dd806d09c6399c5304b558f36049453481650dfe1bd429f837308c606a40d6879714de1e64532870d14d610ac65186170f561f8419a8a5b0ddf295c3fc8943174a1ee45d783a31d410dce3cd8799024a29a40b286ff0dee24b43cb8a6f14ca1c3453582d1059209f452c8373000e1e143d5825686e71e6c3cb8a6f0f3229940b2870d14d61bfc2158617024a29a41b987df14be3af431a894314c22e9475241658f361e5c5378ca30c2e049453487b512622df43e883db02ca298c2098c9d1d7a29643f183df14b505963cd879714de185c65187b51262))))) (q (q (q (ReplayFast.packedGroup 6 0x29b410a82530eb21d5c23181d1057229742b4878d0f8e1f1421f81af0cd90ae63ce8a6500161b24536428d8c7618f423142538f3a29940058a6d04a615a40b24253801629b43c5821585ee072e3658a3a82cb1b2452e412580be1e143c182f50ace342c1e787c880171e6c15c8a6b042a049453487510d5237ec0b2825300161ea43ef8a630c42297c616849f0b46072c37f86f705a207dc23180f181e201fa0e5c7990f36299415c8a6b024a29a410a875104a6059400587df14c6188452f8beb14ba11a43d485a3019a1e5c53785f70fc2296c35482170f6a24dc68188750b0a1e4c3668a3b17e2295c1f2832a80171e6c15c8a6b042a049453487510d5237ec3cb8a6f0f32299417387830f161bfc165800b08c630b424b828d14be33f452e400b80be1e6c15c8a6b024a29a410a875105ce1e0c6b5871f04a61aa46fd8165039629840a285e10bba002c22d86f10c0e06041cf8a6314b2188452f8c0500fe08a400341cb8c52186c52f8a630b5a072c33742e780be094c3cd82b914d608540928a690ea21aa46fd81650f2e29bc3cc8a650a6e0b9c37f871f1ad60d9c3f68b590f6a0b444ff893708c6050c68185e114c218a42b98a5f17d638121b3c05f0f36049453482b914d61c746b582151bf614dc0b2845b09da0d9c2ee81450292118c618890686cf017c3cd82b914d604945348d6b0dfe08546fd85370ea21e5c53785e30c0e1ed45318c9b18be24ea173c05f0f360ae45358215024a29a46fd85370ea21aa40b286f50dee1e1422d850905a207dc14f89ff09da118c03f806d05ce17740058181073609c60d580b484a71e6c15c8a6b042a0494534875104a6297c6168beb06ce16b43d48e3500be1e6c3cb8a6f057229ac0928a6902ca08543a8825314be0d9c3d485ad14c617dc1b985b5143e1eb4138879914ca2fac52e84690dfe1c7c6b5871d0f6a24dc49d8d0311ca1614327857303821f445308a5b07b605140058f3886e7250c4a48ba511ca1ed432686ff0a961e0a1b3c2710f36094c52f879914ca0ae4535812514d208543a88beb14ba37ec24f86a902ca168c07889c90452307a138c2150f360ae4535825314be30b40928a690ea21aa410b807d08c6282c64e823714b2295c4db800707d625143ef85ad10ea1ebc19e8daa84a71e6c0928a6902ca0ae453585710b1e08546fd847f0ea21e5c53787990b2a0fd44a287d107b6094c2f185f70bda1fb41468a6314c2116c3ef82710bba128c23182e719e6349c4dd42538f36049453482b914d61e5c53782151bf611fc2b8859507ea25143e883db0f9a232c5d28b810ea2279c4b1879914ca26a41b38ecc842b1e6c3cb8a6f0572279c4b1879914ca26a4533821514be094c2fb862119560c245f78c811dd61d341b988e1192239243ff88bf0aa61c4c62784fe86e71e6c10a8a5f024a29a415c82530f2e29bc3cc8a6512c6279c533830919021cec5f783db0c4217dc2b8867313522e045d2889906cf326464787b50f7211942e886ff07460e0c53086f514b20b9c1cd43098bee18846558571128a250c4a48d0307ea2e944728c99191e16543da87b9192211ac0b584890e2a3dc2129c05f042a1e6c15c8a6b02ca0494534879914ca298c3ef830914ba16dc2b487af0cce19bc0be8d6b0f061e345aa875308c6073c759805f04a60122184c79b14ce1e6435b8a64851b05943cd812514d21e5c53785ed0fda13a453042158f360594533879914ca19cc3cb8a6f13ce258c4d483730b62168c2d080cd092a12441ba8309042a118c0c280f5034a03c40d58a570742272452c81e50ad9085602f85b10f360ae453581650b42125424883750612049453487550dee1bf438f871d09da085452c82e700160e7a10ac05f0f36049453485b1057229ac0b285a1092a12441ba83090eaa1bf437b871d09da35ac15a85a30f322994339879714de279c4b189a9042a17742f186070f6a298c49b89311276340c5be88e51ac23864594828d03ca0c1448380f314ae0fac209428d9c5e33842c283070fe9085602f879b02ca0ae4535812514d216c43aa86f71ad61bf42d0849509221c742768377143e1c7c15a85a30f2e29bc4f389a90f3204cc05989f9139208c40fc8215047e0d9c4ca87af0666296c3ef83db188a0ea47378a63126224f43138625038221fc404807707261084435828d05c90dde3cd87710bba31a40b883771732001a3b8c60702fa0604003837786ee3602209c0cd0f3605943cc8a650ce61e5c53789e712c6027c05985dd0bc6181c3da8ce114c624dc498857510ea2df41958bbf1ac6087a184c1650b461e6c0928a69057229ac3cc892d08261f8c231827d04f60b441648a59120e03cc0598a5705fe0c2437887850f561f7c3b847e382ca168c066879b024a29a43cc8a650ce61e5c53789e712c626a40c280f5034a03c452b89c903ca09fc52c856d87d60bfc2b685e30bda1a262ee8a608adb1ed46708937126215dc2ba887516fa1fdc19587cf177e0b1432c43098f3605943cc8a650ce61e5c53787ed0bc20c24670441382ca168c3cd812514d21e5c537879914ca1cec5aa86f308c61fb407a80f10f6a295c4e4893104fe2df45988a5886eb05942d885a1092212542d1879b024a29a43cc8a650ce61bfc1ba86f50df61cec5aa846301ea06940788a570bc22724530827f0ae6) (q (ReplayFast.packedGroup 6 0x298410d8a630c0a1efc2b68a690f9e1f4439e861714d617742b48bd302e219b22b6c05f0f7e1c6c3938a6b01c2247c5be83db042a297c4c88a610436298c30287cf0fa21cfc30b8a670bba069c0b8807d0cda12ec358428d82960e7a10dc98101c1085610a828d0b66086c50f43678d6a299210dc2150b56038448f8b7d07b6118c0d781ab0b52307424c84b914ce2e44070891f16fa0f6c4ae8a69001629b41b38a6304361e741bb86990dee27f435d83fb14d61fac3c1421b81c2247c5be83db12ba29a44958809001629943d186b314d61c6c3c187870fb60b7c10d8a5a842b0a3423181af04290a36070891f16fa0f6c16d82d705a638e4533895d14d21bdc146837781c2247c5be83db12ba29a438c8bcf14d50a36070891f16fa0f6c4ae8a69001629943d1871b12f9094e231828d042b06ac2d141218c763222070c05f001629b41ed87a7042a297c1298a6301c21cec16d812114d62c6436186d10d9e299451d8a5d0f3a126453786ad0f9e17dc117894314ae2e941a48cc3143e29a45da875b0356039c74c412180be038416d873b04a6298c10a8a5f001629b43d383db13ce258c3b4812116a2118c2a38c2d0ea615042d485a114ce29a435a86bd12ba299452e894512861e742d98ba511fa29bc50f85f7069e0d242dd8a5b14ae15cc1fb80f319be2982090c33d001629b40d781ab034e168c2d48367143e16cc52e86bd0d921b545338a651476127c352833714ae2c3c17b825d04ae048410286d686cf0d3c1a48a5b07fe295a070c25314c6085452f800b14da1e9c1b38a6716321af435f85ad14ba28ec1bb855f0ada287c1a7834914b6038452b456d867a16cc023856d161e295c6f680ed035e077c097456d9e960bdc217825d025e06ac03e436780be094c531821514be002c53687a717d61dac70586a90d4e29741b382d70942127c36786c914ae36c42318a6b14ca0d2411481ab034e1e7450f890714de02d405b80bf18060ddc2a5856b0a261774530895518123c1a129c21514be002c53687a704a629ac2b6869314ce1dac6168e0b0d520d9c03e8a5703560d242d185af143d1a4e0058a6d0f4e085452f856d04a629ac35a86bd0d7e299452e8a3b0ad216ac1bb86930996011c50f834f14b61a2617b8d228adb017c1298a6b001629b416d828d0ada299c35e8a5d0b56168462685a28adb0b6c146833d001629b43ab84630356168c2d485af0d4a287c19b84ad8692295a129c00b14da1da43678b1914ba2fac2d582db051a2cba10ac00b14da1e9c1ed89e712c6094c39d82db0d12299c3698a63042a29bc3e789451286340c5d284ad0d861b443678a65147615b43da8c8f19321ee466186ff0e1e1c4405b845f02d629a440b86990eb62284102846308da06ac0d384450daf02d448344ad801629b41ed873b14ce1b4c531821514de1f3c4a18ba5128a0fd468189e712c629ac3a88a690ee229942b687b5191e32643dc85710e161c240b58817105e228445886d7095a1664050810301791b5e23686d7000a0d4405e477180161a143d1421585b6002c536879d14ca1b0c3648a6b14ba1d5c3ec856908c608540d781a114b630841a785b9143d1b4e39d800b14da0f6c31087d3128a0fd43698a6f0f3a29942b88e330d861b2c2ca8a6b147611fc3a886ad14d208bc33a8a5706322142369c3db0e7618843e9894911ca250c5d2894507ea340c4f389630da51dbe0d385dc8da715c42fb85950f6a161c2c2864d0f721414256876f0a46154c14d816b0da51a26129873b001629b41ed89e712c61ad435d86bd14ca1e7453785710f9e25144a18ba511fa16ec2fb856d14c516ee47a8d030f6a161c2c287b90a0a0a6c0b58813102e017442f88a1120a11b438b86811c26111c22486ed0d460e1c15e456d8f3a29bc16d85e30bda29841ba89e10bb10dd60d785ba84a7017c0058a6d0f4e0f6c1ba856d0dfe1a24531825314ce1ad4532879d0e32300c5378a690ae225743a2867b128a250c4288ba511fa1ed43db86e50dce178c2f684cd070e298475b8a5884a7163c19e800b14da0f6c70586a90d4e1dac3f2825314de0d9c52b8db106920bdc50f878b1a46076429b84a3088601f422d83a3034e17843db8a6112622df44c843678d520ffc1b3807c8ed72c3c4868db28d1315b40058a6d0f4e0dd41ed86210b5a299c353847f0aab15c42aa45ad8dfe0f6c0058a6d0d6a29943ce871914de29a42fb88ad12b915b60058a6d0f4e0dd41ed83770a9615b453186210b5a299c35a8a650f3a29bc2fb864d17ce2fba2d6c54b001629b470586a90d4e0b5c29b84630b5a0ffc5f88db28b5b069c310800b14da295c6d88b0f1e960fec3ed8a5914de26dc4a488e5192225542f186888adb15a452e86bd0daa299c51d8bf114ae2c3c209c7e51e950dde02f800b14da1e9c19e87830f0e10b452d8b0f1b660d3c52b82f3143e2fc453386b50d7a299452e879d008e1fac2dc84cb08ea1a5c036825b03aa0cc40974375867a002c5368a6b16321b0c36886cf0d521a9c1ba8a6514762974114807d0f3a2fc424989070356069c0d08a6f14ae02d42b88349016e287c023812f0b72298c31085f70ed6161a1bac00b14da1b3c353849714b90dce0ec866e86cf002c53686a717e2125c71d8a3a842b1e74532800b14da0854173c6b514cd08563ce8a650016) (ReplayFast.packedGroup 6 0x207c594819b1e8509ee13d801297a70eec1dc806c878f0f1c1e2806c979f133c59d4b9d8cea31cc3828cc097330fdc1994b95948a0d345504b618f9e2efc61e4b5585363dda5a8ca4d14961afc5774a4d8d6a1b2c5264b4795ee1b2c52a4b4395d6179456f405f80be3d025a0c05f1ce51c9602f8724961f017c71049d580be27524f0c05f1b45274602f89d08027017c009401180be004200ac05f0029277602f8c029393017c686499580be342a4c4c05f1ad5260602f8c2692fb017c615496980be2f4a1e7c05f079d24b602f8b428093017c024404b80be012a487c05f16a101b602f806c921b017c5a0472780be1c9a483c29b111122c60058a6d0f422bd2411c5710feb3b943d345758aea15dc10f47ed80be0e641cd8277029601b23f1c757092e1aaa3f0c36516c11f0e15682128f5f0d946f447ad80be005472c47ab87ca2ab23d4cb7713211e6602f8e608ee70ac41578314805700ac62247718bee30023b7c05f0e4e1bda3b5c7731e211b5e02f80151cb51b4e02f83370d5a3134354469382ee085232fc0af01ed16ee0d78d6e8b5b0b6411c44e78032005c23d838980d6084a1bbcaf5154e2b5c6848a2e86eb1bec37a82d505010c3e00d84e705050ae6079833a843708144ee4215834a331a070c00b14da0f6c070891f16fa085410d879d14ca0ae429f853d06ea297c2d0830f14d213a453087d10c360dda187c215057214f42a080e1123e2df41ed830e86eb085415c853d0a82038448f8b7d07b6264453084e914d20c3e4ae82728573086c10a80e1123e2df41ed82b906ea298418785450a861bd42ec8a690c0a25745318a6717de128452f430f85720e24535830f0e761cf437a8a6887130ae410a80e1123e2df41ed838914ce25744b48a6887132f7410a437585720854070891f16fa0f6c4c887cf0fa2297c39d861b0dea298c534895d0e7a299c53584a10ac23cf215cc21b0f3a2994070891f16fa002c53683db05720dd453089910fa2297c30b861b0b420dde53185ab02c90dd610d87c501c2247c5be83db172a1762187cced01c10ae610d87c50f3a299410a80e1123e2df41ed800b14da150c2ec8a611322297c24a816484370854070891f16fa24845d283db14de1f4430b821b0dfe1ed42f182b914d22574533830f094214f452f85d913222982187c3db01c2247c5be87cf057229a44ae8c6d14cd0ae653780e112422e9410d86ff0f6a178c48f8b7d07b61f4430b82150572362c53042b994de03844908ba50436094e37f8f6a8437002c070891f16fa0f6c53787d10c2e1f3c39d82150a3e24845d28b8113ce258c4d4821b14d21bd4274853d14c2264430d862d14be298c2d085ab0b5e29743d18a1f0ae63dac03283751e0e1a1405d882105362ca402e87431e4d086e070891f16fa0f6c3e7821512ba1cf45338a6b043629844c88c2d14bd086e00583db01c2247c5be87cf0e7a29ac4ae8a670fa2185c39d82150d4e30b424b849d0a7a14dc52f8d0f0bb21e0c32f842d0fd5085618786ff0712094c00580e1123e2df41ed82b90fa2186c53086170f9e1cec3d1830f0dfe086c52f8649042a06ac0d385a90bc2177422d850d0c2a13bc61481810dee301448381f50d310c3e129800b14da085452e80e112422e9463b85ac84a7038448f8b7d12422e941ed800b04a6298434982b914de1e8c3e787b50e76178c18781a700fa0ddc2dd42b9842a0ae452e4693842a29740058a6d0ada1bfc2ddc00b01c2247c5be83db0fa2185c3e7873b0f46094c5308a63042a0e240d581a70b7617742d4865f14bd0e261ed80e1123e2df43e7873b08c601f416983888b77017c04281a70bc2177422d86071852180c277806d0d321bdc13b89fc84a7298c005821514ba038448f8b7d12422e945c083db13ce258c4d489910ae62efc3e787d114be18b434982530b5e287c36982b914de1e8c783806510420dd434280bb05362ca402e85ba8da7002c53680e1042a29744908ba51ed616b2349c00b14da038448f8b7d07b61f443168bbf042a29744908ba51702279c4b189a9056a2ca41ba85ad94de15b63ce86c914c90dd62b985ed1e0e019441087b5053605ac40a421586ea085452f856d0436298c070891f16fa0f6c4c88a61001629b432f830f034e118c03e82d30d2629943d185ad0f7e2e5433385690d8629aa2d6c0e1123e2df41ed85ad13111a4e070891f16fa0f6c1bb83898dee29a44ae838886ef0ddc1c4430f861e177232fc05f0016038448f8b7d07b626445308921174a2e044f389631352178c30386050c0632640368a6f0f460a2c3e787b50d0a2efc3e887b90a0a18c476e881300ba207c2ddc9050e861d2438b430f81c2247c5be830e86eb0dd42b6c0e1123e2df43e1437581c2247c5be83db042a297c4c88a6112422e94005837514de1e8c3e886170ada1bfc1bb87b514ce1aa42f1876f00f915b6070891f16fa0f6c3e886170f9e085452f821b14c616e44c88a610ada29a44ae873d14ce29ac2b486a90f0601f432f876e8adb017c10d8a6301c2247c5be83db1322298437b86f505a613ac27184630356069c2ee8607019601b405a8275120d0dd610a8a5f0436298c070891f16fa0f6c4c88a610c0a15b42d68a690dee0b4c23183750edd16b63e7873d14d615a43ec87828adb017c070891f16fa0f6c10a8a5f1322))) (q (ReplayFast.packedGroup 6 0xec41e187b8925b1e7c00348c3925a2f52171c2e3118540be28287b49ee717ec7b9409d85420272649c3e1192540b63008edd0f7140ae2958eee9c131e7c52a48a79c12113c24584d51136229a814c3570665409e3f28c1383b2304a812c3bd0f91076e2dc819d833a05c40ed50238ad216ac33342bd857a1bb26acc3f707310e1e4a183871ab140862488040a03f33e419a4a1d869a0d3c50e4fc19f8229624a3c901128d40763108aa0a03718042ff8812a033269c118501781ca00f24cfc5e3133d40561a88a1ea02718c43ea5011947e0d1c53843b997a6342a152c3b9054a0e62807c7e7088540362fb8ab6a01722b43e750098bba17640a584df00d9401e0a98b4d1d5e0e6c2f08f750306143430a4d59974a35623d6c0110f5940167ba8bd49de70cec48d4d4f9de6353a7bac6031ee9400e2d78372993b3bcc64e459d8b3a083a64ec75519393fae1fc8fea99b701ac66d500187360e7c16982829fff0ebc5aa8d729ffb0ab41ec4ffb802a05442f04ff995363f245574ff78cca10fa7fac705154d3fce020803d0b4d0e765e9839c9fe317dc53d4fef8bee2b9a7f6c399059210ea7f5c2ef087d3fa63e687451f413f9e17b835f08713f9652d8fe387ca295a7f0ca8507ca2aba7efcaa70ff229f27eec5f7196d2c5658a8343068e29027d0caab0ff22a02448cdb911223e8400a4b6d8ae22db27edca8107ca2aaa793c5430a8e1ac2119cf270466004a6c9c7e51b253f6655483e514fd3f5e13f83a09fab2a9c3828aaa9fa7054431c85da9e4f3c9c00947658dea3e843b24fd19c662b2a4d9c08913653f3e11b83329f9b39f45694fcb961217dc5744fa39f462bfa714ce29175d3f265d7888b107d3f1e3dc8fc59ebe29627e1c0e919793f0641f8a5a9f23035c14e49bf937e3e4454b4fbf816600f27deca9d0bee2a427ddca9507be2aa27dac1ad1f693ee653d862114ed3ede1f28a889f6b06942ed473f8e7e1f327c8cc9515313dde7c8883f1eed3e567ca87ce912313a44484029807a00fc0144fb3952218845464fb1923e2df44dd4faf9596327c5184fad94ea314453f4f1b82fe3c6a7d5cdd714013ea621d843f06e234a242ac85504013e9e17f8a849f4b036450d4ee79dce29c2057c0af00793e8e2fb8ae49f431bd416a86fa9f3f2a4c5988a7c9f3b250c4db473f9f361cfc54189b715313e6e54a89b714fd053e0a7807e9f331acc5564ea395c63a8c5744f9795123e561f28a709f270744797427b84f61bda7c8caa119022a92118c335066600f41188cbc82ab06a40aa4f8f846e0cea7c6ca9d07d62a1a7c5ca9307be2a9a7c4ca9d07be2ac2600cf5d0f7230046564f8785a60b341594f85970232627bfc2770df5385670a8ac89ef706ac65e4f77952232045464f758c0e01b27b8c57115a53d9e52b899916613d660438f589ecb2a346cbc0d7144509d613a8d9700253d860d581a7016a01fa7afc3a914b53d765498baf154d33f616d8cfc9eb302242064f5392861f3a7a8ca7d069228ba22cc50b08b1256e086895a9dcf3b9c5468c9f1445373e33d8dcf12b926664cc8a669e8f32f4079849b00813d0633a8a969e7f2c143a28afe9e7b2a4c54d8f398d862a62796c0110039055605881549e5726ac3db43d580d201ac1ea4f1f93563c7c57b4f2784f207e278fcb050e022c22788c6cb14893bce16d82d30ded3bc63f2878882ab05cc0aa4eeb8ae22b3a773c571151939467288b029dcb2bc43a28aee9daf2b4c3108aec9d333a645644ebd95ca18845654eb9959e1884574492392462bc433d8aee9d6f2b443108aea9d4b294457986cb160d3a8e3598ae49d431b0c57b4e998c422b8a745c5f715c539f62fb8ac69ce71ed42fb8aa49c073a8c42283f11c0539ae3898e6785362cea730c51b0de9396e03684e313a1396637b871d13120a363cc828c9c9306ac0d283a09c6b0b5c2054e2b834a02cc07e4e2180d201ac1eb43738fca0dca705c7e51d15381628885170ce137c61fe84409bd732642c285731589377623784c51b83142422e4da384063aaa609c569182535be18388449ad7082418a4d6998721312437c86f072134ee17582549a4f03a419c4d1d893e01024c6c4a113921004201898c9a1f311c3564cf789420ffc1fe8cf69a1b127c3584d0b87ee0e6a67fc22f06be1b4c68e4cfd859a1e2267cc3ff00fa0d5c1fe8cbd066d33de0098cc499e71d743ad8cbc99db1d5c3ac8cbc99bf1e2c3c182ab05f1215642a881683d307a41cc4cc99e8e24f2663c3591a3d331624f84a100220102492c0150022004c4924cc386b22e8226cc4d90a92144422e42fd84ba096c15382fc99830d640f04c5f8d5208dc4f84c4d8a6e128a61ec75517d30bb43c3465197d21942615c5711015309e3a48ef0983f0d845f94c058c4217dc60287b9183e1e9c48f892916fa2394610c41517dd307e3108411083233245f74c058bee188449b893112762f145be88e50f4e2fbc20b864e980717b42e74bdd87960f240364bd58bba17640a584e300d90f161e28d6885470a8c512834314410a8e1a7834914e50a1615182848be30ea41ef8baf188a107c20e85f10be62d5440a8f30870f25144a188fd10a20e1c373419b9242247c5d28b7d1ce2066c5ea87411d1d2f561f787fb1cfa207c7a1419b923e2df47388921174a1fec3e88bbf0c5a) (q (ReplayFast.packedGroup 6 0x450e3c082c90ded450608789dea27f157c3c3513d9b661e9a89dc365008e4372588cb1114d912b62568a1e9b330dc46cc51398a0613f43265137960a19d457b513589261172899ca6b0d862992898c0490989386e40f8e1aa25f0d6c19a4d7f85e235fa896c2f30412097a895c54b18b144a635a86bd1571449e179825f055e1e1a892c2a30f4d448e3678ab885671b1457a424f85e210e412782b29d433a845844cd3839a334a890cb0315ea1c14585511f8d921b2c52146938926130210ac69309de33bc0348214a23b08b4355511b837e107a862c011002a00ea6cbca8d1b2e29c285fd0c5188e42fa499c3a9126621ca88cc6ff19f9445e3ae8f3aa22b43bc22d90f0a2272b347f7824aa223021485a4c319862004a65dccbb0f9911f628b847ca21f2ac41f28a86a21b36741cd50b5a16a0e82885c01121f1442616782cb0d51441e2a385430d4d44160a88ceea20709dc38f86f6a2031a943c350ffa1e201f448786a8a1fb0b6c3b147018e7a1c0433a89478dca251c3e750fb845a0bac12b50f9807e010435650f7802a004c86f50f585a20b5435450f395923a6471250f18d5a311c35350ef8a8214f435350ed8d521514356508fa11e2aea875c67b0dcd43a65508a73144a3fd62b88c9e85bb098416e4d359a6a1f427edcd171fb60f947fa500985f20a7c1548398993b1c6464e4279969a09e413790090101439e13b87250df543964f685dca16315c453b5007946228d43598a2e9f333e645544b3b941a05448038fd700fd283604280872161262e4c589cf141a2cea871c983138e281459d50e18a361cd286fc041007a16a286ec2ed21b708ac12e50d9974a435e2fb8fc6a19b17dc86642d385a60e7a86ac78d0f060b3c17c50d381ea32f2868c7b90f6e3fbc3828e8aa19f0bb412e4b25964a1a42063c0c7154d43363da90cb94d21c145324fe99fd23f643e850c985a20b5c1cc50c78992131c288856e9f6f0c9414e8fb6a18b01ec17e4cef8bc233bc2ee41e188020782861c33f14754306105869897cf194c5f38d2ca17f0b3c12e50bd8a3211f2834cac920d22b2a2e9cea315de2bec57f8fa30e1a174c64750bb8e763d2a73fce7f1a593bfe68188510b0a0c0c1808efea1731a7c640504d86061fda72cc27f217239643a9801302a20e7c8268798849715c412550b98eaa09f472c4e619cc201b285bc06900ce1cd285aceaf05052046022881108d942ce0de864ea16313ac7fd509799b6425a83dc7d10f9a0f6c39d89e0a08f13a4823907aa15f13ac13f807e9f4b036c7d24f999f322a9a855c00b153629b475b87a115fa2bd4855879f161542ae56885711c822bac4eb8a1513261acc18487cd0fa242ac46590ad8d3e1652855cb81174a371c4cd4dd185fe3742854c25f04b60b2c11e496192c22512739cc451ce52ff63ef856917f9429e3c58c9b99361e12852c88b136d2446008801500262442851c5150add418e178820b18953d3e48088269e8716e40e7866a9b1311d40364bf98b7215a46c447038aca2fe22e8c5730ba10e1e38183869baf1fec7a14c038ae6300a1e0c3c11e9d04de6eb81368ba3008c2e8427182a609c2798c0931e613ea61758fa89c831224720423186ae08c27f6c3f91fd933ae2f28cea824b1f94092502b85e2418a587c237161d3ebe27b902a861f02241874eef89ee3bba02fc2b100bd312e1b88c4a9dd706e43274eb98c4234b24b8c71912e137967758acf146a3ae46f24c799f5e29fa2bec57d18f127d623f89f4a1432cc453d509f88fe152c26041738ae20bfc44c88730ec1031e35b8a9e816302c40b980c6a13b19cc23488c6a137146c289878c918f231c2c250999c66291284bc51b0e713cb60098f2ca12b21943ca509383e600fa848c571148908c667c8230a11f1d1455e508d8c06136c2ec508b8ace2f72349c5d90d261782672c5f719c921be17f83a9188a0f744374e0f9c1e2b42844caab06862a020bac17500d9421e2748934a10b06840d5812ea1073d743da87b919a21c341d48aaca1030dac10183149cc3138c730507f85e210e283ec51b0bb141ee4c489709fdf3fbc582507998023ef47458fef0e0a31143b88aa4a0ef075c336507586e211027afcf5f0f6d22462758890a0e72a845d78a8ca0e3039c01e506f83120712642cc8512b9204640888a2a0db06b43224f958f26161a68ccd191f2a2a2226fc4db09be129a69dc5b906de03140ea8d80844b089469d506b84fe07e2834c6b3159d3ea61de83f91f520e6a833c577017935be6fa8d6f0fdd413638e904c9c1b06bc70642d385a60e6a754c0151d51419600b80c6a0c70dac1048254a0c30d7c04c89a70051417e5598621156d417652c8dcd14b5266e030899aa0b70bdc1b587e517ba10ea821c71f20854166009875504f5415e3f28320a0ab0dc40ec8442a0a713ac49a5051952a2ebc554504f8fca0744190504d89c63d12825c4e32093060403649178bee245a138d00704e20042823c14b0bc1411614684e30df50a36146806ca0870efc1798277208308241594c9387ce324a81fc5530c9940f620184010f5940ee1318a58a073024404984228daf004436b50379172154a680c6011a013b2645c8ec8a0330d5c24a849119f2406281ac6250c4e2ca440a85fd07621ee2819c7990fd940c613b806c878724ac4048921174a) (ReplayFast.packedGroup 6 0x187c6d69187196a1ed449d88e50c9e454a213c11b016e089412680b306e2350c288917d0f4208f42de8427086e2e6c17582d91aae2c32112c0b306e2350c18a84331895046e11e85b30b7216f408d847f0f420894568842f95960c4e35a8ac8844b08945858aeb1d6e17dc1254225a2a615c463088cb1702161c7d185f70d6a2bda08dc7a1047a10bc08f80c10a220c4c11280890b7216f41b88047023609741758c4b03e60c3416887e718f510be2888313044a022411e85bd01660dc402387a122fa350c08d855705d613145cd842f22e914460598371018a074c6a143138f4202cc0238371039a049c042823d0b7a046c62582eb061a0ffc66942eb86e2011c8aa825c844b08f42de8371008e089406080110f4245f4175825d188e2c342b287870a321312112c04706e2089411e85bd22f60b461b88047225a01b41b8804705ee159462484c508de00fa11ec0b306e2011c0968c17047a366406081cd06262fec11285a705a214441688bfb016636640e6804706e21e848c4801518a5144675984c7218e1444896806c85a302cc6cc804706e204b40608c17047a1e7c1898bfb039a08942d380410926116c63e801514060bac23f81b3016e3acc854825d0f42152c1048c4705a201b428a85650df236b48348ea30ba62f9c8894c7d8bb232bc75945a78b4e12447f94bfb97f608f402384970992155c03682f184120bc46254bfb801602cc0238371025a03048bd8371008e0bdc2af825d189613240f9848f007d0c4e0238da9016636640e6804706e204b40608c170c8a08948108047016636640e68c1706250896101822500250c4e2d28644847b0dc406281d31b01044e815806c81fb03948c2858681cb15cc2b88ac481c72bac57486c315c502ce07180b3008e039404380eb0f4203f400d8c7c81fb02cc1b880e5039a360407180e9008e0c4c85440e581c602cc1b8804701fa45fc3d0879b022632f424a848f22f2005c072823d17c3097408dc2f71619044e059917f01c60dc402382eb18960974101822b22e6039c248859f21bd03f607180b306e2011c06080c502260834057811b098e123c2488cbd01fa0bac86d420d8036080c3d08be1002645e424a8c52823702bc2378bdd00da0bc48c140e381660dc4023918901c632f424b917f0992030429d8bf117d603f2071c371008e368c05980e30356073403f8d810926031426484c70a22045e5ee907f00d902ce1b88047041a368c0598087201e37745ee40b3808e0dc41069189022e046c2d985b90b7a32f424b80b317ba462c5fd8314a3172f748c48cbd092e1e8461a80fd00321e7c23d8443098a157c3f340b3841a011c05984bea31308b4175825c9bbb038c03f84931bb9403e08b820d06e2011c6d1811b062a460465e80e3035601fc21c849317f7093435644bf892e12e62ab84c48167045c10687a106e2011c6d1811b0b6616e42de846f0972146428b803d22da0394059879f097e0c548c08cbd21da1a9c1268757201d12fe61c83a3076e2fec12e822d081a11043f38ced097d2fee06682f70bbe2fec57b8b090d862c2a5fdcbfb126e0fd48c4918b0d862b7c568897915d5462e56e8ae912f22b3a8c4cad715c625e4564518795fe2bdc35a8b0a97f732d43dc420d8f4216f4586811b06e2011c17b8c49189607cc8c18bdd040608342de9187007a11bc58680470aca2fec2625187841a16f41b8804701ca2c342b28bfb040608342628519161a0bdc3c3825d05b208f28c2ccb50bca2b828c1d18104ba10e4198823ca303022404282eb04ba01f421c517f86e2011c6c084c9098e074c288917d97ba35ac0364bfb86e2011c8be80e7092a1244075803d17f632f28bec371008e45f412e8c4b03e645cc67a80e5045632f42479178a2e708f4044808522e545f63cd82f722f71e845865179807a03f48bbc203044e096a8bac5190f1a2c328b9c4a722e3006407e461f950a2bf4568861f15d545be0d5840ca2db038c0e68d42a2d7347c8b4c22f0da5459e29d85470cdd2ce6052816b167145962d180eb1bad3bee2bc8efa8317062c0c48324a2c70d243d35161928a457e1a1880286830d0451b515d8e3e26743c24d378aba34da796c0151e592e0e65e807b1705456e3d089e699cf09848754187830e057467351598e121c2c40b4913802a004400989129d2f29041a88a248e1f1c3c74b50f7838a108a4a9c953064541d60e69074a03709a41c744a388b6128a432c8650b311cbe39787869baf004487b47fb8ff6406c6eb51579e722a4a8aacc4b03e608f28a9cae50d6a2b8a897c2a105052546074912e807300e401a89511379290e36786d114853a967528e75935e39d4529462385662afc58342b38c460acc5605151958211a457a4b2d965a2b8a891ca8b0d922a4a311c6c32245187e5858b030cf615c42fb8a1513ae264c57a91210ee2339449b830306020fd477f86230cb2286c30f514f85fe3b32774c343154d188e3118ee896270d0c5894d69995235a25c1c46317061b5a8a5c0351a09391e2fb85711242247c4948bc5170201544728d15191e38947088e470c9a193c291914a9f4b15c4490891f1132015433f8e251f4a38428a6c43b08822f4c5ee82b102f60f5a87dc36b21f5452e0c48101142d45268948abb228f1b2457751458d922a2a16ec2df05b92afe55f86c915e5)))) (q (q (ReplayFast.packedGroup 6 0xcda446c7cd058e1f423d6c371176d1b5e7928a768be319cc78442318112102a0dacc090b0d061e5be888512d900763868d38802b17fc009c7090f69004600880150026007487c88e680f744e42c2401d803a1b5c0da86bf0f590106069832880772e6c003401d8052247400a8013002232f403d891b003900c62bc862902c6165422784d6803b004c00a801100760074014823f00622e0c2054031836a1eb4014891d122e246401d804111ce1d346b4891f16fa2efc3e8892b10122cd44908881174a08c400a80130022233c446803116d63cdc1a188d111a60bfc1d485f11dda107c1c888291436061a468cd69002a004c0088463123e2df43e88617124a244c1188ea9208624444c8900511a1286e02a8b351692035c3c983030602286c2cc49119ad2244448f4b6b997a01ec19c835908c524966b4891f16fa24944ae804111cd2496014891d002a004c0088cbd00f6246e1ed83e51de5245e3cf8462808335a448f8b7d00260054008804100f6236e5c886aa846306d43d682310052249448f8b7d123a00540098011197a01ec3fc87d118d6246a01dc1b50f5a2dac118402980763aa449280150026004423187a111b600ec75481b50f5a1e7c48c8231123e2df401489171e6d249630b86211bae2492488c92516fa1f4430b8dd6805300ec7548015002600444888028803b3bdc00e491187b6341246bce190d2f285c327403b836a1eb401d891111ae1af4473403b802600540088041007601ec34b86ad1b551a5e17b87e50ad20964262878d0d2e36226d5c8e7002a004c008801d036a1aec3d64d898a3211ea6b4c1b504621eb2620cee10c5231026a6c617136d2dee3108b7a9a2f16dc75a48d78026005488542318f4e08c468b891c84630cf400a8013002200ec03d823111ae2e2412d801d1e42118a118c015002600441a384630462246a68bc015002600443d38b1b069a2e0c48d476f80ce09dc3b7457b8af61a0444c4d05802a004c00887d117de185c86f8924979b3c8c3e649178c9200440098015119e223401890c500f6245c3618f2d179a1fe43e88d63123a0fc468287a7067a0d1c5c488d69a0b24844948bc5174a239468a8c770f7238647354bcd802a004c0088943174a1dc4768891296872d0c569420d8b562f32073c5b3008e0dbc07580e7041a010228ac5151cc62b82611d0a71846337a676c0eb01ce30c401e4c9b89ce44243ac8c9a995f167c0d690f0994f02ec2c34c9788ca17462e887cc805700ac6d345ad8b5a1ab215ccbb517d603ac676421b963a127c11790ed17e20ae487c84070436434a63ec5730bca1e9c7b685869807151426446df974a2e042b980650f6a161414d816b0a0a1ff402e88311146241436f80bd000a0294766846c8dbf2e042b985850a0a225c2348717017a029405188990dbe300a63dc61b18c3379c4a44c238ad601ac17c4c178fc632f25a1ca3915622d0c5434bfb893a1a9a5f0cff1150d2d0e76b8b430ff12dee41d8b43928a21d41fa8d4d0ec127163fc8a76936715c456345558c42155248aca731e9a2a1a37cc39f0732069c780461f938a3e5a30cca93153a31cc54b45e99a2e2a1a2e9cdab1eca0ca22decad715c21c1456d45a79e0e162428acac308d22bda288c56721a913ee2f68ab089cf442461144df8d4e1d5c87844bb9d5e325c1cd44b98f6a1ee427d84a782c2241a219c5e92165109e223848a85e332d457085e515d90b463418898855b116c127d0ef09dd08f63ff88ab0ae238442ca8d05000a1232112d0631b11084e5f88b1d07fe243a08dc49308e21312071c6c3150502ce0238371231200b417b8b89189601ec0e680b300ce0abc15082ad0416093c22190850356049c06484e701c61a9425d912681c7046c26240b3808e00b417b83711712312c11480b3039a01b410980e32126124c23884c5023641d422181ab02fe049a08dc7790d4d038e1b880bf22d902ce034806b0aca084c23a89dd22021312016c371008e02cc288811b2312368c178806d005a0bdc5c48c4b01c601ec0e6812701820b44249909281c7159425f87570a321e1a016c51105e201b4023811b06e2462401680c122da004425f85170166350c0d9823d0b72125c3d08d690b7a1e7c2d991070d4e176439d875b01c608946d68f1f1fba3a82016c51105e201b408d8371008e368c11e85bd08661e842138493005910ce23a846f0059109e08d8371008e368c11e85bd0f42109c016c915005a236a213c23d008e046c2dc87a11ad244d208dc79f007f08f42de85b30a2216e40598371008e046c01180b70f4245f46a181b3039a00fc21982f71892109c05a9187094e05645f990c905d5129e2b2801909e6054c85584b90c2e329c26284a709be151483e87868973145435a8a0913962b945658a95097215c447088df174a2df44b2899b17dd14565718ac915de3a2c32788e311be0fd45be90b921e512e67d1864f15c910ce11e85bd22f509365698ae10bca2dea112c0e3160e2b7c5858af515a21c345a186191cae34e201fc371023602dc02387a1047a16f4112820317c202cc1b8811b016e350c0e6851122fa011c01f846f049a01f424784b8849b00fc11e85bd0b7202cc1b8811b016e350c112824d084e06cc288917d0f4216cc5cd843b05d61f9c15a82d913660b442b2878708b61bfc38e851b0bb2) (q (ReplayFast.packedGroup 6 0x1cce6de884b151a2a44310917315261ccc48f8b7d00aa389423f8c6e8e6745fc54d86cb0f4e28fc1a48a590e66288a425c84b153a45fc54d8a8906861e9c48f8b3516fa0c5c3cf8cf122fe2a6c5448343062e187c4698d18909745fc54d8a8d15120d0c18b896b13de26c43d887a71242247c4958ba516fa20241f0861f003e30144258d131a3226ec81780ff0ffa204c4268fff21ed461e51f86d1153146162b487e509ce25b44f8518387b6086a07cc1ab01f12eee3178bbaa2ff1e6c52c4fff8a660aec40f4f6582d610644834d4b88da352c2a94733805a2dca014c2f70ad21a243c6871b0e561ccc4b4897d0cfa075c2a38e0d087e0b6c0144e9d94e240441a48a5905ee288c1e6905496e72a2c3648e9c803f2a7454d8a230692163c7b289ef13621e9c742891f0c6218bc5be8b35003e2ca41f88b730ba5007e2c78f651536288c4b589ef1362007c74ed1731525212e1f28ffe803f15c41a4917b205e20543d3892917a2247c59a8921174a23ac742862f0c62188438a8f150f6a35cc14c801f0172160c71b8690803f2e041a485710b12007c23281c7108e212c40f8b711d3945ee300917981762e1a8bac0b7016940be3d38921174a17fc81790b2a2e71e8452c516d87c200544098c93184e1f3a8a1c00b22862a6a8b4d169198d43b60058a9b153229643d090ec9a230fa468851558e860f9c3e74dbd9b7a2f360058a9a8b3f185c2cf8bcca227189c0c6864e9ef3189c7bc4dbd94e236f48898a95228729643d086b51525444e52c9111845e0d643698cc69b7b36f451f46df97021b7c7834dbd94b21e846de510b953a1e7c52c51018d6a2a5287cc36503bf16cc0ef50ed8d862a4a86fc85b0445038e0718a7ca0f307443364e738b563bca0a0c141016931e63d88e728d671ec483c43098d660c2259cc58f18f127460118b3881071e9404142cf859e450a0a9c14d2221051e3a889d080ff051c03f4141828201fa0a6c14d00fd03ce079807e817f02fc03f40c1818201fa064c15300fd027e04f807e8033006406441578032055a00bc01702ad03de00b80f681f3005c07c50db840a095a854c1b30cd13bae2f28eea996f0dac85448a38c5232da427c1c3109e228a0bdc17b02e2230a86ac0b71e0d3eb65768ab1038228e263ccc791f5a165c62880d7144d43261f28aa09ce739cc7de42138426086a48cd1171231431e0058a6c85fb2fc4117804721da0bf24d3c9a7013201fa0a4c14900fd43166d98fc51ae5397672e8a3aa17f168c2d485ab094923662b888d90f4d22b63e885e3115942e62b88964a16715c44b9c9730f4d1a4e2388692a15f07642dc86689233246400842ab8a3610f421d817d055601b2723c91f1c8e2df444650ab82ce05bc3274e1b8bce386a34bc62111822e046818b7d12ca238468a8d13111a1a5a657c49f195d42a61e58438a14b06bc87f50a192da1aaa849c0e9174138c671890a1152141fe24f86a6979f08a45af44d189a22f3a306c60d079d41f604380850ecd41de4c88a5e816b02d403f506988fe2e4a077c177073500f6077803c9d1b3a3456b42cb85b20b2c3c24cc9954e2a4c7c58f5d07523322815c1d90fca110a810c51b055e26244ee8736886b1e1c21a8782a027293c3828a4a854b146c02f82a49be30bbc6f8467183b216e433845ad8b5a1a9a807c7dd0f9131866308dcc9907188452f455181ae0d142a88c9e92c3258464140c3818601fa7fcc5470c892f9e30d8be69fe710f422182cd05f53f762a181ad0021219643287949a4f0d9469347c38f86334a3aac7530eaa00427cbc1a1033e0cea73dce7b0f693e0e3398679044508c604382309edb1bdc2a086fa9b2b1d6c6ca4f4d835e004279bc35f17e53c162008f048a2b021c0448408894f15cc47188e11a062e9444b851518ae2d9c41087b500ca173450284a69cb70e7c1cc81a7081522d629088b49c37186c65b42a587360a940bb806c9963189c70d4b4d99622d3403f44bb98d212ea64ecf831ed511562b98f070b0a208405d80b908a9230e13f839e84e325c438c8c9d22061bd437b80111cb642bc5a688c3030209c2796c74d07da1f3a791c5e71cf634e2790ca7b136e2a4233ec7e520ed15fe33e857e85fb0bf404290be9e133fe45854ef7893e3bce2d0863b195f169465785a09da3441c8784d059a0a2b5a68ecd1d094200441db83fb029a0e6a754c61b21493a8e571861b15ad39ae0d68f5a9caf0fec1cc475d8eb61d740084ddd87f600426ebcae10c522b4a6d5ca831b130d2451a4d698b52168c24c85c49a0b1b0c56e4c55835e315265ec6c318d73d443d34abf8e7a2c1a25ac57909690ace17b8256810333e4663407f80fe0202041c2b3157d02060418081002126f64de89fb12ee2b4c5468acf03362b125dbc7b50c5242925c8c7510e3a1e1c28486f497071c742b3878296d72f4c1fd843e968307642dc8d98943708bc749496d8eb21d5c00849258cda19ac2b485c2923b2d042d4491b870a404c59449198eb627c248bd11d0021244e00d806b0a320dd2488ca8d05fe29da473c35b1bd11b7648f8b7d1242225c36e459196fa2cd44db85910539234e39d895291a315cc67047e193222dbc77044b58c5212d44c840e78922039a223c7f31c5e111c2c441df808e37b407687e10346077a467cbf1043608bc58e890f0356) (ReplayFast.packedGroup 6 0xda489085b90ad224746258c1320261bfc19a83371b7e1a9403e8787214a073c20182df0cd2178c3658cc886d31f7c1b48d488b6f16c480887b11896304c84587b10b6d068e23f8e9d0b6240443d88c4b1826068c84585b7a24233e446c41a3989601244d586ff0f6215a45bc8cdd22422ff42db87df0022132c0d18e0508f5337630b847f123a16c480887b11896304c3d3891f16fa01543e8859507b615e419d85bd046e18e40084b79935615a4625804916e211fc2d890110f62304c37f8cdd22422de43c187870fca0b7c7ea87a7125620242b88c0f11b245ec06a862f205e262c1f38423083a04043d98b8696f324743d88c4b18261cec352833b07b62de266ec5690b6e1f7c6de491d8b6240443d88c4b1826247423f8cdd228536f62658c250ccd33760668571181d24762d887b11896304c48e80e900921a9c39d87b1019a40444d58cdd1a2e26148908c3908be42cc62085e31f6a16f266ec7b119f233743d38b72923b137c4d545b19356126464585b101ea3eaa2d8c7b10dfe26ac48e84991c462dc42d485a50c2e16ac2d88f39224217dc5f18fd51a672e6c865491d8932322c62a896d0d5608dc198807d1a662474469855f0fd631be2168786989726ac37f8c4b06b2432a625c22f0fc6347c5d081ab002225b416690dd223a12f43c34c1d8f6212a460e87a7182608bc62580e91986432a625c7b118260cf44d58b7100960d3c5c48fd4983b4044490891f174a2df43e787cd07b6185c7468e990c5e30740a88eaf1eea177260ecaf10e121c2c5028983138e3e2c5498de1075a1ee486585e306ae407c0d285dc8f871b5452587b10bd226ac37f8b1b14ca3f5425782f7209e1f9463744a593560bdc7ab438994060d7c4d582f70f621bfc0059121230a1e1c3f287c31896463c60e85a9009614dc252825f0ad6407c00d838898970d7c4d591911d3a157c80f90ca8f8726ac37f82f71406002c8c287e50f0e1ec4890835f1b7a464474e8c4b1892157c1138dbf002200b43e15191895e40426decdbd231f190431f80109b7b26ac37f85a90f0e14dc6de90caa31b3a748a3d129228d462e3b385450c7e16a28c2c7851b1a1d9a8bfcaef0e0a2be2799cf3316a145ce3d886ff1356422c89087e51e9626ac2b491849dab1b548094ebf8fca25b475f8ed4a2874484845c79b21953eae4b6907f01e53b564b68ed500210b4618082d09f3b080c159454d86ca1532751c5a50b4203ac7684e6993562dc4603849f140a260c3b487b1067a15342f4800b22420d0c5328aa70182073405a812b029e05342d785bd05e22a4c36f8ea31f3933b65058010980f127c2508cec8b6b2dc44d585b501d625b483f86ab045241c22dacb710f6216d460391208b6b16d42d24c0796e20cf43d885e913561bfc1a18a65154e0bdc60387e5205631be845878c980f301c4d582f718de3a2c79c8a05130626ac3b487b10dfe250c4a486df11ca16f43268b970a9634964b687868a9b03b45d044af9e7217dc208cd2519f23ce42088945128625241fa8ba511ca1b243dc8fab0a9a193432784af13060a6c20c90ab0b361ff40828e6888231ec46928c1319f23ce44d586ff0fa21f3439d84110c9a193c2a584170d922a9c739c2f70f0d104667c87cd1ce61f4469288e311c2340c5d286c90f722bc44e38983140a3b743848411053637844444e738e8e1b245784d2599f23ce43d3891f12522f145be88e51a2a15347398e191a493ce68a18ae29ce71ec43d38921174a1ecc8684d258f4e247c5be888d0fa224a44728055131606340ca8653095e166a4c5cd2515e21c544c54d258e161c148714cf98b1e18848c54c139e3e0cf46098d251ce6404c79c800b22420d1c2f4917319ea25b467c8b9b1f9e0ccc008913f846a2fec80b4cf99e3e45cc6098e732026002c89083470bd2349479c8cf512da1bfc67c913f11a645fa8c5d1431d3144fe6928e732026002c89083470bd23ce48b98cf91e3e304c67a896d0dfe10b489f9185a02645fe36a8e9ca2e7002c5a89120a2871c1457350ed8b723cba407c631101d4046566870515913ce68658e729d3b2af43828ab89ce7002c5a391209b7f0ff41ff80109b7b33e44734d259b7a29546928ab09b7b404c6de8aa7069a22c26ded0130e0a2aac692c34d16e5304e6928b711826404a692ca551472304e1a88b73801644825b8ca330e0a28ba4d8c7e517ba10f421d81d712d70bd403648d38abe1e0a426c61b1e2d055e49b8931178a2df43d387d115be186c575401782ae069400b41579f7e06940ab4031923e015449088970af200c472580051b7d1b4e3698332838f06340e3401fa2fe2a6c00f8b7290971d44749915d13fd1fc617b8f4b0f0e1f941b147ad8c5a1fc2014c7c70051007e00f9143152908560ec87e50f59007e876801f0e6636f454884990d5a085c5f5873b22fe2a6c4b589ef136237f415c8c2d12da288c0c283490f4e248448f8b7d166a1f3c3e683f10c2e189430d86591ad22a3c0668215064e11145b84733893239ca00fcdbd10961ccc8bf8a9b003e1e9a399c31722fe2a6c1a4901114b200b4511401fa2e62a4c490917f15363ce43998dbd10960c5c5469185109a2a742b487e50ed245fc4b589ef003e03fc60986710c72178c36f8a8e909b1f948bf8a9b0f3e3a7467888230cea2a5c69287510249))) (q (ReplayFast.packedGroup 6 0x147c6df43898f62065c1378b5104f21ad479c8cf915e234b44a28bc50b62250c5d289ab05ee163c37f87b90bc6179c2de83890f0e41f47fc842d0ece15042ec442da27643945014389931e09e435a8af10e16236c502826f1e721ec467c8d2d12862e943dc85fd102a204c2f385bd032e2d447728d7d128a2f142d8894911ca22041fa833d138e26ac37f854b0abe159432981b3085a1de41c48dbf1fce03345e985970b3624743c9857d09120e1480d45b198d600fc532442d85ee3d2c8c282db088110463f282f706d315a43c6426f9356065c1378569231909e60cb917e84df26ac3f281970dfe3cca0d1cb7d21761f3a0cbc7b1228609bc7ea87b1034617a41a18fdb032e0f0c58d416987621f3c503894b02d222520cbc26f1faa068c3d885e922c2065a0e2c2e50845065e13781a31fb6236c5df819700de01c44c5419784de068c7ed8fd50f6217a41a18b1b032e24ac4048b54832f236c1378fd504f2263c40a88490f62068c2f487f90c2e3f6c3e78f3906862c6c48f892b166a20240cb80750e920b1415d8af10486108c06681c501ae4044106842c832f1ec40d185e904de3f5458d891f166a1fe430b8fdb177e09e479c83430d36263c46d898b1a22065c776901104860c041b4805b1d390da640988570daa088a13cc26f1faa1ec40d185e90686236c58d891f16fa2cd41b482791fb620ec6b187f907861f3c5df90110c2e262c15a82c50022090c2508c6286d31ec40d185e904de3f5458d891f16fa19241a1836884f31ec40d185e904de104480885b116e203ac0438fd51636247c5be82790ff216f430b8b97093e44122d8c7b1034617a413781851faa2c6c49588091252239448f8b7d0686236c0e08fdb17be0f0c21187cf0576262a208cfd510ba2c6a137c5b11e721ec44d584110e7609bc04381a30bd218643d385b518260d2474e80b316e118663d8891f04f22df42de8b310f9e24741ed8619219516d63d889ab082209bc0d185e90d921e9c53287c3067a304c1a490110b6a39a43528f9c8b631ec44d5841104de068c2f486ff0fca07442d8877d05ee1e342b387a7067a110c5ee90ca8efb1ec40d185e904de10442d88c130f4d16c60e889ab0fca1cec0c288db0dfe1ec4490891f17022e945be8b310f9a1f3c48e861707e2129c336878d0bc60bd43dc8f750b7a3c1c315816b1315129e0e887e50efa159c5b5441193561bfc2088f390fca45cc3c1442d8d923a72208c5f70f6210442de864904de10b43d38921123e2e945be87b906d20e8c252c3fb1af510b613780870f62068c2f489ab0dfe304c1a482f716e21e1c05983630ad6144c6dc441184de021c3d881a30bd226ac3b486ff0bce09e43d38c1306920bdc5b887870166152c74e89550d9223844c18a050dbd09e630d85e7123e24a45e28b7d11ca345470c85b084df068c4d586ff0f6225b475f8f3904de16f42f38279123a129c0088953202210448658e9d076e157c46987e30f0e12942168d3e92a7129c0088c2d1355129e4d5896d0dfe3afc79c87b104f209bc2de861b0bce103c0d185e905de1e1c2a5895511c62f143d3833d18260d241168b711892129c74e42798f62068c2f482ff0dfe26ac75f8f3904de16f44b6861b07d626dc4a2894910ea23944a98f3913561bfc3d88c1305ee1e1c2a5895484df1bfc4d58ebf034609bc48e827920222de474e8ed5135625b435384a119d90da63d881a30bd2247417f83eb1e721a6c3d38921123e2e9459a8ed306d12de60d186ff13563afc137891d04f240444b68bea952f1e1c257c55f002109e63d885e919f212bc78b90cb1d3a304c1a4802d16e109be37f89ab1d7e25b413783f9002230b480884af1d3a157c63788d284df432c37f89ab1d7e25b40d183b716660e640a58a97202209bc04484af1d3a1f8c2af8e731a7d09be008864505de09bc13c87870a2601b254bc96d20fe03246168c308c33054459945b191b6358c30c4369977e1f4446d89ab0ed2189c4c5804f1a8216c41b4491d952e16c63828a9286d3273c5b041a38f62068c1b49013211616c246dc7130e122bc21b4c36917e10cc619886b090fb18ec31e80108fbf08bc3554619911a262a2d8c6d522410da63d889ab211644844b68369202203d40d190cb19863b521b4d08b0f6226ac2c7896d0eae1cec0d191210d9230720d1c9ab1d3a068c196c7571821068e74e85b12022312c4d581a309261a9c39d832d0f360da479c8c8112862e9486643699a2e0da4024432d8f6226ac24986a70e7643c42d890111896304c890832d16e235f479c85690b721864260845f118a42cc2f185ed1fa616f230cc7b11356124c2d890111896304c2b485b90982117c3d390b30c32178c7c9432d8f6226ac24986a7224216c480887590e7643c448e8c4b182603fc2db87a7009216f448f8b7d19021f3c3e68f3907b6185c4c288c51ff634cc30c41a393563a740d1832d12da21f4008432d865a432a2dbcf1d0f4d0cb664587b11896304c3cd91210b6e0d5c3d3891f16fa0cb40a98619830a16c480887b11896304c8098921174a300428387b31256202448f8b7d1faa1ec430c8dcd07be18bc1e1841d05c2262a196c3db065a236a2dbc7b10f36448448e85b12022312c609833507b606bc0d387a919de16f20d1ce9d034616dc1ad90ca8b6f1ec44d5847f0b6e) (q (ReplayFast.packedGroup 6 0xa42084bc786e23122049c53513c6077c04980910f4e24a44958bd110122ee421189df016627ca03fc07f00d92ee604a89eb03be023c0488cc896930ccc5a4833a94271884229c1df08a5279e0669140812b279c29a89e300e601c40378053009e0144509809513e600b45dc40958a6a278c1ac8a1319f228040ef8c350126024404a892912562394404865308460f6c4738bc6986b077c3d34a139982277c0ef808f0122284c0668bdb97b6043a509c53513c601cc038806f00a6013c0288cc30d6a284a5dcc9f70f421b2487141df986a27cc4f3834313d62ee4500807300e201bc0298091009e025402881df13f6188432988df16fa33bc6658a1299df14d44f18bd7198d332e69989e683bf30d44f989e7068627ac1a789df17720cf429a89e300e601c40378053009e014447d822f14261af40ef89f6986b279c67989e70a6a278c17b833d186a277c1a489eb1a662824117808118661f8c0254c358a6a278c0168cee977314d44f18bb913d60d241a189e713be27cc0ec8c3505ee1f9410a8c4b07b60e8c5ee83cd076e159c50c8ccb0cda185c0d78d3522321032665c5e30a36332c5034c358a6a278c01689f70d9e28425dccd0f13be0d3c4f389f3177214d44f1807300e201bc029804f00a230d468b8a131a671ad46604d178eae020261ac53513c60bdc34489f700961af461a8a089a1f0cf467c89e69773284429a89e30d762ee267cccf919df33bc6604cf98a6a278c15f8cf394221b0c6604cef8d9227da66ec3e52071332606b810e8a6b279c29a8cc18f42281229ac5350f36279a5a5c7190ef914d63658a148a13085c749441b8ea21c6c37b86f50f0a1e0c8ae82c90a6a142417c8011079e01b43e481771696212a1eec09301220f7420d4c6f8d6233cc19b45258a4a193a631c1d10cca1d547784c4b86da40aa448c4eb11223dfc7ba4c1d824e04ac2dc804c982307648158bff8ac236343c58d8f00be1daa5fec03d00212fce07980b49657275c4c98b2a97cf441c8524bc78c4227ea5dcccff1411112e2258e1e972f0bbc3f281d92056110402f8cfc805f23ec0178de896f30c545b8c7a104212d261b289ec9357012c6bf498f801a004210cc219064d187630e8eea931719e44aac30510892476076833b046e247400849539f9e3f0c19a491d8b5e06f20ddc1bb07620422451c5ed1145236e4458f6a9177158c23a84ca914f2f1c63848a19932117c326909f1c4905060788140913f124c2d646198c321bda44ac1d116d521e62f6862919751be61cc86f91cb60b5c35448778732100c200801081ab0224042864681a303540688b2a90bf227c236485d9c4a3e144654857974a019241dcd1116de23e2408cbf313da342a3e1c47f1abd1ece43b8b488efb1d4437b4779818602d23b3c73d141d1b7e3d6881f184e3a3a30cd0f51b6e1e1a0fbc4990d5a16b40fb85e90dbe016c2d489f901ee06ac30c46df8d5a16b40fb91071da2429431e81a90c33001c1d08a588bd32ed42d985e88bfb2ed42d984990bd32fac07585a10a8e343a2cdc59b14ce002c53685bd8d7e28ea2dac6d1147516c63148cbe8b37002c5368a1f14ae296c86185b50b3621e449588008b37295c50f80d714da16c439d8a5b1fca1d841948793042e166c48f80550d5d16d60058a6d0b62297c39d8a6d14762fac71d45b19fca1f3c4a28bc50b37287c4008a5a8afb0b6c7bd44898e1a311222ac1d100210e262f684548587002c3d142bd8f62065c8a142798bda1b7a0dbc2df0f11065e13c803f1faa06dc48f8b7d19f6249c47b892111fa065c491898f11b61ad45788a051dca1c2c4ae8d2d107e0fa4161881313163a7c42f852b057a2f22161c03f1faa06dc4908ba507c107160c681c4836f00fc7ea880116e206dc74e819713561ec43d38b1b16a20cf42f490cb057e3ce460281df20210afe02391770ad216e45fc84cb08ae030480b812c837b18f45ff41b7832e1ec484591210952451a084cf690f7100fe3d8914304f244a41378f3904f2065c49184a907121ad457889c7140a3b940848921124e247c49488fd11ee2df447281111a5a257430d8627007e2dc40db82c3057e2f2445386ec836f236c4d587691316207c2fe8ec8807f1ec40cb8b51007e432a084c19704f21ad45a887b10b62065c5a88389202226ac1af87a7085a432c0848dbf203e33048694109a1962dc413c86b515e21c2c50289ab032e2d4417b86bf071240443d884a904de3ce44c788db0ed21bfc04380890a3e157c3c385470a823a2c24481b7037a02ec2be8d0310723c1c7ca858d0b7a384c408918b019a04222bec27913561ec449b894521a225741d183db182906de13782790d6a3a2c578870b140a271c3d884a91e72103c4c788db22b2204c450859b020e06dc40f85b5126e25142be45b59a063e542c68e1308d9166e25488db13561da44c782790d6a2bc43858a05102a22ec2a9881304de3a2c0cb8ee5138e1ec479c840f0ca2195431388e111be207c5d28b7d0afb43447968906891306cc6948f1903ba176c0ad85bd102a3dbc5f3442d8b66011c89d8bb9039a37b46d48010863b0c7444c438984de1ec467c8f39095209e40cb898f11b626ac3b48b510d6a0bdc5788a051dca1c2c6968d7d128a252419e8bc511ca16c41c483a30f6642ac648864f102a06cc45d84390aa6) (ReplayFast.packedGroup 6 0x270400d837483f30c34142907d09261a940fc80c0879b0db4270879f04ea158c0ec85b90cde19c428d83b7087a0fec00885470f0509d62dc8bdd031e07641b98035005a0db41e685691e5e00e430987a1018a09d21e6c36d0f4e24845d287a1079a2b145678ad31f022b221e6c7a7123e24845c080e51a0a00cc5d98b7d1a2601543148ee107ba033457b90d5025509be48f8921174a2e044de826f019a04ac05b8b3516fa2ecc85c83cd151e3c1c54e43cd8066013c68982ff136e3b4c3148dd7103e1fec56e426f80aa2cd414e8ee1151d063e2dc81d90f2e0f34813864906e600d401687a7123e2df459a826f031e344c29ac9111dd909be0ec87970b7214d4016803506e619241e6902717ba1e7c2c880110aba19a42f187a712422e945c0836d0f4209d405b826f191e2b4a13ac31502560274715839e84df3dd42f180110f6a1bfc13784e904ea224406485e08b232f740c284a5031f1e9c48f8921230e013c0198b3516fa22042e3836d05fe0a7476983eb13ca063c59845358f2e0dcc01a81d90b720f348138649005a013c019836d17ba14d415a87a7123e2cd45be89211102171c8c382ff053a27941f58b311dda063e0668bbf1dfa04ac40c80770b2203144218863108a01b40f6828b0dc605861c7839502c2063a3cbc36d0c6e18e400884e103b2185c1b98035005a1e9c48f8b7d136e1e5c1db801e8f2f461c29ac3f907320b2421c44e18b7207642b48b971e5d109676e890686e700b41b98a3c868f15cc2f28b86806b00d41a383738d960dca1e6c5630c0619a21b9c7a114f900e62dc81d90fca3cbc1b9843d006e3d640d78646806f15a41b98b9710f900d60168e09006a00b43d08a3d084a00e44658943006e0f345234037805a292c3618a5109c200da1e6c02d0bfa29140cbcee10636264201bc02d14961b0c5288425006e1ed449882b90066257c5229091101e0f7430b8621204e292201bca4b0d8629440cb868d0d0e00dc72c9091147e0bfc4634039884a00b45258a3d01fe2e941e680390d861ed452881971bfa3964848914f147d00e63d285e30bee29240ec85b91e5e00e2212c02d149a292a1e6c04f12be291c3618278806b00b43d08a4b149a00b401a87a106da0f343cf8a55062a2de41538a4b005a1b0c2d68a5108fe12646258a45149218842fb84250d1a21721e6c7a1005a030444f8b50807339d45284035805a28f41db8a3f05fe1e8401683cd14aa2f741d180350072293a270c5e30bee2924040c1d921d900e652586c316a229443a885650e3a10d201bca4b0d862d446fe8a50806b292c6398675126e1b0c5a8885114a20ae484840338f36275c3cb89cb13d626944f789a1010226d41a780330f4e270c48f8055007226a401a89ad045e1e841ac8cc3198e271c07a89f31372126402d8e3918de18ec4b690fc806b1e6c4eb8081136a27bc4d0834f0f4e247c59a8037006a224a040c5350102274c3cd86c313ad02063cd89d713de26844f589a50f2e272c27089c710061e9c36489a9069226e44d6822f0fc60202401c797139613844fb89c3138e248448f8ba500aa27cc01c89b91bfa273c3b8880313b527de3cd89d713de26844f589a50f2e272c4e389f70f4e26a43648349137226b468b868893ef27ac4d287971396247c02a89f3007226e402d86890c7a25b24f7c9ef0f2e272c48f8055007217f44dc853513e71e6c36489d693df1e6c4eb89ef13a61b0c29a49ef8f36275c4f789b90d9214d24f7c9eb134a1e6c4eb87a713de26d401689a893df1e5c4e5879b13ae0d0c4d489ad045e330c89d87e31f8527ae3cd89d70d9614d24f3ccf513c725b462f479b8f3626a2019c033006a07045ed48a78c760e9a449c3e50485200e3cf89a88f2f002c4eb86b50a6b271c270c7a11351114e180904c87bb013c02a8e1101b22df485c87d1111a0c7c73c420d96162b4c6eb88d883bf052405a4095953a019454740939906298a048c27f04ee05340a184e100d9023e042808710ee396a039c7970f3e29b2038d0a70a6e1e2a037cb311f721f32029c70d15c501462ff8dc48043013c0108e650089013e027800b1429013e0498a0100a2014c037807100e6013c8ad90e30d6a282436489f703be023c0488a1313f612643d384531252185c5e885a10b5216cc4f3409380a2014c037807100e6013c8ad90e30d86284435a8a090d9227dc0ef853513c6024c50c809513e60bdc3f2868908221cec4b686ff03a228143d3409583be30d4401889281270144029806f00e201cc027915b21c61b244fb86c3142215a4049853513c61ad45048229045a02543ec802913e608343c1871b0e62359c1ee86f900a2014c037807100e6013c8ad90e30d8628443ec853513c61b244fb802913e6024c10b809513d6077c4f78c7110ea224c61a43dd8126085c04a89eb03be0e8c1e389ef114e0f72502c921123e2e945be8ce90f6d277e2b08d8f0ccd024e04989f70d922812049c0931402332c5048b5f142627ea049c09314221b0c502420d8e762da2049c53513c6332c50481df011e0244049873b16d227cc5e389df0f4e247c4948b7d17a21f345dc810f0c2e27ec066820c96d302544f581df07ca2da481c40938a6a278c6658a090fc602544f586891c7227cc4fd83e5012528168ad8a04986b02544f581df19b92f1e17b8bc68053)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222ebc0331dfd16460198d6e8af7013c019899a8aeb013c4444563809e00cc41445518066013c649454f809e00cc81a4539809e00cc5b045038066013c61344ff8066013c701419b809e00cc0cd4309809e0c22270c04f120d130e0278574894b00cc02785d682c700cc0278162891b00cc0278dd4889b00cc798435d8066013c1ae444b806638ba21ac0331be910960198e36870b00cc0278384879b013c0198de086e700cc50b4137806604da188c033009e374a186c0330fe50bee01987f6854300cc3f742858066013c59442758066013c32c426f809e00cc40f424d8066013c3ff424b8066013c40c40778066013c03b421f809e1ff210cc04f10350176027805c8423013c40b4207809e20520c7c04f102505b6019804f18750466027821e822b407455240f9809e00cc31485ed1e4a1a7c1258e2510ba325c46540df98f21ed206ad11f1bde292a055c5b92261023619b80f9066500fe2bc86290aa100de7d38a9a80632a6c57e8af5150a19cc6e84017831e00c43998016806b07642d980371e5d005e00b83b700621e7c01a85b306e600b41b687a1062202ac1d182f116a212642d08643003e322406a8d4c802f00c4016803f06da023418a8017006216cc2d2811501be1e8462940df88de3704261408d802e01ac0168b71006200d4016820703e602345a885b30932169479380eb0c8502ae0e680eb0255023610380310b6600b45978b50802f00d401885b301be02ac00b81cd0c8604646d4401781be00c42d985a50156037c01880350b6600b41b680eb0c8636a429c811509820c5400b87a10119005e1b68315006a019c15382a1002e10e41cf8f588157037c0b68030811b02341084035806216cc01680ab006a00fc2d0420d818241c409540ab80620ae40c740a7809e00cc44082ff166226dc1f5829d1da63bb42998dd300ee02ac05388631132346c1ca82910dc5063e0168038823304642d2416d8b66168206fc031005a00fe24c80398f422d4201ac031231e185c3cf87a50fce00d41b680df007217a401f40df8f3e1e943f38031006a0db424c8039007f2ddc39f4039876e3fb2018c03100720dcc01a802d06da03fc254879f0f4e248448f8b8102da00fc7e68fef01be15ec027803316fa2cd47698d1300aa208c85c857117661a0c33d87ff0cb222ac10687f681bf3fbc7e6805516fa1e4c4b2818f01be2bb20c7c7930c422fbc18f859681bf013c019830306021e4c68980ff1766180406f83f1063e207c5948599105602f422340df809e00cc181879301fe1f3c3a48c2710561e8405e826f0b1100fe3d3891f16fa24845d280df0f260bfc5c380b7031e0c543d0801f013a0e641ed87d11dae00fc3da418f87460edc3dc8a9c82db1e9c4908ba5095205b41d18bdd076e138c0c787b901be0bfc54e418f8f4e248444085e31f7a0bfc1f58f170722185c09985da82db12a40c782191f9a1e9c48f90b916fa344c4908b81176615c402a87a102da1624281824d05fe3ef4252826f056a223400886171b1509be027803306060c0432c8b2908a6111c23290f2849b013c01987a7123e42e45be8d1312422e045d9857100aa2cd476988230896207c3ff8b29113a22ac2368e370ce6083606c8e8682db013c01987a11f9a1e9c48f90b916fa344c2b88055166a02dc0b68315013a08347698823103e1ffc32c882b1156216405e80051ca6036474c8599064e3e0c35c848c841b00cc027816d06060bfc05e8fbd105612941cc881f07b60fe4106888c84331e9c48f8b7d0f42037c3c982ff170e007c05b84a5062a02741cc83db07f21f44106c7cf0022185c39d908717a9063e2f18cdb0f42037c3c982ff170e007c05b831516f2027472c90972089037e019804f0f4e247c59a8b7d12422e945c08eed1da6037c5638aed12fe42e481787b90f6a40b473340df809e00cc3d3891f16fa2cd47698eed125223944908e19103e1964594889d106a063c4bb8a4515a60e5c10685771c5e037c10c420d97021614766844b0a0a11b20c7c04f00661e9c48f8b7d166a3b4c776892911ca386440f889d12422e044118c910ae22ecc64c8621089a13fc1ee846c806300e41b9803500621da407f840f0f3e00cc0728dad05e21e9c490891f12522f1444b8b7d11ca1f4444683f3031e2b845698aed1d1225941a3824d02be285a0c7c04f012a2b544bf8278812b00cc4468d1511ad00c601c8373006a00c41e4836d01ca025415383150f3e02dc1788b86806300e41b98035005a00c404a83b705f60fe41648398812b36b41b687a71242247c5d28b7d0f3e0252018c7a71b5a00cc027892911ca247c5be8f170fa21f344468f2115322a3c54683f30e821cf43ff854f116e00c204ac7a50fce3c5c3e883db08760e8c1db809481ab250c5d287b9168d00e61b98035005a07642dc818f0f3e09d4035856300721f9410690af0c2e035417d836d0f4e247c1378b7d076e2f5c21c420d80721f943cf82750ac613cc0c785b903b20dcc01a802d06da103c3d285e30a2e1e9c490826f17022e941c084c108fe08343dc87b503f229143688ace83f3013c5d9842480731e7c13a806b031e16e40ec8373006a00b41b680391fe61e9c1db826e80730db40c7879f04ea158c1e6803909c219c4286851b0b720764702866f00d610d426091671fba191c09581f90ea2) (q (ReplayFast.packedGroup 6 0x2b84005807515be26b43d38921174a1e8417888548eeb128485043e3801631ac56f41a185fe0fac4d6800b15be01d456a897b1e2e055c3d386270c4a247c5be8b351da61e5c29c407594c2002c56f80750ed2332a072c7a5075e1dea03ac1a115ba1dd44d689b5001601d453c8adf154625ec3d38921123e2e945be80e51e2a42e468887a518f22b6a072c00b15be01d453c8ac5115e2b645b889b880eb298466489b515460f940058adf06861e9c4958809123e2cd45be8921174a19244bd83e10f9e1fe45df83e3075e01d42c78d13205e03945bc81c5858a3b3a03ac9b51546002c56f83430f4e24845d2891f16fa24ac40483e507c20f8c1d78bbf0ff219244bd89bd18a6063c1038bed10d218cc03a81c487c7107c3db841d0f722d541f1844c934b0d948b540e5935a002c56f8ac512f603941f087fc915f002c35a8ade8cbb1e1432e878685bb0bfc1d48c711b4e0e3c10b82dc8b3f3e3c11b859e8eeb2b843cf8a608dd30d844a9460f8eea1ddc3f2873112d20f3c30781d7087e19b416d81af0a8e004226ec7e51ada2692187c2f717ed046614e8ec7019e0462048c5690f0501fe37a827d04ee024400884dd061e01fa340c6e70dd21a0427c852b115e1352637c9ad18dd26d64da8a6099df0fe46ee49b599e629e40058adf136a33a456e800b15be0bdc6778d1718d533ce4d6800b15be2ddc6748add0fca33cc39d87cf16620f6c54783b7196233e617b836b087533d6389820699e733a456e800b15be33bc17b89b499df33a456e87e500162b7c3c58d571a462f7455a8c4b0daa012c0898a4699d31da466ec00b15be332e3d08d0499931e7c5704cc180162b7c4d687a7178a1ec44bd8ad505e204da658c00b15be26d64da8a468c8f39c4137864693731b2455a49ad80162b7c4d689b9148d26b653089ad14c20cf40058adf0d921ad455a8ad9196245a453c4cb180162b7c1a18349154600b45154c979a523f9a649c87d074d324617b902a98fb05ac2ba4c7980162b7c36586b5148e286c56c4c6f80161e9c56f4c6b95b21e8435a8ad698a729844d6800b15be1c4c23585ff0f6a24dc6818bc50d6a20043658ad91456291c6298a791bd608bc47d8a6098a7002c56f87b522be24da192c0db064a066474247fd8f4e247c4b2902f0ff931261b880bf024d30ee4b686a8986b126407a80f308e2445422e4205840a3aaa613c7510f0d300e49488e5165e386402b4095978a2cbc04a4bdb94fe1e84448413791c624dc4a28d150c9a1ed43dc81370a0213825ebcb0b150e458c51c4bb9977a282250eca1d1d2d26a63da87b907c20a6c28287fa87c717b44bd85ff040d062e4958809123e2cd41f1818b083d06864d48ad6822715842b387e520b62f7419081a103ae01f40894bb393121d543c14b718b562dc25bcc92b1012247c5be8921174a15440c782070f9e1fbc42490f696e312646458ef701e616925b7cec70fed2da672c8b4c8bd7133c2f585ca96c30dc46c84b2f9252239448f8b7d22252cae1ab85670ac236fc4d84b2985ee41523c0c4390f0210f255fc8d5112e340c5e288e118f9004e2fd8012949b1eb474a826e947f0fac7b14a1985f622ca251d0ef0945285e46d899081430284192451180d6144250ac1cf01d204ba00cc01920e1162e01380230b1528062fb89451286252468188e517562802509c573126e24c449d8d03110a23942c385cd19663a9c05180bc8323186c5be88850fa2223408885cd0322015a508d18900212826051815f027528162eb82749403193c0e0827893f7134c01949f79d9a250a4f9cb6f1fe927be1f28a7a93d70eb41e641e382f2078a2e8c8cb07ea2e044a28c990b0e11942e84817928a205c4a449db829a0e6a4ebc7ad111a0a124e9c6ff0ef92746281818e90e321c41379036939f3a0421e407185ee01c435349cb955a0d0c54149c7825205c405a49c3892e157c264425b84b60a9c12e49bd80162b7c4dcca61136b1b2c4d6c7a115ad0a5e1d782971ae526a63d08a60912b3bc42b08567112a004242cc7410509205e68183f5102d10ae2158ff88ecb116c3b2459d925e16723b2c49b0ec9088642c82208867073c6518128826b04d46ef8432934b0f3c80749a18e621f22268c26704ca13424cdc19f066925de30b85db1b59257e4548274923706bc6cf48d791ae135a457c8af031d241e1b78d6a91af226c142432f865e02d245bcc2d12da3bd4008489f95c632cc5174835801620d2444c8890021224e3cc82d291231ad46354889880642d242ac2bd0f6920d655f8b02905300dc422481f8e161c240c7481b90b209d240ccdb114d9205e47288a0902b061409d48138a76300a04ac8e30129200e17d82748973235449b89450b9a172c4db84b88fff0a840c747fd84de063a229cbd3087500ce019845287bb00cc1ee404f809e2caa3fdc04f1e5109e6027827881a300cc02780d08fef00cc0278efc8dbf00cc02786de89a3013c01984d08fe7013c7b247ef809e00cc7ff40578066013c02b469780661a5a3d2c033009e45b2223c033088d1e6e027803312351e5e019804f19610e26019804f07111cfe019804f13a11746019804f0ba108f6019804f04791cf6019804f1d8512e602784b88dc7013c7d24671809e215232cc033009e38b2323c04f0ff5190e02791588bd3013c8a540098066) (ReplayFast.packedGroup 6 0x171600589ae8b7f002c2df437f80160dfa2e1c00b0fd117060058a528aab002c575454f80162aba291c00b0b8114060058b0286f7002c1bd437980160de21bec00b06f913ce0058a848957002c583441580161f9a1c9c00b0fd50e460058b0a86ef002c56042e580162b4216ec00b0b850a3600585c484e3002c6d0420d801628da0f2c00b15f9077e0058af4828f002c58640fd84b20dc4025403b94060ff401d40f9801603e45758b0b0bee103c07e86170c36010c0a3873b0eaa3c240a885e10bba138c3798cdb051a29b20a3c00b081e2bac58580f901fa186c02186270c4a185c2fb8993028e24dc498893d1a0621d443f8809041a2a6c78483df0752431c1388133175a17842ee81df09c6336c0f2806d02b60b7414282b50e9a0aec160801115fa10741c7833d006e03d45c642dd977a112c09e80a30b0d09c60058a9b07220e4c3c98307060a0b042c287a1009e119457a41df80162a6c1ef8b0b081e2eb42f08b8f0bba138c66d806d0186077c078907101e6004454282a3080a0b72106c37705ca2d34138820d22190b9604d89d504fe440c0a5839f00be2f52106cb4d04e2336c172820c86ef2da472c8cdb04e2178427190330f320832138c14b0eda0322106cbad05a62e3c39f8010828f002c575861b0086185c07c8b0b0bee264c5d787b914da2f341d78b691cb209c466d8af51ee6153c15a86b100222cec0a88a0d0e7d03f600585f7081e1b643b48e29179a03f43fc89590f9a1f44446907b150a1cec1ed814700ee1054484874f041a13cc25583a314da1fb447387a100860ddc2b9886c8957002c2fb8657038228dc4738a6c841b002c3fc8a850fa20f6c44689591112264c0c783af0f72195c49d81c111ca28dc32687af10e21b0452941479c3223845d287b50f721bfc48540fd801617dc44489930db21da44a18949174a23943da87b9196619341d785010ff61a3410640f980162bac58585f713261b643b48ad11d6e15c44448e29179a03e402181b9075e03f403484f309c6063c0a38afd1c8210544a289430612340c5d289a912e910564ac888d04dd06e62b885f70f72195c49b8931038206e468183f516fa25942c385971ca61fe444685e881fb002c2fb899314da0ebc81983db0fa215544a289491a0623944ba91390c9a12ac29180fc81f315c42fb86d90ed228044ac87d101f2129449888df082a1ee207cc00b0bee38a45e6876914021f441ed8f250e7641ec0ab80f9105a2bd450987190f72242e03f8bca9207260c35a89868b9f172c2e78193129d23ae53785e714c522be26b85ce91130ec40df865690db1c4c14b8f2311c213d432647959b6a15e40548e4b0f2a21b42e648878d9229d2251c4a30d4d1e8e00580c30f4521a658d885f94fa1ad453f4341808e16e475942a380160a8c5428341155d20ce0058a8515a22a6c4668a36906324846788dc314c91ffe0058b0b16062e7457a459d8d321e842ce407f80fe1bda3f7c0bf01691dee126890a8edb414c730473f835e06ac2f0904b01691ac68c79046817716142c380bb0e7913464e78440899f1b9c26886e483eb07d489744c795423bec51243d9852e250a1dac5e515490cbe2bc90950b2d0b960c183d8852f2e9469c4295810e021444441a19fa22b920abce9513ad048e26984cf0ffd03f61038f6e8087010c530407581da37b42d4849f131a37a419d840702460cbc0a68b0e8087002c56f81a1154603f4515834f16ea0684551807515aa03f451581c100162b7c1a7897b16fa256402183e70f3e2b843d38921125224ac5e28ba511ca20245ef8297014f09bc14a8d151346063a021c07515aa0684551895901fa28ac05387d10f9e2efc0ab804315c1055e0d08aa300ea2b540e0800b15be0d3c4bd87a71886055c494892b075e2394404842305760a562a789e91aa5010e0d08aa300ea2b540e0800b15be0d3c3d887a7125224ac5e888e51012108c20f82bb0fde0a54433888711720ed402c816b02de19543b6855300860b92050c4c71056028405e816b2235028605280a0898f20cc1378e5f058a0ca2178cb871f2a15dc18840fd81fa24dc5e28c6e81fb01d43d08ad70f3e2b8417880fd0f71029e53084c71991000e5df82ff014e000c18844c783422a8c1ef800b15be01d456a89ad0752310c5b1446990be0a120b0c26d02c10a6624a8010841b2e0447585850b1a1e3c2bb80bd1062087c14c829b0d2103f607f800b15be01d40d08aa312f626b465a87a7075e0ec44908b81174a1ed43898211105e03f42c290670b1903f653080ff135a002c56f86c300ea2b540d08aa30f4e24845d287b50d62291c1b783af12f60ec4389805d117e0844417818f125223945c087b108be11a42328ab50a4a011c0d9873f03ca000c05e80fd0b66083424884c68e7f2e943da8713086a3b3439f8b868d63002c3658ade89ab286426a44ff89421a9a1f1c6f506c61e1a0d0c1a114c1033e06784fe87670fc465c41678536221c45c8903076601640b581670d621c5a0d0c1a107c51ac62c684690a4906863cf8ae1081e01d4434877b15b622bc53c879f15c21a6c0d08a8f19d22b740058adf135a1e9c4908ba500ea1ac437f82f10f691ac66fe8751001a1bdc37a827f0fe208e468e86b0915f33741f1877b15b6286c65848699b5a33023cbc70b075635ca3bdc6d90f3e))) (q (ReplayFast.packedGroup 6 0x224043875713e21a9c5f88787093a0a9c17c459192aa16425bcc06b00ce171a5b9c49f08b9198e3318786854f30a4153869896db180c303806c801f003c0084b6b83a225b226dc4db0bb10c3e3f2830e96d3180c303806d05ea1f946c6878d19de3fda3eec1510c721772332c5610c6e19b2253cadd00210a7e14f82e91cb504963ee83bd0f92265417a81250f1a3634253866516c73fac0084b4f8fca0bdc0e88bf716d52d365ee85672005116e22d8dca968f38742ee4b3f8aaa32cc2a74b3b8b96377c3274aaf955e22c2588c5ad21e203d44f0424f89761774286824e95af004461890f51621285650a8ad713011b6e5be88450db61f32159c1d3189106960a990b5093e06940d485a881fb0bdc07e82b2963346143c282db1b092c5e172890916d92a1654285849627032405a4b1181920e82586c61b026d2c2e26685d8960f185c44441f5873e0b4c0fa4b03977e0a1257ec08503ea023a57ad0f915d71adc1bb44019416100411b837f06652b864ac8adf8a061f3a56ec15107352b6e36685c095b31f6c8124ad795a21d6477a4ad5851a16822beccc7198608bc28a80f50afa30c468680f295a3190431f8010836b15cc2f281b519652b162e08ac18d9a0dda55ac7db1e952abe3428aa380e62dca54dc6b90b812a3e2fc8ca694a300dc70341558bb20554021485d890e119442e4a43817219c21a9ca4306a62942542cc0919650cc619885a894f30af4622413f8bda15cc5d28897027d29b606c830c94c312b410a881894a745ac51d4a478ae63b04032433f962613cc19f85c0946f01f461d46d3846a1b4a3bac22f0ee928ae090801085af23ec16b88e69433075430386688ba318a42e845cf8f26173a3b2c49f0ec9184e3108e468b4f15cc2d3407f813601fa308c06721cd171e2e386128bbf171c30844f18b8e13c2276c5c709d905662e381588087177c02145dd8bba010a0a7c14f0085032606480428293052402144e589ca010a305c60b008517562ea8042828b0514021414b8296010a0a8c1510085182630480428c83190402146398c72010a31bc637008518d631a80428c0f181c02146058c0a010a301c603008513a627480428c7f18fc02144db89b6010a275c4eb0085138e2718042942b006c24f85ac94271da40a3486d8bf621b22e8c5790ba128360448c9a93d71ec4868457b9ee615ea481c3ab13d5060e3f28c1081df060c07747f392062e2a2f5c4fd1a9503462b985ea805f0d6c017408f9cae023a055c0ab0981000600080d0857f0d6c15f473d80461fca08bc36b022d19c6013873c804b00943384009804e0022500cf1105c90ff61fe8b4e8dd336fc37449e186ae407a4e7c75711a50aae02f82aa80531f7401449138a16244a4e5c36b22f926f62f28c5693732dc46dd41218b5604824dac9cb0955038e07184f2935f25a481049ada266431a4d4cea10721264e844850092e32d1c1c847bd9632431a2f0c4711d3514f602385b9142a08bc023853c8bb3176402145db8bb6010a0b8cdb3124a0cf452d834f143e1ef42f0897114ba011c29e817114cd14f65d0853d21ba305a4b8ca5b1b6624942f086bd14ce1b3c535881392da2fc23decdb3124a08bc53389a31b6624941178a670f7a296a2f0c5e114ce268c53387bd869e287c0b8c171162d1786492834f143e03a46d9833d174112ee2f080428673089c19c448f88e202fc6a1417182e2118e533879d06cd1086201833482e3296c53781710b7216cc4d441718842296c492817114b21ef482e83df0086185c4c88c8714be0e9c531442194b629bc4928db322761084231417194b629bc6d9892502e2118e53190f90477301452f417182e224946d9913b008e0cf420c8a150ad22fe411d8a5f08c6449c247854309760f6c4c8900500851ef60b889251b6644ec023833d0f7a417430b8ded012628542b48bf908c6132c247908d12e211ea3deca6f128610845d290d714c514f61178c3304b61ef468f4421847624946d98a5b069e287c533833d128a250c4a58d03174a202435e8a5d008e16e450a84630aba296c1a78a1f0b7236cc023892502e2106452f8a6f067a36a469b84c908be123c29e842116ba405c09680b7176112ee492833d13c2405c25d812c8843296c52c8fc51f8e0f7c7af85e30dfe199c33485c303661e1c16f8420847724946d98a5b069e287c533833d0d7a297402385b9142a204c231417194b60d3c50f8db3124a05c411d8419874e21f4115899282e326640b8804311d6298c5348a5b14de299c697861b129232ec47284190c9d08ee0b88999047505c65338171162d08ee52f8a5b069e287c5338db300863c944a286bd07ea297402385b91abe11fc75a8b1682e3296c537834f143e299c6d98925067a08ec4d489a3008e2fe42b485b91d66132c31b853d0a8a449c7ba85db0cd205c4036847506cd26a652f8c0514c508ee11d90f913471af452e499381da0d9419b498da0e22cfa3f7d0710fdd25ee44887a717b60d24518400b801639424a7c00b17ad24960058b109033002c40c490b80163a92484c00b1d6d20a60058828806f002c01b4889801635a2027c00b009d00c60058030905b002c6e447ed80163c223f5c00b1249188e00586228fd3002c8a847e7801639d23d7c00b20791db60058e0e8e7f002c7f046c18016364a358c00b1e79) (q (ReplayFast.packedGroup 6 0xabe271806c8273064c14287f702721724212885084e721f48b241c382a21d5403f415d8bf23d2a00cc15d14de00640d1c79d135905760ae8a63003205d449281d9103229ac19e86cf14ba16e43de831b1359057640c801914d605d4492833d0c9217dc36187b914ca24dc68183f50d9e29743de85fd14be024c0c489748033206452b812702ea03fc492840f067a0bdc00c902b14c604c453785f70f7224c449d8b7d11ca38640ae8a59034610e466981b30caa152c3c385f912da2fb20d1c819124a0bdc093817507b633bc1fd8a070ade1cec52e87870d7a14dc139415d8f7224c45be8d631276239443f83eb05fe30dc68d838f0e760b043c3826f0a96211c32a815d038504c6070830a8033249400c8a6f079e24943ed881905ee1c0c2b68a5c8033068c5318819124a0bdc0938175067a17dc3dc893112762df4472848f012604c452e82b90bf20bac7a58089086e0062098c8190f62049c0ba892509521b2435e8a6514ce04c421b8429185a0aba247c7cd22561932157c6170c362f6a098c2f702623d2c1ed907512d9068e49280e114c104c60d18930824f05d440c8925067a049c532813105ee0abc0b290c687a317b433242b385ee25a43ed83d0855f011c3e082af04bd05d625690c681b3036c06c804e8263431c89981279032431c09881750e3238fc5358925095a1c94093833d091e14ec02385b92312081485180110236328c159448f9032249425681d3067a089418dc0471b02366410280af09261782112c53b14d505d6098881914ae431c25681270dfe249419e8e3d13320bdc39589dd14de074c0ba8225087229842ac83a302fe296409583eb1a6a024c18ccc071d4508960e98a370356069c0d7812b016e060464e85dc82eb249440c8a57024e431c25681311c7a26643958a6f13ba074c0ad80b30e5a29a43a487470692103c1128011030a0dcc0708819124a0bdc256833d087229841d18a630b7e17dc0ba86170cad089640c813113321cec79d413194ae431c40c84ad024e1bfc492833d02621c6439187250e4229ac0e98a6f0d9e2974023801914be08941ed831b07d6310452c8bd32302129a112ca5f008e402c50b85e30bee298c2dc8b411eb638ac0d685dc8263295c8638963103212b437f8925067a29a4112848f026229ac3c8879306320c041818e27128e25141fa86bb0d9e299c52e85290bfa166452f42258cb6089452e465ba18e295c19e8925095a0f6c1f58a59065615664ee81d307761e02195c6cf14d5089652b90c710320fac52c84ad024e249419e832b14d6089452f85fd0d76299a195c04705ee277405982eb03a60eec8c04225a18e249440c84ad20c6011c52b831b14d229ac4b08a630b7222ec3ce87348263206452b90c714d212b40938925067a123c5358e27128a340c43a83f50d9e297402381310f1e19ec5339189040a00443b181cd044a0334651832b09262e4a112c5fd14be2d046a18a63012602dc0c48588826329ac3678a5d095a21442b88a5f0bfa1ef200cc5b3008e08941588131002200640bf9180891f1bfc17b872b14de1f3c80589430bee2e9453187b7074640aa158c0eb044b16cc6cc4175839a334c07582b102ea06c20c1c0470cb5049e863818314d614ec112815b030629ac52b8349095a156428f86ff124a103c093872114de17dc63b893112762df44728c3f1ac61ef41b985fd1906193a093c559095a24941128819008e074c0c18a6b067a29a435d8a67092e17f41028a5f12c2049c066848f098908960c18a6b095a206449286bb14ce1b3c52e804720c6089425f806c8ab30cf44928819218e298c25681d9030629ac2ac8a690e4a157429d4b6189d217622aec0470aba16e46c08da91ab51566863892514c61e7453784ad030629ac36c90b716c22fdc03690e10ab242bc29d4bf7895a206449290630a752d8630b86370bda35521e8c3d116c1060e37f872b13ba1cb45fb90c71032249417b833d095a060c5314bf79032249417b8089218e12b45378bf7185a0bac5f6cbed14b92fde49281d314ae0cf452f8bf712862e9463b4bf797de2d941ed8a5917a610e25f6c6bd14cd2f7e6bb878697b7282c00880eb036216a40a88145093e3884036847721812f5e251893516da17625e3cb6d167b13a44f8c6370bb1025648f8b7d0c36179c04a48e389c61762306c7e5079e0f441de89690c1a159c7ac8cfd1e9a1372097c12f1cd619aa04bc5e30bb1006604b8018909f13a437a45f9978e0bdc16c82eb0eae02ca2b7c2f70112157c69282ea8aaf052c021412794d6049c29dc6cf14b9049e53586bb0d86299453386491952152c40c84ad008e05c419e82050aae14ec09345578b1e38ac0668c831c220fd44718ceb0c9a178c021453b808e11c41598224824f011c10291890c9232a42a590630ae244d4159806d0a26155c008856f039a2e0409388e118d233ac0214189808e46242b880ff081e117c3d08685095239347088e25019a11fc262854b0312238c681856f010e14ec4f8456f8c9232a4008856f039a144c09380b718d2161c2f28042831344e4326865308da17e40c4884e92bf15e4792888d101e2cf45a2895e97ab2e943da8a6e979733bc1cd4bb1890e0a8245ec2fb11792eb66ed8ee0973b18142ec400f9f9e003a5c7c0c90bb92e360ef8a9b03c9255636681de854f) (ReplayFast.packedGroup 6 0x14462f8851116e21e9c48f8b7d0f9e1cec3e3cbf101a917c619e88d51b662e8407488128a231ea437c83c598ea2fc2156c22f1df222da0edcbf1045e1cec19d80cd188106de3ec860517b625b45f881b70f9214441e341b797b618144b487c702960b4c54c85dc818f01cc3ce81db0ef626b406381db055a0f143cf80190db21da40db861f19e228044ec8a7d0be229fa500c01916e927665be8b3513aa34643508322836f217c3cf801907ca1e9c38d87d9123e24ac5be88090f9e1cec8818995036d27565be8b350f5a2686769853891a31cec048908e87a70f4c4d043c58f3e1e740ed83c50ef72a9c35a8aa8878b217c00c83e5078a1e9a398c2e714c90f1648f8b7d17bd0ab63ec86050c6a27542ee9023119219e42d485af13f1076e4d6879f0f3a031c00c87a7055a296c1f281da855b26e43c741db923e2df43e7873b17d60592063c79d03b61e7c00c87a7018e26b43cf892119e2187c48f8b7d11021f4430b89050e361f6430287c9168e007a063c9ad03b61c6c3ec879f00320ab43d3891f00aa2df439883db1fb20f144ca87c9078e249406380910e761b5c79290c8818f1dec1f280c68ef729d47878a768e6326b40ed871b055a1f643e887cf0c2e1cec881877b132202448948aca855b26b40ed879f00321b643b4869b055a187c3d3832599e2006448f8b7d166a34645df873115420c94539473199e200644ec874f1da6295a156c7510e361f6488189950f922e0c1e341db8f3a1e7c15680190f4e2344302891f16fa26b45ce85690fb2076c30b8fe883b7199c33681db0bb91be65008ac8855b1be45ce89ad0f3e00642b487d90f4e247c4688b7d0c0a34644dd873b0c2e1a9c3c185d90e620ab2468c8d1123d1be65ce89ad0f3e296c00c85690fb20cb4273801117b61be45fb8cde8df326b45ce85690fb2139c196801117b61e7c52d80190df22fde39d87a7123e2df43e783e50dad1be64d687d909ce1e0c66c87c71ace1be25edc6050fb92e763cf80190f4e247c5be8b9d17b62f7e4cc87ce97b744a47ec48d196fa23425cec79f173a296a5e3cab30d922b220dbc7c907460f1c20e8567036d2e763cf8b9d07ca1e3a5cec0190f4e247c5be87cf0fa21cec30b84a311a22e724d6c79d13590e9e31a83a696bb16dc567496f91aa10646d946798c6a168233bc5ab028e1264779425d884625bc20f408b8116097412f820913fd036643a803709e621447db86790cee03625a0d06f084523e6172857111f12a6631b8010874316ac1d08aa71c2e2a4c41f8945178a2004517814709323a8a1d0c5ab028e242c3618ef70932016c5e783a11532169430b80f31e2e2a0a1d0caad067a26d41a7853d14690b5624c85ab00b62f3c31e887d1dee169488e8fbf01e60b5478083a0935b1e7c4d64ab78ae20f7254fcf050021298631c801094a300440a885dc93e315cc6ff49d993b20d0c29a49d99a2229da29ac53501b718c406d8e84824f1c9c093477b8c0a2e7427184eb078e01b45c7814b11850c961928d650e9f1dec3a745ef8bde45e24eac635173923e647c820c903341940588eac82c72a9c5788af3103229f2002c005089e058a4e2c9c51541263657186c9156d258655287f914f5249627181c3008505960b28a64920b297c314905c91ab296c1a78a1e85fb0d9417e48d19fca41da42ccfb10f4d131e5398aa50f4e3284263484f9e4a1f3430d8ac68a7f2b8c3658a4889e32dcc27880870a7e33523ebc7d70f4d209e27289f090330f9471347d7923e2df43e0cb9f13222b1a04cc20301310b3655686c3154d0236113808c8133089c04c833704aa06ac166840882b3056405a47918f221d8a3d8c909022a0d0c7dc479186861e3e4438a7c8ec72a9c3648a9e867f0cfc58a854e833306643eb44cf846a02321c6c793071a17320b6c5730db22abc5c5882710a2348448088d507de1b9c26785ef02d91d662798a5117991cd624c85ab0eb215a483f911d13b213244c680488e570ddc35b81de8e4b1ae40ef472392aa0dda0bdc56113aa2d7413f817b077614fc758866c8e43006c4ea8b5d00d213b238bc4990b59169e2f68c4f0b4d1bee3018b6d17ba0bd438f8c630885196e27186fa8c1b17b446845f9a1fa1d8c16a8ee2894f0edc25345e18fe21bd22eac69712e9172603983908adf13ac37a456d87f6334a2accdfb1722378c61345378c1a0852158c1cd056112b67b6839d84ee3dfc67785d50739129e0d1800d0eb633bc25344298b5e09ca195c601040d0c6e114906a85d718e42ec42af89d218445e340198032431a0d1c00d01361bd427484eb09c633bc0088bd313b506263a18858816730fc6b188590f990066059801914b905d63ad884e8263185c2ec4127855e1bd2059c81905d6049c0ba8925067a02cc0988a6301c226b2098ca5702ea206417585fd14be320c4928127016629ac0988a6f12c603fc207833d0ae217dc3618697026e299464c83f5031103860ec85b90635006619582eb124a05d440c801907460bdc09381a319da038466941a38eae2f7a059c0b3010e15ba098c925103200641d1833d034604c453541a38ed2068a175c7bd14ce00641d1812702ea2064492833d05ee1af435a8a5d14ca011c2fc906305d646043c381d30aca01b20b3c24d120a09bc2fb8c770536059c38b8d4106e627a2212c6f52206)))) (q (q (ReplayFast.packedGroup 6 0x15c452f44d580ea0ef41fd87c90736050c39344b19e2e2f9430b8e770bb112963d98c9e88cf142c27644179e9e1b9a1dac5bb0c89031e2b98b810b0a11942c38b6713e2225c44c82ff088e21044598a09115d01d63cf8075218d026e2f282ac80eb01d406389ad01361e7c0b887a70db21da45318417076a0ab220bc7a7123e2df436c8769190e119a156c61b0ae6248448f8929165e2e0444b8b7d094a239403d85850b96223474a844911ad055e2b9861b0bca055c1ef8c8718c20ab44a184fd0962225c2e584490a42135c394855282af179430d857302ae25144a189491a06225c472807b0b0e16142e58e890c3a193422488b51411055e2f2861b0ae61eb45cf888d0f9a055c20b874f0a5a2cea233c5e50c3615cc48f8b2f16fa055c25244638f4e247c5be8fdf12c215cc35a85e5165e129204dc79d013510065a58a0b13f9026e039809b078f1e7c1b3409b935a01d404d80c70f3e299c1e3801f143624b21e3c71b03860f1c3048924878f3c141e3839b073e100c13b801100da13a43058556864b1f642ee860b00d9026e03a86d9135a1da4063879f064a026c30f8a5b02e2454c67887a7123e2cd45be892112c634644ac8bbf08021a7444c8a5709860c8a04dc3250ef601d44d683250f3e05c43d3891f16fa026c7ec83e50d6a29f204dc71b0f9e1f4439d86170ade026c5c7860b08490c96063879f02e21e9c48f8b3516fa26b403a86d90ed21a6c231861f1a3226ec19284670c2e163c5528a731512189c4ca446799e205c468c8a6312b214e46b28a5688c701d44d6871b0ea21bd4271856f0386003404d8425078e0e6c5e0860b171d111e3c98dd9006510065778a7f152a192c1a182ff1e2e247c313831d96fa2cd44d0407b8bea01ea0abc5e50c362e7c0ab87ad177a024c47089210c9e105c3d340938ae62e0404942ad8ae62e7c2f28ca484e3219c12e41b7954a2a8475c8aa880eb1e7403a41b58aaa17942b9854f038206d459f8a85167602dc470845f0fd2133444b8b7309323a24645813317e502a62aa8b8b05ca242458b8e7f1d72390405489451286340c1fa88fd1b8e389487586e5090e07bc26a407580ea01ca068c2b90a9a2b1203ac075036d024e44b858714123a2203ac075012626b43b480c71242247c4948b81112e2df4472888d04e22a945558aa7076a03444de864d165e21c2138c075018e024c48f8b7d0f9a248444b8b810f5a37341388ae315e217942b9874708ce161a138c91f16fa01d406387ad012626b43b4827115ce15cc2f286b5094909c6063891f16fa22343e68921112e26b43b48d2d0dbe1d1c45c80d1055a09c457242ad925223944908b810bca26f481f4271818e247c5be87cd0e8e223433a87f90e760c7453d407580ea0ab2080cb7d111a01545c08571101e38cc71288991b8e0a1402b8307060a1b242f4844710e204043294075880201d423140dd9fbe458453e4075836e024c13887c7123e2df46e680dd012626b406387d107b61e7c03a859f15a10376049891f0d3626b43b480dd159a2df43e6888d12b242e43a740dd923e2df402a87d10f9a22344ac83db0e761d1c12588370f3e05c43ef8675062e03fc06e86cb17e2291206ece33104602a406e47df923e015452f8e331c4a033423f83350fbe0dfa3e3c9ad0f8e238c3648b1b224a0ae453a48e3923e2df43e8879f1fc91f1e4d68769036e247c5be8fa1125223944908b81123e01545be86750f9a22343fc8959138a1d1c8588e331132371c05485e90d920704438865284e3024c0638ae30f8e238c3e68945178a09c2471c0c701261f1c5718ae70cea1cec3a38749063b0c740638ae313662b1c47182718d9609c42888a4891c70c5c490891f11322df402a8d110fa2384471283db019a02a423f83350bd21f7c07f879f06fd1f1e53d8961068625145e28270863b2b8c365898d149208bc71c42e789860c72049c79f14ca024c3cf82e68c971ad458d8a7e8127024c200c79f14b5024e23180930c2e26b4063864b0f3e05c43d3891f16fa20fc03a81710f4e247c5be8fe30f9d01d652c80751112100407a896d00222fac2508ad48c97024c47189ad0f3e05c453487cb0e76189c31286210e92140c3258beb0f8d192e433882b0cea1e9c4958809123e2cd449087690d921b2c12e81bf0382192c48e8a75057228824cac921123e2df459a829d0006033407f88888127031c3cf8092923b2e044ab80bd05e1238e06388a78f3e298a3ecc60911c51b1e36385c08a230cf48b544679d122ee44eb44638f3e2992230cb1f1215106e39f87ce836f1e9c3cf8170818f01cc063879f08c5031e4d680c7036e1f6450d841a87a7119c2308591031d06de3ce81b6878b44ec64942ad8f3e1cc20dbc79f0e62031c4d681b7055a2dc43cf876316e203542a688d514ca45141ef83c4855b26b4063879f14b60ab40db85111b660f4c1ef8a588a2308bc28883d307b60f7c54686291e1a3a12288c33d11aa14f40b243d38f52297a175c6cb154d0ab63cf87d9036e18141e989d90c0a08bc5f886ad12da116c17541b7836e1e7c3ec851107b6265415688a706fe1004199800f10fa402411a85610eae42d43c4819d0f8a19b2453c8a7123926563cf81b70a220f6c4ca89d9839629924cac7d917e208bc505896d0d5a0cec6938b491f2e3f7475789950fd5) (q (ReplayFast.packedGroup 6 0xa42e1483180522c1220ac02908290e4e0148392902700a4543480b80522ac2401c02914dd1fd60148a388fbf00a458447db80522bfa3ecc02915d91f260148ac28f8f00a45694615805218521ebc02907ad1cde01487368e7300a439c47c580522bda3dfc02914a91ece38a8cf48e4f186c39341918bce06423d6c61709751e7e0e1839b05a633bc3cecad109d212ea0b0c21d02c118163f287550f061e142b0860486330c641e7476f8fba05d60ba898e8ecf1f7448c436386c61e0a2abc4a30aad0bb6176865c8ecb0f9c70047318fba204a164c6ff057a1d4437b915d0f0a0b2417c472989d61bf229bc6ff0a6e0af21b1c3630de9156637f855905791c9e49488e5123e2df44908ba51a72179c37f848e8e3701545be85790c523c944b2880f111a1d3a209c6ff057a1d44209470393b60042375c3db1aa11aae2b0864d83ae0d1a30cc3eb1dda2682308c7510c1f15a430c460585de00422f4c14f03610e4624586a2837300a42aa8391121206e417245d58ae217522efcc971a15161e0148aed16fa358c4cb8ed7156e2b4a29bc751034514a60148a9d02162a1a080d0b9020113763f281d91be2324a1afc02907223954348425785ee1a243f2835f095e095c1158c4710fa32220e5c8ed1a061a440e58586894b1f9420886ff0c1a338431a85e3204509262f185ed0c6a09240ce41c3829626240e1419d8c6a16ac2b490230cd217743f2819c87a3178c1e844438ae230ac4fa88c6887b1e9c48f805516fa203c3fe43cf8c6a168a161c02905850f1e61880c8877b17642758b8e86cf18d402d434787761842189c7e50ea215a46918b8322ba0bbc0368b6d03ae19f43328a60856314a437541cb8c0219c20d0d0b90f4905b63f282f706be12bc409416582a21f740aeceaf16d9049e6778011024b074421e40298f3e00a2039c0730a0100a6863879d14ca00a40e540a3959a2a0431083dc80eb186c3d3891f16fa1f343a3888d173e248444b85e50ae60d1c6018e890b962cbc16880a309a6200a039c1e5001619ec0b64071865a12648788a15191619040a7824e80531e744d6816500ea01cc0d0807100520ac409382dd229201d417b87db141604941b387c513bd049e4d6807100ea00a43cf816500e62f1c18986290af2049c4d6807500e200a40b281a1056201cc17b87db19e20ef41e3880b02ba11fc10b86ab21421cec30781d11a423cd41ed8567079e10fa1e3ccf100320f1c7a08a92878f0f1c33a8a7d094a28ba1e3ca81094a28ca0aeccf1003215e4197889902ba365a1dec923212a2ce2189c9ad034201c41588075005201cc17b87db02ca181416e91491416277c008863909b90ac603a87db0a6d057643989e50f1d01c64d681a10f3e0574093807300ea0bdc3ed816505623ea41898acb06ce1d5c196807086cf01d41de864d19de35c4008431380e606843cf815d14ce0064453830b8c4223643d3847f1ea90ac600c8cf1003e13f415982b11c2a1fd2158ccf100321fd433a8a8105622b9a159c72714f905761b38072824f06840398075135a1e7c2f4801902ba29fc3948165135a17a436c876915ca3af478b87a7152a026c093415d80ea26b42f480730e5201d44d685e90e361e7c0d0807305ee1f6c0ae82b315b245243818d8d0bbe05f432642b380321ad43b2415d80e605940d0879f0032049c00f815d05660c4a0aec127135a068403a879f00e617a438d87db229205744188890856726cc85882b18c423c5a0d0c073135a0ac403a8729135a0ac4398807506be01cc17b87db02ca110c1e38aef15ca2b2c75e85e50d92174455d81a10e0603341e78a03061646141ed82b3173e148c40b444380ea33fc22143c7878e01ca221d14900ea0ff41af82f70fb61c0c8c283cf05660c2c2218dbf1a52363c60c84ba8e6326b403a835f05ee1f6c398875507fe266c22047318e362ad403a453783b214dc59444a587d61292197c629065d05963cf879d218e0594398472980524522257c1d107fe11020b2c729135a01d417b87db02ca17f424c8703079e1d9c4b6878b223a12ba3b3cc1b1c1a22220b2c165218d1d965718a7d109a2a4a394c07300ea26b401481648c9b01d41de861199de10fa26ec07503a218142ee84dd028a25a22a6c35f0a9a012c61945e980ea1f6c3a8871b1e9516ce08389e4895b16ac2f44373895a12643208ed080b33864326864f10e201641b9400f9b7e003a1cec39d09d21842158ccff00e90a6607685b30562280c14c45b38b662c82393ce991e2d049e03a83bd024d02ce568864a8127247c5be89210c3617946b180b3177a024a36fc5730bca061a33bc5e30bb90f762b88b7d1ac60f722ddca7b145a32fc56344d5997a1e9c6c480e2895b2f3c6c3891913f203c427584ba864b1cec5f54127895a13546a7864b15a216ec7fc83250ede049a325cb6114a118765488a93137a2a2a305cfb31dcd1826275876508b90ed62c7891f16fa3c5c59883eb0c2e2652192c075077a019c0a58557064a13a41da44d5895a01d43df87271f5213542ab84e9002112b603a860b0c121c9c0368277095917d64df861b1c6117a60de8a2a8b3f405451d43718c523b8460587d481c30dc4070453193f242fa296c6770c4514861fe8010832b2b3c3148b5d0f52236474282c70a6206543a7450b992a1d9c30b8b0a89fb) (ReplayFast.packedGroup 6 0x24ac5be8b3510120c6445b823b030a296c7e28fc107be107415d87f6863329646788a5707d63b4c5b742af8b5e0c62139c6d50f7d08ee616863502da22dc6df8a1503a203d420385e884431f944258b4a83d707ac86341f7974a23f43da86e50bc62c2a0f5c27300260b0c4b1880314ce07ac52f84fd0f4e248448f892b17022e945be8055101240b440781f714b633ec3fe828b075e2db46b9870b16aa29a45008fe483ef299c1ce81f70b7907ae533827300260b0c11d82af133229a43d3867b14b6163c40189630c922484493891f174a23f447b8b7d07c233ec3e787cd18ca0fa42b186bf0a5614bc37286ed1792190c0f58220868315a41a042af8e320abc0e186350bba12ec3038b6d09d6109413b87551c9242fa1cec719055e33bc21387550fba180c1ce8b6c83ef0c3c0fb8bd30c0e27745b4427384e6431a233c7e505ee12bc08643478bc60a52139cbed04e6004c1a3880307c73f144b18a6714b6296452f84fd07be1e9c1e18d73123e24ac5be88091e5a2d5421e434790061f941618569170a2e045d2896314ce296452f84fd0f4e40b448f8b7d00aa203c79687fd05161e5c5b68a69021a074431c866c84e7200c5f680130b5615a411d86351f8a299c52d8a5907be09cc4cc8a691f923214185c5e3215109ce00985bd05861c6452c85ab0ad2163c3248c3d061633c452b818b1002287c5fc849504e5062e1ef891f03162df479687f6861715a438c8c3d095908ee00982c317da1f9431a90230476181c4ee42958c6a2cf42ec88c909d616a407a905901e508ee3f2863520460da417a8b6c83ef0bdc18787e517a62c644ee81d70cca0d1a09ec7e50cca36fc220410d8e321812009d0c714c61da400988030c36179c3d3810d12422f8c03cc96304f1004e03c87a7123e2df41f1801304760c2c003910b072630b409e81f7135228343e7873b184508ee03c87a712420f8c00990d9052a08ea200c61315410a5648f8b7d072630b409e81f7141a308c39d8fe50f9d04f609e88b70c820a521f1c07900260e4c40187a7124243641f1823b8476296a1f1c92911ca247c5be8921174a30b45058ad1002206140a889630bba178c3da87b91c321bfc14d8a5b0f4a27f453440138026298a14ac151052a006c12740138026200a18fc2d114d90b9e5058ad105cd0c2e18587c68027103c009810d812a1e9a009c0790026043414987a7081e0582149cc2d142a33bc56b80850c820b9a0d1c75116961c640d186f5125e43bc34c8b2308cd043600986ee812b179c4948bd1178a186c04a810d026d004e03c82c30f4e24a4472891f16fa0bdc20787270526004c2fb83970c261bfc505848f0c2e297c173cc2d19de00440a884bb0bba03bc286861480271e9c4908ba514b2350467f801285270bdc3a88719184e0a4c0d184010d3212dc35340138f4e247c5be8921174a258c52c8a5714d23584598879700262742149c75107c501e603c90c6827b070c782879d052501e672e90c714c601e409e880285273c140598011109a100c1cd413d8f4e24a4472891f16fa24845d28b8105861a143b485f7072e2eac59787b91c320a6c5338a5b07c233ec3d2826f0ff620ac28289e90b0a16340e0906680f3298c17387a7123e2df409e82f7081e0b0c23982930f4e24845c0894d1252239448f805516fa2e943b486d90e32026c24d87db0f8e247403c881317de223418f86e2893717dc3dc848f0746185c1254473827a0b9c3d3891f16fa103c161847305270584149447387ee247c5be87690db21c6404d842703861cec1dc87cd09c61eb2173c13d05ce298a213c1c31fae1bdc37a84250ade09f427483bb0e050b9e3d382e710050ece4fa85df20c22f4c272849b08e61172173c92911ca247c5be892711ee24845d28b810b1e0e0417b840f0e4e31dc2fb8bab0dfe2cbc3dc8e19091e0e8c14d86170496177c5348a5714ce19ec4ae801307660b9c2ba824d179205ac45586bd084e16322efc3f704c6177a125c1c3097613a45e5413d827a298a0b0c61314bd04f6207813d12c6200c5338a5914d21e9c2fb83971242247c5e281370f2e1c245d28b7d0c4a35041e6895c827b0bdc16186850ed21b6438c89631006299c52c87a70bee0e5c3938921123e24a45978b81174a22045be8b3511ca35043dc81111e5a0e8c1d5807704961fec43188430a0a27a40b0858503661e4c2bb8fe7027a0f6c6df839504c23db2149c7db123a34b441841b7836e2aaa0b0ca5714ce200c52c8cf11ece0fac4f2829d0db20a4c0b043e38e320f8a500c7dd03862cf454f489581121d4c44a46ab8ea21f9417b8f4b0f161aac4c449fd9bfa0d8e3a8836293f3140c6c1826e93eb3cdc1fe90d293e326243f845a785ee1562014c0290b4d277e0148b7893b300a45ea45c78052171a07cc02901f123ae01488ea8f4700a43d147ff80521ffa4a7c029129d275e0148c12937f00a47d649ad80522d0a4d4c029221d1fb601487ec89f700a427d49a180523dc248ac0291229266e0148be0932f00a48a64995805244da4c7c029135125c60148fee92d300a47fe492d8052336a48ec0291dad238e0148fca91af00a479f48c780523ef245ac0291e3d22be0148f8c914f00a47d1489180523e221eac02907a921ce014897080f300a403c486780523aea426c0291b3920de01489968b87))) (q (ReplayFast.packedGroup 6 0x199c337878302fa2772042c16d0fca07641b08df1010a021c374408592da004435486a70ac208d424e8783202e277405f8c1c80cf1b5c7928b311519013601a80130246013409480670306431c1618013006a07ac091804d025218f402d804b00ce083c1bd8205010a1e9c48f8b7d029a1c644ee872d1ace023c39d87770196097c34a84f0811f050c83f80f1016a05fc047414d8096083c1bd8205010a082c39d87510196127c62a81a4819703c40a680b5019605e462e81b0841f100c10d420b985a41fc66c814d01e202d4065817f00d213b423b86990dea2bf2033c2c3002600d4091804d025218f402d90c70f4e082c48f898106fe2df410780670dfe4314401420f8d521cec68c80f5066d019e105837f0b3603d411a83351ec2032c034806708ee083c34c420b8f4e247c5be8b3504161cec68c91830f9d082e3548bf1042e187c678832314ad01361618c2d12da004445b90f118622fac5059109009a0de42cd907f0b5e301c09685a3017e277432e4123a18e004c0f580350586048c14f840f0d0a1da44b1880314ba17b42b987a7170e316c490891f02d62e045d282790b0a20843da84e105360f4c1c486830ff5075613987c882530214616842882471f94616896d002222dc87890ff18622fac83f86a909ce0bbc50582cb0ace01344ee89971e360df42d78c07138d00d601a90c68213236c3e6403597da042401a81eb05861a1425485731006299c52d8a5f0bda18a481787a9216623641f383e9054d04362b485b906822fe402383650a8a22ec893806d03aa1572084cbed14ce200c00982c30ad2043401a810903d61da452d81230252060e2cd837f02d1048e2b985ed12c616ac3428123037a287c52b880122f6248448f8b81174a2df42c287b90f6a319428283af0ff505a607a8420825318f409441238b5618f40e780eb008e19a44ef8122825303ac5ec412391764124094410d97da299c2de81eb00260b0c2b9803514b6299c401896304162664534810d143e45ec4008921123e2e945be8f6b19f6293440f410d8cf607ac0098573100617b452d89630ad20f145fc818314ae3f9423f845f18ca373c5038169201625141818301075e190c17d8123104900d608481eb00260b0c4018a670d7a297401a801307f60b0c5a781d10fca1e9c4908ba500ca3dac1d186ff087e024417a907d1a56276c10784710d3100d601a810d09521f942f6823b0f4e248448f8ba516fa3dac37f88d11e4a1afc522423b8fca0c3c20882f70d122f4c37f89dd0e761bac80540358fca08ec12282e9009200d41678bd30862426a174c23b0b5615a43f284c9117612542e3801105de1932167c7e5204e07647f5887c848b08ec2d587e5061e0bdc34485c703ae459c3264109a18e200c52c810903d6004c7e28a6714b6268c1ef82c30ad217b40328fc9127a1cec4cc88090e32091420e4109821207ac00989631006299c52c82a914be268c14fc1d10fca15a414f42a98ae617b481787a70f523904490890317450a7e31e85ab0cdd04268638bed100607ac161829f0ae612a408485e30d0a299c52c8a5f0c5240bc3d490b311b20fb41f782a79c82121c234429f9006004c08485e303d6299c52c8573053e296c7e38fc9126e1afc34e8bc510a228ec4008cf1078a287a14fc2c30ae61f940868a690cf61afc51d830f05ee104425285c700be33c40eb8ce2841715a438c875501221e1c09082cf002104265f6820b021207ac1f187c711221ea2105c10900260b0c0f5810d14be26642db410980260b0c2b481eb0b5608ec4018a5914b63f142f683df1c52082c084423b8b5615a43f28f2f0cce075c43e89dd05de0da20f5c1eb218d082e30b90a883d70b0c0f5801304760c6414f82a70c72054410587a70fba12ec49085e30c0e39dc22c8ba510061ee44ee8699074612b2105c1510c72021c16183bb0ad21f74301860716da277425d820b0092184408d84ee84170bcc1058c27118a1a62153c29f12da0ba4154860716da2774153849b00210aa6174896d073a0aa2213c22d219d0e7618c863708e50ba64b683bb0ad20e745b6872f05d20bcc804832d146d0e762b484270092046c1ce442799da1f8c31b882704522e3a14fc3bb0632109c31c8151053e1f7425d86071cee11644ee869912d212b66fd8afc853f073c0a88639010e15a42dc8693143219a44ee860316da3abc201829f184e13bc25d442792da109c15380110552181c5b689dd09370ba43318784855325b4008831908e6155c4ee91090cb90a9e1dd83190ac218dc239860716da277439782a7053f0aa414f447389461762213c5690b721a4c1cec32d07390eee1dd816587f605921ddc7e512da0eec0eb842687771f944b683bb084f27743c187850ace25aa1ddc7e50c0e0eec3328b62863318d46168319142a0e740a887dd049e181c3a8871908490e7651b8ad6863330b431a8367141600440a887dd0976181c5b6845913ba430211dc1eb00260b0c34287691006296411d839d14b63f141ef8a5f1006258c81787a71ae6248448f892b07862e045d2880906322d543fd439d94b20b0c110839d14d10c6602a8b7d10061e5c52f896309fa40bc18c439d94be200c4b184fd0f4e1e5c8178921123e2e045d28b7d00aa0c6685c902d101e1ff41e68e008477200c52c86490b1e0abc50f87a7123e) (q (ReplayFast.packedGroup 6 0x50e00285ab037a406433c411b81c22d4408d87a712422e94094c1290d6a3a2c7ae412995ca17dc828411b800a103c1fe814722920bdc01d802d0f4e24a45e8895b12422e945e29149028e048c5718e8b00120e5c42a8ad10dfe16a407a811a82471e9c49488e5123e2df44908ba5170224ac35a8a9515ca01841cb85f71a82358470c8f73040e063c346868f0d0e0a142bd85850f9e1e4c21a82c1058a07c208dc755152d04662748548804f0ea435a8a7f05fe1e9c490891f174a31cc4ea4003804e1ad474a8a7d1f3e0bfc1f589e5000615fc08c40ef8a660aec2b140e18fb6006635a87c480132b8c003c5e7161900168638009000a001c53580e1003236cc46a82fd0a7503860028a6b000e296c401896301c2297c27e87a71242247c7218ba516fa0f848aa843c81c30024002800714d61b3c52e86d11476296c58f8beb0bfa3f9439d8a1f0f9e2dfc4004007800e431a022c2ab07b6402a003c803000e00640028a6b0b6a33fc004402787de3c0a003c0ef004e03840028a6b14be287c3d3891f16fa2eec4948bd100aa2cd44908ba51702258c004823f000e192434d840f19fe295c61f8d1301ae01dc13a885b008a29742408033064e088c0f68822808b00145358c3f1776344c1378847101a035c2548045021e40b40e340e180120b0c002800701c20892086c207031103de816843c804f009c00480070e6614ea031c18d00c503be2da8026800f200c0028a6b000e006419e80090da2294a003c007081e1e9c0b08a62811f184c53b4007811e001c07780192076167a077c7a7011e001448f8b7d06a603bc00482c3011e001420a8beb09321cec35687cf0f9a0b641ed8617021a0df438b84d11112067c07b410d8932322c61a85a881df002404780050bfa0d4a047c0050012023c19e8019163e233c311408f80120014161821314c629ac52b80ef0f4e248448f8b81174a2df459a8edb187e14ec53180051ac6287c5358963011e1e4c180830318ee2a3c388865881df001453585fd0a75032e76d82851bee081a047cb5f17d6085c39d83270f9a02160668b0680f300d413b8b6c809b16ac1e740358fba2cf40084027800a29aa009c6311be500263de8005a18e001400980190be20022009c0130012001400c816d1476009c80a90c6804f001400c8009002602141614013800a004c0b890c68027431c0028009003233fc2cf833d000e29643748b99183e1d5c89f4009a18e004c0028019067a299c004859f11aa0bdc3f282c308ce0c3c5348035004e25741ed84410876265c0eb83d7082226aa013c005067a006446a859f05ee1f94187880312861af452e84110dfe27744cb89d903ae0f446df40098012299c00980050032009c6d982c3021a268a013ca670026009c2de403587ee114a013c7e505ee001400c8215165207645ff8dbe8027431c53389a3000a0024533801314be298c641880312c605c420784fd0a4617dc09b881707ea42b4640401393461ad4531800502e2103c2548a5f1906200c4b18005067a1da427e8e410bee04dc35f8d0307ea28ec4ba8c8f0b2e165472685eb016e033434f8e4f0ca100268638009000a006419e801309ba167c53382c3134615a42d584110076095c34a84c0802725bc00c4009a18e001400c831702e2103c1618685006a004c4b1880314c6299c50f88eb0c3604dc35e8d03157e15cc78385cb0b0a041c05c84f708920024327846d0cfe237c44e85910321004e002833d00320b0c01a859f02e20bdc03c801300960a3486e8ad10b42168c07a8f468027001400c81710b3e013419e82f700f200ec01380f501e6004c272852080f3089c86d4027804e2b442d4404d87ee0eca01dc491092a36fc8304035800a05c400c826314ce1bbc21689a2804f05c400c803b14b1004e2488d74800b431c0028013009a07ac52f8fe50f51001620780270702013401a869b03d61da4863857314be1e9c4b186291242247c44b8b7d00aa259438d880f132222347708d5f000a015c18f8284804f004c02680350d3607ac3b490c719e215cc3d38a5f1242247c314871b174a1b6c7b588028027013401a81eb0026009c03c8a5f011e0dfc863913d0f52247c1ed80551759023e5f88b1d1392076a03cc027002600d402681eb01fe023c8638769227a248448f8b7d00aa01e43e38f251a7a357a047cbf1163a0d944e48d1e804f004c02681eb120a023c02680cb002600d40f58b1d143611fc00f80ef004e431a077c891096a1f1a065c04d002600d40f580cb011e2412065cbf106ca424c4b640bf8f521f1a047c94512862f145d2808f227a1722047c5ed1f8d004e02682c3006a07ac00987e502da021404781d107fe02fc16e80cb023603bc2e382a50ace145c337859d035a101a08dc1d10fca382c3f581a90771032e05f804d0586004c01a808502da07ac110801f218e0754013c573004e45ec50f40bf8586004c01a804d0fca021404783ff02da01242b4811b017e068c0a984070da627b46858e91077102fe00982c3006a01340f58221017e056c00f90c71006009e2b980cb004e297c53487970f5216dc163843c8197297c2f690b2817f07ac1618013006a01343f28085011e05b402483ff13ba02441b482f500da11d44c2847f0d4a0cec06690c70ae6303c52f408f92da317c77a86a705ba004424e8543189a) (ReplayFast.packedGroup 6 0x516002864900060dcc48c8639003e05142f186070c06272c05b8c8f019d051600285dd0bb202c40a284e3139505fe3d3892917a2256c48f8b7d0d6205fc0be41ed800a000c67f87a1024a242a0bcc005024a00b40b8c0b91215049609282230dfe1e9c6b98921174a1ed40bc8cad017205c410d4179824a088c37f800302f21e9c48f8b3503da35cc48a861f1bfa14242e9417984461bfc7be800502f215a409281ed0426000c11182b90b7207c437f861f0e32089c2f682210f69089e4c48a190c2e2162111c0050006084c09281790c221e9c49082230f4205c65d282bd003e05c46004223800a0494001821302f218441b381f18f420af40f8422192622df44c886f883e31e9c6b98921195a2e940f887b48427049410986ff04461e9c6b98921195a2e943da80b90441089600285690b721e841b78047225a132c28c87368447001410986ff024a07b430f81790ed2000c34d86d91bfa262469d8b770f4e35cc68c891f122a2cd42e982c50a6a14e2109c005024a1e8410982bd0f4e35cc4908cad174a3004110c5ed04370494001817906ce07c2103c0050ad216e41b7804717f2368c4e18493040e0304219421382f215a41058002841f1c6c2f690728417309c17987510dee27fc749420792da2fa400841ed800a1e84092800302f21e9c4908ba516e207b415e8c011ae608162f68cad03e335cc0b787a712422e044a6891f16fa23f45d281f1188a0eac55080130ae21ff4446874904ce1a020f8cb7d15122a345498d111e2a06820f6c1c70ea206042f687b50dfe183a0c0ce93046a278c6fd8493007a071c31c814f0c22177405a81811311071e8888004824b00143d08005000605e409280170f4e24845d281c7034a0af442a8d730bc60e8c0ea804903d617b40ed41eb92da3afc691886705de0bd403680110a3212fa0edc7e503a218e43f541d5800a1a245b59056838f1f943a8831304a602420d2c05b0e6a21f2092c179000602e400287e506ae064415e8d730746278c1ff812482f300140bc81a5038e1e8408ac7a712422e9406f86ff123e2df40ea892b1012187c1c980030d661d443c282df1376369408a41d59f6626ea0d2c00502f20e4c00187a712422e9406f86ff034a1d4450d8ef50f0a267417c41c7800a05e40018dfd0f4e24845d281a58f421aca0bcc0050006103c0d280170f4e247c4948b7d166a01545e8895b038e05e40be80b902ff1e9c0bf80f7011f023c53d41c7800a000c0d280171bfa1e84069c7a7123e2cd44908ba50006215415e88c71fe20a740c580d3076906963d38921174a02e40d1c0050322279c0c6852310aa0af42f18f6b19fe01244e189e113da41b42ee4191800a0d5c3698dfb065a278c249803d13c10636002835703071b4c24c8b1f030501c66fe8070831731dc5164183800a30b4588417f8f4e247c59a8b7d12422e945638ac914ee24440308d611ee635041f58ed3040e2c0a0beca2d14422d94514417994463ecc5388a8d0f9a327c6a3873b08fe2e4c2c9405380a62ba20b8cc4509f505b61d687ba800700143d08002824700143f2835700d2075c30389b10cca36fa08dc96703362a0a05cc7a10009000e070800302362bbc35d87a71f16260c5498aa71242247c49580b9174a2df44048f5d188a25745aa85070ff5046e00186b5130e2a545548fbb07521e9c5e18d73123e24ac05c87b316fa2024226841c81730f7c1e1400381c2001400180b902362bbc5498ac9130629f415986bf0d76292c57982f70fca03dc517801720aa2f741548f170c06159c30b86c0823702e400186b5152a29fc56580db05fe0fac3d388230d86247c33a831c81ef1e9c59b8f90819f05b453b40b9800a103c001835701722bbc5498ac913061e9c30982a90ae2248448f8ae31c822e945be8d011e5a004c21e864705160eac3cb8af316da1edc5788b2b0dfe033c4d8806d1b7e18dc33e40cf8fca2db427186f50a3a1d5448984790c7207447a187ea817300141ab840f0006007c35a898715961e9c81786130ae2248448f8ae5174a2df44b280611a02004c1e6843d0c8e1ea43e887cf0e922bec30b8af90fca2cac37d866d0cfa07445d94027958e26cc07b40038236163c07080030c3e009c5778aa7152629f41d482ff01721e9c4908857031502e65538c4301b9009e08d80e10006187c88086b514fe2aa40a38a132292048c2d58569004e192455483a90b1e18d40b68931111e4144185841e8007046c2c780cf0c9202e45778a93130629f43d38921123e2df459a800302db0fac17f8b7d166a05b44db40b9819e192408d858f0d6a261c54a87a71242247c5c08ba502e2018405c819b04f105c654a8a7f07d60bfc5be8b351f3605b67698bbf02d9059e0328c7d1e0d033e207811b0f4e248448f892917022e945be8b3511ca05c45778ae31526260c53e8f9f1d163cb46b186bb02220bfc4f2829d0e8a1ee40b384c3019d05c635a8123930e048a0b6ceed0ac5046e08d80e082c31ad43ed415b874e05840ce86071311046e08d815b02e22bbc5538a9307521aec0b68af282e3056c08d86b5152a2aa41d4814702db45241248c5a82c316ac0de8679079e1d5424a849104f603ca0adc11b0177051c5a8914907fa0a7c51540b98ae617b4783898b017202ea0a9c00516561f941ab84af029b1bfc15e87550f11))))) (q (q (q (ReplayFast.packedGroup 6 0x159c5cb8e0a809b02fc01c8003067a0134109c0050f424522026c0050c6a083c3f2804d053e408c208865f0ee62db2107c005169a3242102c12309b605de00289cb0162177208cc0050fca1bec59e40bf800a00e43d080ba8073001401c87a1017e02bc00240bf83da000a01cc039011b02e45a84039800a00e404687a10232103c00191530c36179c3f98137085e016c68183f51dc2040c783408d800a1e845a880050f42454c00287a12292001401c87a10232000c19e852302ee10bc05f84e3011902fe31080bf126e24ec68183f511ca17dc450408d80d61c74046837482ef001401c87a10232000c19e852305ee2f7410780bf126224ec5be88e502ee116c61c84c10a96157c6df8205087105de17b82130bc624b430a81770e6e12ec30b848e8427001402185d913da185c667420f841e13ac274800507fa02345fe89e0841f0014046820f008617644f689cd13c1083e1fe892d0c2a05dc14084bb08561bf2102c1b30ca619543108e7c8233001401691488073001401c80030f4204640f641f194f60d2451641ed80b60d2442f4119800a1e8401c80af802e452201cc005015e00e2083ca4906a228b2057c005003e000c3d09149000a0ff40c687a105ee0cf405785ed22a6041c49182bd10aa24c45be8885173e186c1c6860c820f046437f83d9020d063600290d313c104662af87530f0d041e00286ff131234e41e5893b11ca2e7c30d83db0c9e06cc3c040af800a0a6401d84a90f420ff419e8ad10b5203d4008851f0abe022c057873b0a82041c498809710a9041e8a98923017e24dc6818bab000a2d4c4788b7d0b1e35843e783db07da0e144d3902904ea226c22282171152122c3518af918ce0e2c134844b108902be002808b05ee1e1c2a488670a1e13944e59065015d03de3c98307060a3e546e38585020e119445e8524817f17dc42a408b8ea6046202dca310d6a28ba001c0050f42022c00187df0d861f12001c0050f42022c3e281e3011602fc44887692216000c07b8573031a1ea43e38dfd1372265402d86171ba103de04587c50ed2442c001869b03da0d9c4d087a7123e2df459a81f110260bfc73680f683e3071c43941ed811602fc405910b00061e9c48f8b7d107e373439d8beb123902fe04587c5017e078e36487c882031b243e240bf81161f143b4910b000604040c681e3115e069405f41e399fe1b2c3df418d8ae61f143ec861b0bca1e9c5bb82ad12422e7c33a8897071a2262080c10106260d9c4ca87c710460bfc4098cff10e504063e287d90f4e248448f892916fa23946b0810110260ed42c3410196fa1f6420787c50ed220dc18b8191132a06343e3891d02022fba0d8c5730c3617943d386dd055905fe0c783cd15bd05b62b8843c811702e4045408f8be605b2045c08b011e188a063c00506ae0cdc5cd85a907fe2c3a047c08f0116031c5c282bd174a1edc89183a90ec5031e04580c701a9050667b8330818f023c15e8f7d000a000c1b5808f057a022c0a087a71ae624841d18ba519fe21542f181450fca32440ed8cf90096031a0a0c00505ee000c1b5808f057a022c2a687a71ae624841d18ba510aa05040a2ce8b0d9240320a0c7e51922415c67c804b03a2031e7ac8a10811f05140a0808f0db2000c34d8769018e1e9c490891f174a083a063c08b01aa000c0a0808f0db2286c505861f185a00440c287a71242247c5d28b7d177e15cc2f680651ed625cc7ae89150d16031a0a2c08b0c4505060458623011e0514001808b024a035208ac00513121d445058c2d19b241fc00880c30281023e04586230116023c06a407d800a239c47d823500fa03047b0408f811e000c3a8808b1436101408d81150f4e247c5be89bb0c2e2f5a08fc75117ad046e3a886a720fe282c66c8cc515a203c40a785a3036202d42ee811f0cc2078a047c08b01aa001408d808b00061d441b58a1b05ee2e445ee87a712422e9409286ff0e3e1ed4047804b171227fc2518b58811f00142f1808b0f4e247c59a8b7d05ee103c0018c4b011e12c446341258ea2178208dc08b0006034c06a40f785fe1862069c751141633646fd907f15a23314078814f016a12ec3d189f0811700143d0812501ee022c15e80d30f4e24845d29083040a3caa069c08b02fe03dc09280d307421acc4988b7d0be9034e045817f000617f406940cf872e14fa045c0f7024a1e9c4908ba5210617b409287a7019e022c48540cf824a03dc3d38921174a07c462282cc8117049466886ff023605fc07b85c30006248448f8b81174a253484185e302f2192406780050b72011c1b7808b025e1bdc0e7875c8237000c0bf8125093207b408d87a683db000c0bf81251216066e2fe837282ff049400181c7121505e62fb8052828b1bfc7be40f7800a05143d38921174a03dc2f687a110a903de002814502f2103c0f687a1024a1e9c4948bd112b6247c4908ba501a605fc32480f681a7000c1b380d2828b05e409280030d361b640f681450f4e24a45e8895b0436065448f80550336084a10dc005024a000c24c87a10237247c59a8b7d12422e94001821b17ca046a10dccd11ed5084e5118a710b622a320a2c0050f4204940a2890a81ef07c4067cb7d019e004c07b8bbb0c8d03de51a80f715050516092800302f21e9c48f8921170207b42078373028a05fa0f8c12522ad) (q (ReplayFast.packedGroup 6 0x1f94034810700ce012c089878b0f1a25b4022851b03a20b747054067800a02e420981d508221a241d18bdd0a361cec4b687b700ce076a034c0050fca0bdc016821519222f742b38d57213625b40d786c08053006405c8003003e01f4051810100523d440f885f700d221543da86ff024901a6001893712620fd45be860b0d9205f41a48a74805301f400f80190172028c08082f700060cf42df80c3057a00a439d896d00d20f6c66983a313d624c45be806f224501a60a2900a8053006405c80a300060cf403e801f0b7e030c08082bd05ee01b4034850f0a3601ac0e680290256033471581ab035a25dc66985db07463dac69a8937131a448c1f583f51c6629da035c06d003202e40518003067a01f400f85bf018601a428d850f05ee355c0439171005201aa043c00500da006405c80a300060cf403e801f0b7e030c08082bd00d2146c28782f71aae02d4060806b019a38ac4bb80431ed624dc498898d22460fd45be8979136e29da035c005025604b421b831504a21aa2034c06d05ee00643c385130a96021c05187f100060cf405a807d003e16fc061806b050e01a405c8101057a02240e68029025638ac83689770bb617b47b5893b1bce2632014c101057a02dc0148154818b00140608ca3025502260088645045a3b6485083db189a20144bb85db11b61f42036c005003202e403e801f01460404001833d0b7e030c15e80b517ba01b4433873713961854104912d016e03f408e822d0f02103425181af034e00a42ed406d800a2f7417b87870ad602247ac8289182a074c820806c8187001417b8125131203140e98cb70256445c8b740679116019a051c005003202e400f807d00060cf425480170a46028c3a880c28147000c03e81f1020e17dc7a88769057a215449b89311276340c1fa8b7d11ca253430580a302fa19d41a480f719ca29da061c0ed0186124c6fd40c3800a0bdc5c88bdd016a1a9c74984bd04a21e1c18a80c3131103b600282f717222f7405c8b89084e44b44e189ff002201b40e4832101da124c37b847b0efe132a076c4c90efe1df2046c7790009007e00287a1000a000c03e801f1a8a005c06a401f800a0064001833d01720bdc046801f0fca06940258113084e097c3c5878d10fa1d444b68867135e41e200fc00300fa0234083801901720cf405a82f7003e012c2ac8427051a30b400880ed195e03c2076c28d11121694568849f198a00a40d49174810f1d5c2ad8786803f01f40468019000a000c6fe8499020e02e47a8833d016a0bdc04380cd065a03b40d580f1033e41fc65b8c1516be1cec08b83a3042e11bc4f59135126e24e4266887512022d5c00f83a51501021e0438888820f204c1a487f4810f185c6fe8499057a021c0768641064a0422076c96d122d021e6fe82bd010e1d5c2af863f20fe1e1c64e8867016e0562046c01900fa000c19e80bf011a03a60758c0709bd0236002802d00060cf405a80b9011a040205ac00504523e72046c00501720bdc0168559185a33b4046849f20fe16a439d861702121902046c005005a030405a8133034e053c6698f6b074624dc4988d0310fe187468d878e80fb00143d08003011a0cf400c916b00fa287409480d5000a0cf42b485b9065a278c3698953039e03a40d783db025619a406085e309261a9c6fd873b13ae402a03ec0050f4201f4001808d067a00648b58129172a00bc1a682ea80fb0014046801900060cf40638a1d1bd20b5c28a8d0701da2ea403e40c78afa0012046c0050f420064001833d020e003c67f808d099e012406a803d800a06440f5808707fe27844d8803d08de124c4c2400f800a003c3ab84a10c763234063814101e613644d84107800a1e8400c8cff020e1efc36587c4820304043e441078032083c67f8003011a041c0988523009203540028cff0346270c49b89e107ea03343659098811b006467f808c841f0064001833d001e021c45b408d93ce035201ccb1f05ee153200cc005007200643d0808c83db202c1a18812811b000c3bd834310bd006600c808c8037185c50c4019800a00e4001801900361ad43d081768033001400c82bf042505de517834f154d006e518834f1551006601c80030032006c094c80b069a1efa00dc0030072006400d8b95005e0d3435f8aa8805f29046028a48803700140018a1d005e0b5c473801b0a2a341c7854019800a006400280390252001401c87a10006452487c805a82531e84094893712620fd45be8f77027a2b945658c05155104f635a869f21e5016e3bd834f00b500e6002803900331f6c3d08018807300e4046413194960d4451740af800a2cac3f281d91be20134336860316da2f7417a8c4a809b18dc5304039800a000c3d0803903da001401c87a1015d01160028bdd20b6415c7ac82db08a900e60268039008a00143d082f702a64524691873b02621ad44518ac88263228c565404580720014001833d0f420bdc0a991490fca1a24208873b0262178c0224131800a1a2439d8411027a1f940a6850f026233e46df8637040904c61d187b712622df409887cc829b0014091905b02ee18dc6df413d800a0bdc0ec8c91027a180c5ee404d811a001401c8003067a1e8402691490bda0bdc3f285690d120a7c208814d0e760424805861707b60aac81140bf800a16bc0ec82151922083c0d7840d17ba) (ReplayFast.packedGroup 6 0x8c00680a10f6a24dc5e282248143008c74586c311c50036011800304421bfc45a805302ea00340c2815102f20284059864101d62ed423e84bb0c12138c0cf861511861fba050c083002e008c050822580fa1e9a050c083002e248448f89291256015c5c08b7d166a23944048c051c32028453b40838172020c011890a82eb1bfc0ba88b48107088400b802301720bf404142239e8a0302110c0b90046051a050c0ff06860f943e780a105e100162fc80048437129c00242158df6001204cc0990009084e4bd8004841f33e4002411382260012104cb2b0009081e483800484073b8c00241ed936200120f1c2bf000903060608004805b00b400241d393960012073c0e70009073687d8004839344b400241b79a7600120d8d081000906be82b8004835b368c00241ab998600120d4cbdd000906866638004833f1e640024197878200120c3cc15000905f6190800482c30d5c0024159966600120abc315000905561df800482830edc002413d87920012098c209000904ae101800482530dac002411d86b2001208bc35b000904061b7800481d30db400240e596fa2b2c57c857112ca0392067cb6d01d1008e05c802310e6008c06a80cf0046045c0808017162a2d442f680fd164d045e06780230202005c58a87a712422e945a882b9022e1ed442a86ff0c21045e00b8b150f4e24845c0894d123e2df45d280030bc603a415e8d73022e036e5be8b150d96290451e8a4f148a3c5406d4117954e29f45648af1075e036e06d81a0820f2df45408a77217234443d240e981d20012080c0030046028c5a840fd8dfe184415e407983860b4c03c839e81d3070c08040a381460012067c02301aa005c1c9802301d22c545a882c9019d03a6002800316a2028e4f1840312a100be0178a4480af1004552402380461f140f180570046041c3e2405780461f643e28057002e03a40f689a91b35008e02b80a30ed2005c07f80890f2215cc2f687a7170e24840118278814703f402b80050ad216e402384cb08be01ac15f80170bda398c5c08921014503f608b80fd00ae005c3b48791131a06c41cb4117811203f602b80fd002e12a43b480ff0ae6037435a80df0bfa047430d8117057a3df414b8f231326232c4a184d312be271208bc7690ea2045a08ec97f154a2b1c53d82790c52250c3fc41178db2186c231813f02ae232c4a18aa1032e29ca06ecaa715c6186c06e40df8d6a2b945548a7f01be186c1a186d908c503f602b801709521da407f8317134a43e43f98279085e232c4a185730f82213c314880f168a0b1c09e823c80af015c3e280fd03c6041e035816081fb078c3ec80171016000c07f80e903da26a440987a71242247c4958b8116fa2cd42c388090ff2358c5f787cf177e17f430b80a111ae0bc40e1867681d326940b0405780ae03a407e8003020e0af400b87630f22452415787a71ae6248448f83b1075e2e045d28b7d00aa253442a85ff031e04543648fdf15e229f456486310ae2120c4fc411596fa29d45598abd1a2642e44fc4107800a410c0e18b6d0203010c01a84e3112503f6002805706de011c03585b90ad22fe489684cb08ae2db461c80f71382176207bc6350bb103a60028057057e022202bc01700ae03a4076c0ed0f220514078c7a7174e2152076c3930f2205148a487a706c6335c49040e980ae0226002836f22d6452202bc00501120dbc023912d002e0e4c001838100520af406f85fd084e368c1418e5b074627ac6b9893712621ec468183f516fa27144b08fdf0fa222344a6857107ba42e44078c0500ad037e0618855126e2f14051c8690ef500a600280030386028c00181c300520e7c169839b1782102c25d81ab0de613ac378808d0849028e13f88c30f321c7432d4089802e43e40e3913b085e030c1c9808901462152061ce8b0d6a229a051c93116fa454c60281b68113000c0e1802907360f6c20180110eaa157c27487830976010c37f8617115900a6002800307461e642b2800303861c7427189250f0612ec2f1873b0c2e32ea00bc0050f42005c4858005002e00b43114017805203540028017005300140168101000a000c1db836d192200b40a2898d229200a42b9808710aa061c4984087800a15cc00183b7024a061c37f89311ed500a60028003076e0bdc2b6802d06da32448a4896d021602d44c681450a6e1ed449b89311276340c1fa88e51756007c0148e991572333487940298d9229d482f83dd1565007e002907f01d203045894017802e279c5a84019800a0edc3cf40038172006448580050f42000c014801f054600642888f99069e401a00fc0050f42000c014801f003201f64da80e30d863ba200fc0050052006400f87a105fa188a014c0050f4200a400c890a80df01342ee406d8eb613a449a40298032000c014806d1b5602e43618f5080db001400c802d0172188a014ccff003f00143d08147003300143d08003003e01f400c8029162a0a8c3c8806b800a34ec1038989044900a6002800300fa007c00c80290f421e42033c00520fe3364060806707aa355c6bc831480cf019c3c5878305e6045439b406789fe15aa014c00500062c540f682a3067a17f43d080470f62109c6d1912d13760a044a18ba501be274c359401f800a007c03e80031a8a005c3d080d4803f001400f807d0032000c19e82f70052))) (q (ReplayFast.packedGroup 6 0x2c40d880c90926209c87840278042188c004800d038e038c26a8921123e2e045d28b7d00aa00a403e80271ed617b4731868d014214b406e4027923e01545be8921174a003400481c7000605e4010819b004e018c30b83bd0bc6180c5b687b5033e033c13b81310dfe3e1c72d40638ff243a2014c0030702103c0148f070bda2d9c03287b51cc605ac03c40298012000c0598174804302e4004807b004200a40e3805b801a0a8c2f680f08053008403d800d00121da450d82a3224a24845c080291bfa1d8c05d8d090bda01b45968e6280531b643b480090d360034892891f0e360154151812f145234240368096804301ec0068009000600a415e80210ec602ec1a7880101e235cc49485e3028a17fc30083af17a205744ad818f00b602ec400891f16fa24845d28107022a0f9436487cf15e2037c564405b80061cc4004402180520af403d800d001208fc25481c7054644940788d731242247c49485e3074605bc5d28bd112b6016c04386490bfe02d41d7805d031e008446e800d12b62cd45be810707ca1fe43e78bbf01c2018c31981c504dd03865198a2901bf344428140b5801a0a8c07885ff224a24a45e8895b124223f415e8d7302de002434d800307022a9c5128a7315422aac2ba80d70ae219d414882d1181e255c15840958602437a043c00d054644944948bd112b6247c02a8b7d12422e946b98ff112e2062c73e805716f6344406b83af136639143d2405b8012071c001849900b6054426f402980f600240018053143603b41c9802880f70024001810b00f602342f6808701e202ec0068f510692221a043c5ed0012000c35580871319023617b8129001a012c12f81c90012462405a800302820234800828315fa0324101896d17f643fa046c00d0252000c004804b171202d408581410032070c092824b02b20e7c4c490bd0de203ec48d845d011901ee001800902160504207800d03aa037c2f6807b10aa03c449886df03e101ee2f685730012003400183811bfa024c0f886df0c36230449888df0c9e01ec78380650e7a1ed2049c7a7012a247c02a809281bf000c004832d141633bc008815102b1030e48f805512422e940048003003205d205dc00d145e1b245134097801a0a8c3eb89ef098d016e169839b17821772004c0b90012016c0708a132292051c00687a71242247c4948ba516fa01545e8895b012e01b415e88551ed635cc2f1819d085e15c485c880f01761ad45788aa7075e1e9205dc0e10012016c3d3891f16fa025c0a38921174a284c03688550bc6452400682bd1ed60674217857100aa203c4948bd112b60394554406d801a1e9c4948bd112b624845d28b8100061b6402985ed04f2398c0328f6b00da1414346829b0ff5025e006800900b603843d3892917a2256c4908ba51702284c061885518b61ed436c8097053610bc8178c99205a1a343fd40978012016c0708b51142645240a380c307261e9c4908ba50f6a1bfc04b802901be037204bc003023a05a40f0875511a60042004cb51028e0bdc001814101c2452400482bd017610bc0ca814b0fca348c107873b07b633bc2a38541142e025c80540bb80122d4400181412292051c05d814b0fca083c0908cee8297038400680c310aa2e9c10940bb96a204a40018141028e00340cb83f702d202ec0ee81868013103c0708b51028e003400183810112030c004842f032a084c4908b81174a32643dc87b50a0a07e2004c00d01c2000c5a881470112030c0a0840f0032177c2b9821312422f145c08ba50b16398c7b5868d0011016e006805a81970d3c51a40a78e76085c3574027801a24a45e8895b11ca247c02a8b7d12422e945c08bc51bca015c8aa8e43004e3b6c4ac80a7037e032a067c19f07360e640a5903080f31414270406d8ae617ba029c0cf02aa01e201ac053043600d41528b6d00da33ba044c7e500a605040948088844f0f6c0d089a8844b05940f5417b82f61c82037c2d300dd08862f1897111c6142c74541b3801a000c6858d5902c202c404e8156832b000c0a0800d02c22042059c0530436267c059417982560c6a0bac003001a014c10d86ff0f6a178c2fb864b006a26cc30b8e7d1336327c51641719dde1b920aec63501ee1f7488a896d19b22e3a097c00d144a29cc2d88aa081d705443f190a10466124c0644093801a36bc2dd408982fa0bdc09381d713122252029c3f904fa080a011c62d07e61f42006c023001a005e05c898e801b02e400680530112005c011809280a702e4006808904421a6c0298017004622d403e86d90f4e0654361891f16fa0282006c221001a008c00b80b9022e242c29e862281432b243148fde8113008c0b8800d0442005c0118003020202e4044862300fa16e402387a7035a248448f8ba516fa02843da85e301d61b0c0b18fdf0c2e0ef2075c0230442000c08080b90c46011c00b85c3001a014c04485b900fa1e9c4908ba501421ed42f1812f036618043db8b81129a24ac404891f16fa038c55687ab159e0ebc21187cf057605b2050c6ff116a05d43b78151210a0572044c221020202e400680170a7a0222041c0b9028d014e05c80a0801b02e40068083002e008c029809380fa3df2029c023001a028404182210d36005c0018381116a014c36c80e300fa1e9c0498194814308842fe80230c45003605c8083002e) (q (ReplayFast.packedGroup 6 0x178c5b687ed0e3e04c4179873b0e961d3412a856f0ac608ac4d381850811016e0ad863501ee0a542ee84eb0292262202bc003001200640f281df000e01542a78bcd002e056c7378e290dfe0d1a02ac0090006153c5e683a90ce6291c2f6857300ca0c1c18287ed1c5224dc3a5874d0c5a340c6ec804e8063000c004800d0032001c2a78bcd07be0ea40f281df0ce60154172857100ae00dc41480310eda24c4318862f1106251462283e1071e34643d982c10509015e00181df03c62baa02ac00300120064003854f179a0ea40f281df0ce610642d78037148e18d457580458ad22fe402384cb08ae00ee61c8c250bb1006600180070a9e2f3407c801780060024557800b1e91001e00181df03ca005c00380191536000c0a087e503ca0224594820f001608341ed83f719de13cc01d812105ca18a44f987d48077000c5754019800607940ef8a9b0006003400480170ae617b45e680070fca07940ef867302520bdc00c82e50c5232ac01d837702a612bc344873b0eaa21742808073091a0c1c18288c112620bec02887bb011e0eac10840198012000c2b985ed0fca077c00c80370076185c02a86890822408c28d804480ab000c84e83768077000c2b981df0ce61d6439d868915d5006600182f702521f940ef84af07fa28ac5754007801200340018017081e077c2aa80070702050436f88c1126231dc7b9871502cd001e001800903be005c2aa85e70c36009c36c81e5179a15cc018800700761702003c003001a0024207855500860ddc2b9861b0bce077c3398769005a001c436820d1a06214400c81351e0e398c183830508ca290c17d83fd0e2a22cc0c68f230a3e135a021c003001200340ef89bd1a06001a01dc0030e49009e00180090a02002c3af40198006002400685550c36179c0ef867305ca15e40038e4107ea21446ae879518a20c1424382a1061a22e41c2855318f62fba00bc00303ca077c00b80191536000c02981410fca077c0f2812905ee06bc594820f1fda075c677804d0d6e0ddc2088c191032176430181d28033000c0f281df1536000c5e6801909e60fac01b81e503be19cc11f80270a022abc005803b05ca1db42b888ff128a20a420b8d210dca23a4132826904ce18bc3cd88531136080477786908077000c00c801703ca077c57586350fca1a2481186030089009e0018129003200dc27980170fca07940ef8673042a009c1728571007608340ed80d70eaa2194344848506ed00ee001802d15d5009e3f28129042a02fc31a80f70232177427585308033000c00b81e503be2a6c0018161015e077c00c86b706ee1044013814d0a1e00ec50189ed008500ee3f2816105ee12bc057804d040a0042013c4110d121f940b082f7095e02bc10481230c060aac02f81d3121e06bc4a08c250cc2130200cc00303be050c5754017801a000c00481df03ca155400b85f7004e250c1848ba505ca006442a40278006050401381c30032056460682e4804f000c00481e50a022abc005885512ba24e41ed890119ce0e6200bc00303ca077c3b48bcd002e13cc01b8029004e2a6a014c0030e55009e0018009001a15542fb81df0ce612a4016820d005225144a189491a0621d44288ba511ca340463b8f7300c2009c02e868d086a22fc2c6821d0b661492014c003001217dc1f581df1ac204443e7874d0d42093413788bf004e24dc49d8d0310ea23944f283a5020604142c6846b0a49009e001800903be3dcc010c003001200340ef8d0100c2063a00bc00303ca077c54d8003179a077c0f28aeb0006003400485550bee103c0f281df0ce600b4106801705ca24242b88309026e21443e88c7f0706195a00bc003001212a40b0855503ca077c339858f00760ff4568818d0a3e157c0458501155e002c42a875f201624dc31383db07da23d44d38c2f049a111410b88ab072100360018b8a80131724001c021002e02e40108027001a1fd4405834f0012000c43987c5044e1b243e4802900aa1ea416a87c680ab00a40108027001221cc3e286c90f92071c4098227101600343fa83670f8e268440080d7123e2df459a80550f9e029c121402f8e7641a2014c0270012008443987c50d921f240e38227047e00343fa880b069e1da44df89ad0fb237f43d38831123e24ac5be880915c21d9413840278172009c0108003001205042078769001a1fd441b838110e61f14294810b0d920d243e481d50fb2253c03a809a804f02e4001800902820084006838110e61f14294810b011a07544a7891f05ce161a010c0b900420354254890b0012003401382bd005228741cb8d730f4e03c429f8921123e178c0b785ed06ce2e045d28b7d129a00bc05a80db075e2b24578876502d900be00480030fba278a014c021001a002401382bd01aa242c0248003005235141cb80f10bda089429f4029800605040d9402780421f9c06a890b001200346fe8027143a01b43d3802f1252015c36588e51d163a6444f402780420034004890b01aa37f43f3840f032a351403687a70126030a010c0b9004200240068623004e0af40148063038e35cc07887a700b605bc2fb891f12522df45e8816312b61b0c5808aad15d20ebc3b2836702da2b3a031c00d02ee1b0c0658aac805300840068009004e188c001814102161354490891f174a23f45be88550bc617b411087dd00de) (ReplayFast.packedGroup 6 0x7c10681c10caa152c65986250c2e3de449e88090a02126401c8049130200ec26240398006153c0038769047e071c279873f08360a8c4fc874904e100c600480030aaa17dc1728909184206e200fc0090006003c2a780f90aaa17dc42a893116fa0e4c0ef8007057203441bb841b0d9a1cec2e08cd90202007c033400f8006077c0188039008a003c1bb804b15b61f94003812905ee044c0e4878b16da076c4b6400f80060114106803905ca15c4018800f09e6001c189882d00aa1704024834503d605945e68037147d015601880070626011401c81d50d12104409e896d12fa076a022c003007200c40ef800701d201a42e08ac101d215a48138081172e013201cc0030062001c0d28377007200f64aa85c08073001c0d28039009618d43f2812905ee044c0e4878d0f162db44b681d10ed500e631a87e501d207642d790030cd6159c5b681a905ea40aa018c0030012003420785550bee00c43f4803905ca242464c8d03026d00e6001803106ee077c56d8009000600c401c804b0fd215540ef800702520bdc2d380d304be31dc41681fb164900e600180090aaa00c43f485f7001e13cc20780ff007217541724039800603fc018837703be2b6c00480030b1e155401885f7001e13cc2078007047e169c0698c770a0220b41738937126224ec5e6803710ea2df447283eb166233846b18e190a0615dc43d8355062100c60018009001a15542fb800f09e6103c0ef8031041a00e417289091fea0fd409b40398012000c0ef800f0062083400385550bee13cc6fe8855126e24c443a8b7d007217041a2803d05262f3201ec007136e021414e40398012000c00785550bee001c6fe885512622df4279849905ce2f346368b308063000c0068009000e15542fb84f3081e03fc074802d0bfa0b944848571026e1a5c1fa8c8f0b2a02dc23f80270282055c35681f30b59009e00180090ae217dc2798bcd006e27dc5b2400f8006001c0b08027001e02bc67f84cf0b82012401e8722804f000c01383770053077c0038cff15b5009e00480030aaa17dc00381a313ce24dc49d820d11ca009c17289090dc1009e003803900e100660e38006802f000c2aa81b90746002e00485f718ee402c49c83db120207a2003c0b9000607940ef8a9b0012003400180070a9e077c00c82e5001618a42f6802701f2079465583770ad2005c1c08673005221e4792810907460ebc1d8894512861bfc389821f07ea1db444b8c3d10863a2409980ad073604ec0c288f903c6102a014c0030012077c00c82e5001617b40f285d10d3e357a005c00303ca077c54d800303ca077c00380190a9e005c0148501155e002c01882e50ae219cc022820d1076390402b80550509015e00180090ae23904557850103be19cc44d805700ba215449b89391a0624040b88c9880bb002400685ff0655015e0048003155e14042a781df0ce63c541d7893912621ffc4808b7d051e1b946968faf06bd015600482b507ce013402a404580060794003854f002e00a4557801903be002c35b83770a0200c41a085b90c6e0112018c00305ca15c433980a88053000c02980f88033000c0f281df1536000c02b80310032005c00381e500060024006820d0a9e077c33985730bda00a402f84f305461cfc031862d0c56019402e874d20161f3c38a8713128a175c108405d801200342f680650ae609d414287b300ba3daa032c1bb0011018e00485ed0ae61fe4698894512861c546818851174a255c18083e10ce2398a02fc5ab023a06f40f08a2a80af002400180310c92163c00b80070a9e07940ef86730c6a014c02b8501155e002c1ed873f07d20f9c0fb88f3128634b42b1852f17921ae410b85c1023a0cca018c003171a000c00480070a9e15540ef8031000608fc003854f003208342aa81c103ca077c339876900be0a8c39f80f90006002400681e50a022abc0058c8512ba402c0b783af1286252c2fd821911fa202443586e708460adc12e405f8006002400b80070a9e00641068555038207940ef86730ed204740f08ad101f217dc2808aaf0016215401386b7201607dc49c862707ce23844a189010caa1b9427a88708033000c0f281df00322a6a02ec5d7126d016e00487f9027e250a00cc009001a000c00c80ff002e001c0f281df0ce61da420c873f00ae00a402d82790a02250c4ae405b820216bc2b48bf9008e06dc26580e70922262461c82230259015e001800903ca18d40298501155e002c02ac95d03ee250a018c5e70c3603e401340198006077c0f28a9b000600242aa80070a9e077c0f280190e7e03e42fb8aaf0016402a00cc00315e9005e00181e503be2a6c0018bcd000e153c0f281df0ce600c4106805709e6005c0b982e4802f000c00380310a9e2f3400b81e503be015400c8aeb000615a4031819c80af000c00481e503be001c01880550032153c5e6801700ae0b9402d861700be1fa4025805d0bc62ebc5fa8c9880bb047459e85d90bba13ac4f6805d21ba004202fc0030ad2017c031c5e316da1fb438f82f318b1017e08e8b3d0bb2177427589ed00ba0044115833680bb04740d38339029d016e0048003001a0b940f286731b9a39bc71489450e2a1c4c30083f50eda063c7128307060a2ec202bc003023a00c40f281df000e015400c86490a9e2f3400b858f02b6012c04c805700b6)))) (q (q (ReplayFast.packedGroup 6 0x1fa4731801506ee006e68189370f760e8c56d87e5000e04a417b8c9102fa012c0e8811312da1e2a00cc0090006005400081df0aaa006c00c8376803700240018555002a003c27980010bda15cc0ef80071bfa140441687710c1a186c70d893106060c0473d87490e8e2df42698d63009d0056001800903be001c55187510dfe103c00a87e501220ddc2098ada802b000c004800d001e2a8c0ef87130e2a1c1427980010bda15cc003869b0ed2155430d804309720ddc6818dfd05ca009c38d83811262059a007c0090006000400a800f0fd217b43da8f13126d00667b58bf51379003e00a800f00020064004800305ca001c0e3854f0bda1ed449b89311276340c1fa8b7d11ca326422f80310ad21f0c05540198006003c00381c70002388c5b88499041a322c0da86171112260407940158012000c007854f000e2a8c50d80f90b8203f4391400f8006003c0008019002a0dda00cc0030051005600480030bda1ed44988b7d126e0fd40b08007002a0b946af8d3d06e100560b08183000d00463f48e62801f000c0038aa303220ddc50d803c8003002400181df001e153c00f801b041a00ac1728571000213cc39f82a301ae00441bb80150a022abc41680551ec617fc300830306022b6c2b88007047e00bc012401580060ddc01d8ada8023000c006802b05ca006c106800109e6035c00782a30e7e153c00385711076007c0ef801100322f340298501105a3d8c1818301005e005402b8503054225144a3844f1d0500be001873f09e624dc498887507ea2df41948599005e106a012c0030012153c78a8015004a19c44038056803300244998f908023000c004801f0ad2001c00786ff154603f4029820a8003000c00c85c10e46000c004800d0066140400d820d001e153c01580190b820d2c17285711076077c020846b0002004449b8931127a340c5be88091dbe1f3c17189d08023000c004800f0a9e001c00d802b05ca08342b8883b003e00642e0834b006600e45e685690082117c05584970f5e124c55787b707460e6c56e83c68003000c007801f003600ac00c85690082117c055847f03be1194019882d155e14041728571041a153c1f38011126e24e449883f510a224044b285950b321f2c00081ef0dcd01060018009001a003c2a7801b00560b941068571107600642e0834b006600e44168aaf0a020c5c0ef8041008a005449b893d1a06202476f805105c6063a00ac009001a3c541f08015031d011628187cf128a23b468188510d22162405281fd103901060018033105a2abc007801b005600642e0854f041a0b942b8883b03be0f9c0088937126223b468189650d22326414281ff00b900460018009001a0f6c007854f000e006c01582e5041a15c441d80190b820d2c0198039179a2abc28081df1e2a1edc00a85510746147c43b839b15ba02740758237002100e60018009001a2abc280857103be29e41ef8f49126e24e4498893d0e8e340c3838b7d10123b7c028817e8067000c007801f0032170400381df03022b02015c003000e007c0ef836706ee2b6c0018009001e006c01982a30e7e13cc00f800706ce012c2c7820d0c92153c01c8501155e00ac5e6815d0bc62db442a900b02620bcc49b89310e92096443a8b7d0fee085c020402b801221bc0158e6f1e92064c0774039800e014c202811a8067000c00f800706ce0ddc00781df15b6000c00381ab0342031c07a87750f5d006e0018009003e003c2a781df000e1a6c3b480ff00720b942b8801b0fd200cc279873f008a1b643a8805300762f342e0833f00c6098437b86ff10de39bc7a481930c5e0b043a740638012000c2a78bcd075200dc2798527071e0b84441888101b2250c5df40458006002439f84f30ae2153c0ef8501155e20b402a85ff0c02011478a89371262340c4288b7d0b120c0c02b882b01790116001800d09e615c4108818f105e015c4a289431a06255c05e85888077000c00484f305ca001c34d87690db2014c5e68037075200ec37f886f188a39bc7a48193126218bc3a7887f05820e3a01dc0070ea2047c176804c8067000c00d837703be006456d401b8012000c01c82e50ae203fc00f800f0a9e077c003806b01fa00ec279873f003614044168045006601560018009001a20b4280857103be21548058d31126e1d243a38631140900ce0018009067e13cc2e08569000e0b942b886490a9e178c2ff860100aa160c3ee845f08ca02ac24b849300220ad40318033128a250c5d2895705a23c540e5403380060034004873f09e6153c5df8d1100ae09d40c780331d823c52031c1fb06ba08cc04f405580060024006873f09e60b942a785ff0c020154348824103fe091c02e818f1092015c4a2894b10ea20245a0832880af000c2a780df0835015600180090e7e0b942a788e911de2df4404841b177e3444171874900ba0a12022c003001220b45e680371d8229e200dc0030012001c03585b90ad2153c0298611179a262400d8e6e8077000c00480070b72045c05186d313c62f340e780c51e92124c6364039803e0abc003401f8012000c007854f03be001c2aa80f90bee215449b8931127620e45be88e50062007c10681c11966195430b8889019a00e41bb86cd09661704087833d22d60a8a01cc00900061554003800f0a9e03e42fb885512622df449d88e50062) (q (ReplayFast.packedGroup 5 0x2efc0c4813910c2346c1ca83ab04d900760e3800e8037001c0048ea90039004600080110c45006600780030f5e0682008c009001e000c00a81c709e6066c17280190e7e006c0bc801120161f3c2f18945077a0fd430b8ff500420832008c00f000e000c00881c700321cfc00d854f03360b9427981df047e1d0c3a0801f10ea0fd401088f9041a0a8c03b80d70ec202541944021801e000c0e381790a9e066c279804702020084498893b16fa23943fc80310c2e16e41de860316da033c12d90851c6900860048003001e005463b87b50aaa178c3b3401f801200340038937128a0f8478a870f1a26043200dc0070012000c00780010032153c0e3819b05ca13cc0ef8015179a00dc24483a91e9239bc49b89310e76242443a887f0ec20e3c1068261008e04040db86fd0e52243437b81ad09c6030410387388033003c0018009038e066c17284f3002a00b410680d7003200d42aa8ecb18ed0066001800f002200240e384f303360b94016820d01ae12a40ef823f179a00dc2b88019166225144a18d0307ea21445d28e450b321144452805100410066003800305ca15c410680d703be1d0c3a0801910ea0fd442883a511f2206c7c14019800e00240068937128a344c3234015800e0024001870d1161004634d800f8002020a003c001000612aa000c0b90006002400680150a9e003c27980010ed21cfc00382e51d8a1f844a180d704f1001e0048003002a003c39f80010bda001c00c87b5201624dc39d8beb1a06004200cc009000600340038015001e1cfc00c854f09e600042f681df0d361da437f8aa30e0a1c5438987511bfa016c3f4862b0c5a398c4608d0316fa2cd444289370f9e2ebc3dc83e10e9e2f341d1818f056a01fc41e86f50736133411885cf08520a8c6b240198012000c00a854f001e13cc000855501f22abc49f40158012000c00f8015000217b40ef801906ee1fa400d8e628033000c0068009000200641728629003e003c27985ed0ae6077c0038025105a009c10688331fea035c466814111960cbc0ea8b81112e255c0248f07088e17340f5815f10822052013c00900060094416801f0ad2001c000801905ca18a43f2800f0bda03a404085b913be2e5c221897d006e273c0a08126804b00240018007000200641728629003e1f9400784f30bda15cc3a886891a4617041778025041a3fd401f88cb179a225c0bd85cd047204cc3f18cef02b100963f280070ea22e0c074902717ce07b200fc003001200644848555001e0b9400a840f09e600042f6857303be1da450b80430ba20a5c0cc83f11fea23844a180588033002400181df000217b40038019034a) (ReplayFast.packedGroup 4 0x5040e68157009a02c425d8159049e13946774017802200240068015000e000c00d8001105a077c00984f3106a37e41f58943070e402c3808ba511fa13e4795806116b60eb40c782690869004e05c800100220054004800f000e000c009883503be005c00c81a107b63dac50b893105ca2df436287d306ee186c02f85548033000448540178002242c00880150012001c00d8001001e000c009801f106a20b400e854f002e077c0d581a100320f6c31b900b0e02178c26685db13da1b1417e8376803f00040088015001e006c0018009002620b441a801f0b82068400c83db0c7e07dc7a9401f8b8a001a00ec0070006003c0ef801302161b1a009c0b90022000c5e6882d003a00040088003000e0024006801b002a20d41728571070e2eec0098e270c8e24dc49c885112020e2c373401d8002188c007800108c1006e00880030a01004605c8001121602e400086230012000c0078011002a3dac4988b7d00360074279801f0a9e24fc762855505aa0b9200fc009001e000c00a8f6b126e0fd4498801d09e6050401686df041a155439985b105c900760078009000600540d0822f00320f6c6ca8a1705c9006e0018007001a002400881df002a1b645e685730bda3dac49b893116fa21fc00e84f3006e0fac00d8bb7187e2cc44db898b0046))) (q (ReplayFast.packedGroup 2 0x5c5e680050a9e1cfc20d900b0e0225144a184f911da2e9447e8f151e562d6c1d183b104c2086472d8863056a09ac16881e70b021a42002c0011216004400a80030002006c00b8bcd028220d4416800b0aaa188c00780010022050400c8131025607d45b680c9104e124c00286a68033003c0088129005a) (q (ReplayFast.packedGroup 1 0x20d4084862b09e617b480583f10c5a09d47b589391202077c4168a0f13f61832002c0b9000600440008009001a006c00a8007002613cc41a81df105a) (ReplayFast.packedGroup 0 0x5c80010022000c00380150012006c00680050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473943 : (runProg 6 (evenMask 217) (s2473943,get4 s2473943 0) p2473943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h26 h42 h44 h52 h58 h59 h61 h63 h64 h122 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473943 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z866 u26 26),Z3999,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1571,(R u42 Z2348 42)⟩,⟨⟨(R u71 Z309 71),Z3591,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4072,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,(R u57 Z2505 57)⟩,⟨⟨Z528,Z3806,Z528,Z528⟩,⟨(R u57 Z1231 57),Z4158,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1921 6),Z2754⟩,⟨⟨(R u70 Z677 70),Z3924,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R u42 Z2122 42),Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z4017,Z919,Z919⟩,(R Z1611 u64 64),(R u63 Z2388 63)⟩,⟨⟨(R u1 Z370 1),Z3635,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4092,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,(R u52 Z2601 52)⟩,⟨⟨Z568,Z3859,Z568,Z568⟩,Z1339,(R u7 Z1962 7),Z2784⟩,⟨⟨(R u71 Z720 71),Z3943,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z955 52),Z4035,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1638,Z2421⟩,⟨⟨Z450,Z3707,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1846 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,Z1381,(R u71 Z2000 71),(R u63 Z2814 63)⟩,⟨⟨Z758,Z3962,Z758,Z758⟩,Z1513,(R Z2272 u106 106),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3519,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,(R Z4054 u26 26),Z1004,Z1004⟩,(R u42 Z1695 42),Z2474⟩,⟨⟨Z500,Z3759,Z500,Z500⟩,⟨Z1168,Z4138,Z1168,Z1168⟩,Z1884,Z2712⟩,⟨⟨(R u6 Z641 6),Z3906,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,Z2045,(R Z2854 u127 127)⟩,⟨⟨Z790,Z3980,Z790,Z790⟩,Z1539,(R (R Z2328 u105 105) u125 125),Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4003,Z882,Z882⟩,(R Z1584 u127 127),Z2363⟩,⟨⟨(R u71 Z313 71),Z3602,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z4077,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1763,(R u52 Z2544 52)⟩,⟨⟨(R Z549 u44 44),Z3824,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1237 u26 26),Z4163,(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R u70 Z1935 70),Z2761⟩,⟨⟨(R u7 Z691 7),Z3928,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R (R (R u42 Z2141 42) u44 44) u58 58),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z4022,Z928,Z928⟩,Z1617,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z382 1),Z3645,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),Z4096,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z575,Z3863,Z575,Z575⟩,(R Z1347 u59 59),(R u7 Z1971 7),Z2788⟩,⟨⟨(R u71 Z727 71),(R Z3947 u26 26),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R (R Z2222 u105 105) u123 123),(R u122 Z3090 122)⟩⟩,⟨⟨⟨Z188,Z3470,Z188,Z188⟩,⟨(R u52 Z970 52),Z4040,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨(R Z472 u106 106),Z3716,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1850 u116 116),(R u52 Z2661 52)⟩,⟨⟨Z613,Z3885,Z613,Z613⟩,Z1385,Z2005,(R u63 Z2821 63)⟩,⟨⟨Z768,Z3966,Z768,Z768⟩,Z1518,Z2289,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3546,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,(R Z4058 u26 26),Z1022,Z1022⟩,(R u42 Z1707 42),Z2483⟩,⟨⟨Z506,Z3775,Z506,Z506⟩,⟨Z1193,Z4143,Z1193,Z1193⟩,Z1892,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3910,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,Z2054,Z2859⟩,⟨⟨(R u1 Z800 1),(R Z3984 u26 26),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u63 Z1544 63),Z2333,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4007,Z894,Z894⟩,Z1588,(R Z2377 u106 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4082,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1774,(R Z2566 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3830,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u122 Z1314 122),(R u70 Z1944 70),Z2768⟩,⟨⟨(R u7 Z700 7),Z3932,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2183,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨Z935,Z4026,Z935,Z935⟩,Z1624,(R u63 Z2401 63)⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4100,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u52 Z1811 52),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z579,Z3873,Z579,Z579⟩,Z1365,(R u7 Z1977 7),Z2793⟩,⟨⟨Z735,Z3951,Z735,Z735⟩,Z1497,Z2257,Z3158⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3486,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4044,Z980,Z980⟩,(R u1 Z1656 1),(R Z2459 u64 64)⟩,⟨⟨Z478,Z3733,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R u52 Z2665 52)⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,Z1395,Z2033,Z2833⟩,⟨⟨Z775,Z3970,Z775,Z775⟩,Z1523,(R Z2302 u61 61),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3572,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,Z1722,Z2487⟩,⟨⟨Z513,Z3784,Z513,Z513⟩,⟨Z1200,Z4148,Z1200,Z1200⟩,(R Z1902 u69 69),Z2736⟩,⟨⟨(R u70 Z661 70),Z3914,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R u57 (R u42 Z2067 42) 57),(R Z2883 u64 64)⟩,⟨⟨Z814,Z3988,Z814,Z814⟩,(R u63 Z1552 63),Z2337,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z4011,Z900,Z900⟩,Z1599,Z2383⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3623,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4086,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z558,Z3839,Z558,Z558⟩,Z1325,(R u70 Z1950 70),Z2780⟩,⟨⟨(R u7 Z706 7),Z3936,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2194 u44 44) u59 59),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3434,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z4030,Z945,Z945⟩,Z1634,Z2412⟩,⟨⟨(R u42 Z425 42),Z3689,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,(R u52 Z2651 52)⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,(R Z1373 u123 123),(R u71 Z1993 71),Z2805⟩,⟨⟨Z749,Z3955,Z749,Z749⟩,Z1509,Z2267,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3501,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1000 u116 116),(R Z4049 u26 26),(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1673 65),Z2464⟩,⟨⟨Z490,Z3750,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4134,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,Z2700⟩,⟨⟨(R Z630 u69 69),Z3902,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1403,Z2039,Z2839⟩,⟨⟨Z784,Z3974,Z784,Z784⟩,Z1533,(R (R Z2323 u105 105) u125 125),Z3304⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3579,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4068,Z1041,Z1041⟩,(R Z1743 u106 106),(R u57 Z2497 57)⟩,⟨⟨Z522,Z3795,Z522,Z522⟩,⟨Z1210,Z4153,Z1210,Z1210⟩,(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3920,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1423,(R u57 Z2076 57),Z2893⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3992,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1562,(R u42 Z2342 42),Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z4000,Z873,Z873⟩,Z1572,Z2357⟩,⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4073,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,(R u57 Z2506 57)⟩,⟨⟨Z530,Z3810,Z530,Z530⟩,⟨(R u57 Z1232 57),Z4159,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1923 6),Z2755⟩,⟨⟨(R u70 Z679 70),Z3925,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1429,(R u42 Z2135 42),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z4018,Z921,Z921⟩,(R Z1612 u64 64),Z2389⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4093,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1794,(R Z2620 u59 59)⟩,⟨⟨Z569,Z3860,Z569,Z569⟩,(R Z1344 u59 59),(R u7 Z1965 7),Z2785⟩,⟨⟨(R u71 Z721 71),Z3944,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R Z2219 u105 105) u123 123),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨Z161,Z3446,Z161,Z161⟩,⟨Z957,Z4036,Z957,Z957⟩,Z1639,(R Z2432 u127 127)⟩,⟨⟨Z453,Z3708,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R u52 Z2658 52)⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,Z1382,(R u71 Z2002 71),(R u63 Z2815 63)⟩,⟨⟨Z760,Z3963,Z760,Z760⟩,Z1514,(R Z2273 u106 106),Z3198⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3524,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1009,(R Z4055 u26 26),Z1009,Z1009⟩,(R u42 Z1698 42),Z2475⟩,⟨⟨Z501,Z3760,Z501,Z501⟩,⟨Z1174,Z4140,Z1174,Z1174⟩,Z1886,Z2713⟩,⟨⟨(R u6 Z642 6),(R Z3907 u26 26),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1408,Z2048,(R Z2856 u127 127)⟩,⟨⟨Z791,Z3981,Z791,Z791⟩,Z1540,Z2329,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4004,Z884,Z884⟩,(R Z1585 u127 127),Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3610,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,Z1768,Z2547⟩,⟨⟨(R Z550 u44 44),Z3825,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u122 Z1308 122),Z4165,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u70 Z1938 70),Z2762⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1439,(R (R u42 Z2142 42) u58 58),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3412,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z4023,Z929,Z929⟩,Z1619,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z383 1),Z3651,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z4097,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z576,Z3864,Z576,Z576⟩,(R Z1348 u59 59),(R u7 Z1973 7),Z2790⟩,⟨⟨(R u71 Z729 71),(R Z3948 u26 26),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2254,(R u122 Z3091 122)⟩⟩,⟨⟨⟨Z189,Z3471,Z189,Z189⟩,⟨Z972,Z4041,Z972,Z972⟩,(R u1 Z1649 1),Z2439⟩,⟨⟨(R Z473 u106 106),Z3718,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1851 u116 116),(R u52 Z2662 52)⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,Z1392,Z2011,(R u63 Z2823 63)⟩,⟨⟨Z769,Z3967,Z769,Z769⟩,Z1519,(R Z2297 u61 61),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),(R Z4059 u26 26),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u42 Z1710 42),Z2484⟩,⟨⟨Z507,Z3776,Z507,Z507⟩,⟨Z1194,Z4144,Z1194,Z1194⟩,Z1895,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1412,Z2059,(R u52 Z2860 52)⟩,⟨⟨(R u1 Z804 1),Z3985,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1547 63),(R u42 Z2334 42),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z4008,Z896,Z896⟩,Z1589,(R Z2380 u106 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,(R u122 Z2584 122)⟩,⟨⟨Z554,Z3833,Z554,Z554⟩,(R u122 Z1315 122),(R u70 Z1946 70),Z2770⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2185,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4027,Z937,Z937⟩,Z1627,Z2404⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4103,Z1105,Z1105⟩,(R u52 Z1818 52),(R u52 Z2648 52)⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),Z2794⟩,⟨⟨Z739,Z3952,Z739,Z739⟩,(R Z1502 u26 26),Z2258,Z3178⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3489,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z4045,Z994,Z994⟩,(R u1 Z1659 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z480,Z3735,Z480,Z480⟩,⟨(R u71 Z1150 71),Z4130,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R u52 Z2666 52)⟩,⟨⟨Z625,Z3899,Z625,Z625⟩,(R Z1398 u26 26),Z2034,Z2835⟩,⟨⟨Z777,Z3971,Z777,Z777⟩,Z1528,Z2306,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3574,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4064,Z1035,Z1035⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z516,Z3786,Z516,Z516⟩,⟨Z1202,Z4149,Z1202,Z1202⟩,Z1905,Z2742⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R u57 (R u42 Z2070 42) 57),Z2887⟩,⟨⟨(R u65 Z821 65),Z3989,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1553 63),Z2339,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z4012,Z903,Z903⟩,Z1608,(R u63 Z2385 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3625,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4087,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2594⟩,⟨⟨Z560,Z3840,Z560,Z560⟩,Z1328,(R u70 Z1951 70),Z2781⟩,⟨⟨Z709,Z3940,Z709,Z709⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,(R Z4032 u26 26),Z947,Z947⟩,Z1635,Z2413⟩,⟨⟨(R u42 Z434 42),Z3690,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1830,(R u52 Z2652 52)⟩,⟨⟨(R Z601 u5 5),Z3878,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1994 71),Z2806⟩,⟨⟨Z751,Z3956,Z751,Z751⟩,Z1510,Z2268,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3505,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1001 u116 116),(R Z4050 u26 26),(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1679 65),Z2467⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4135,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2701⟩,⟨⟨Z633,Z3903,Z633,Z633⟩,Z1404,Z2040,Z2844⟩,⟨⟨Z786,Z3975,Z786,Z786⟩,Z1534,(R Z2324 u105 105),Z3305⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3581,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4069,Z1043,Z1043⟩,(R Z1744 u106 106),(R u57 Z2499 57)⟩,⟨⟨Z525,Z3801,Z525,Z525⟩,⟨Z1212,Z4154,Z1212,Z1212⟩,(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3921,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1424,(R u57 Z2078 57),Z2894⟩,⟨⟨Z845,Z3995,Z845,Z845⟩,Z1563,Z2343,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z4001,Z875,Z875⟩,(R Z1582 u127 127),Z2358⟩,⟨⟨(R u71 Z311 71),Z3596,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4074,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,Z2541⟩,⟨⟨Z533,Z3817,Z533,Z533⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),Z2758⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,Z1431,(R (R (R u42 Z2138 42) u44 44) u58 58),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z4019,Z925,Z925⟩,(R Z1613 u64 64),(R u63 Z2390 63)⟩,⟨⟨(R u1 Z376 1),Z3642,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z4094,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1795,Z2639⟩,⟨⟨Z570,Z3861,Z570,Z570⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2786⟩,⟨⟨(R u71 Z723 71),Z3945,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,(R (R Z2220 u105 105) u123 123),Z3052⟩⟩,⟨⟨⟨Z164,Z3467,Z164,Z164⟩,⟨(R u52 Z958 52),Z4038,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1640,(R Z2433 u127 127)⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4123,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1848 u116 116),(R u52 Z2659 52)⟩,⟨⟨Z610,Z3883,Z610,Z610⟩,Z1383,(R u71 Z2003 71),(R u63 Z2817 63)⟩,⟨⟨Z761,Z3964,Z761,Z761⟩,Z1516,(R Z2275 u106 106),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3531,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,(R Z4056 u26 26),Z1013,Z1013⟩,(R u42 Z1701 42),Z2476⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,⟨Z1186,Z4141,Z1186,Z1186⟩,Z1889,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z644 6),(R Z3908 u26 26),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2049,(R Z2857 u127 127)⟩,⟨⟨Z792,Z3982,Z792,Z792⟩,(R u63 Z1541 63),(R u42 Z2330 42),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z4005,Z886,Z886⟩,(R Z1586 u127 127),Z2369⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨(R u6 Z1060 6),Z4080,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1769,(R u52 Z2553 52)⟩,⟨⟨(R Z551 u44 44),Z3827,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1312,(R u70 Z1940 70),Z2764⟩,⟨⟨(R u7 Z695 7),Z3930,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3413,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z4024,Z931,Z931⟩,Z1622,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z385 1),Z3656,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z4098,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 Z1802 52),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,Z1353,(R u7 Z1974 7),Z2791⟩,⟨⟨(R u71 Z730 71),Z3949,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2255,(R u122 Z3094 122)⟩⟩,⟨⟨⟨Z190,Z3472,Z190,Z190⟩,⟨Z978,Z4042,Z978,Z978⟩,(R u1 Z1650 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z474,Z3719,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,(R u52 Z2663 52)⟩,⟨⟨Z618,Z3895,Z618,Z618⟩,Z1393,Z2022,(R u63 Z2824 63)⟩,⟨⟨Z771,Z3968,Z771,Z771⟩,Z1520,(R Z2299 u61 61),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3553,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),(R Z4060 u26 26),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1716,Z2485⟩,⟨⟨Z510,Z3778,Z510,Z510⟩,⟨Z1196,Z4145,Z1196,Z1196⟩,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3912,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1413,Z2060,Z2869⟩,⟨⟨(R u1 Z808 1),Z3986,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1549 63),(R u42 Z2335 42),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z4009,Z897,Z897⟩,Z1590,(R Z2381 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3619,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4084,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1777,Z2586⟩,⟨⟨Z555,Z3835,Z555,Z555⟩,(R Z1316 u89 89),(R u70 Z1947 70),Z2771⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R (R Z2191 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z4028,Z939,Z939⟩,Z1628,Z2409⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3666,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,(R Z1821 u44 44),(R u52 Z2649 52)⟩,⟨⟨Z590,Z3875,Z590,Z590⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1988 71),Z2803⟩,⟨⟨Z745,Z3953,Z745,Z745⟩,(R Z1506 u26 26),Z2259,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3491,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z998,Z4046,Z998,Z998⟩,Z1661,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z481,Z3737,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4132,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u52 Z2667 52)⟩,⟨⟨(R Z627 u69 69),Z3900,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1401 u26 26),Z2035,Z2836⟩,⟨⟨Z778,Z3972,Z778,Z778⟩,Z1531,Z2311,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3575,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4065,Z1037,Z1037⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨Z519,Z3787,Z519,Z519⟩,⟨Z1204,Z4150,Z1204,Z1204⟩,(R u6 Z1909 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R u57 (R u42 Z2072 42) 57),Z2888⟩,⟨⟨(R u65 Z824 65),Z3990,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1555,(R u42 Z2340 42),Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z4015,Z913,Z913⟩,(R Z1609 u64 64),Z2386⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3632,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1079,Z4088,Z1079,Z1079⟩,Z1784,(R u52 Z2595 52)⟩,⟨⟨Z564,Z3854,Z564,Z564⟩,Z1333,Z1952,Z2782⟩,⟨⟨(R u71 Z714 71),Z3941,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R Z2196 u59 59),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3441,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4033,Z950,Z950⟩,Z1636,Z2415⟩,⟨⟨(R Z442 u26 26),Z3691,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u7 Z1122 7),Z4108,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1832,(R u52 Z2655 52)⟩,⟨⟨(R Z602 u5 5),Z3879,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u71 Z1997 71),(R u63 Z2808 63)⟩,⟨⟨Z752,Z3959,Z752,Z752⟩,Z1511,Z2269,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3512,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1002 u116 116),(R Z4051 u26 26),(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R (R Z1687 u105 105) u113 113),Z2469⟩,⟨⟨Z495,Z3757,Z495,Z495⟩,⟨Z1158,Z4136,Z1158,Z1158⟩,Z1881,Z2703⟩,⟨⟨(R u6 Z635 6),Z3904,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,Z2042,Z2845⟩,⟨⟨Z787,Z3976,Z787,Z787⟩,Z1535,(R (R Z2325 u105 105) u125 125),Z3306⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3582,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4070,Z1045,Z1045⟩,(R Z1745 u106 106),(R u57 Z2502 57)⟩,⟨⟨Z526,Z3803,Z526,Z526⟩,⟨Z1213,Z4155,Z1213,Z1213⟩,(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3922,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1425,(R u57 Z2080 57),Z2895⟩,⟨⟨Z849,Z3996,Z849,Z849⟩,Z1565,Z2345,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z4002,Z880,Z880⟩,(R Z1583 u127 127),Z2359⟩,⟨⟨(R u71 Z312 71),Z3598,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1055 u69 69),Z4075,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1760,(R u52 Z2542 52)⟩,⟨⟨Z539,Z3823,Z539,Z539⟩,⟨(R u57 Z1235 57),Z4162,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),Z2760⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R (R (R u42 Z2140 42) u44 44) u58 58),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z4020,Z926,Z926⟩,Z1616,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z379 1),Z3644,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4095,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z574,Z3862,Z574,Z574⟩,(R Z1346 u59 59),(R u7 Z1968 7),Z2787⟩,⟨⟨(R u71 Z726 71),Z3946,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,(R Z2221 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3469,Z187,Z187⟩,⟨(R u52 Z964 52),Z4039,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1644 1),(R Z2434 u127 127)⟩,⟨⟨(R Z469 u106 106),Z3713,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1130 7),Z4124,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1849 u116 116),(R u52 Z2660 52)⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,Z1384,(R u71 Z2004 71),(R u63 Z2820 63)⟩,⟨⟨Z763,Z3965,Z763,Z763⟩,Z1517,Z2276,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3545,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,(R Z4057 u26 26),Z1019,Z1019⟩,(R u42 Z1704 42),Z2482⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,⟨Z1191,Z4142,Z1191,Z1191⟩,Z1890,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3909,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2051,(R Z2858 u127 127)⟩,⟨⟨(R u1 Z798 1),(R Z3983 u26 26),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1543 63),Z2332,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z4006,Z892,Z892⟩,Z1587,Z2371⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,(R u52 Z2554 52)⟩,⟨⟨(R Z552 u44 44),Z3829,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u122 Z1313 122),(R u70 Z1941 70),Z2767⟩,⟨⟨(R u7 Z697 7),Z3931,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3415,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z4025,Z933,Z933⟩,Z1623,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z396 65),Z3661,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4099,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u52 Z1805 52),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z578,Z3868,Z578,Z578⟩,Z1356,(R u7 Z1976 7),Z2792⟩,⟨⟨(R u71 Z732 71),Z3950,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,Z2256,(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3475,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4043,Z979,Z979⟩,(R u1 Z1653 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z477,Z3722,Z477,Z477⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,(R u52 Z2664 52)⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,Z1394,Z2025,Z2829⟩,⟨⟨Z772,Z3969,Z772,Z772⟩,Z1522,(R Z2301 u61 61),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3555,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,(R Z4061 u26 26),Z1032,Z1032⟩,Z1720,Z2486⟩,⟨⟨Z512,Z3783,Z512,Z512⟩,⟨Z1198,Z4147,Z1198,Z1198⟩,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u6 Z653 6),Z3913,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,Z2061,(R u52 Z2871 52)⟩,⟨⟨(R u1 Z809 1),Z3987,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1550 63),(R u42 Z2336 42),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4010,Z898,Z898⟩,Z1593,Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3620,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4085,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,(R u122 Z2587 122)⟩,⟨⟨Z557,Z3837,Z557,Z557⟩,Z1322,(R u70 Z1949 70),Z2776⟩,⟨⟨(R u7 Z704 7),Z3935,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R (R Z2193 u44 44) u59 59),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4029,Z942,Z942⟩,Z1629,Z2410⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨(R u7 Z1113 7),Z4105,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1826,(R u52 Z2650 52)⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1991 71),Z2804⟩,⟨⟨Z746,Z3954,Z746,Z746⟩,Z1508,Z2266,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3498,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z999 u116 116),(R Z4048 u26 26),(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1670 65),Z2462⟩,⟨⟨Z484,Z3739,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4133,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R u52 Z2670 52)⟩,⟨⟨(R Z628 u69 69),Z3901,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,Z2038,Z2838⟩,⟨⟨Z781,Z3973,Z781,Z781⟩,Z1532,Z2317,Z3302⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3578,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4067,Z1039,Z1039⟩,(R Z1741 u106 106),(R u57 Z2496 57)⟩,⟨⟨Z521,Z3789,Z521,Z521⟩,⟨Z1207,Z4151,Z1207,Z1207⟩,(R u6 Z1912 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3919,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R u57 (R u42 Z2074 42) 57),Z2889⟩,⟨⟨(R u65 Z830 65),Z3991,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1561,(R u42 Z2341 42),Z3321⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z916,(R Z4016 u26 26),Z916,Z916⟩,(R Z1610 u64 64),Z2387⟩,⟨⟨Z368,Z3633,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4090,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,(R u52 Z2600 52)⟩,⟨⟨Z566,Z3858,Z566,Z566⟩,Z1334,Z1958,Z2783⟩,⟨⟨(R u71 Z717 71),Z3942,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),Z2214,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4034,Z951,Z951⟩,Z1637,Z2419⟩,⟨⟨Z448,Z3696,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4109,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1836,(R u52 Z2656 52)⟩,⟨⟨(R Z605 u5 5),Z3880,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1380,(R u71 Z1999 71),(R u63 Z2811 63)⟩,⟨⟨Z755,Z3960,Z755,Z755⟩,Z1512,(R Z2270 u106 106),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3517,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1003 u116 116),(R Z4053 u26 26),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1693,Z2473⟩,⟨⟨Z496,Z3758,Z496,Z496⟩,⟨Z1163,Z4137,Z1163,Z1163⟩,Z1883,Z2706⟩,⟨⟨(R u6 Z638 6),Z3905,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,Z2043,(R Z2853 u127 127)⟩,⟨⟨Z789,Z3979,Z789,Z789⟩,(R u63 Z1538 63),(R (R Z2327 u105 105) u125 125),Z3307⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3589,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4071,Z1048,Z1048⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨Z527,Z3805,Z527,Z527⟩,⟨(R u57 Z1229 57),Z4156,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1920 6),Z2753⟩,⟨⟨(R u70 Z676 70),Z3923,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1427,(R u57 Z2081 57),Z2899⟩,⟨⟨Z858,Z3998,Z858,Z858⟩,Z1566,(R u42 Z2346 42),Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473943 ok2473943)
