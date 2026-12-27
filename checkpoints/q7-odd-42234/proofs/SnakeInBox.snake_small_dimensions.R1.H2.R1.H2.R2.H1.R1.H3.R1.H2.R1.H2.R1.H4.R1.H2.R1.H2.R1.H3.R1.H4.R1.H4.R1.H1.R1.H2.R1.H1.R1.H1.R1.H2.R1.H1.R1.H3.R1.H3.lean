import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2455899 : Store4 := (node (node (node (node (node (node (lf 141839281733636) (lf 3375413) (lf 141839281733636) (lf 141839281733636)) (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 9445746397716005191888)) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (lf 3288703019) (lf 118211393151171) (lf 8389500973)) (node (node (lf 119307817394325) (lf 15436128358) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 1695823) (lf 17249018073)) (node (node (lf 14966579355) (lf 2031633) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 122610245001371) (lf 3260675))) (node (node (node (lf 1122437) (lf 3391803) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 16644636744) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260913) (lf 61029942616103)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 128106595147973) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 12080701492) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168982) (lf 16040714443) (lf 17249050845)) (node (node (lf 106113677910169) (lf 128653061865496) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 123709890977949) (lf 3293453))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 126458870415456) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171377) (lf 7047274537)) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 113813212455107) (lf 140203773452495)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 11511056563710617518104) (lf 15101206729) (lf 141304358756543)) (node (node (lf 1306066984232058915) (lf 139649252048936) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100906021021) (lf 140202833862871) (lf 3473689))) (node (node (node (lf 1417349) (lf 3375445) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 598085) (lf 1630363545496281162)) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 7315497035) (lf 15906513073)) (node (node (lf 2214846491) (lf 12215001142) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 123709622509769) (lf 17249067233)) (node (node (lf 99517413499043) (lf 14362787894) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 12987084341976450695248) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 14631305280) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 9445746397715736690848)) (node (node (lf 1695919) (lf 3408231) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 7896134315035445444742) (lf 15906726061)) (node (node (lf 6789122479188201341064) (lf 2031749) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638441930791) (lf 7449747535) (lf 16711884985)) (node (node (lf 8191210140627843104918) (lf 17046683665) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 120960977551514) (lf 3449251))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 15034138720) (lf 31338833158153) (lf 31338833158153)) (lf 35738221944865) (lf 13208364209916567142438)) (node (node (lf 1946361877) (lf 3449251) (lf 1946361877) (lf 1946361877)) (lf 1433647) (lf 128107132035269) (lf 16040943823)) (node (node (lf 120407194820755) (lf 12483354682) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 8781650092566125297862) (lf 16980484285)) (node (node (lf 123705863938201) (lf 98967321215016) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 139103322218653) (lf 3244303))) (node (node (node (lf 7379454313395251101828) (lf 3408201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 139653010145376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 15638257865)) (node (node (lf 100615582834835) (lf 3539327) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 129206375243971) (lf 17248936173)) (node (node (lf 85837127663781805736280084) (lf 2031751) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 565269) (lf 140754602934462)) (node (node (lf 93469629776035) (lf 109963242962996) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 122610245099727) (lf 3195163))) (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 129204361732267) (lf 109964384813188) (lf 130307900137643)) (node (node (lf 10330320810210796666888) (lf 12483338298) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953460909) (lf 7315628109) (lf 17248690353)) (node (node (lf 2080595991) (lf 12886089792) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 119311441666201) (lf 17249050817)) (node (node (lf 810742502000967812) (lf 128655075131446) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705583) (lf 12987084341976450596896) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 16644571200) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 7046996005)) (node (node (lf 270353) (lf 3539303) (lf 270353) (lf 270353)) (lf 7315365933) (lf 1646665) (lf 16980484269)) (node (node (lf 7969822190145161576584) (lf 17046741118) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103861782) (lf 7449731143) (lf 2072701)) (node (node (lf 53330676293663) (lf 100065759117336) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 8389402717) (lf 3383707))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 16913186940) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228421268288176160) (lf 130857454854342)) (node (node (lf 86321931657363) (lf 3391869) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 8560262142083443769540) (lf 16040911023)) (node (node (lf 981871590655615122) (lf 13422878792) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 12396576851988690042896) (lf 70927023726655)) (node (node (lf 8264866511433774596240) (lf 109962437656616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714830349899919622172) (lf 69825498701903) (lf 3227925))) (node (node (node (lf 368669) (lf 3539273) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 1187845) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 129207314800843) (lf 16040927441)) (node (node (lf 14832345243) (lf 17046757502) (lf 14832345243) (lf 14832345243)) (lf 136902151184567) (lf 122610110881943) (lf 70927023841377)) (node (node (lf 3557072931) (lf 126455917625396) (lf 3557072931) (lf 3557072931)) (lf 9298010295745849426076) (lf 140202699612319) (lf 3522845))) (node (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (lf 102816082649251) (lf 56630151028807) (lf 1071986469458493610)) (node (node (lf 10330428900450345582600) (lf 13422862408) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538930286629) (lf 15906480331) (lf 1153052362329948336)) (node (node (lf 6375596055) (lf 1753233) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 136904298930329) (lf 141303956119745)) (node (node (lf 56627600613411) (lf 105565599039546) (lf 56627600613411) (lf 56627600613411)) (lf 96111964126363120197550110) (lf 123710025212065) (lf 3162411)))) (node (node (node (node (lf 73733) (lf 3178809) (lf 73733) (lf 73733)) (node (lf 8486322021408760414342) (lf 14631370824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751483038) (lf 195720049623076)) (node (node (lf 1319057) (lf 3457387) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 12101532530700077023300) (lf 61030076833839)) (node (node (lf 155033153011739) (lf 10201653272) (lf 155033153011739) (lf 155033153011739)) (lf 105015777091735) (lf 14966989007) (lf 1711438235534458972)) (node (node (lf 53330676293657) (lf 14362542104) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 8389369933) (lf 3178765))) (node (node (node (lf 1630343) (lf 3473729) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 15705260138) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421857) (lf 1071984270166769830)) (node (node (lf 702645114753925252) (lf 3506557) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449600047) (lf 8560262142083443769480) (lf 131407411994831)) (node (node (lf 4093878299) (lf 1785991) (lf 4093878299) (lf 4093878299)) (lf 35737953542169) (lf 14027448521) (lf 1720445434923434046)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 123710025195727) (lf 3277079))) (node (node (node (lf 1286289) (lf 3342667) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 16913465468) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 136904835670185)) (node (node (lf 118209782210711) (lf 10201636888) (lf 118209782210711) (lf 118209782210711)) (lf 11215908654132681342992) (lf 1679437) (lf 17248919785)) (node (node (lf 12684861589) (lf 11275477032) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 122060287959190) (lf 17249067261)) (node (node (lf 3557138469) (lf 139650057355316) (lf 3557138469) (lf 3557138469)) (lf 35738356244511) (lf 9371954918371161129118) (lf 3359011))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 127007083520195) (lf 8389501035)) (node (node (lf 119307817394327) (lf 1785989) (lf 119307817394327) (lf 119307817394327)) (lf 1387141674337476628) (lf 14832738501) (lf 2039989)) (node (node (lf 12819112095) (lf 15033573472) (lf 12819112095) (lf 12819112095)) (lf 1414164371881811994) (lf 1117015867454455960) (lf 3187075)) (node (node (lf 30239724199971) (lf 123157785346106) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117051) (lf 123709890961569) (lf 3309867))))) (node (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 139650460008506) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 8302034753247350751392)) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 127007486173379) (lf 13429788191944845393964)) (node (node (lf 101715094446217) (lf 15704342533) (lf 101715094446217) (lf 101715094446217)) (lf 12148056213) (lf 5436465227) (lf 17249018041)) (node (node (lf 12819095703) (lf 2031761) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 122060556427466) (lf 3293443))) (node (node (node (lf 1220741) (lf 3440955) (lf 1220741) (lf 1220741)) (node (lf 31338833174565) (lf 138551887888456) (lf 31338833174565) (lf 31338833174565)) (lf 35738356228129) (lf 1612349146718330950)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 119311039013063) (lf 13503516619794991923246)) (node (node (lf 120407060603027) (lf 12214255623) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 14966972615) (lf 17249050813)) (node (node (lf 123705863954585) (lf 16644243480) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 139103053766861) (lf 3326221))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 128657893703776) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171361) (lf 57731273269289)) (node (node (lf 1252017190694215686) (lf 3441023) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 11745452199) (lf 120410416455883) (lf 140203773452463)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 11511056563710483300376) (lf 8265082710607389065360) (lf 140203773386943)) (node (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 1679493) (lf 3391829) (lf 1679493) (lf 1679493)) (lf 10994736874783114616866) (lf 630853) (lf 1630363545496281130)) (node (node (lf 31337759301653) (lf 12214255621) (lf 31337759301653) (lf 31337759301653)) (lf 12953460911) (lf 6241787981) (lf 17248886993)) (node (node (lf 2214846487) (lf 12482723857) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 136904298930391) (lf 17249067201)) (node (node (lf 99517413531813) (lf 14631223350) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 12986944728738600452128) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 9445746396616225063072)) (node (node (lf 927837191354318982) (lf 3424615) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 8486430125394151096454) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 16912449541) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 5302214727) (lf 141303956185305)) (node (node (lf 1318945) (lf 17046839422) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 122060489179290) (lf 3482023))) (node (node (node (lf 73735) (lf 3178813) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 15436791910) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96716463925156082222497824) (lf 1612349146650951718)) (node (node (lf 3556974613) (lf 3187075) (lf 3556974613) (lf 3556974613)) (lf 3288719403) (lf 128107668906181) (lf 16040943791)) (node (node (lf 120409073901723) (lf 12885426183) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 1712209) (lf 16980353213)) (node (node (lf 123708011454621) (lf 100066832859176) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 1135028616763637916) (lf 3260687))) (node (node (node (lf 237585) (lf 3424585) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 128658296356966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 15638257833)) (node (node (lf 118207768879251) (lf 1105925) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 129207314784459) (lf 16040960209)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 6241689621) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 14362771508) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 140202699612375) (lf 3244315))) (node (node (node (lf 918828892453732484) (lf 3539285) (lf 918828892453732484) (lf 918828892453732484)) (lf 102815948431523) (lf 112163408068740) (lf 131407411765419)) (node (node (lf 10330428900450345598996) (lf 12885426181) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953460905) (lf 14027432139) (lf 1153052362330144976)) (node (node (lf 4228112411) (lf 13422362641) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 136903762043033) (lf 141304224555201)) (node (node (lf 810742502202318980) (lf 16644489270) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216705567) (lf 12987084341976316379168) (lf 3424553)))) (node (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 7084410014100092207262) (lf 7315431461)) (node (node (lf 401425) (lf 3359083) (lf 401425) (lf 401425)) (lf 11879686315) (lf 44535120453641) (lf 1135037413930401964)) (node (node (lf 7969822190145161560200) (lf 1187847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501730326) (lf 7449862223) (lf 70926889492541)) (node (node (lf 35736342732825) (lf 102264782405656) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 6510321693) (lf 3178761))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 17047404670) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268019740704) (lf 130857454854310)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 7969930299079227113608) (lf 17114718415)) (node (node (lf 1286173) (lf 1753095) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 12396644407632502292496) (lf 70927023595583)) (node (node (lf 8265006124671624773776) (lf 14362673192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187765) (lf 69825498701855) (lf 3277077))) (node (node (node (lf 630813) (lf 3162443) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 16644915306) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 16712016073)) (node (node (lf 100615985488019) (lf 1089553) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622121) (lf 129207314768067) (lf 16040927409)) (node (node (lf 10805813397) (lf 10200743953) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 119311441649815) (lf 70927023841345)) (node (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 140202699579599) (lf 3178785))) (node (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 1468216364308684806) (lf 129758144315562)) (node (node (lf 88520954929301) (lf 1753093) (lf 88520954929301) (lf 88520954929301)) (lf 31339638464533) (lf 14027432133) (lf 1153052362061512880)) (node (node (lf 6375858207) (lf 1785873) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 136903761928345) (lf 17248821441)) (node (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 123710025113761) (lf 3195179)))) (node (node (node (node (lf 172037) (lf 3211577) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 123158724870216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 195720318058532)) (node (node (lf 1450129) (lf 3539307) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 12101532526851584983048) (lf 69826438324303)) (node (node (lf 87421711769747) (lf 11274616839) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 16040730831) (lf 1711438235534458940)) (node (node (lf 87045020344130017658339344) (lf 14630977560) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 8389369885) (lf 3195149))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 2031834) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 130857387475110)) (node (node (lf 810733704834072708) (lf 3539325) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879702699) (lf 8560262142083443753096) (lf 131407411994799)) (node (node (lf 6241361947) (lf 15033171975) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 15101206735) (lf 1720445434923302974)) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 140202833862875) (lf 3375385))) (node (node (node (lf 1417361) (lf 3178833) (lf 1417361) (lf 1417361)) (node (lf 58827026554915) (lf 17047683198) (lf 58827026554915) (lf 58827026554915)) (lf 111063963566275) (lf 1117020816129196200)) (node (node (lf 6715326495144419672198) (lf 11274616837) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783085) (lf 5436448843) (lf 15906709713)) (node (node (lf 14832345237) (lf 12080021521) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 118761685827734) (lf 17249067257)) (node (node (lf 88253503491431971867082756) (lf 102266795671606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956091) (lf 9371954918370892693662) (lf 3424547))) (node (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 118211393167559) (lf 7315742797)) (node (node (lf 101715094462601) (lf 15033171973) (lf 101715094462601) (lf 101715094462601)) (lf 1387139475112755220) (lf 15906480325) (lf 2072757)) (node (node (lf 14966595743) (lf 15436226662) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 122610379350219) (lf 3195139)) (node (node (lf 56628540137507) (lf 126456320278586) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 123709890896033) (lf 3178801))))) (node (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 109964048269376) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 9445746397716005191840)) (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 127008023044291) (lf 16980484331)) (node (node (lf 119309428007061) (lf 15704563818) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 5436465223) (lf 16712016089)) (node (node (lf 14966579351) (lf 16912449553) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 999920078253801626) (lf 3326211))) (node (node (node (lf 1351813) (lf 3473723) (lf 1351813) (lf 1351813)) (node (lf 31338833174537) (lf 139651399532616) (lf 31338833174537) (lf 31338833174537)) (lf 35738356162593) (lf 1612349146718330918)) (node (node (lf 84672462880915) (lf 3482023) (lf 84672462880915) (lf 84672462880915)) (lf 15906349229) (lf 128107668906183) (lf 16040943847)) (node (node (lf 120409073885339) (lf 12214919222) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 16040714439) (lf 141304224653533)) (node (node (lf 123708011454623) (lf 138548666662936) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 139103053766813) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 16644833376) (lf 128105521160357) (lf 128105521160357)) (lf 106115557105825) (lf 7047028777)) (node (node (lf 1252030385236402182) (lf 3473791) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 12819226795) (lf 129206509478091) (lf 9372022478413690945710)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 761925) (lf 140754603065566)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 140202833862863) (lf 3522841))) (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (lf 10994736881380318609451) (lf 112713432342723) (lf 1630363545428901930)) (node (node (lf 31338296188951) (lf 12214902838) (lf 31338296188951) (lf 31338296188951)) (lf 106114751766697) (lf 7315529805) (lf 17248886961)) (node (node (lf 4228128799) (lf 12483436602) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 123709622509721) (lf 17249050873)) (node (node (lf 774711505958748292) (lf 123157516910646) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956063) (lf 12987084341976450695200) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 126456722931776) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 7315726405)) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 8486466157489772093574) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 16912523388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579666835849238) (lf 6375989323) (lf 141303956054201)) (node (node (lf 35736342749209) (lf 92369177608216) (lf 35736342749209) (lf 35736342749209)) (lf 103366643761306) (lf 1810525) (lf 3514795))) (node (node (node (lf 188423) (lf 3277117) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 15705227370) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268288241712) (lf 128108608413863)) (node (node (lf 3557007381) (lf 3219847) (lf 3557007381) (lf 3557007381)) (lf 7449485359) (lf 128106595131529) (lf 17114718439)) (node (node (lf 120409073868947) (lf 12886007872) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813353) (lf 53331750412361) (lf 1153060608667254972)) (node (node (lf 123708011454617) (lf 102265856147496) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 1135030266232406172) (lf 3293455))) (node (node (node (lf 368657) (lf 3457353) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 16644882534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 136904835915977)) (node (node (lf 100615985504407) (lf 1089543) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 120410416439491) (lf 16040960177)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 186923151294484) (lf 140203706269886)) (node (node (lf 29139809902627) (lf 14631206964) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 122610245099679) (lf 3277083))) (node (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 112163609419908) (lf 130857723322570)) (node (node (lf 10330428896601853558792) (lf 12885991488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7084346957107568115856) (lf 13758980293) (lf 1153052362330144944)) (node (node (lf 6375596059) (lf 13422960712) (lf 6375596059) (lf 6375596059)) (lf 7084382990303170461848) (lf 136904298930377) (lf 17249018081)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 123710025212113) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 139650862661696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548590) (lf 195720318353476)) (node (node (lf 663569) (lf 3391851) (lf 663569) (lf 663569)) (lf 11611234469) (lf 44535120437257) (lf 1957999)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 11437260579666835849238) (lf 14027448523) (lf 70926889361469)) (node (node (lf 53328528777241) (lf 105563317338136) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 68725987057741) (lf 3211529))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 15034171488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228420168508112928) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 8560226109437932765320) (lf 17114718383)) (node (node (lf 2214830107) (lf 1753223) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 114912858317001) (lf 69826438225983)) (node (node (lf 8265006124671624741008) (lf 14631108648) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187757) (lf 1576312652513787934) (lf 3211543))) (node (node (node (lf 630829) (lf 3195211) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 16712016041)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 35737416605737) (lf 981897982156300482) (lf 17248936145)) (node (node (lf 12684894365) (lf 10201735192) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 122609976533143) (lf 70927023611969)) (node (node (lf 3020234789) (lf 16644472884) (lf 3020234789) (lf 3020234789)) (lf 1564735) (lf 140202699579551) (lf 3211553))) (node (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 113812943986883) (lf 130857655943338)) (node (node (lf 119307280507029) (lf 1753221) (lf 119307280507029) (lf 119307280507029)) (lf 33538661720085) (lf 14832771277) (lf 1153051262549885104)) (node (node (lf 10805829787) (lf 1786001) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 1008925627905540248) (lf 9482770506747171569856)) (node (node (lf 56628003282983) (lf 14362820666) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 141302345490593) (lf 3244331)))) (node (node (node (node (lf 303109) (lf 3277113) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 126457259802696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 1603340847951675428)) (node (node (lf 1712273) (lf 3178861) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 12101532530700077023240) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 13893198023) (lf 1711438235534327868)) (node (node (lf 87046200935750735069642768) (lf 123155503644696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 123709890977997) (lf 3244301))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 16913219708) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389089) (lf 1908841)) (node (node (lf 810733705035423876) (lf 3359103) (lf 810733705035423876) (lf 810733705035423876)) (lf 11879702695) (lf 1663051) (lf 140203773485263)) (node (node (lf 2214830101) (lf 15033491552) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 14027432137) (lf 14093889002892771967038)) (node (node (lf 2885984291) (lf 16644374568) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 123710025195679) (lf 3408153))) (node (node (node (lf 1679505) (lf 3211601) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 139654889193596) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 1925227)) (node (node (lf 7895918115861830975622) (lf 11275378728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879702701) (lf 5167996997) (lf 15906709681)) (node (node (lf 14832607389) (lf 12080783412) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 999917878962077846) (lf 141304358969569)) (node (node (lf 95119098552483) (lf 105565330604086) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 1843297) (lf 3457315))) (node (node (node (lf 1695889) (lf 3391845) (lf 1695889) (lf 1695889)) (lf 1053944579064430763) (lf 127007486189767) (lf 7315742765)) (node (node (lf 119307280507017) (lf 15033475168) (lf 119307280507017) (lf 119307280507017)) (lf 1387141674136010772) (lf 15906611405) (lf 16913465524)) (node (node (lf 10671579287) (lf 15704342545) (lf 10671579287) (lf 10671579287)) (lf 1414163272302936090) (lf 122610379350171) (lf 3219847)) (node (node (lf 56628540203047) (lf 128655343566906) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 141302345474209) (lf 3211569))))) (node (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 14362869824) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 9445746397716005126304)) (node (node (lf 1695903) (lf 3359079) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 127008023109831) (lf 15906726093)) (node (node (lf 101715631349897) (lf 2031621) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 6376005711) (lf 16712016057)) (node (node (lf 14966841503) (lf 16912621692) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 122060556427418) (lf 3350935))) (node (node (node (lf 1613957) (lf 3506491) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 1786070) (lf 31339370061861) (lf 31339370061861)) (lf 35738222010401) (lf 1612345848116068390)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 119311039013061) (lf 17114718443)) (node (node (lf 102815008776339) (lf 12482723847) (lf 102815008776339) (lf 102815008776339)) (lf 104465886920854) (lf 16040845519) (lf 16980484317)) (node (node (lf 106113677893785) (lf 139648178307096) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 139103322218701) (lf 3211535))) (node (node (node (lf 7379382255801213173892) (lf 3375433) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 138553498501216) (lf 101716705222793) (lf 101716705222793)) (lf 106115288670369) (lf 16712016103)) (node (node (lf 87421443301523) (lf 3506559) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 120410282221763) (lf 16040960233)) (node (node (lf 6241624093) (lf 2031623) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 761877) (lf 140754603065534)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 140202833862815) (lf 3162395))) (node (node (node (lf 1679517) (lf 3473749) (lf 1679517) (lf 1679517)) (lf 102816082665643) (lf 918844288368394372) (lf 131407546245323)) (node (node (lf 31338296188949) (lf 12482723845) (lf 31338296188949) (lf 31338296188949)) (lf 11879686313) (lf 6241755205) (lf 15638077617)) (node (node (lf 6375612447) (lf 12885426193) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 136903762043081) (lf 17249050849)) (node (node (lf 810740302977712260) (lf 126456051843126) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216705591) (lf 106390194929471084095471648) (lf 3375401)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 128655746220096) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 7315726373)) (node (node (lf 139273) (lf 3506535) (lf 139273) (lf 139273)) (lf 7315234853) (lf 8486466157489704943750) (lf 16980484301)) (node (node (lf 7969822186296669536392) (lf 17046683653) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396149973103861798) (lf 6375989319) (lf 1153058409375531192)) (node (node (lf 53328528793625) (lf 98966247473176) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 6510321741) (lf 3547567))) (node (node (node (lf 319495) (lf 3277119) (lf 319495) (lf 319495)) (node (lf 89464347790445215167578120) (lf 2031830) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96718788228421268288241696) (lf 131407143297191)) (node (node (lf 10182836931263069331460) (lf 3375485) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 3154468903) (lf 128107668971721) (lf 16040911055)) (node (node (lf 837756402579759250) (lf 13422362631) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 53331750395977) (lf 2089087)) (node (node (lf 7084274890716363292816) (lf 105564391079976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 1826911) (lf 3326223))) (node (node (node (lf 630801) (lf 3490121) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 138553901154406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 136904835915945)) (node (node (lf 118208171548823) (lf 1106053) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 129206509461699) (lf 17248936169)) (node (node (lf 12684861595) (lf 17046683655) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 122610110881991) (lf 2105473)) (node (node (lf 2751766563) (lf 123157382692916) (lf 2751766563) (lf 2751766563)) (lf 9298023808194401632412) (lf 140202699612367) (lf 3440925))) (node (node (node (lf 385041) (lf 3342687) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 1630279) (lf 130857723322538)) (node (node (lf 10330428900450345598984) (lf 13422362629) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1482805) (lf 14832738507) (lf 1071986469257216176)) (node (node (lf 4228112407) (lf 1753105) (lf 4228112407) (lf 4228112407)) (lf 9150449853405299277976) (lf 123709622395033) (lf 17249018049)) (node (node (lf 30239321546787) (lf 139650191573046) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 141302345490653) (lf 3522857)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 14362935368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 195720318353444)) (node (node (lf 1187977) (lf 3441003) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 57729796874249) (lf 69826438324327)) (node (node (lf 32437673631771) (lf 10200743943) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973036613654) (lf 14027448519) (lf 68726792364093)) (node (node (lf 53330676293661) (lf 109961363914776) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 68725987057693) (lf 3227913))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 15436824678) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 127558852591782)) (node (node (lf 99516339658901) (lf 3473789) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 8560262138234951729288) (lf 140203773485287)) (node (node (lf 1946378261) (lf 1785863) (lf 1946378261) (lf 1946378261)) (lf 35737953542185) (lf 14027448525) (lf 1720445434923434078)) (node (node (lf 8265006124671490523280) (lf 123156577386536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187741) (lf 123710025195735) (lf 3227927))) (node (node (node (lf 9887797121271134814212) (lf 3244363) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 139653681234026) (lf 32438613270563) (lf 32438613270563)) (lf 13624713411) (lf 15638012073)) (node (node (lf 118209782145171) (lf 10200743941) (lf 118209782145171) (lf 118209782145171)) (lf 11215841098488869093392) (lf 1053955576194228418) (lf 17248936113)) (node (node (lf 14832378013) (lf 11274616849) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 122060287959238) (lf 70926889394241)) (node (node (lf 3557105701) (lf 138550545711156) (lf 3557105701) (lf 3557105701)) (lf 35738356244535) (lf 8265145767599913156766) (lf 3277089))) (node (node (node (lf 9961593105864873607174) (lf 3490145) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 118210990497987) (lf 1941613)) (node (node (lf 101715631349911) (lf 1785861) (lf 101715631349911) (lf 101715631349911)) (lf 1387141674337476644) (lf 15906513101) (lf 2072825)) (node (node (lf 10805829783) (lf 15033171985) (lf 10805829783) (lf 10805829783)) (lf 1414164371881812010) (lf 1117012018962432152) (lf 3162371)) (node (node (lf 56628540153895) (lf 14631256122) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 123709890961617) (lf 3260715)))) (node (node (node (node (lf 565253) (lf 3359035) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 128656283091016) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 1892455)) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 12101532530700077006856) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 12080021511) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168998) (lf 14966972619) (lf 1711436585126035516)) (node (node (lf 87046201075363972919820304) (lf 126454038577176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860061) (lf 139103322218715) (lf 3260685))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 17047437438) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 7047274569)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 181424653697099) (lf 140203773485231)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 11511056563710617616408) (lf 15101206733) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 123710025162959) (lf 3424537))) (node (node (node (lf 1286277) (lf 3342673) (lf 1286277) (lf 1286277)) (lf 58827831861283) (lf 5167980613) (lf 61030211084331)) (node (node (lf 7896026205551422750854) (lf 12080021509) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783081) (lf 6241755211) (lf 17248919761)) (node (node (lf 1302559) (lf 12214255633) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 122060220711062) (lf 141304358969537)) (node (node (lf 99517145063587) (lf 109963377180726) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211743) (lf 70925010329681) (lf 3522851))) (node (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 127008023060679) (lf 8389501005)) (node (node (lf 119309428007063) (lf 15435874309) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608667668) (lf 8707854109071898132676) (lf 17249018089)) (node (node (lf 12819095707) (lf 15704662122) (lf 12819095707) (lf 12819095707)) (lf 1414164371814563866) (lf 121510733373595) (lf 3227907)) (node (node (lf 88859811084653856798556166) (lf 16644522042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117047) (lf 123709622460577) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2455899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c0884bdd87aa1d1a5dbc46f176d2b5e0eb8616901b2b5c4064bdb83ae18625ecc6470de52f5e34a873697ab027404b847f0c9a159c25c4bd3833217925e8c0ab05f52f3e0fb862497832e445e04bcd861e230c408c8a910212f2e4618bc99152222a5e3c1d705ee2b845624bc581a20d3c0884bc381a204425e0c97100ba01642d685b70b552efe0fb8958977b1be44c14bbb88c225b25dcc6950ddd2ede34a862290a7063c2f4479980ae12fc4298798976b084431d4bb3842218da5d8c4d70b1520ee464842f0f1f1e3c41d4baf89ae16225d6c6970c451e263c4887e97571a5c3124ba9868a114a5d3c2210859117e22f8614974b19e438f4ba387ae0c425d0c6790e352e7e0fb8626973b164c53f4b9b8cf6118c30a4b99901a22fc3dd4b978d2a18c23bdc8ad0ef52e560ca80ea950b2a1403b44e18cca198c27084be87bf06441ef843297270e4c2174b918dee260a4b2c38712c91de63cc80568eef1de43bb4b7181362dc25c7c0ab05f12e36570861690a722ac4294b8b88ae13b42354b89869a2e1e105825095cf0f2c5734b858d62083c3194b83869a0c7a5c0c1ab0b5218123c6c4870f192dfe27e806b0b521a4a5bec48516f618c42af86b10d5e03640454b7b8026121431886370d6208525bccb791436158c50b4b798ace15b45144b7789f211aa5bac6b10de52dce04c809d12e225e42b1860896e3016c02e809d0d261bd25b7c64514492db619d803b01e126e65b58a1d0c8a26e25b5c63f0c8226c25b4c5590946157a5b3c1770306113a548c5a515212d9629085150de51d2e20086b50e952d8e1b281ad02212d862b7860896bf11f43184b5d8a82182a5adc47f0ab52d66175844a969b150425c4b378dea0b043754b3583be2c66100824e960f080c191484d914a2132568c5bf08f615723c6c6af0c611e2e483878d15a21e2c4794afd83da0c8a3c5c0bf160e1e2c46b8afd06521be446f8b3711c60cb458c4b0786521c3c3c588d715fb15ac4794ad18f1a241c5688b0715f92cb65868718960f0ca419588e3160e23ca586cadf115d2c1e3c588d7017e2344465856b16691e363c6890696031a9c55b4aef96061cda56bc8bf10f52b4e1f0873a91ff2b1c43d482f8c7a2d323c5c78b120d0fc603b83f10f562284417482b8a0e20aa443c35915dd007e00f801b161521be1ac8b068f5f21bc3c3c0770f0e1eba440c39b06f121a644388bf108d0bfe40582fe8f1723cc05f878d10d2158c2b388fb11de1be458688df10ce0cbc19d878b11c6236c4408b0111fe18fc5a6486986522cdc56988e28f1b23cc596856311f62c34434878d10122b5a596c8f3017e007400d86f911be0bec404878d10d22cb458688fa96af0e441c44b558d3e1cda5a9c12d071d1fbe3c787ee8fd722a43f54b5195be21ea5a7cb490e392b4e1978ad2969b007c00e861896971a3c37a4a798d1e29e25a4c78910092d1e1f98320968b082c3194b438ba62d063608744967f11fc3184b3d8e6e2cee56f88709673200c3de4b3791a2232c59ac5590ab60c8c19081870a462a4e164808a917b2a4c45e4b3387fa0c82598c803106920ae2848736876320ac1d848039166200a597c5610ab12cb647b8b2b8b6e156256bc01d00362b5a594cadf0e712c9e424887d916621f23f3ca7b0fcd1f0e43c87c2964b1a5c3154b23901a22fc41947c791561f1a590c18708352c7e2b18558963b1cec289873896370f8418747c98b821d223d3c8ad0f911df603b877d0f4d2c6632a88da962f14ec3784b15872a1c72589c80704621fb63c587ec96231724268858a961f0ee41c44b0d803e006c37b890b161716442a64b098d5a1d1a583c2eb08912c161758450916322cc4584b0395be2002580c35515ff082c1914afd8ede23aa57dc30f15f329ec4004af78b5e156257ac34506412bce2a0860895e317342af4aef85d6114a576c35506452bae269858a90171e3c4054ae986ce2b6a573c3c900d52b963c6886895c72204452886690c722cc4314ae1953a201a56fc8bf11792b762e5855e95b70bac128481f86ee1e463c8881e95b3007400d82fa95af0bec569484f8f1a213a3bec77d0f92046256ac47f0c6d210e453884295a71be446f4ad191be1be44834acf8f9a1fde45087f6959b0e6c17b4acb865a07dc17d862715932004563c8bf110d2b1623086189573149455c4ac384ee19d2560c6a50ce92afe33c8660957b19e455a8661157722bc449c8bf11252ae6166808a956f1d6c3a24ab5874a1d4c38d4ab384ce0e2a558c7590e912abe3ac8aad8d661d12555c30f0c4a2aa6409888d914a2232553c1fb03fa299e5338000954b1d643a24aa38eb21d1a550c12d0b0d2a7e1fb8388953b1e2c4404a9b83ee0c3a54cc583152f13f43364a958d4e1d1a549c79110c129f600081d914f92a462d1806a951f102c1c74a8d8cde19d415284f100d52a2e2b4855a95130b240e44a8783960722542c7a70f37015c3be879a8eef1ddc0004a8389a619ca540c0ad14ff000453ec0570eee22ac3cc4a7b917e2032346c68d0f4929e6348806a8d1b22ac42d468b8d1a1a2c0354a7789a229d62e7858294e70ecc1c44a7187ce1ce2537c3a50e3529b623f855694d711d4534c4cd08b5299e03b877b115a1e9a532c7a700ed1e263c488b494c7115c3364a6188de189a52fc0d10ab5) (ReplayFast.packedGroup 6 0x75c17b491587ae0cc421649058cda0a6433a48f983aa185a46ac6411861005647a8014917f23b445f48b391ca22ca456c90d115922ae47e88aa9153242445448a79222229a452c9051149228647888a090db2384436485591b2215241ec901107920c646e8830905323a4414482191f22082467c3f3161d022e46a808a8fe7234c3f94029919a00a23f8c0170fe1232e0128c3c80670084019404580420112023c021008d00fe047803e807b023c01e4041811e010201fc02b007d00f6015803c808300ac020408b919e022a006c00d0115002e005808a801300240454015926a005245fc92d002922ce4928014915b253400a48ab927a0052454c9490029229e4a88014914b251400a48a192620052436c9210029215648c8014907b250400a4831923a0052414c9290029208649c80148fe7245400a40818102005203fc07f002900e601c8014806f00dc00a4029805200523f8c8cb0029020e0418014806b00d400a40579062015a000c831000101de43680768f0721b43c1479f91421e7a3c2c8a10f091e0645087808eff229c3bf47b7914e1eda3d8c8a70f611e5e45387968fbf22b442a47dd915a1fca3edc8ab0fe11f3e45487ce8fb322cc41047ab917e1eaa3d6c83d0f59052641e81488fa320f441447c5907a1f120e0c8a50fba07023e7c7db03811eb63ef81c08f571f640e041498fa205223d1c7cf029101de3d680768f3f1eac03b40578f46015a3cec79d00ad1e163cf805680031e1400047838f0600023c0c78100011dfe3bf8000978f19145e34b7d801a2df25bdc00d16f52a9e0178aa6988f00e46234c11801a304263ac36b18f1311601c8c4498df0dac6374c41869e310256bc64115ad1d2e3b1874a97031dac5c040c3805a030a16cc09305b10b5e04982d6833702440cd419f8122067a0cec0910339076e00e81da818b00b406241ff805e07fa239c03108e500fe00c803e807b006401e4533812a14ca298c0950a61010600c8040815f006c0574c3d852a31d25efc09d18792dde2b58bde891f009c5bb448d8072123a244c0390911122e01c848c88d300e42454049804e11a2019c0330091150e04e85428173008c05c40bb804602ea176c09b05d906be04c81ae836b02640da4045806601120dbc099036d011e0198046836302640d84ab980722ae206dc03501b5037601a80dc843700dc10d4215806e085206fc03501bd02f601180bc83d700940f541b3813206ca10cc0370431087601b821c842f00dc10b446b804e11aa233c02708cd11b6013846c83d300940f441e5804a07920f3c02503cd317e04c8c5e98ef008c63b4c2f89da30ba5c5c027171532fe2b18556997b066419c842e997705742d68cb980d20f4a65bc043022132d626885829967181c30081ad0aed32c6268866c995f069c2294cad8a4e14643794cab8dda146c37a4ca989a21ae43364ca789a214a244cc8a51131329623f855e99470fb439c4ca18086044a64fc12b0711327617b88059152201244ac8b31129326e11b86329933052c2264c9783020e2264ac53f0c0d324e343868900d5324613783868f4b1e9403b4c8f8b761d22646c5af0a5617a2645c597075a1c72644c2b9056e0c3a643c3ef190b16cc39d4c83828a0be23d0c05710da1e822ffc5ff0de913de37684f70de532060bd845098ff11bc2ab430b861603aa63ec1ab089d1dee3bd800098f709d41c34c798cb215cc3874c778142053405d4c75838a07a2639c043021131c60e3838698df010c2b9811098db07ec3124c6b8cb231a62b3870e98cf1a5c39b468d8a621a3403b4c6584ee0e1a631c4770ab531862e5874c98bf05d40a581b098bb062c2f44c5b834a04ac0c44c598cb2159c3b7870e98af1dcc2a086f298ab14e425a4c5391861cda628c38f070e053c546483f915620fa627c20b063d222e454888b0c4931361f38378989729c439c8c4987b6277220bc211064d105620b80850829307645a88750b2e307438e4c478912145c29286ee988b101c55c4c438b4e16a403543cd80ce01a41e64c4187fa03341904c3f93fa0e545074c3d89ee150a61dc757180930e61988c3787ae0c3a593cb2709352a4e01b8a92986b1ad420587469863075c6188ad69867252404547a591561e92618cae105ed30be22b84d6985b188c615c8ff0c2930a6554830e984f19e438c4c258d4a18c2432c8a910c92b8e571861498471e2430b487f915221fa02ec9830dee01723dfc8a90f7d305e60b88c498430f845b94c19885e2c8c1884b73980a0cac60c405d93062f0402e85dd0eda2dca02ec05900ba16b25edc64117b5307e45a884b9152212a60ec13f0bc9306e34b8bce983322d44088310902f20f440b4c17911a188a60ac3d50e71304e00880a317613046008848501b6157a607c09d01361a5434b86f10d0a25fa5dfc63d0caa2efa606cbcb0e6d302e04e809b0cee19e437786a512fd30261028632980f0f5418f4c05874a1c725dfcbbf0c49300e1ed87388f531ea403b4c018d2a1bc243ccb3b0bc921de43c887697ff00440968bb097fb2aec3314bfb8ebe026c04c83ff17f30d442284bf787221c725fac39b0e392fce3ad898297e325fc35386f097df071c13d4bed958e22ba5f5c71d03ae2fa645d880b05ed2f9e586871c97cb2c3439b4be38bca1c745f0c8b110e52f7e04c809701a2)) (q (ReplayFast.packedGroup 6 0xd442d8882b18ba11326afc6331abb071c13c4d21937e348452c832d13da0cdc50989871a5e28c2690c9bf14b2348450983db12323556400880315be1cec51885af0ad615646ab80d113d934864df81d71a42355417b4d2194b2200c5188369130e15ac6908d2f13da355e40788c106221cec57bc0bf15ed34be1b4856b1a5e1c3a6aac9bf14b20e641b48987121626144a58a310ad61c3c31e8d211a5e27b46aa887b1002343a6aaca7b0f222b7c187873b0e72321c0f785b11aa934be62080d10ab2156c19083230b9218b41fd800b042d34861ea83e719fe27b2028cd1b00a23482696c3931a7d2e5650a83d713dd070608c837880a31bdc4de805106521bdc19683370676284416a89eb1346075c0e0873b1186260c4848a2f01a233fc5ca83fb07fa1a541918d2d1a3208442af85c91a652e565e4887f01a22e546888a20972b15a45ad855b149a11bc320862296b715a45ad41c1930624242d781c1145e0fec1fe80d10abe156455c856914422e54461873906463464696ca4d042e1a5c00581c714a6134433a4d198422121c6994b9590fe344216ac9a313d6095e1ea81c199fe28ba028c6f705aa26f40e083d507d60f9c1f489eb130624240eb8d571a5e1cdc34a805116aa1a6c5268a530d0a19b42658ae70e5a16945488d2d05d202f41a7844a80a3075c6978d19100e20044048a9d15ca21dc3c88981128e29943d387a913d6241c5178b951aba01441cb81190efe095c1be4d5d8f4a216c5328d1f176234442f080530a6134664f58d19145d34be4f58981128e260c48489070b5e16c45178d19100220243c88ae50f86345c4d18d5d04fe0e5c54885870b0604541be825914a6132c5738d2e9abb02ac3d487b7176235660ca80c501d5346617d8b95815634620e0c1d71aae1cec39c85af0b6216cc4c189091ab220043c881c104fe0e5c5488379022a161a0e0cd59100e2a744048ae51a2228843e188010f2229ec5178981128e241c6af867715ae293423f8d5d0aae157c2b480bf13462e540e04d5f8d2a26044a389071aba07041cc837704aa0acc33787a914a6097c3bf41c197620acc15b81c11aa935765178981128e02ac4d18ce30ad2341c4f54d59945e1a544c08947120e34e467e82fb0156268c6ac87e9101e212467189eb01a215642af856908de28842308645093214bc3cd8a651ab70ab415b822c9ab321f42a486190c7a19143208a21167e29326abc9831212230c43f880505f615240558a2f0c32268c31e86450c8228846ab8a4c9aab1e043bf87cd0f5204646aa4d578ad211fc66186370aae1e3435885cd001634ca6aac2b306fd353e3968587072204541bc4bb18f4a29943bc8d1f08c6153216ac6f714221bdc4de8d4f0b6216cc2d78d3b07b60e4c39c8d3f05aa19dc48c88d5134628bc6a889eb1002293406887910abe0de42428487022a1a143478bb085ab0f6c1c98d3f0dee26f469d87390d2a353c2d885b30b5e355417b880110061e4441a837906ee10bc2168115026a0acc04882d105aa241c4a389a3145e354437887a513d61de42c580d109b214545b485429aab1bdc6a9c1d7137935464a389811aa2200453d8ce29aa334e44a3898119c635444074ce38622322467180c29aa31f641bc8d2b06ed353e69d873b1a9b0f6c5084d4b9056178269dca111186201469c8ad911921e3c46087d907b60e4c69d837906ee0bdc0de8119128e1dfc3e54b7792c225545bb89709a93046456782629a8f02ac6a2c4610a99350e0f68baa9a83159c25d4d3f815632f4598cb3105f134f6136866e9a770e4c0c8842e9a730e6469bc0ad05f1336e464878f11821f641ed839306f20ddc21681190556336a69ac17b089d34ce0068009006d34c601d849e9a5f1a143964d2d8e4e2a44336866f0afe1344269829304d209b4492800916ce029230ec1d70c3934ae159877c9a53147c6174d2793ae1bdc4ea4d2590b614c2691c7d11191348637b8a5a9a3f164c2c7879a9a3b152430c4d1b9a2a28f257ccaf9123134664d18d1781a20d3c1904d158dee28ea689c58f1a0134463228ac49a1f18642a482fa9a1b03440864d0b81562632684c68300ae227a683c0d10ab134160cd85ea9a0707d40f88a669a0314bc2f04cff81a20c8267ec39719f7074c17b4cf98a56126267bc78f119133d63d887ca99e70f9c1884cf18a4a1222677c5170a8533b61f583e9150933ae04a80910bd133a6323863099cf2804672c6f713fd25d64ba800d0012002c4104ce38f6e1ea2670c19b0f0a1f5a66fc6f7146133763e9819a96070f6c48c8b030e75336e3d38a6492330e4c48c4cd98a32148c25c4cd787ae0e542164cd584ee3142253c4a709561bba669c67913d133460bd81b0999f0b1c16581c8999b083c31d4ccb93d627fc4a88a5a999309dc649866e998f324c3364cc58112147c33a890504f1330e3248630989300e401a855a961f31245874cc187b60f9c4ee4c498e7625446244c798c2a30f633c8a56986306040974b9f8cf21852587c9f115a6276a4a8c3e70e7525364e08a51173e27ba4a4c0850bb52516041807f0bb5250636786d90cd924f60c280dc8067025c01949398382204a02dc00f058609e402d8008926b24744e1493181ae0c82496c2930cdd24a6033812e924b00e401b863a9243263c1ab89c2923b075c5664919866e) (q (ReplayFast.packedGroup 6 0x247c46f871d0e320e441ce839f1b261cec46188c710fe204443b85e109ca1de469389c3061e07bc3bb4d2791be256c2c885e109ca1e6c42e85e503162c544e3891f06a211341fd83fd1b2a140469385309b2b2574004800d001621b26c9c9cf135227542c8871d073e0e7438c8d8d12b6247c46f85b30b6236444e18ce10e72230c408830f03de07cc5334ce1939e272c2d885b30cee256c48f88df19c2299433f879a9b23273c4e585b10b66164458a89c70e3219dc38e839f073a256c48f88df06a219fc3cd8a6519c21ce4461887f1b1f256c48f88df1a4e27242b38d6899c31a54350869d13a2274c3238ce09b1b16444d483e707b6270c43888b5115e22e443f87bf15be21dc6828d21123e0fa41f5895b0f521edc1ed89c707ce270c4e58d791ad635660548d589af30d440eac1d50d0234444e485670e1e18f430b4d6b923e256c53288df0f3619fc6afca650f36118c3bd81cf0c3534164e3895d131e34bc4e5487187b6271c1f389c306a20fa41f583d50b22256c48f88df06e21c7438c8391073a0e7c33b844d0896062c33f879b14ca16c42f2887115be1cdc5aa86950d3627444e986470cde0ba41718d5e99c319b4375878d167e35e23e9cd210f4a33843e984e51a09349e688867f0a13073c53f42d585aa28fc16a89b51a4e0b54028832d0676142451a89e31476266c6b585911b19142616a8a351a4e0cec19b832d06520b5402883e907d60f541b88711147616445fa88af11722b7c43b893712e6278c504899b0a1235ae2d78d63144d349e16a89b505aa28d416a8d2700a133766758d210bca1e9409e8cdc9a4f0e6c69388f7126e25cc2c88bf5115e1e4456f83770e721cec58e82b30b6635aa6c6cbf51b172c3439d4d27873616445fa88b5100a2b6417b81cd0b222fd445c8877115e2b7c1f483eb126e25cc6934d8982d204626c3c6410c31361640288229b07002c4184d81801622a26bfc56b1aad34062ca8d0099c31e6c6708a649afb0ba437a4d7b8d2e2932296c52d0bd133862d88d211056165467085e89af3132c2a14d6581a2043a634c8090f8603b23e5c7cd02310b5602882d51492262c4e08d67065a0cdc19d89ef14b628544d38d2f14650b5602882d50f9625e44db8a451af231a46bd873b1aca230a6bdc39b02da35f41bc4d79948a26dc4bc8d7b18d225dc47d839b1afe35e439c4d7f87360acc1bb8d7d9aca208a6bdca45136e25e44bb88fb127635ec634c32d066e0cec4f28c69141535ee1cd8d6b163a35e646188c1100a22c43ec8d3919fa2fd41bc85991ae21f1c3bc4d6b87361e7c3d287cd1ad62fd438d85990b361de467e8285103f207c4004d6b916a22bc40287911ae20de23e5c39b0b222fd4457879115be0de41bb87390e760acc3e58d729ac3358c50347cb8b222fd44578adf0e7616c42d9873907361e441bb82b306f222e443b88b5100a2194458801f0f96255c48d879f14ca1f3408c80ad05fa06f43bd47cb8e7616c42d985af0e720acc40287cb065a0cdc19d8d6112a6245c6b54d6196ee3584491895f1aef1e7c3e6811903ae35d605682fc9ac335846b1896f1ad5358e2b58d069ac324ac69789328f971cec2d985af0e720acc40282f705f235c40e680ab0f9635846b1856b1aae156406889230efd35ce2d885b31ade26f26b8cd39023135be2c88bf5116a2014432839b003e251c4c08d6b94ca1e9c08c80ad11b70bf40e6877a85ab01441f583e707b60b5446d8979136e27945058d6b067631a6634899c9ad7282c4db839b1ad6267405582f9101622ec5fa871b0b32166c1cd82f910121f0c505835112ee23ec340879b0faa067c5b68a1b16f235a26b5c97918d334bc51448db87b60fa41f383eb073616445fa88b5115e22e44028adf10ee31a46b5891b11b6255c69087a514ca20641a080ab05fa35b60e8877a9ad7246c46d895707d20fac17b8adf03a2349a6b4c6530e1d31a66b3833b065216445fa88b5100a21fc1cd8d6903ae344417e89971a3a266431e8c689ad322d4402887f03ae344417e88b510fe35ac50b85731ad135ae45a887f0ad635a6387863d1a39359e2c88bf5116a3596402891c9ac724cc4b78d269ac3254c48b8d2685ab26f452283e71a960ca419d82d484af095c4d145098bca1cdc2f0818b0a12113422887a5053a1f4c1e881330335352e2c88bf5117221dc4578adf116a20141f483eb07360bdc56c81cd128e2604693ca671a4316c46a5405180a2349a68dc0a901e131760fb89c2872f192459f405180a20e5c523490d866e0e4c1ed880110061e4456f883506f20ddc39c873b085e05b41598513026a1df21cbc6f71489014668d8051137e297469089a506760e5c50983db1a590e5e0eb80ab067629641cb82f910121f0c4008adf0f22201c3f68985129624341bc83770e761ce40b682b3146216bc2d88a650f4e31745b680eb144602fc2b3855898bb05b40ca8118921b0cec4c3890d06e20f541f389ed06a20c7c19081ed017e03ac0c5844d08a20b4414e82bd045a0f44320815d029e293c2c485870422061428f8d329763201c54e8d10872f075c1cb8399072202ac19d890b130a252c17d8807100220243f68adf15ca21dc62e873b0e7228c42d985b10d2a2ec435082ad056e293c115864700762cfc5114c5d921626144a583d507d60f9c1f489ed1762) (ReplayFast.packedGroup 6 0x1d9c484898313d628446b089a3067602ac0eb82fb100e2a74634898312121d9c396867714f22b5c0d58a4d089e1b8436686dd0c0e18c42a78a2e98d317e422782e918852bbe1ed83d500a224244c18a5914221d9c634839115ce169c29f868f0c02182c2d78445035a1bc44d1869515de34aa634c90918d2167c51d4d798a7e182a634c76717821cb453c81ab18d135de174844e9aeb27b450989a50ee635826b9c2e90de131a622786e10c152e062db8b80965306f4141826295b32ca445748d79046230c6b94019803600643c58ad918d2235a6b9c3770cbe1ce260fcc1f1a6134360d68d0c9ae31f4445d4d0d869e34326b7c339171d1ebe250845508cd16d63d785b49ad700ac01781d7046135860d6834f08992f066b08099013a2f043054d55835a15945e24b819702167c6aa8587034a04bc0518b2a9ac3026404e86089aab167c2db86049a77015c42f4d27873235d246dc3371421014602888db13b226a44e78d3b1a4e1dbc4e383db1aaa16bc4e58591162a22ec458878f1abe263c6b18d970662270a6aac76f138e0f6c4e78d550e75357e19e81489aab230445885911629089e2178227086135462cb8d4d873e1c72680c875183a34043bc4be197c21c626a5c2ad056e08ca1cec39d0e3534ee46d805113ae1d94693c8db13a933762b48d06966707c4312490d88ae13b423348db80a208a44e088db14b62ccc19b890c9667270448e880b11762fd42c88a48921b1dbc50a48db8452014452e87650452296a438c197028a1792114c0510452236c4db876f121a282a0cec871033924364bb893b121a246248ac80505f1236e114805116660e6c46d8957123616445fa88b5115e20143c88adf122a0de41bb873b163a1ce40b682b30b5e26cc53287a71ae21dbc4d78cdb065626346b189aa969322c4407491587b61dbc4d748db96660e6c114805111b61dbc5a4859117ea22d445788bb10221e4456f878f06f21cec58e873902da16bc69d8cdd0126259c48a8d2696930e6c5a44d3b805a00bc48b8933062e358c4914cdd915e1e441bb82b306f222d44028d76969316446958b4917e9236e1cd83eb07d20f6c3b78cc111d6259c495859117ea22d445788b9100a2b7c43b8d2b132a348407488db19ba16bc6b04d2b86762e3a693c95312be358c4b74d0596920be260bc69f08e2305c5aa4ce197ea2f842f04cdb867234b2599cb3300a208a43b289be966708a40288765129626143b78a1307b60e4c19b8d2d134a2c0c2d985b114623554599856b1a7227b466d8a711aae1f643924ccb8ace29b265ec3db0e752cce2d78d6314610cfe28e84d684af2ccc2c14229845226f419f832906760cb44f58a450b222fd44578adf0f220e6c12b873b0e720de41bb8b1d0b660acc6b7433f948a26f41cd8d4b0b222fd4457879115be0de41bb87390e760acc6b94229948a01444de8a59067e08a40288a590ed234ea644c3931979320e01d849a966706042c4419b833621c63cf87d689c717a427185e49037084c31d477d841a0c7a114c22914891c961bc837702da34aa114c22914750b561cc8c82850b13a43cd422980a20dc41148ccb137a0a1419d8a5913d60f9c39242858b6216cc52c89eb07ce0cb45388d5107260a12114c051045226f419d82d514b21c966968284845326f402882290e760b561ed82d485a70954337422980a208a439c898105a50cfe19b828485a70b4c402891905a90b4e34a85af10460b4c1cc837706f229644d18a2f04aa045406885870b16157c39285a308b2147433784d685a720dc41185b10b660b541c98337085a0de416989470ef90b5652c82858ed22842114c3db045228c43b48a0684530f6c1428d4d069e08a2142c3db07aa33fc114c9a50ed22652112c39d0e360a141bb42238d3e31b2074c3eb07d22992028c2d500a203a44ec41d58d0223e20a4c3db1b3103a64e689cf0b2226a464489d504460cd44e180e911862304463887f116221dc38e871910e236441c8839d073e349a074c9d513523224111833513860cf44e389cf065216444ad891f067e22d445c88bb10fe219443b8d2101d21ce439d89cb0b662ccc0ea87a51abe216c02980a9032a15342f584610a6103a62c88d21123e0fac4ad83e90f521edc53287bf10fe0cd44e1833d138e164446f89cb1af235ac1cf80a9032a05243bd8375018a03a411482250f9d0cfe4d48c8904460cd44e189cf13aa21c46c8873a844727546448329139e16444d482231186230443f88b10e3a1c641ce839f1b1e272a111cc891352273c19f89c307ce263c4ea83290b221ce439d89cb0b5e15ac2ac870f017e206c45a887f10220c5c11181f713a2193468889c890371c7438c839d073e338219fc98f13aa16444ad88df060e34146c688c111621c7438c8b15073a0e7c19f867f0f36206a6c6c73b139616bc6b14d0587b634126acc4eb0a8532264e7895b123e237c4d489d51b1a364c45a88af117622c443f87bf10222b7c3c787390e762c744e585af0b66365c4c78d99138e35644e1830f191207bc5334d59939e272c2d9895b123e26a4183835116661ea43db81d51ab2357e4e785b3135233846af4d99872a06642174d5f92b6247c46f8d5f16670d4434a82a90d422744323870f0c621e342a98b331b29365e6b1856b1aae270a6c9c9cf135227546c6859112b6)))) (q (q (ReplayFast.packedGroup 6 0x20c42c88c3b065622d445d880510221e3c17b8ba70619068e6bf88d9000e00140018015106624442e081a3119a1d3c6dc8744919b018402f82ef00c637941e988331222000c0038005002a17046bf88d903462334045c06311da23940308007000a000c1ea83d710520e1c045874c8347159401180210346033c08548cd91ca018c476832b000600140038de5115a0e946bf88d9002a159460c88331222170446680bf01ee2dcc2c686050eba22a2466c565000e00140018b2b104120ce03188ed000600140038de5115a0e946bf88d9002a1594472832b11a62334011802107c21d4c00b8311017e042c0c5842f10662b7c39c8b1d1bee338a00bc753074a234c4668017101e20444588803106e230c55a8c0505ee37bc217873b0e722c7414784e902820ab40b38a849c170b0c3374e098aca1562703c2750ce9381629285569c030b3420d4a8f84ea2a3a6fec3a507c20cac46188c904432014408878f05ee0c3c1108def874a1d4c2164d37874634da5c9c32b07ae2e4a045c2c701161af413d4ddf8ff60b5a6bfc007000a000c6bf88a89b8b1cec58e85b49aff239403188ed0656001c00280031afe23f437b88ad1b7b0e94055859105f220146ddc8b5187535fe47a80e1000e001400185631afe16346de88209aff018c4768003000a001c37b88ad074a239419580ab05f220245728007000a000c6a28d6992022282031c007000a000c48480631ae92ec60558bb09203194c6f747d381da2e641894063800a000c00389090df221b46ef891111ca107c46988cd002e018c43d8883110a2a7443e8adf10ee202c45b8e0110620cb40eb82fb05ee02b405583ab11b223a447e87510b22321c38c87d3002a0fb46bf4063800a000c00389090df221b403188d906d21514478830b1b922372474c57111d115161b4857303e71dbc6b4406391ca0014001800700c6242437c886d1bbe244420f8545120236ec418830b114219346e281f30cee19e445286a51bfa19ba6e2c02700421d4447e856d1b890c2e0eb8d1083e70cbc05581d705f6200453d8df3100a22d440487c315be234c46680171c0a367c701871903e60eb42c885990f0a1e6c3eb8a65033e0c2c58e4dbb86ce193c6dd4e05800e00140018801100a29ec45a83130e3202fc2c8801511fa20842b18b2a9c07341438d45458a8a2374700c3671b9319546dd454581560cbc0138021000e001400181d703ee190456b8acb158a0bec340867f08de2284403880110122014329888d14f621dc25b8625061e15145bc869f0e6237226ffc6b1058618ca6fec2750d4a37ee10a86329bf31a6c3d24df787de0c440b8873a9beb0e1c161827a9be70fbc06083109bdf009c01085410ac212ea5acc76916b1018e0038005000622a40018005000e018c6bac6f7115923a61b48d7480c723a46ef88e500c637bc6f188e09bdf001c0028003115237bc6f8c56311e937be3b88def12220f9c6f88007000a000c1b388311bde1c1c48e880114f60c4418780bf03da07dc00a89010ab21e3431985c30d62022a6f8c39b1b6b36d43874d75804600846ba4def80460084194832f11b224246f6c5711ae9018e6ef891111d2239400380050006378c4368003000e001447e875110420e6c38880631bd716445fa406387ce017c03188af15be1e444a883790b5e04542d685869bc7001c00280030df222a26efc007000a000c6f18ddf0802100c04585cf1041377e6ef87630e8d2fde5fb83889bd3205c1894de785c6113a6f2c007000a000c37b88a89bc7377c416c7630e890ebe3c2882d075d3786095858b0cd60e3a6efcdb9000e001400188a908061d7c3a485d511e937761dc83869bb70ecc1c34c8587d632126ecc5690ab1375e1b28cd09bab0b7c1674dd3840e0fec1924dc991a6233400b8735057230746e485e49ba309d4337454591a6233400b85990b36151430a86190d0214226e7c6a5072d373617d8dcb8c2615326e4c16515092c261ff8b089b8f1abc3194dbb804200946dd4dc58a8212ea60cc0230042044c087818b017e30626e1c7471b731ad46dc47e18eee1f840ed4c018c6218dc3588214909b07dc187880f102621f43f6884d111a1854119849f0c4a19dc168852b1801370602f80230042044c08780cf03652ec60eb8bb105f536fe00380050006191c32a883d17b620c26b2c023004235926dec5b70b0e36745954dbb85d6094a6dcc6b3011536de1fc875f0e9136d60038005000619543298831178e23c26d9c17b036536c60ec861690d3019c0328692893b21a424e4daf8ca612ea6d6c455091936ae1c48297071d098615781bf04c136a60eb8da790fe185a6d2c17b035d368e4bc800b001222aa6d0c5870b160574277806a94fb074453e4c0783da301a6cfc3ab0d021c6a6cdc0310f36366a6cec17d01b5366e287817314c9365e18882b50625364e1058355049d36461d283391939363e005800d006935d60d6811298d31a943194aef95de1c4437e4aef87b60f9c0288aef0dee27b45098c69072235843b683510e1e194c0198a23178e0cec4d28d55146131a637b876d07ce27b41ed8a1306a20f546ba844d031631a46b0c563146131a6055833b06a21c3c3298a2303ae2db459c82fa95df01445778c69072235844d18d8d8aca28ba6b0c33b178e28bc2b08a2098d329641ed83e707aa) (ReplayFast.packedGroup 6 0x257472983e10eaa107c397809d0136222c37886f90ee9394e4c3898312c239744ac86771ca62fa619881d7074a2fa455a488b8d2a1a9439c897b118619040fb888a9cbb258404e809b1cbe1a544c186550de61bbc3b28677130e394c1f08e5d116a2ad2732c25304a2070c0f44e6388b211a272fc98312c20f845e089790eaa397c39c4e618dee261a72fc96107c2230c32a89611ca6397640888050136025c1958d5b03da093412881cb06d62f444aa4e5b8cf22ad272cc00f025d395e1d48e558b361c7202cc099012e01640898111013e02ea5b8c6a716e12f6604e809b0d5a2f62729c6f912b939461a68c4e978325c44c1876d1781393e1ca871a9c9b134c2c14e4b84f219d2724c4bd0b05063e0c785e4847f0c9c11f83209c8f06342174e45825a0e32721c6790c2d34ee69d85309c8323842174879833221e271fc12d0b1138f65e587389c77164471c4bf1813a026c33b867917e138e623086151c6f2a7445b87189c6b0cb446a4e33867623525e0c563178138c604d809703da07dc4ac83670caa0942717cc71042938b60898111013e037a715c4b91b5a12ea714c2eb0dd92e3632281d7171a246260cc32318320c82713c2770ce50ef61dd83bd00d52a2633382a315122b9a712c4fd02ba01aa711c87f0c3138863258e1f841218ca22fc67f08bd38762ea8e1388061d226f2c4010e8d378e4b0800b001200344594dc98ed20bac37a4dc38e722c746f582ad14c936862a087730c15363e4aa800b001a002442a4d5b86560c3a699c1970b26179268cca9b1455000e0018da099ab000c6c74cc980063462663c0031a65324e0018cc898a3000c66a4081800602024a2c003128931260018cc680ff000c03f4035800600d2041c003010500de00180369887000c6244039800600e2492c00312492dfe0018c4295cf000c6284a918006324a546c00316fd29e60018a7894fb000c573491180062a42035c00300d524260018a8c8d17000c34549018156066400b80f10ef61e5402048fd829e04ba47cc153089d23c60ab81b091bb118c53e45098c2e23e4284402783ea356c31240218316181a00bc1d105f5001e1a68324800b15b40f94003804e1d3c00b8007000a000c00a802111fa379445687570ea2242445f891106a20ffc4808dc28043005c0038005000623c445f802111ba0d346e488a89203005c1fe802581b20c82010c00700060014454800700060014010801711e222fc6aa8855004e1d3c2b1890106a21be4387886d06760092478c007000a000c6f288ad1212158c48086f911e221b41d28de31062382e19b8bc69bc7009c3a7801706aa374632a870e9aff1aec6e84d758d6e1d1a6b4c85d0c7300ec69886390935323634083a70e352e9e0be80dc91eb1b2c30348d98c962d12013c8d9002e001c0028003004e0d5445448ed8b9a1562410c4690abd009e47a8007000a000c46c80171c2635d4410802711fa16dc6bf8e0b000e000c0028855106221b41b785630ab202ac05f8e1b0f7a03b401d8d68804f005c0038005000620c46ba88ed11b2384c01380211bc621b4484835710aa06640558e1b0f7a21cc5d38b6d1142159c2ac8c8d1b5d386e0eb880305f52086003800500062082705c34b115135d646c8017000e00140018351115135966b2821691b323646ba890903e6159c47a4dbf825e161a6b2c2cb1c1523a622686e5089100960028003000e1be443688f111d21dc442a846101563594441888515ca202c2a6858d05f6208400a81d70b6e158c46e85570c02009428b84689acb001c00180050df221b42308dbe91b323c44848d75000600140038dc91062384c0028003000e1be44368bb1002a359446c4e198d2e1ce25d3c017000e001400180bf01a22e9c42a4e17833203aa6bac007000600146ba88a89be334dc3bc4db58ade12ca6bac007000a000c6ba8e1711fa1db470988ed1c2e23f46f880050006001c37c886d074a36d270bc0050006001c6ba80050006001c37c886d11da384c00a8d651b7a215270ac3e5150935966b280169c270ca400380050006242437c886d1c26215419d833911ba372445f4e1392120ca400b8007000a000c00a8d658ad63592708c4d10d5219b2012c017004200946c9c64f1b25383e2c185270cd9383635e85cf0e9937ae0b281670e7537062048db98e9a1b3c3a44db3869e03445a34d7f81a215945954cfb88121d32584c763161130661648216974f066405580ea91cb1c6c470c8b11069234e1a781ad0891233610b832690671d8c41943f182e60fc2419c3ff0e8d18e628285328a0f17ac2838530802f001c00280031152005c37c88e0802f005c47a4287874233ea0d1c3a105ee0a1c2164063841218e202fc6ad0e99008e3ab8dea802f35fc46c8007000a000c41980631afe23640d18017019e017c0108023021636cc2ac4061817e2dca00bc007000a000c454806311da2394030891107c2068c02f81b31afe236419580230042001c00280030ad61bdc08588ad017e005c188406180c2000c00380050b962082186c275071d01866f280608117143c311406180c6068c02f81b31afe23641778061000e001400188ad07a6022c18688338ad622a2186c063034635fc46c80230042001c00280031b82042c05f88a900c623b41d281a311fa1d5c6bf88d911ca001c002800306d6)) (q (ReplayFast.packedGroup 6 0x16bc37c86f713ae1a5475b89cf0ea22f9275bc6f91d553ad62db89cc9d671be437b89d70b223ab25f2cbe5184d3ac637c85c313953abe25e8abe9d5b273c755c9cd0b6e272a751c1870c6618c42918a929d2f1be42c68583139933a637c8e9719d2274274bc9d30d2e2adc4ec4dd584e21be437b874d070e27641e98dd503923a5c0f6820113a23a8c5d54dd5838637540f54a8980b204b4092812b09a2132c2698d9500d621b41398a890cde0b346678ea985420e1a544c05909a6132c092812d00d62a240404ea780b21be458989c512a232f44e189c706a20c7c16182bd089611440aa89089d4b1c1c2254ea38c8226a2750c38913893a7e7278e9d961a32f274dc69711153a661a8831e9d2f083c0e44e9589a23a4e26984889d23016432985410ada07cc300836906ce0114747cdaf097211542474c2d8c7e30b2746c6530ada12c2745c6f913953a2627784d697470cac5d14e8783ae26b249ac93513553a16195833713553a0e2c5858302a204ba740c0650b5939fe051812e9cfb01643a48e390e8939ee4e389c3131e271473cc33307ae331266ac0590012335273bc9d1148228344bf899e9ceb164451a43ff8eb60ffa737c1d11501398e5c5858b0b06054427c85ac9c2f081c18f4e0581560ce470b41b5836606d40a98043021d2c4e02c827515cd2b260ac83d287ff1bdc7378a4f07fe1d1c35a8e0514610ffe37b86f913ae0ffc73a8b13142610045644b139cea0e4c500840b159339b43598e770e890ffe37c86f713ae291c1ff8b131cc61d1434a82cd0d6639b4201818314260cac51885590abe15ac2b3846f134a288c055863f05f22b243114e778ba628c2731ca310b9628f21ffc3d50dee10441ff840f081239b45098a011cc628c273ac403081a284c1c98a009c0b1bdc3a48e050baa39b2739c6bf0e8d39c623d85569cdf1bdc2e08a309cdb0164005800d001222b2735c48d1cd312dc25c84f308d517063ae85c10f91398e2e986f90dee275c73185571a0e14944d287450e9e336a731c5d30e022ab2730c56b133d38ee15f82508b8301642b185c10ab21d142ab8e3983062ae2702c5d30e921d343808e049c63010c1294e21808609426f4c2cb1315374e06c85589b6325fc4cc498b80b2262a6cec6790d4e28b2577c2ef15dd366631f8e389abf18fc71d4bb186762ec2114c2ef0451357633e8db095df087c57748dd803a2372114c72f0451340e0178d02998f1d546af41498eae0522662c7571b31066e048819a850f0cdc1434bfb8a4e33120eac64103a92fce3588e2097e31d4c6024bdd8d6e18ea5ecc34d1ba52f561618d5c978314747314bbf814636725dec05900160024006883c977701640058009001a22fa5afcb5f16e12e9e23e8cc29723028c5d34b7180b20024006800b12492c4e4f686f713d52a4e02c8a929317002c66349878f8a21aa4c1c3e7061d25e61d2897186560bda24cc84f093125b601d8b1317a125a6008812e92ab1d4438c49138736380a468c0ab065e0be204dc5b116a902661cd871a811b0f846ad405d9bd2224202cc05d1316260c3ad8983011a255402c856b12e1016602e898b130602645c8809b0ca625b432a89b9177a261c468808d12aa2f044bc80591c760da43ab896891a3260c46889131cc125ee0e281e492c309dc3374959874a36a445a871a8e1721f430a423384060c7a04ec00f017502364688b91011a18f404d408d96e201744c58bc112f21c2c4bd809d1722261c4c188d1110a1fbc43d8a7b158e1d5c4b4809b17f61954329896112b225b419a8e31177e00ec31386950a2208cc11882ad039e02345ee831496e323445c8898712262f044bc809d12cb2a7445b8e5e922701745f8898a91a301745f9898a813b2e4402e898b130e260c3ad8bf1013618f43298bbb0c29026e02e898b013a026c5b886f28fcf0304077470b80ba262c4c180998eb62f62046c913011a23440608a66812f004c244407d8c96094203dc3b900f5017602e898280f71da4396407986261f9c118405d80ba25a45e0897900f225ec37b89870ea225942c88719116a21fc03d896d17aa25c203dc09b012e118430d8615039618f4322895906ce094a03cce610e1601744b48bc112f201ec03c807d0b221dbc04c832906ba0d441b383691b2a25844ac895503ae38c43208bd11592189204ccbc112f21d4404d809908a2114c1ea83911ccf2f9c39c470b80ba25a45e08979013a026c34a870b130e1dbc3a886f10de619dc31e86531c7625b272fc5910e31397625c8e5388aa11aa6dec0dd183136b66d78dad0971303e27484e50bd5302e14482d68a5b16c42964be98eaa2dde2d983e50e7501764c1805d060e2f044bc807b00f201f437b86f9130e36545bb897f867236f24b2c647181525760e181e480bb01744c1488b87c219040fb87659c7a189202ec6f700b91c2e3b28c0e80bb258472e895906620f845e089790eaa107c397809d013601ec03c807d130e394c4ae867912fe222c37786f10eea1c2c02e86470ca625ec0fb896511862b4c4ba89710b5e160c731855692cb204458d495d9ca6261c4b083e100f61cbc03c841f08362f044bc875512ba25fc5f48739118222c444a871b0cc60e441ca825512c92fa63978bc1013a026c34a86970dde1bc44bd86470ee925765e0897912c2261c72e895917d2) (q (ReplayFast.packedGroup 6 0x11ec2ac865312b6237c48f87030dd61bb429e82bb052601ac6ca813301aa1de462181b90eed223e02c86f913a221e437b89d71392118431f8ec30cee19fc3408cf9139e3b2c38287010e1215ac4c7804718ba2f042af888f1d9f1bac6acc5151ab1223e37c863f08c212644e9895b11be1a5435586a9111e3654311862502be03642388aa713853b364608a7098bb1be424c89d310f219b433986950d561aa44658d95111e188c312846f03da157c12780d918ba26a2447c6f90dee275c24c89d30d561aa46ca86950b2221e458089d912b6237c48f8889111e22344318877118a1534690873901520f5467689cd1bc22712765c6f90932274c43c85590aae2f0433686ab0d523b266ca817d1d7133e637c89d1139218fc230849913a621e43b685630ab2155c2378bc10cda1a5435586a90c4636544478177109e33e43044ec38df227444e4863f08c221e437b89d71abe18544e78a9d0ac622dc2ab871917823a5a759c3e7062d3ac638286ff0c013a9e1a88eaa90f321e437c8ea70a4e1bdc4eb849913a61aac6ca818102f6061c75889cf0d2a3acc2d786a70ede27643a88737118222c438e8391089e0e241758ea180a2271243cc6f91d4e149c37b89d70932274c3558d950302061c75889cf1d6616bc4e3887913861d5c3538ea113b13ade38c8b0d15a521e637c8879138d3aae0c28187064121e61838ea70a4e1a5475985af0df212644e986f713ae1aac3538eb11b2a27644e78185030e1d4c190873710f22482753c6f90932274c75386770cda19bc761851f1d6e36540c28ec91d56270c190870706a20d543768eb585260bb2755cec91d6e3ac475a86f90dee275c75386771d56276475985af1d96271402889510caa230471488b1162a271a765c0590df212644e98ea70cee19b428f8eb71b2a060475a8ec30cde1bdc4eb8eab13b23acc2d7838904de0e4438e88af15be2b4c4e383b700d6132c4e64ec98df212644e98ea70cee19b428f8eb71b2a06040c28eb50dee275c7618eab13b23acc2d787030ede0c844e389c31d432b4c46088b10e3a2c541c88ea09d6f3ad437c849913a63a9c33b866f11963aac16182bb04ea271475b80510caa1bb4381824a9d6b1be437b89d71d4e19dc761849913a619bc75589d90e9e1d4c3a889c7139e3ac415d8ec70dda1c1c2284ea78df21bdc4eb8eab13b2272c75387511d6a273a60fc6f908c21bdc4eb8451089e1c1c1b3836907221bcc4d4898f0e3e14ac3228c1e9d8f01642f981ab15221bc2753c6f90dee275c75589d91d6616bc24c89d30e3222bc56f873b07aa3b1c4e78eb116263a9c4e2877107b6271a763c6f90dee275c75589d90b5e3acc38c88af15be1cec1ea89cb0932274c2ee89cd0b9217346ca8b13138a0f6c4a88051138e270c762c20717053b0e0c386f90932274c336866f0a3e3b061628d949d571be475589ca9d7b1c241284ce98c8e3a8a24cc6f913961be424c8ce91d57172c4e64ce98df212643ad8ab70e921ab435986b51b2a060c0bf89cb139a15642af858b1577159c5e044998df2272c67484991d561be42b385590aae11ec6ca81771576273c579c76d15e52aee7558ce90ace156437c84990aae11ec6ca817d13b229b44e886970dee275c3a88abb139933a675586f913b21bdc4eb86791392118467489d10d2e18fc616861508de21ec54e89cb112622dc2ab8abf0ac612f44e78e9712a933a637c8ce9139e1be475e89ca9d7f300c5868e4e9577162c2c384bd0b1a2afc55d8c269d7b1be43b6864709323aac32e878d0ac636542ac855702fa05dc24286090a7e135c75cc58b139933a637c86471392118424c8eab13b21bdc4eb86790cba16444aa88b5116e21fc43288990c2a186c2a686450396272c05389a90f1a27346ca8dd51d7205f42c58587097a13bc55f84d70d2a11646744eb980b215642af87090ad6121402380391d5b08141274dd581aa04a405244998df2276437b89d70cf212644e785910ea2255445a887f1baa27242308d5f0c2a27443228bf31351375675686f91d1627446ea856713953a2e1cb8e8a9bab1be44ec8ead0dee275c33c8499139e16444aa88af15be22dc44c88b517921d440428eab0d2e386455f83d5097a272c2ab8559139a11dc2c1858b02a2028c2d68e83007201a46ea4ead8df21bdc4eb867913b212644e7859112aa22bc56f88b7113222d45e4875105523aac4ad88df123e1a54358866313a2272c6af8e1917ca27240b985b10ace29942ab846f164a06fc3bd44999d561be437b89d70cf2126434a82c1058e0b3435889d11d5a2724616846f197e272a756c0590df21db475589d90cba1bdc4eb86530a8215b474886010dea271c2c68a8d0ea60a946138387115e271456f8c0289331be43b68eab13b21bdc4eb86790cba272c2b1855708de12644e88697185a27242a086010ca6016437986eb05ba2a32616c4611859126623786f90dee275c33c864717e60e5c31989a913920af4230864516ea1854295849911053aae37c89d91d723ab434b89d10c8e18cc3188ea31d7a02145f98b8505863aac29186f913b21bdc4eb89cf0bb617643a8848500a221b45a989c49d7b1be4756869713a23ae432386310a46365474585cd13993ac637c8eb1139616fc6ca4ead9d6616bc37c86f713ae2f943a88eac9d77084c3194eb99d66) (ReplayFast.packedGroup 6 0x314602c8c5098930164624400b80b2002a004c0590011003602c800c988b01646224b7f80b22dfa573c05915cd2a4602c8a9096fb01645be4a8d80b22a3253cc05914f129f602c8a7c92230164488404580b20112023c059008d2ae602c8ab880d70164035490980b224221d7c291075d3bae02c8387071209bc092806a9dd301644c58009001a002c01c863497870d4c5e14ee78f3a045c3d44ee5854207a2771c35319fd360602c800d1b0130ce02c85cf0ba230ca770c6791b313b7e4f281f714810ef602c83bc9a77238472748718bc221c469d4e398b22309a345c0590d1619ba6c1c5570abe15a406d48f580b201ac48884c70b051b2636488f4992f1d4472f451180b200346c1442180b20c8c31b8e390c650ec629082898b162b742c1816f82a239fa0a1c187192d009e19681f70c82075c30c887b110a2b1c53d87ef10161894313830f0626009c11682f705f614440b782890842050c3d283b09dbb0044007846b00d207a276dc73d1796189276cc6730cda0b1c13c4ed780b2002c004800d105137461b3876f1ba13b5628e845909a9133e00984cf04f53b4e02c84cb00d63b462d0811f0b0d3b2e327863295ab194456a4ec981ae0c9a73fc17d1cfd3b0e30286df0c053b06092838c9d73195c25c4e978cae3362745c69713a5388632b8e209bab05fc2c34dad8ee638a26cac1ad0c1133e613087db0ef12a2632b86f490f30b743784669856e275224dc0590e4e35cc5bf449980b21bb437582e90a7e2dfc53e872c856f1be437b89d70932274c43c8b0113b20adc3528647184a18cc23781ed0cd21d3c3a88753139e271c4e585631d22156438789c9017e0ca41b4831b06ce11844c789c31352191401d849b108e29ec18946698df20adc323849913a61a943198c2510f219a438089cb0f1a12142ac8a890cee19bc16181c71b2a317606a807e95131be424c89d3056e1a9443c8b0113b219a43b689cf13960e5c4e484610e02156405f86f713ae16443b789c70c8e18cc0f68719116a21fc40886150c8a26a45a289c307c20c5a334c6f9056e191c24c89d30d4a18cc54486f3057a19a46ca878d139519a602c86f90932274c15b86a50c8e2a243758a910d1218cc61288791602273408f858b0b0e000c22c86690b42056c1c689c51396375403f820500a12a2602c86f9056e191c24c89d30d4a18cc61288790a2e2a243448a9118ba2b041618bd51b2a047475c4c5d80b21be424c89d30d0e2a4415b8647184a145c43c845909aa31742c3811f024636545c2886c98bb016437c849913a62a4415b8647184a145c35285a11d162f7a544c0590df20adc323849913a6309428b86a50c6621e4336866f0dda116427582c3038e0a4c5ea84d51b2a01fc0358a890b0e000c0ad8389183f060c05242b78df20adc4e54af38de61bb4295867717c21782447cdad00b2091c02242b780b21be424c89d310f22c044ec89d10dee275c15b874f0ea21d4c4e789c70ac63a442ac85571d9627242378bc10cee2a4474b8c2d03561a5430486050cea14ec370815d183e2d9c76042b78df212644e98879160227644e886f713ae256c46f891f111e159c32985590aae02fc23d847718ba33e45798d9502be03640be80d50306270c1c78c43138a06e415b4af380b2159c37c865310f2155c23d847718ba33e424c89d30d5619bc33a86890d0e135457989c51512000c1c64af380b21be424c89d30ace194c43c855708f611dc62e8cf90d5619d4337868709aa2a4415485591602276437b89d712b6237c48f8af30b0e16342d08719139e22bc45c8adf10ee32146908a650ef606e443680d713860f9c7614af380b21be443c849913a62c042b386ab0cde2a4433a855708f611dc34384d515e6263c34482a90ab2194c37b89d713b2256c48f811501462efc621820d039207ac10f835503e61c3c18f89c70eda0f5472783951d3e273c45788bb0b6616c40cc87910f1e01dc1bd84310ffe0a0416b4af38df23b442c38c7702963b2457980509da316840ab815b00a23b261b58ca09d8702fc37c849913a621e458089d90dee275c4ad88df0146161c2c685a10e32273c45a88af10222b7c18b8b1d190e2a9a67cc8790ab21be424c89d31602232c67c8ec91b2a09d413982c30576271443680a31d8619a437687030eda3b4a764c8790ab202fc37c849913a62c044ec86f713ae256c46f891f02be03640be80d51386310c0dc8277138a0ade1f382b70b1a161c4e642b78e3222d4457881115be1dfc18b8739163a0adc3d44ec38df221e475c4cf990f2156437c849913a62c044ec86f713ae1a54355866b1b2a3a5c06c80d50e32270c62188af04ee2b7c53889c498bb21e42b3855708f6156437c849913a619dc62e866d0d563b2262ec67710f2159c2ab847708f61be4329849913a62c04761866f18ba232c67c81f30e1e1db44e78ed11b2a09d416182bb138a3b4e12580509da31be437b89d70b22271c43c85590932274c06c80d5188609dc4e28e7b11c22c52761c8790ace155c23d8559017e1be424c89d31602276434a86ab0cd6365406780d902fa060c4c789c3071e27141f38a71118620441888329066607cc4e34cf990f2159c2ab847708f6156437c849913a6033c0658d9504e6310a62ec0590df212644e986770cde1bdc4eb86810cfe21e42b3855708ee))))) (q (q (q (ReplayFast.packedGroup 6 0x147c71f4fdb8abe155c2b58bbe9fb335cc0354d1993c234644d94fd786f227fa7eaccdb13493f4e5e58bac9fa30e4c1bc4fcf82160c640894fcd8112104a7e5c6970e7d3f26617845701053f1e74389c49d173a2c4e84fc58b9200340048c429f87120401c4fc18d2e283206ec0a301b93e3e45b8e4f14213e1e52a8697149d24a625484f30a851e2e5c589291f0e3c8437f892917163e1c2c18f210e821e2c7cd8a870ece3e3c0068fbd8b9228ba7c7cb8b009212ac2c4812d128b310c4a24f219e421cb27c3c9290f163e3c7c3837117163e6c7d683d508ba18f432986550c8e0124236800d00d2160c2e485b90a4e16bc37f86f105da0fcc37c8f6d14663e2c4618fb70e753e3e7c38b8b1f360f547c78f851f3b00246c04f8f9716160a7c3cb8b1f3629d400680090092194c6c0478b92522e2c7cd8fa907aa022416682c907ea102c15f84050b12160c1c08f870df61cb437b86690c763eec3a785af1f5218f43b385db1f1e02fc016878b0ab612ac23684d91302296c52989eb1422293470c8f9d181a230c6ae81fb0eee20146f84fbb93d60cac5084f8f94b63e3c461873a9f1f204418889ea9f0f3eb422e89698b5e18f4378874f0dfe3e747c3492997163e6c7d689691f7a3eec20c8f8f1252160c29387691f6a10dc3964fbb97163e6c7dd4fbd97163e6c1ea8fbd1f1e3ebc49485831f7f194c7c24fbd97163eee53a8fb98b1224a60068009125211aa7dbc75114513e162d785b914b63ddc39d88c11162294c52c8e39148925a67d682cd057e3e144b48fb58ed21bc24b4cf850dee02145c58a870b123e142c18969082a3ebc25582bf059a02247d68fa91f2e1bc432b874f0ece176c2ad83191cfe01940a781e5060a3e924b4c08508021d0439686fb079a053c4b4846a9f0b2e2c2c48f850b053e5e0508f969f0b02147d782bf059a3eb422e86f10c92194c31e83d50e823e127d9ca2514ba294461e8d5f14913ec663c8a5c9f5f0124236801112513eb625484f308d93eae27986f0879f019c03483ce9f53128422a80489f3f21fc30a4f9993b227bc4e08a51142a30f419683a511a907860f082a68a9f153c2444edb84e20722543cf991db6004c22e846b1716012427985830ca6061c00582bf081609c45498a869e430e042c44a8787aa3c845438f9e9f4f3e047c14fa580a227fa7d1c2cd058a19ba7ccc01308d62e2c0338f989f431dcc3784f9f8b5e18f4378874f0c323e7643d8adf0e76296a7cccf991f37061c0bf85849f33003c09785889f2f05340974f959eee296a7c9c9cf0ea227627c8c10f0222054c05d4edf9dbe26da76dcedb010e003c009846b00ce04bc7c7cb8b0b113e3652d8f771efd3e2e43f8f898c322e7c4e981d713753e1e5298b9f14b13dde7bb8a589f0b1d3c7c1cf7f14b53e067a58a589eff294c5268a591c322d445cf4f799ef235ee6bd8a529efb1d843004edb80263b6c7bdc65300913b6e009845d0c7a11ac5c5804900d213cc32486571db53de639c8f759c46230a76dce2701120f542c48583070a16bc2dc85cf0a4e3b6c0e481eb0df6296c7ba8a589db70f540f6821b07e60bb4378874f14b6293476d869714a53dd67ba8f778ea229127bac73b11863dce43f8f71973e294a7b7c2ed0eea1bc27b6c94b130a293c4df89ed004e275a7b5cb510c2929be53787190b22282a7b4c3c100d53d9e092815907193d9627c845a9ec701ac2658c489ec319bc3438a911ebf0ef47604f5d8592106a7adc06700d20f42118c1d7066e08c26cac7731b293d661ac83049eaf07d434c86249e47002c7914d798ee635e27aac3fb08a101f6175807c9ea7118443e8863173639be5628e6f0a993d4648883c90b4a167c46783f30256112c227834f03613d3e35486ab19a93d361c8828b0e3a3d2e508875314b53ab60ef8eac96c315045b04f498d6e1d327a3c1e306093c1623f8f049e8b03241b74f43863a18ea7a0c39b01323cfe6b883789e7b1ad43a64f3b81a20d3c1924aa38d6a2a8a79ccf110c753cde16f82489e633c7c2ea8f3095ab082c56a4f3589a619b2799c48500713cc678f85d300113cbe1d2842e988b121c6228405080e2dc2796cde90c6d3c6624383fd07f63c62795c4850c753ca61f983889ca3082c1a6864b1ca13c9e53e872c9ca310847284f25857e1bc2791c009001a229a790c527030e0b340054d1b8326346a78fc0d70abd3c761fe8a93068a0fec78dccd506453c660058f109e2f1abc3588cd49e2b1bcc375829f05d93b662698ed89e270d1c6274f11890a121c00480389e1f05540d74f0d801a002400580149e170d1c57f4f09842633242af44c1898214a4279845a9e0f0d1c70b4f058ca218d2781c51709113b4e2de8ed29e031aac17086ee9dff0d940d6810c967b2cf42f34df98d3a37e26e1c64b1b910f0e37286d9054d0a2e1e283c300d50a162c38583024a132c0354141874a1d4c41b88b5118637bc2178ab5180a0a2c6e1814105093bf61ab8355008932461df8c909b4b182c6d286009df72b8448e4c0d8d2e30345d54cf18c6633c431b427384e6002a77cc6c30e8d3bde37186049deb0edc1da806a9de70f041df806a97fb2e8433c8bfc9de30fcc18f4eef866207bc58d4eed8fb23132712c6a90d56002202cc0591c49000e02c80029a5f01646974cc980b23322649c0591925) (ReplayFast.packedGroup 6 0xed452d89d514a629645088a4d0d2e2af2122c203063e09140e4490d9f9212841e18c2f0256243481390750b9e1d3c61a800a921b195c4868a7500161ad4138820105c20b3a83ac4a1185e04ac7e48dbd038a0f0c31e865b0952409c2e790751546002a83acc2f024a0dc422e8c330d6a09c41c3839120e60f4c16e82cf041a3db48018a52a0e71ad43b18fa6a04f0f0c8134fc989423f2469490719c7e22a2837c5830b0e13b4092806aa0db04ac1c7506b84d60722629c1d70d2e388c6294fcf9f9e26fa659c773196541a650683e113cd419e44a86629ee709dc1c741c5891e07142558048838b012432980490c92128437d83c3171638fc22e863d038a22a47138f731f2a28bc2c182570b92002c1389039888e0e1a801cb9f0f122e8276dc00b1db6333c15e86f09efb002c1068eda9ee70f0c2508b8b0c7a117437d8e3f038a22a47138a752072002c138838707663fe4223c39114a629647b988b517410716235806909421bec7d6804907862e2c71f845d0c7a195c7be9069088e072c0f281c5070e0e441d98f8114b6186443d8a9d15be22dc2c185af0e6e294c34b8ba1149d111e22e84a107862e2c37d8e3f08d601247d68f7d20d2019c8338da10ee60ecc0d69003070e02e42dc8305088e3e8416386c4a0cf3df48338e3f0c7a3e0452d85830b7222a40058edb041a41aa74dca2b1366281c5168e9b13c141ae5088f7f07c227aa834ce271151419e09585bd0b093b6e76d800a9efb16ec7be50658d4e3d8a4a4c0891291418e109831ea0c31e2430a44a19ef61282819d033146140be8178a4e991f1d746474e9d9d3a2c5282fcb15161a300a82ec71d1fce280c4e28bf113e130e60fb8c38a0b71c747f389f9138a30ec4f85059819a335282bc5b70b0541565e58a70a0a71b9c228505193e60f6c502504f8e76413c7fe432593163354192504f8d2e411a826c1ab1cfe161a825c0a300692e565ca8a02a09328042c889f8a08f27ec1ed8a0ca08b281c60189f49c1f1344707504384d20b6e16d82a6a08309cc0e44007806a00dc003503f97763b5c65e8f22a07b13442dc8582985f161c2c485cf185d0df61be83790562098a81dc9f520662fd281cc5d1078636e281bc3a513e132660a78c98a06b083419348f982b223e2819c591145140c6225844f06ca317a666cb71199a249204fc09f006940be2c88a40a05b19b41638672a05709a43374f85825201fa06ec0dd1f0940a63c4809881bb081c18f832706a60372813c74d0b06148461750258cae0122811c9f107c2276a7f2cfe5118540860d28da0a03f3e54028501d9a460dda80dc39b06f94066139866ea02b095c2658085202e161c0c285bd014a40547b75017823e04a480a806a9e8b0c9c18f8f450069405669e807ea0270c8418f8035041a3352250c48f009212ac2358b8b0b12019c2508a2f1cfe156a808c6fb00a1403e2db8a2ea01b2f2c39f500b8d620b8c7d0500993fe294c52c89eb0cf23dac4a8500784260c9a7facf951fea296a802ca0107ce27b27d8ca5714ba3ec43c48c26a00712ac2548600a0033f1c30c4fff94020f6c5094f839f0227fc50883db1f053ff64fe83db141d3fd64ff89eb07ce3e0a7e7c1d713ad3e9e17186f09f1b00240974f85931633541934dbd8c920122531c71d184e30fa3c5ce7b139d0f0e1e1878b0e8313e4390c65308d90f0e7fa84570e421e2c5318911078612b613786728787298c390878b12220efc2d2859f09f211b432b8649095a12ac7d68ff508aa115c00987411b7a0fd47df800d0df6149c0f3858b070a0f0a6decfff1f0a3ff420d80130022101c0d986fb01763f3c1b78dbc9f0b1014792874f14b6294c4de8a4d13d63a6c5084a638f1613e423686490e423fd422b84551f5a3ffc32b83d508ba18f45318e630b1616840958385070201ac54183c303963e9c1f98a5b14a626f452689eb0c3223fc60d43c387860a9c79286d30a520032531c7211fea115c22a8fad1ffe1e2c22e81871f0a3e8c53186a900193e160c383d51f0a3e340064fff8816103400685cf0d6614a2233c65708cd1d060c387409ffb3ff420d8183030e15727fec4070aae17247fdc00b1f893fde2e58ff715721d127fcca5914221d5c5224ff78b96155a7fac48f0f153fce1c2858a9fe3060c66a4bfb80263e6c5fd818700193fa67f38fe917e93fbe4ff8bf513a93e6e00884d31f353fb60288a029fd716840354fb9915e2b7c39c8a5a8e87021c3a147218e421e2c7dc857b1fc2061c247801317f600327f4cd7106ed3f9e1cd8395138d3f9640889bd149a2a6c4f54f25859a3c927f1cfe3148e1d545094fe38ea61d445054dfd9f2a3e923a1c08908391d06043817f185e162a390c78b17163eb424780111bfa1d0c2c58741030e2444390800d0832149c7dfc2e91f691c8616682bf0e421bc23a1c78b09f211b42478fad1f522e2c1ea845d0e863ee40c38fe31f7e00327f1c6531f1b0afc1668089030e3e342ed85ef0de13e3616482cd07aa18f42db863b1f193ee63c5848f171600447cdcdfd0b151d0e0088dfd0b161d060c387410e86173c792800c9bfb05440bf812e950f37f4569478b950e1e2c5c58673070a162265accb500112a1e543878b17163e6c7f08fb917f6160a7dccb8b1f713f86166866c9fbf2f2c70c4fc995423f242c14fdd8012)) (q (ReplayFast.packedGroup 6 0x12427c85a100d615f41e18daa9b5336a445a4457888e01242bd902d1d3228ba223c48f0093012422384570b053a966fe89d69d3317242e6800c9c1f16e42de800c9bfb288c4df8bb1134930c63268032921b164452144ed870e0aec22542db9dea0b6c03544478092115c27684470ca600444864c2f8e460144461887f200124f60288a00921b11b40338c310b1113b622386f70092111c22b8257185e24f448684ed1a873f8c52e8a490eae2852276c90d0e9e111c02484570b02095c617893d0786117431e84ed14ae29745248c790cf2164454e8a33116e172438f800d07220b8c75244ed888e195402480130df224343a78fad08ae095c617858106e224f432383c308ba18f46a185c9001a0b8c38386f11bd20c7c2764d4386e2176c04482171f6e3a62486c4470ca611b4034804908ae095c6178589024a24f41e18d431c1e172400686ff0df224346fe4e0f8caa176c04486ff1c1d350e49e84470c8e194c02484570b02095c6178fb30caa004c7d683710b5e0f0c22e863d0ede1be46a185c9001a0b8c38386f10d2a37a418f8f6d0e6e3e2c4614d439f660dc42d785db0112085c6a18e999d323db26a1cf8b116a230c39b8a2d0d2e38e45204c2f8b9e12a4006493d888e1bdc0248447127a115c2de86531f5e162249ec04908ae16f42dc800d205a16dc1e18447191e191c32a801108ba18f46a18c2f127a28cc77bcedb146124f62f983710eda0b8c0d686f90de224f46f48a33064e3db47c4887b158e28b44d98a2b1836278276dc753140d350e02485bd0b720034223876d08ae1624092890d0786323c81685b70caa194c2d7845d0c7a30bc2f9846d00d2350c37c8dfd87a60e1a6a1c76d05c61be4378869514661cdc4618f8b146130be3b68fad0e0a182a53ac7370d2e29d25a8c88d1a85111e0248457088e160a54ac9ff14b226f44ea8efb1ee123f677b8602888f012422b8011088e2a542c4825711fa1cb437d8faf0e9e1d643b386571f492a565a884470092115c00883c30b12095c61888fd152a052c7ca8fc91f012d465a885bb0b9e24a4024845704ae00342c0844720e6117431e89ff14b2294c33c8f8f153a18525a8c45d07860124223845704ae16042c4801111fa30c40a588e900ca115431e8b510c96296c61787751c1e022435889291db530be2d785b9001a1ac440d900896a3117431e8f83140629746178395142923a62d7863d1f9223a45a886490cae37f41a28ff496a323a4194863d16a2192c52d89ff14b2294c4de90090cf20d1430a8efb13a93f263b985b9089e0b8c0064b518c7a196c1758449069a402452d4723a09e1cda223c04908ae0f0c12b84470e461d3c39683b916a23eae8078df594b628443aa8a448e47012422b844704ae0f0c3918b518b9e2a8c006472380923eac0348457088e3eb42c0825708aa004c1e18b510c9637d47e486b10c760af439186f09f930ee43918e0e9beb1cb43678df50c753eae236864916a3012422b84470df616042d7863d16a213642328fab0772403c48389471302294c52d8a4d144227545088a450d2e1cdc46188c710fe21dc5628d5d1a663ef60e88a7e9f5701245a8846509b2115c2c084470df616bc1e1863d0e5a1da43b3838704aa241c4c08a5314b6293451089d51422291434b8c170e6e230c46088c710fe225443b8d5d0cca34cc3cc4dbd93a6283c5218e0513412d460248457088e1bec2c085af08ba11b432b8a5b14a629344de89d50d2e075c39b8b511b0d111e024845704ae111c8128a958b9e16ec0068ff9125241ca223c44712d3172c51746e594b2294c5268a211b7a291216dc26705b5111e02484570b02095c2c483c308ba2a5437186cf0dca111c7d583830dfa0ecc3ba8a5b0b72003416782131ef625a27d5c4470c921b3c22a801307860e1c236806904f60b0c31d4f7b93d60f84508444788ba18f422383c314b60e1c12a845d0c7a29645298a4d173e19e434b887b1126198a6dec6791abd2a5602484570b021624092825708aa0f0c54a864b0dfa36f41de83bb076613cc70786b11db71bc415e863a9c1f00341768c529b7b0e1c6de890d857624326dec01304f636f40064a958092115c2c482570b0204941e186fd152a119403583bd070e099c1498c5300192a561e1845d0c7a196c7de8a95001936f66298293070d34a6133838698a7146429386f0952b0b84486903894eb283c56989e8921b099c1638fab00d5160612b8e0f205a0032276cf6d09da23fc7c444ed8ea2290c76f8bab148112a63ad8c3480933dec02444a18eb62a52233caa111510126250804918a612a423384ed151d12a662983c30942012448685811b7a196c2548a748b03389c2c08f7294eb2a3c2768ef31a5229d44544d29951e16041c7826f04ea19ac03583b702b222a480a8fdc98a7012425083c318ca012425083c320e213b47754a8f8b120e0c3394a758ba204b45478fdc921b0124250828504de161c095858309a20f0c1c38aa1054222a46288ccf00150716353874c809312840e28fc918a61d3c53a8d2904ae243439683bf077201247d6865703d63b6c044852705da1bc2486ca7518a62434812d00f1f29314e8128a751b7a24340e2863d0b5e117452d89d514a626f46298a4c985f295c8018a5c94eb36f448684a11f9207141e1858320de12f41358387077e) (q (ReplayFast.packedGroup 6 0x2592131c7dd0cba1e6c0998d51073e16b445a88af0b0e2f243c881152146098c1bd4a7387663dbc85a8a73070e132c60a812b04ea38440064f6f9c22331e1fa83f71f39329e354853908f6329a5fbc541198e1dcc4ff8bf70b7a16e47ce86ab1f4d2fde2a090bb05161dcc31e90af21660ba434a86a90d563e740d28ba913d641545e7446794b226f4508846717ee27fc65e8e9d118616444088a45187227ac51785b7211d2fde4de8a5914224344248863d198e29142c890cf21a642d403484cb0a7a3dbc34a86a90d561cdc7ce88c1025622c45fb4f6f8eea3dba869c5911302251c48383d50e76230c46088c7179222c443b90b71cae015c3cd885f1b02140434f888b13d6101c865c4051f39360653285310322179a663c541217642d46c085b9204d119e52c80490b5e119c265853d09fe163451790250b16045460a89ff07b60e5458a905f115e1a543c8867104aa0dea60ace27025a22a2233c5af14b243440248981128e241c31e90cb148a28bc2c885b10b66409486790d308ce27fc58a88b5117620443c78c39198e27ac66e89a288cf42d42338c14a1a7434446188c1179222c485b90b888cf26044a389070d2a1a84532879b026601ac2d68d3d08cd433e33f89652141432e2d78d8113fe43342cd85992192432c46150c9872a0f6c2d78981128e241c58e87390d42433c40790c8a1a307543c48c8ca19f21f43ec81d50f3629940b68378a19b27fc1ca85af0e3a22d4865c811219330e44f5908f145d36061de90c9154239342c188a909a209dc7d2838d02563602864cfb104de2a0c722838d115215fc71341e184da0782812c4d32049431e77a8eea8a23002428850c58d0a132c29e85a309fd430e2f285e11bd61e9442d853108c6139430a4f6980a227e2648ceeb19223da2860cd5119d935362cd8d4c9edf3dbc37882bb0ce13f665488fd8a1771a1c02490aca11f15042b08b2b01b23d3c85d86890db2423a85fc5310bd542f61a2847b08ee3c744989012a177155c2ac847b08ee035c80c8740a17316c42d98a650f36165c1d4871ca16f07d43508624a16b0ef477550b38a821dcc85790b18d1235ca857c06b03564002856c6870996167427f50ab806200bc31350a992220a12853c6850b3e1d9c2a0872d095e18040aa856f0b0e160c0ba84cb14fa06ba852c4cb09fd39561d68e5492f70a544bd4e159cae3852851c1f108e6189a850c4630cfe185284fc50d097d139e39b88c1112a22c4461887f17ca390c5cf8ba1157e139c14681470a161e6284ec50f08e5426e1a2831ea1330e8c21750978ade42560ba814b035d424e2a085610c0142463b985410ac216dc6b9908f9f621802846c1d71c85392644a88b1184e392455f4db597562eb40f6846f063e0c9c1b780fb1b69422e05f80eea113035c843c4770071421678e832082d33f445d18169154d420e2de8586a10312f4330507f819200d283ec96f126616d2252c55f094a15620b8c1230b0d059e0b88166a00b27b48028a9aa0f70e6c1bb416782ce03ba83cc1ed063d41de4ff89bd14a629344f58c1b03ee0f9c4488817061e0c5c1948335017e268c0d68d8d022141d626c806a9853293452989bd13aa27ac4ff832d183607dc1f38c28a0e70ed4838c299070d3dee7bd8a5aa0df164450d4fdd9fba2a82835c5cf1559413e2038405001540e60fb8c1b15522c6a813cfa3030e3e72596cb2d0e713bee0968efb1541409623b845aa02b161c2c18125098e01aa724c58d1c9140260968aa11b560e242c58fb102ba13bc2d64feb9b563faa800cfb1095d3fd61da8c7120d53fae0018388895f181c25786049fc73ec41424fc987da1e927d8c59d1fd53ebe2b28d949f5b38447d288210256162c5e085570abe033c2bc4fa59f462c4a7c7cbc10abd2c4e3558b129043003466a88209bcf0fd46f34f8b8d421e9216cc7a50ff60b620e6c1cd03e21eaa7c1c4cd00193a060348e809df7162c27783bd07120e34162827a9baf0cb40fb896c9aef0a841e94c2f825a29ca608c58b025a09ac133803909021eba5edca4d175a294a3d7c00d0256162a390c5570aca3042013c9471302293401389bc85bb29344de8bdb13a9012602484f90e420b7451744ab94220e944ea42dd809213e416e846d09561ebc2ab4ab399822e5254acd7700d525064d98a2b179e2782494c5fb089d23a652b89d317e2283a3a0c039006a15722f8c2e91506250414b903083cf3bd41378c6503ce0ba477a82a68bdb3bd41c542dd85ba1d04024445783ae388a223ca4713f23a7450543c394fa113c6eb844a85bb01242f6859f0b4a2444223845509f20f0c2f88a2f1d320b7422b8df511d212ac236445788ae17c41e180490afa17b44888447145e3a6443c82dd0b3e169422a85af09f2117431e846d0956192432b88e914b61bec61748e98ed229f4227844b19a203dc2ad4879877e2aca2f8c0490bda167c48884470b9e17443ac8929001a1ad443c4027804e27aa2f6c04909f217b42d6815d02ae115c223857d0b1a0f0c22e863d145e172c2e68f9508da3ec4324838911d23e0a2f7c69717c917b62dd804909f2168403585f10bda17bc2238e0f0b7a115c2c683c308ba18f416e86f10d2a11b432b8efb1f163e047e4845105160ca454a4f8b8b7616f42d78a591f621cdc46088b114c61c741c88fc89df7) (ReplayFast.packedGroup 6 0x7d61378e4503ba22a20b8c1f500d61f2c0b888a89e9b39547de4db58b1a3d3458a8db514213f8605c8304873b1a041ce4fa78106135a7b7c719013241227afcfb11da3181c0a585868f973b4478e41398fc206ec0de86250e6a1a841bf83770f3e04e43e54f1d9c223926724800a9db315e42ab4e5f80263b62724c6ab203138ce3b988869b6b0d643b98887183e0c1464880b8976f134c22d8bb71891366e4fc8bf5139d36062c385831cfe3e3a0eec1dd04da0a9a65ac1e305ce019403483590ee60a2c5818c1f20860c1465a80b8994f161c81e8129001238948154c91834a17ec7128fa0983f0d940d684529753134c4824b8193f62c545064b038ee606944434a738996389a438c4cb02b601aa40ac5911155179e8048c1f0011152e2698e111f4a1eba298c1250b150fc67af806a85bb01747f141f58a7e42b202ec3bb05ce09bc0f182a6804f29344de80270cee01743428a530d2e07d439b88c310fe2b5c40a41f580ba009c348891114f21a1432d85af03ea098e092858680bb18f452c83f100ba27fc52c80270d8e1b7436c8677137a29344c089070cb6124431e868915221a1c09982631d3e28442a58a4500a20b740c58e5f0b22433c1bd88af11721e6c56f887710ba179c5aa85308a9727fc74f8a11137a29347d881ab1b4215bc4d182dd08cf27541cd8e3285bb27fc1e28ba908a6113c4f5832907aa3f944a84263826626f42d789ff14b226044a38907092218f416e8a450b6216cc867837b19da098a16ec5af13fe42cc5088e4f219a22bc2cc8adf2191017652c863d07e2009c3448a910cb629344de8a5900ba04cc33b8981128e241c248863d05ba291472f8591219e0dec45a88af11721e6c5e48adf10ee217485b8b5514e50b768078fe280bb04cc33b8981128e241c31e85af1fc629142d885b31cbe433c1bd88b50f362f2485b8a64804f196c233802700ba07d44de89ff10e228443b486fb00a228bc2b08b8083eb16bc4ff89bd03ea28443b486fb00a228bc2cf909283eb293452986971806230c402891910290176526802714a61a5c2338049137a196c31e805d181a1cdc0fa81f71186231c4f5887f100a2f2443b8bdb05ba1da41dc872d12220ba47a842dd973626f45268981128e241c2488a111606291437d89d505ba075c46d8d5d1922152c17d4c919a6617843cd850510ba3602581c5410df608a42de85b9219636d202ec02714a6119c4de8a4d0cb618f42d78b030ed20ee437d872d13aa24441748a2f1ea212944f580bf18360cb40fb805c960716bc526802714a61a5c23389bd0cb6284444589eb0df627540eb88db0452291451784a5017e03444d18e050f7a200c5e842298b3e1d9c2a086070e5a18040aa856f0b0e04ac0d740278cb6119c02490c5004e1da453e86fb0e5a38444ea89110b3e08a472440278cb6119c65389bd1422009c4ff88719606205637d89d4804f196c2338ca700924314388849106e21bec4ea881510e229140138c91030e10147088f9c90e316f42dc8f1c902b119c32d8049218a1bec4ea8371194e1c4424890a7148a009c7b78c90804f26f446d81d7142229344c0890713d63dec01381f71116356c231869f101e2054401887705f60a1c2a58870994f16bc8538a2f194e01248628d9b0ed229f437d872d00a22444724c1e713fd366e2d790a7145e01248128c07202227fa603d0a9077e09bc72288a918ca34f47b7838d02563802233c63d14b2119c1f8c3f10a13293452986971302241c273873717962f6a1f8ca5914a619e44de8a4d0cb618f46cd8a1107e227fc28489d520522b5a284c5af120e251c4c08a4d14a614244f58697068a392444488c11756301c70c43f18b5e241c4a38981149a26f452985090d2e0dc47248a53149a26044a3888911822f6c7ab8e190a1e0fc2284c6791836222443e88b12142309c2cd85089b3729345298697111627ac52c90d10b5e2604483863d145e3e9c72484a5148a1ef444488c1017e03448678bdb1eae38644d18d9b03320cf405480ea9f4f293452986970ac239242ab888908de2f6a79acc511e6a22a27b7c407080a3e7426886a91fe619c278ecfa51f392fde096900916220e3c2e68275001129ce53285311bd6179a233c4670df925963b985410b6e15848488ca70c121aac0d28f9c83cf331c0f3485380ae1e6c42f8a650a62214a233ca59009229344de865b0c7a119c5fb8a4514e627fc4b28f1d145e0dec86785911302251c4838491204a17342e48f9d0d5640644548fa7118623044638bc9116221dc6a880570f3a217c7b7869f16661dfa7d3c73b12a20f544f5834512613c765178a4506f6433c2488ca71e3a3e9c34f8b5511862f245e7862513d607b484d4fa7948a0dec86785911302241c7f088c1118e22c443b8d5100ae217c7d34fe1948a433c2c88981128e241c39b873b0d42430445a88b910fe21dc8614f1d948a16444c0890707aa1cec46188c1118e2f2445888771aa2015c42f8fa70d3e2f3c78e89ea9f4f29147b7c5310bc1259652689bd14b2196c2338bf7148a0dec53989ff0c7a433c4c08947120e12442d78a2f0b6216cc4b2826300ce132c2c58e7f094930567f0817f1f3925962d88981128e241c1ea873521820f9c45a89eb17920d1483c862484c7098c3508e3d216d098e53287a91086098a1bdc1d50d02)))) (q (q (ReplayFast.packedGroup 6 0x4ac1dc8ef30a7e181c3008d8d035d0bd65298a21149a26044a38907043e16342d1891104fe08fc1ea8a2f038227fc0b8857d0b92173443c8f9c847f118470c8f791186230443f8bc917362eac7c581bb0fc105c62d18ef312220b9c2cf83d502e23dec3b490311fd505c67718dab070e15e42bf8c110aad04f650e8c67143d04e60e88b9d1f15016e13084e080a7017438880270cae18f432e80531442016c09c89ff027a05c446188c710ee1bec4ea887f08c22b1430a828f128e241c0e88777113a28bc34185b71a2629120b8c13913fe1a1465e89510e7605c450889eb07aa1da4175834d1d561cb462984510bb633fc1e58cd082731a1402482f50272132c8528e3f0dc61b447908f3482731a147798eeb1c22409a02dc0270cae2884029805d0c7a12b44ff813d00b623043ec8a2f0b0e160c08a8bc10df604e44ea876914220f6c7e8405b9c9a27fc3428cbd12a21cdc39d8a1113d61a541ea876905d60d341198451063e38443378587115205d402d413d88c22604483865d0e22163448885a50b3e09fc5228a2f047e230c46088c710ca1c2c43b854d1a26179409e8d08847f32f411f8a10895b30bc85442f5922215ec25642b59de61cb2029ca2f149a01742d78685004e195c0298e4d0b0e160c2658bc102721b3c80b8f1d1152028c2af41398b06132c2c38e4d0d0a1cb453e814f0abe301c73f40538cae28842d784611302251c483821f0c7a16342d189110b3e09fc52285b10b6630bc4ff8053027207061ea83db07ce284415a89ea82731ce446188c110fe21945e487d90c321534312813903761e0417a80ad0f9a0702029c5af1222195c510859f148a16cc2d8827f0b1a11844c08947120e1974388821f0c7a1a5439a86a10f3e1e1c03b8a650f9a1ecc44f87ff05ae14245088d3d1046209c43f886510ee186430a854d0d061dec0298c0f03a206640574d3d985e27fc32b8a2108c2251c483863d0df6275467688351a7914262cf89110b461a142844d3d87263f442188197023133b643e8d6d0c3130be17386850a960efc0fa47e3822a3f42345c34d046624c400345099f7e38442a144e784d21a2a04ac095012217aa15aca7d069a2d6202ec63d056a01742848a58875f23bc4b58a1f0d2e1cdc2738fd2847f1a2439b873b12a21a541ea89eb1a7a0d3449888a909a631220b8c7370e7632f44a8869507aa284411f89ea827f2f042ab405d856a009c32b863d120e251c4c08a4d144229642308c1700ba27540b888c10e6e1cec34a83d5027e27fc65e895107d628444f5823f148a433c2c88d5f17ea1a0445a87e310ca02b42a6423f869a0bac32b82dd0ee6114422581ab034a06b40358fd9008e0a8429d824903b7081c4c5413f87aa296451081db148a357c33b813e83b70f545178bf70b6e3d7c79a417190fa22c456290a11b3e3d3202eca590cae288402e89ff02e2230439d8cbd12a228bc1ea8a1113d632d411f8b83148a3c1c06c8d5f131619dc708417193fe18f432b8a2108c221f443188b1158a18540e58677145e05c452285911d3a1c742a68a110722029c7ac41718b6e076c0b8405d94b2017446087370e761a541ea90b50d0e04fe79a8bf7145d017602e837105de18f432b8a21182e11844c0890710fa218c4588ac5214218540e5828f0cee30bc4638877145e33b452285910e3a17942a68391027e029c1d7830503320d7c4d14ced8b6e3f8a617c981128e241c39b873b0d2a1a841ea8e151e6a30bc5084cb585ba329e17583590ee60a2c22542dd8a7e42ea15ac0270cae18f451082dd149a294c34b8a590cf226044a384611abe30b47bf8b9f0a1e05cc43d85b5158e0ad45d547e38ef233b43d286a11f711f2e2ca867f0e310b7652c80270cae288431e846105ba1f2c4ea87e31b3e1a0483047e3920e251c4c087e3116a21fc432845f158a07443bf879d0b3602b46a247e393fe0e6c230871d0b321f8c30c88851016151c17e47e3930239544838779128e07443bb47cb85ba27fc52c80270cae28845268981128e241c2d7821f0c7a0bbc3e58a451ebe18f4013821f120e251c4c08a4d0cae288452c82dd13fe0bbc3e58a450b5e32d40b8ce5f02e11f2e8678d5f0d021f8c65387ca8fc7230c460887f17921f643f1417180923ec40b84cb585ba29642d780270cae019465a8a2f1d02360265ac27f05de27fc0138657144229344c08947120e16bc10f863d03b6329e45a88af10fe2f243c887e3958a1f840dd81bd0c4a1cd4289837f02da04e20edc1e305ce0194034827f05de27fc32b8a2108c22604483821f0c7a36d47268cb51422329c7278e57115219fc3d081b91a7a1f8c34a81db1eea300a16eca59004e195c5108a4d1302251c48385af0c7a0b744ea8e6f148a35447afc6d90db61a247af8a909aa335447f14e6f88c216c42d990cf0b22357c7d68681116a21fc4328e6e9f5b367c72a87790f4a1a847c588891182189415a87389f17118443e88631cdd35462a589d5004e195c51084611302251c483863d04fe0b9c0fa83b51422354460288b510fe219422f8e6e95032a042a64d518a9616342c88aa1148a22a469e8f1d0d9e1b44095860702f236aa16eca59004e195c5108a4d0b5e017416e86771abe3f8c52242dd804e195c2d782dd1f5a28ba02ec68900b91f2e2d885b31aa243043bc8f8b0e71) (ReplayFast.packedGroup 6 0x1bc46f48ccf1d9202020f3c03d037608a41dc83c907961cac00185831cfe079c1224229807a06ec013874f1bea08a42cf85870b06053c2578e7f048b2f042af8a2e84531bec4ea859f14220e4431e83bf1de60f04550872911ea000c2c1822911520e0c1c0812b0986196c510800b040209140e4846113d6072c0eec61915c225c201ec1bb149a009c3a7863d0d8e1bec334803d0b5e098c39686830cee1a3c53c8a530d2e07744ff827f137a195c0e08a210e7e11847b5427f949a294c34b8981120e2b5c43d8adf158e224c39f8bdb175619841f5850b1a05077609285890a3e0772131c6fb0c7a168c48885a50b3e15ec2be872705d2314c0ee8263093e3e7413f8c290cae0f0c2a18f24893f061c69a427f9f3a0fec227844b069e23c2131d02d204e34d47ce41dd998e0e2201ec1bb004e29343a786c70df619a44c089470c7a00f439686830b0619dc53c8a53097a04cc34b8661112e21fc0b8c61511ba185a01ec03d004e1d3c0dd86c703ba1bec3348981128e241c31e858d122209fc174817114a6098c32d8a21145e3d4c4448bdb08de155c2af857901f20d9422942638c7a195c6148a2f094a2d9c06888f108a60c64227417183762444013874f0d8e1c9c2d281dd1c2205c40f3865b145e157c5e084690b1630542f841e7894a28ba0b8c2e916ce3d3c2738cd4807b06ec013874f007a1cb41318a78807b2934013874f03761b1c0f38a530d2e077452286fb0cd226044a389070c7a1634488827f05d23d444f586e3137a195c5108461145e3d4c0b88849111223045ed8bab0e7e11bc23881fd0b66177c2ab87a9093e15e43cb80e100791b8e0eb832d183612b602e888883cf1bec34286831c2242a425685a303cd07762cf872d0db6077453c46c78e9e37d42cf872d0db629e480781dc85ff3b040928259858a0e220eec59f1da106ee0138f95201e07741c88a59004e3e047ca8a4d1302241c3a7863d05fe28840dd8a5304b2293452986970cf228841da8ef51f6214fc659846120ae3dc416ec4bd0dc509664ff86970cf211846168f7108e221ec54e8893116e1984331871f04b2166c2cc87988377009c7c08f9503ba0b740dd81ab034a2a440358f1d052e2a0c4548e25121106ee013874f1f2a3e040ee82ff145e0b7477a81bb20ae161c5e08467829e1f820ddc0270e9e3e547c081dd05fe288451782dd1dea27fc14589d50cba196c1758391128e241c31e858d0b423ec4548827f052e0a840dd8047134602ac6a2886110ce21ac3c88a9d10162b1417c81d106520cbc3c18451049227ac3fc83fd15260df408a8b1085ff2964526863d0cae26f43638a530cf2119c1c883b5076640044ea81ad03ae2b5c4d1888501560cec17f443d85c61aac76341dd804e3e548078a4d03ba294c34b8a59004e3e047ca874f0c7a10f432d8a2105d6307c230804713463dc4517887b11062b1c4498ae517562afc0f684bd20ae16347d8854d00a602ac4ea443d804e3e543a78f8103ba10f431e865708cf28bc4ff89bd0a8229645298679149a15843048d95034a01144d184670ac241dc85e8556887b150421e86010ac228ba21eca5914a619e45178fb10b42195c4de8541149a18f42b086091b2a069421e89d515ae21ec5638c7f17b510f632b80450e6a0a6483982a31c8a10f47f04735809235cc259847b157234a47ce41dd804e3e5480781dc83eb203c18741dd804e3e5416e8a591f0229343a786c70cb6288423682eb183e118402389a3145e07d44ff81dd20ae40f42c38bc1022a1cd44ea80ab0f0206ac3f0ce7f0abd1e061cd8453089e0ca41ea82f91b0a220239ac2eb05ba32d47198b03152606ac029806a83bb0bac0fa89ff183e268c31e858d0b423ec454881dd0e6a27541cd80ab0a9a21844358ac710162edc17c88a90652324422947359f620bac2d08a9103ba32d471980531f36324401b41f58e6a3934142868903e91cd62d08fb11522152c0fa46c785ba42cc3638965145d1a0e3428e110d061cb42c48257151e40b41e58f8c8dc71984449887a8d071a142658f26895f1504257860102ea15bc0d745099c4a19ba17ac00d1b4508fe77a83f5089d06ee2b28d950da219ba02ec87d1006343a029c35903c60922013c05314a629340138657144226044a38907043e18f4230805d0b5e319c60688c3118221fc5cd8ac50c2a06ec33e8a2f0b6e1b8c522405d8c7a009c32b805d00a60bd4510846114a629344c08947120e087c11f89ff0a12291434188c3118221fc5e48b9b158a18545d581bb0cfa1b8e09c87e08d0727fc34b8c031c3229c450883d5038227ac033834d0b0e39fc1904509944211845298a4d1302251c48387670df6275428488c3118221fc5e487d919da18545ed867708e203a46a745098d2e300c70c8a7114220f540e089eb00ce01a429f834d11ea32cc4988233115108fe31e80270cae017402982f5144211845298a4d0d2e26044a3890706e21424522823f18ce303446188c110fe219444a8b9b158a18540dd867d0df627542c18a81097a164c67c8664847f288452282f508c2294c52686971302251c483821f145e16c42d985870b0612f45e086fb13aa1a0c70c8f79118623040ec8bc9112a08fc5d586651a3e0abc532468387aa1a0c7bd876907720bac81846839dc63b62284c05d0ece098c53c85870e5a)) (q (ReplayFast.packedGroup 6 0x305462986ff13ea194c50b86551fce32464d98a071c16272a629c0270ca630544fa80270ca6305437c8a170eda195431e8c9118a632c63b686530caa00cc1b481ad0ae204443048e2d0306414a648c65511fa26cc4cc89cb18ff0e6c63cc33b178d23f61a886530caa00cc0d685710222044c47e80c90b4202ea629c9b313c2266461fc4611099255601380311602195432989550ea226dc50d89f914521be46098f930ad60e6c607cbc7067626724aac02700622c0432a8c0f12aa27d2614c8f312de24cc09b4c0f804e00c458086550ca6303c609856b0df2014482489f1138a3f1c4c9905d183b364445a4c1398261562607c02700622c0432a86530c7a107c37c805111ce258c4d6892713f241244e28fc713e6066e1bd90cf1cde3e2c5628c1710e62224460887f0bca42dc39d8c1d176205940cd495580a21bfe37c80268063009c37f8030894b28b434b90448063303c25280270ca618f40188a4114a2292c50e8a4f0ea219e4230882fa0c238e2018c027181e129432a8c291a8600c437c893c8063009c25286531a863ecc32a863d12aa17c445a88af10fe2f2456f882f215600c450f90511c3100c601889fd12fa30fc5218ffd026d30a625280270caa194c31e8c2914aa28c44df8a5d18a627b437182b698a734bc37c8ea49853009c32a84a5181e194c6298a25143630a44f94c538c7a009c32a84a5181e194c4aa846118a600c44fe8a4318531d4437c8050909b00ec1f38335109900c623086790d2e2e7c616887b11062a74018846f08e22b1c449884f116e155c5d58abf0cc6325c2b581bf136e23ec614899c98a7009c252863d140630f463c8a49153a164445b871f07360ada4aaca1708c228cc51686791f3e22d481989551451303e60784a5004e194c31e8c5313f629445258a1d149e28342308753072a400a629c027181e12943298c15146228b433c8a07146627d46038c2f8ea63afa615c4611f1130a669887770a67136c42d8532981f129401386550ca618f460a8c0f146628ac50b8a31145a301c2308b9f10f62b1c4a08bab06a241e2607c4a5004e194c60a85dd0caa18f41ea8c290a02303c34a8a3313ea26cc5158a17146228b433c8461173e3e7c43d882311862b1c39f90b720fa05b444082b6985328ac50b8a31145a301c33c84610c2a21ec563894107f60ff47864c158ac62cac609c557178205ba607c4a5004e194c31e853b181e285c5188a2d0cf211847cf8897145628b433c8c07185a11bc7578528981f158c59585570a3a05ba603ca330d2e28b25edce8b13b12ede50f869714491296013875b0e8a1ad483584a50e922edc2088f0c976f1954329863d0d2a285c51889411b3a11846154b9d955e3e720eac32d13a9009e01380490e9e07520b7c58302de162a581c40108063e72567c3951c9e0f5c79f4acd8a42135a54bc0871f9904be0438011099a04bc2c54a8f885a10bc15581611a91298e567811892cb1494290845b010523d67d88ed30b050ec629283b0913f028c609858b09de161a44ec58d1ba921e60bc8183022121ae2658a9690c30b94224483b89fa160a3c1c783149920a6206900900fd209e228844d05d20f423c0d02f170105d60ba814b1f191cd6277858a8093009c02487350f0230cc2058aa28fc315f46d547818eb21d24205840d0f011cd601389690092009c39a80271b72009c024840b081a3e7483580270092102c2068f9d07aa28446e089eb14b2293436c8761148a384452986791c72357c45a8a211022195c4de83311535012601387e1009120563428fa28fc31d640ea47978eb212ba024c02700921d8c3cb802700921d8c393c40308021e02367c39b1c69089e5488e108093009c02487610e4e28ba024ca4d004e01240eac4a5145d0126367804918c228ba024c6cf0db218f452c89ff14220e5452285910e3a22d443f90a111761e3c45c8877179220444c08947120e0f5409b8a210cae26f461c81d513d610442078f9d0a0232c45298f571c8601240cb8226826f164438e88b510fe4284457879110ca11845628d5f0a9a1a041bc8377026e1e660de8a7e8f2f36e4619878b8d6a1d1a3c1cc3913d51e068358f9c8e6b0fe46dc45df8d6a3792252c5cb094a177a395c90d14a912961e184a520d636e435a8ff08bbf172c1e1906b1b721ad42ef88208e4f16ec3e483c30bbe3fdc83586b50ac22082363c6b5081e1d1a2efc5cb030605fc2ef858a8be3298c824890d0cf2393c71c8a0a8bbf12947c745818356181a273c36508a112be353874487d7134c2c043c9959a1e2a1e1c5cb0e890f06456881510522c5445f4381819600d213fca0b162a27e2131c83b1c3109162c7854c84530b0c0e3821c83cf04b404141db84023cda013c02714b506ee1dc83f520620e2209cc68714e501263bc879b0f4a21740c890be807b09bc1c64027804e06ec01e81e71f5629f43958729009204e428f851909fd04e60138a4d0376079c01e8fab14fa1cac1dc89ff078e19a43a7868314a61a5c8078a4509b216bc4c08947120e18f4114865b144204e439f83d507ce27ac1a68b831d56076a09cc4611186230443f8d5d02721862114c0270376079c01e8fab14fa1cac1dc83c70e9e1a0c807872900920f2431e86570a7a07ac61484ff098e08a44a485db0d8a3aac2208fb4845317347ce82e31e4a) (q (ReplayFast.packedGroup 6 0x7e6a1859120b622ec3c788b510220ca400f8559017e0f244e389c5029233cc49044b186960d8c66385870ace2efc2ac40a380c202e45148a311a86028c2c88d1906aa0dac6d840a386960d8c2c88db080c302e40308a4711f624ec4bb89f91492282c1ca83db01461be44e7814d133a358c2b589e50ab20cac05f814110222e8a0a6c3390156052e48a8140814728a4030c0b91a861be40a68061149e29448178a0d208e2e044e8897f1162267c6b1856b13ce0cac6ab4061829a1be405c8d4304fe01845008a5d14263ffc4eb8cdb134a358c2b589ed0656355c2c387d90fc501860a686f90172350c0518a1513b216444bf89a71ac615ac4f78b9500c21562051c14d0df202e46a1827f0062164482d88b510fe007c38785590aae0adc2c38e630b06304c63b80a31cfe05f422c851d0e82019c099814b09ae3c742a486770dbe27c456b84bb12fe26b40218992803f350c2c8905b116a21942b3856b003e37f448f895b138e27144e483db1b6905365158a310df202e46a1827f006228cc37f870f0b22416c0a688af15be1e4415b9045094a161c731858313ea1a54726811509a2406c246825509621b7c33746ff829a15cc60746e9940a3b8450744a59a8612920a6cc2913e902e613f86f901720ca41b3835106d2053452389f91492273c4db89e51dbe2474223c3e715f505366a4814d0ab22efc2c3414d8ace354205cc27f029a28a413f80b9029b00c43b7870f0ace161c2c18cc71782157c06c8e7f00ce019464c83fb19aa134429085150d261baa05cc03104fe1be42c38583206602e45188c5f146604543a889f5056e1dbc6dc839b17ea0bac45784510f220f541bc40b9856e1dbc5188a3313ea1d4408a805107362fd417588af16ca1e441bc8c4d07aa278462080dc814302840a680b884ff1bfc3b7874f0b1a1c0c3748a47127625dc4fc8a491416111c13f839507b6417c28988af0d421e441bc816d0b691c0e3a7858d149e2944506904714561be438082b71cee15646b180bf16e6279a374c6ff0ede1d3c2c680310dd21be43808703056e304c2ab85591ce211dc0b784ef09ae16b4099815b02ae152450089f120b60e9445a880512fe264c6b18ca113b63f1c4b8454980a232842a48a5d13f628522a4ce2519823854660865d20b63fa4457825515be1e446428c4b1102046434a86a10f9a19bc3fb867716521522712c55901ae03643a0901308322a4c78e83d505c2092c33b81cb0a9238567ea8a128a93416c7f388b510fe201430d854905f937063208e429b6b0e5409bc63f026d1ba637f876f1d0200c438086f90e06398c4fa8c0f0ede1d3c02886e9185136c64fa8db514651ba60218daf096e14e4374848d04a6004c0f44d9b94ba334650a89a712fe2762607cdb1139527ee4bf89a68dff1bfc15b86f90b1a00c44fd870f0652303c658836b14c5303e018870f1a8616346078559017e05bc27785ad02660f24523893b12ee27e45248a0b1b36111c7f383db20be22bc28987910e490f261948d43079228044f8905b074a22d4402897f13260dac74382f687930ca46a1805106d60d541e48a5d142a27bc5ca8b72981f28a46a18dc11a3127ee6a182b7181e27ec5288a41141a411c5158cdb1cc1303e6a182b70df2163460785670ad637f45238b791b3626742308cd09bfb37f450089f11c1725fc4c94dfd9a8637f452e8a131ffe3f526fed05b116a219400f8dd512fe245c4cb89530c7e269c7378e9c9bab28146a38994981f0adc6078a291b8327d46148c751b6328c468fcdb1140d30a65198d43146230a41ed8a068dff0adc37c80311a3e0ca41b3835106d21c246588dc10aae11bc6fe8dd500a23a1c4d6899313b6190437f4dfd936e26744aa89e49bab37543a889bf1f9e40143208de580ba203a6eac9c1134e27bc4aac64112a937066a48a289a3f1c3c6c082eb181f1be46e085670ad6303c5018a011a3e27e2607c2b70df23a941cd8dd516f2303c4db4dd59d4a01446a8875113820cec4d34dc193ea36e651486f900a228cc3a88a3094c7350c4fd8a4f14a229045069047133e2e044708cc48793350c66083c9134a284c66d89d68793330482e8fe7116a22bc45d880515be1e443c78e19190a1ce41bb83791cf60f243508b291a72298a6dacd43146233044f08a07162a22ec4cc878f06663312614ca17140e18fc1ca8c289b4729244e789b7148627946c2c6410dc536066b68d810b5935b627e8d6c9b0305740ab84529adb13d437a4d5d87362f1a6a8cea51a9e280c68fc7511a3d353e02887511a7a3e4c4e08bc71449352651889f500a21d445194cb193f632c45274d3d87363e4a69acc77021134be06b8c188063009c37b8030917b22f46a24d1f80a23a844d689f31762264a68cc05113e92aa64a08aa91a31343e196833b132133e666a80091f2105a61eb8168951f07445474ced822a3bb2668c0ab116a21942a64cc78b0e160c5e08fda996b0b2410e4cb39402297452389a51426275c7ff8cda92ab075c37fc0ab1595127624e862280632554527802700622c044fd86550ca61bfc5158c15196329445208c538ea201424aac02700622c044aa8653144a2974501865513821bfc4ec839b17622f1c4d3832d1466358c4f7495592aa009c32986550dfe275c6fe8a310ad6304a47ec8fd19612556013865312aa) (ReplayFast.packedGroup 6 0x335405d82e307f623e2201c39b08061954329859b933226cc63c8a1688070e6c1778f0d1332166c50b804704fe100a2cdc56d166e37440f986771b4626ca13fc36704fe3742112c96f146623cc4998a07146230e41ed83930ea616642cd8cbd1186230440288b10fb2151c11283770f320bf26d1c32911a934be50a8d6f134d2cde3b686530a822cda670c2e11a5d32063b7836705d632b42ed818719012f5e3798bdf0dd912965158d2317ae1292200c4011ce52f5e4fa82ef0dee1dbc2d78da3146628a451890330ea240ec6708051115e14ac175865515be2f5c3794da38b9e17447868d9d880235763ad878a9aa315cc021865919b2176c0c2817b18dd35262a382f89a7f0ce44c84d1f8dee350a252cd23094a337a63ac29d0de112964fa85af094a1c448198a331872281a252c4a51a7e1d6c35387471a3e0f541778fe712de40ec47989331452281c45a8137100a285c48c8c75136534be32a86ec9a3f347c51444a58e2234bc2528d430be134be6978d3f94521d5c5034d2f8eb61c442f888b5100a28b45148a070cf2347c48c8d5f136631d450b4d2d8f9a36225a5c53d1695348e00c8a2e829b0e940a6437b8ea20dea675c00f1a5d32362e68fc496871d4c64643c38d6e0f0c6ba8b430e8a1754549863b16e20b1433a8fa309e23b52480c33912011c96289872490a733ac4294d198eaa42e2579c75115e509fe3b9827e8bcf04b42f34d0d867234fa0ddc2df037533b63a890ce92db0cec4b64cc98df619a2577c72f15dd0b6604982d899830cdc81c4c918ea64342390c4850e4113b61fa84ec987f1d4c82f4c398ea63a7224dc773093530a63a98e9e8beb1d4c75b443d8bea10f260ac641216d0a262e5828889331dcc24c46838ed21a0a029c2e500a5304e3488fbe981f3e6c7264b818aca34325bcc5411d192dce1098cc895670dc455945ff883e17fa0bbc5b702ed137626e909e8a9f148c2a744cf8112133a5b0c4dd097d0166152805895f70d9471844358122024c21a4acd87c61a8439e46998d3207f43124acb85ae10c255dc3db1806348c7e84aa98ab22aec2af4a638ace1564844855693f7368c52049218dea32ac2a140198dee006244ec9c313ca34b44c847c78f8e046205cc7450e9241ac35a80b8911f279461c89b68fef28544ec8a5d13f629223f1cde904a11d362b886fe8e07094c12782e104390d8e2b883630e1d1bfe1b5870e81470f6c05145ff87920ccc4c744a5915e2b7c2528a3282af2a5c3a6401f82ae062200cc031003e006452785ff197e158c23786ff0ee2052437c870f134a0adc1a88367015627b44df8fcf0c822b2a37fc5630ab200c460a80618eda1504030870e8bff006451845498ee23a42258c6f913ad0d2e3b6856d0e1e152425841778ac6156465f875d1cf905a6230900282931dc42b883690e1d028e1ca814c8033007c3b680a306520064748835d06ce30544fa8a17139635744d940198146007c3b680310032158c2ac8c150a8201862a486090c02055c0bb81ae803327d4051814906960d5c00f8329056e018400c414993ea28ac00f80a300620524503839502d20d8c1b585491922285a0b4c9e1140e0f5c1ca893312de23cc3b68031133217fc50b84610c7e05a4519814d109a272c1b089b28bff1db42a084b10c12323c55b906b02f21ad478645498eda15045b08601020e3a3a258c76d0a82182430081571f6206bc0438085111e1bd437986890d89052600f80a30eda17742b8899911e625bc4998a0716f227841ca863f07ae05a45198149029a0d844e5416993c20f5c31f846112de23cc1948b01156e28b434a8d9d173e2aa4616887b06c211c45638a7b0f22272c0b486248147007c3b680310e1e158c4fa801f00621db43878563014615c42b680470bba1be413f82b7073626645bc840398f226ca13fc2eb04a2094c0e18ee503d2114c15185fe82932de44f08c3f1365028e00f803104fe05243b6870f0ac6028c76d8a3281471db43878563191e2c0455b86950d6a1be405184131fce05fc2c3858d1b3a1c7a13fc0310eda1c3c2b885630df20adc030801913320ce450340199fce0064503899901560be44028a3312de24cc1ed814080c31db46478b01156e41ac207841100c1052600f80310df21db438785710ac605244e58fe704fe0f244f7899113ba238c4af8923198205321e4c32b065e265213fcfe70032266405582f9100a28cc4b78933140e33040a041498eda1c3c2b18c8f16022adc34a86b5056e028c209889d17e902e62b3882102fe060c7c7858a8147104c051817f097a162a00fc01f156e1ad434a8b010eb641ac3a486f9056e0ffc030817f0306100c2c58587097a16342778acd08b22b7405185f101721d5c1d28ba5148502e64f88a0f1fce2e92051c8b711322afc5164061801200347418acd00ce13bc6df401f84fe02e46a180610146052400f8a4711f624ec4bb89f91492282c1ed83950792273c028814d06d626721e4ca4914160d2c1b089e5136e30e44078ced0b0d05261948d43149e294481790471702298c4588d630ad6355c4f3401f8146018405c8d4304fe007c5008a5d14263ffc0a489d7127a336c1b589a4829328041a5836113da26fc3208c3903ee204c44685870c4e11bc7ed401f8146018405c8d4304fe12c400f8a1513b23fb44bf836b134d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331c34b89a513ae284c2d785c90b9a1cdc19c8eaa917b22f446f88c1116238e447448bd934a275c50989ed14463e1c05583e1117a1ce20eec6550dee005415b88ef0b5e17242e68c5103ba0dac49d8b4911d531465068a4f205e2b2a0eec1dd1692282c4f282f507c23e94535c67714d52d262c88acb140a37f45dd4acb97e222bc56f8ad30e76378c1ea8b1283bb284c4f68a231cda18fc2308b1304ea0b847d28a931522092c76081cb07220772477ce2d1d8d23ae02389a513ae284c4f683391d562b4a46fc8df11d624ac4b389dd140a271c643863f1b323754737868110ca1cec5aa8fc91a01237e5a488ef0c7e3664676868112fe256c48f88df1596270a5a4c98f12a6245c4c88bf1169231423e0c015191a1bdc15b87c1148228344cf890d92fe293a3e0c0151d9202fc1aa8e170dee1be42a88ec71a86323410f890d1a861f0446188c10f7e22c475b4ec98aa20d54576855f15520c84101858b080e2a4c0968fc28aa30d5470b85511d0d3b1e2988dbf10413afe3c4861a91ff288c52a863f158a23fc5d54eb79d6e3afc6ddc5911b753afe4d28e0513ad24365058a471436273c521890d1dc115461aa8e170aa11f066a187c11d6f284c374c5910dd11f066a187c10b222d444778dbb116a1efc7708dbc9b771c6433c88e891df164449788ef139236a46dd4b51932e3b844d047c19f0e26944eb8a2314aa1ce4702863f07aa1f045a8831e991b0d545838c8c9d5f29d4834873a9d57231c43b88c11162230c75583e11d6e3abc2f24eb7902220142c889a513ae39b46ad82e117a207b40e5824c9d3b155c2ac8e6108f63a7272fc5570ab22f0472f493b91f624ec4bb8a0b148e27944ce89cf07c20532757c199131e2fc44d24eab93da3a864c8897f13853a7e02889f09d3b2efc744c58b1d12161a748cda91185348e2ac8e71113e348a747c35518d53a36845855e9d1706642f445518b9217342a8898b15d93a1e2e485cd1ff5385e2028e169cfb3f7c5d64b3b86560c422f4c5e91676319a3e9c0ab0fa539ee0968a7301ae1014052838902b202f259ccb391c0939ce0fb8c0c9cc3155c2ac84591cbf2efc2c54de1854207aa6d1c5571782160a691c5591ce236fc06d4d05854a0f4a583c0d1160d32362b58d6319fe10146464a739ac603441ab8cff0b92413c60c494995260c8a1bdc035006e0c8a00acd231b460052158c451089605540d84015856e28a451980150dee28c43a89033145624cc4b788f31a460dec5168c070cf238e45f28d5f116a22dc45785b30b62285c402889915be15144a486630e7226644f082b101560cbc53280170ef50dee5148a33002a1bdc5188751145624cc20f8d2314e627846f089b303ae19041bd832d03ee01743f48889118208b43128c15190e1a7c16c4bcd979a1ce25f7cd050e3925261f9835106420c7c2a28b911fd60e3c6d5894917dd378637b876f05d619541b38c811b0214c4142858700d2019434483b502563e9437a84531316150c71081b094e7005469183f306a20c7c19090c700ce01a43438a731ec635947a7865519023782565c3e10e722c746438ad30d423464532807711761e6c3ff878f032e0ea456540158df2005272aca5d1f0e397a09cc2771caa3d84354800b02560e3409c83bc9cbf293c5098a5d137e222c4f64e57825a106c0048fdd071201647084be787222f9a72ac6ab04ea3d8271fc86b00d538c629e84b49c4b36ac13d4db98ba236c6206874890a7066427188529b531efc4028900905310340958f73010a17444148d8b89a61eba6a8c1431b562b240524c5187c20cac6438739163a338a06ec73b0e6e0f5434a8c50802b348c37b82b71b62350c06e8089002a16bc2938a33206628ac5148a0714622fc44578adf12fe2b4c39d8c67133227841ea8a2d06ae0c7c6288e11042e19dc6a88d5f142d29ae6c58a6e802b037437b8db11a860adc6918e631b5214c45199033145628a45038a31145a2fc46038679116a22bc55e8d5f10fe2b7c25e8a1715ae25fc70c858b14d626cc4cc83d5025a36e400a490d8b1a24342c18697097a2af26dcc36b046514c62688531044d36a606e8089010e1bdc6d882b71a46106c7f58125044e38c451940dd9b621bdc69180dd0bb625240a18181030a061c65d838f1b5616241e9806702b202946dc40dd8dee36c415b8d231b7e38945198f0d080a38b47f580dd146240cc5158a07145a26cc5f886790c8236a2712cd230dee36fc6d882b71c4a3c347168e319462350c8198a2b1452281c4f08c3b180e0f8456c4e2d9f4a1a24548828519760bfa712cdb1146537f66fe8d5e836706cc0aa82fe9c2b28544f7832b074a29444e08f9911aa37f633b8fa49b7f021409585870b1613bc65d8e810b5a0e340ad85e71b7336e426b801304f536e6269827700fd36c66918da389521d6c8358da30ba23c326d1c75b09521d242068f0c8f1715c471647278ec61c9c8358c3316061e2a393c7630e4e1d22691ca2f15460ada65ec6770dd92d7635586ec954708945174815902a2a8a32cc3670cb21c3a112c22514551e6632a86fe844b27d437b8224894b15b45ae42259a4612941128a3088071e643298cbc844b16f42dc85bb0b5e0bbc1128799080532f62b685411ba223e60228e2a8f331dc40a481ad06d215c42a28655006638b408981110192) (ReplayFast.packedGroup 6 0xc7c0f68015168e036467f8feb18be0dec1e08ea50a121d3c228844d05c60e4477a898b098614dc2c1858d07d629043a88a5087d71d3c2a8888907d5154643e88b10e3e30f43a88a748a13001c06a83f30dee0d4400a8cff168e03641e08ea5063e0dec7f58c5f03da1dbc228844d05c60e4477a898b0e56130c29b88b510fe2f241f58a1d137230aa1f5c3eb0aa614a434a8b6b0c490fae38785570c7a29821e0c56714c639c43be800a86f7431c03484cb050a13f47138d6483bb0af4161838f18be1dbc2284007802a03541a88b4701b20fcc498831f0aa2385c119898b000e13342c58583024a1bdc2d684f509fa1dbc17586550de9035600a80d5003216bc37b82b70df2350c0ee837b0ad60f0449e80511fda27c448689da8783005406a80190b5e1be437b81dd06f615ac6a182b70b9a17241b583c10a1217c41f587808a13350c45a88af10222b7c587903f172a28547d9850913dd0fae52e8fff14263e1c4f68e6d11be0cac5e682e107d50f066a1865d133e0dec6a183c1101e2304587903f172a28544f786e90a130b846ad83eb83da38821e0cd4311621f64537905d0cee16348248f1d07d62acc83d83c104aa14224cfca5d1ffe280450989ed161e0e4c19588bf9186230446488050fb21e3c69c82f703463f44547837683bb1bdc6a186f9056e005406a80190b9a172445f893d111e3a7c0ee8f68911f03441ab888e917f1bdc6a186f9056e005406a80190b9a17242d78355133e081c18f88bf064603443fb8cb3134217c245fc3d5133e350c45f87f7196629ac7d1499f88320c924a4c2e11277081c12848bf81a2223e4a48cfe8f031e04527471793f2223c50546e99a86280c5ca8a51142a2924487894f131228946da8a5c86f7350c3fb8cb312762c3c46088b10b2241720eec0511c15035600a80d50dee0adc37c8d430e2e0dec2d785c90b9a0a1c0ee8e5513f63abc5868dba83bb17342e485af11de0772143c99f14b9077632e837118a20a1c0ee859115961ba44ee89af117e075c196864101ba0174460428794263a14143437b8e2e1bdc6a186f9056e00541bd856701aa318c2ab8e5513f611bc7cc8dbb116a2f244e88a0d13ba26bc50781f71649274645a887f121a279c4d589d113d11c5e37b8d430df20adc1bd8653002a159c06a8a73008a2b345a485af1d0e101473d8b5108ee12dc25c845d0a561c5c5288a151382297452b83a5150d1c5e52389a10e5629bc1d28717184e283a4d0c8af15be39dc6338a43134225fc5074a47949e291c5098a551d1626925a8ce691886155481a4b498df21bdc2b38a631ce236fc8278f7d11963aa40f54acd90a63a1c6314a878c82400a485cb0d0e55096612c838c91df134c74c86ab1c0d1ba65fb800907aa09d439d8be71c890e867318559204a0e02143ca4f1216275c50989bf130a27b47b681f708c62c6c407887d10062b5c69b82871a110dee06a8371002a1bdc15b86f91a860dec0d986e913f63ecc5cd856b07411ba61b881b31a8623bc2d785c90b9a1ba44cfce151e451ba61b881b303ba2d24628437b8dee350c37c80d5002a29cc752837b0dd21be437b8ea5056e0e9439588b510fe39dc4cf8a75936e290c4e8c67915ad267e2c8897f16a10dee37c86f7002a23bc2e485cd10a63a1c74c800b00121c241bd4853880a2c4a374c6e9141917d637a86eb05820bb22f7ca1d176e26c444589de874303541d08ea107c217bc4e889a913922f6c4e981f70c861ce45e58baa8bdf25fc4cf8997131a26843218cc0874328144ca89af1762271a0eeca0b13ca26dc54389ce8337075c0cd41b3944611847b640d5802a077437c80d514920e8437b885314ba17bc66885c90b9a06ca1d0c0d5149200540ee86f90dee2b346cd40d5802a07742b386f90922087c06a86f7056e214c6a185ef0b5e17242e681b312760e84527890b134a284c4a58e9114e906ce2b386f906d6010c67c82e10366388463781130586032c7b380ba8bdf1bdc2b386f91a4639c42ab855906d636fc23b80cb19aa310c17082011c410e862c883a1141a17bc50743a18b223a8448685f50cf2274a06ac0150caa07742b386f90922087c37b82b71a86214c566893b18c616bc2e485cd01aa0e845dd8b131f4a0f5453540d5934a284c4f680d507c209dc78e8d0d15220e447604c639c5a39c42ac8dbf19a92b3637b85670df20dac0218acd1c5a39c46df8cf8959b010c2e485cd19f22c4c1708a931c41214e2b383550aa23b2470b8e710f83036466a473d9886036c63143a19d422b4c46088c7116221dc3e040d5949e242c4d289d7142627b44a583e11b52343443a88c307220e841d180d50b5e2b3439e869f10a503562ac8e610e8203545fb8e57058a39120eec6f90dee077452e8a4914a2350c5128d5f0cee3ecc00a88ef1f4a38442e68f2283bb1be40ee472b8e3a1c6c33c872a917b3f6c2c547c18b22325c2f085e50cee14ac0cc8f011b1d07763e086f71a8600540ee88bd0ad60adc5cdcb9b141a279c4868a4e9737237c475890d0dd31ba4505490d874a0f841958d571162200c6a4871c91d727944ef8cd31abd237e4858a1313da288c4c2894b1f0e295431f83e106562f346ab805d03f621f440181d90eee2e6c6f848bd927622f4506899f121a274245ec93b008e350c32a821f002a22f42c6872b0b22)) (q (ReplayFast.packedGroup 6 0x144647c86f7056e1cf40018015005210141ab831f03da28cc37b86f9056e14443f8ca17137220c445a8c2b10f62b1c3f88a0d1cb6292a3f8cc070c4914465278fcf11fd00a60068e6d19aa2eec0058f23131600245de8511114a1fc401487f3064e19040eb83370cf20f546d3814091f3000c00a876d0caa23bc479834b027a14ec47c812d212a2e443038aed0b3a3ec4101846d05ce259437948f98b0e162c7d882e716c923d67f58b91064104f666a813c8e7b1bdc0018fe30d123e9439e48f38eda19543a6473d8a623c3409580d511ea161c1ea826f0d121634518838d0cde28cc1c886950e7923be1aa8e1691d701a42ce82848ce33d3c548867091bf1dc42b68659029223e2163c653048e3c3437986f5058e22ce4348d05070d0ac670082b1083522b632982471e1a1aac37946e38dc630ac43d8ac7128122ae12a82ce914f1a5c51546e3939228744ef8a1f0dc626c213fc76d0caa09fc3a68046914321543a98e9a90db1cec586871a8bdf17bc75788311185215650689af138e283c37189dc907b2e94474483190fe30aa138c2710ae218023f1c73d074a281a2f7ca050ea617ba3c5c5b90b7a3c3239ecedb1ccd1b3e1768293053a0e1a2f6c53b195618047d8805920e10bd617a8a308bcf0a8c0f445519f6240521f5ca2d140e272c55e8a30876b341469443ad810a02241638de9071e0e1c12681251aed0e0e3a98c2085eb23cc4b78933140e272c0a6899885630afc37942718c0e42542c3419b86d206b43c5413d86aa2bb4549832081b70cac5f740d5817204ac8048f7300fd02e604280871b15005609584071b563ec48414003802a000c2e580191b6e1bdc37c80d50eb602e47fb874881ab021c6df4003802a035400180190b5e17242e686f7056e1be40cd85670ede194c09e8dd11962036c1388a03138229744f78f230d9e0b8c33b8b5d187909c665882b1137e190413842b18ea227e44fd89e5136e0bd435586cf05c632f206dccb101b624f47f6805105c63da482489ad13b6190437189fd0d562bca0cdc6f9056e1bdc00a8003003217342e480d5083e04f410c8cb103362dac158419b99622dac0cd42b18562280c52489c114ba27bc1968d4e856309c43a889f913ca26dc50d8d3d065a2f1a138c9ed137e3f3c1968de52009066e658893d1fda01447b488e7124e258c82489f3033626b210cc76f06ce374417586550ad62f5c02387e2827b1dbc1a8888f027a262c78d41dd81560bf209ec2e307f60ac206dc0511dad001e16586748007035400a800707d6000c2b380db0b92173437c876f0a8a194c022813d0e7a002c13883f505c60e1c77a83b510da13da09ec5cd0b92004409680091cd209642aa85ec81b70054001856703ba001c06a85451d39000e0ee86f707d6001c1b880d5002a00cc00185af0b9217343b782b70df206cc4fd813d0432036c0088e9907ea0b8c1d682cf17ae1c1438384ed08a23bd41db83830362131c05d810f0b1215547b243ad8d2a0b1c1c383910bce0eb206dc4690aa2036a09ec9fb06e206cc00583f505c609c41c38391076a07ac6678bd70c7a04f42f3c75114a227044f78c3d1c6904f67d9872b116a22bc43f8adf1f12118409e45518ede04b4004825907ea0b8c1db838f058e2f5c38287070ab6114406581b0875b3ecc10dc90b0e6d036e45388a110622294456883d116622ac3a886431ce5000e37b83eb000e035400a8cc71d021be40f58003001e0eb41fb83f5043607241c2858b15522f0406d856b0aad0eb6001801303ba0dc41f580070dee1be40d982b701aa1dbc00a8cc70b1a107c7f581251fb616b423784690a4a145c26c84fd0a021bac31e89fb0aa21d441d68a4b143a38e43c48c2a8aa327044f7894d065a075c25643ad93f63ecc47585e710aa0eb41d583ef07da05a471c8bed175905a6481894312fa2a12001c6f7002a001c6638e8103ba03540b483f707ea208413d80030a963e0c24088bc800704b40018e4482d307741f580070df227ec1b886f703660adc06a876f002a331c740858d20120f047f5854b024a3f6c2d6846f090213f427a800d05c635b4378863d0e0e1a54276839102d2188c2f38551111121567d98e7d1206250c4be89d31376066c50f416994a2292c50e875102d1179e7d9872b11d622d45e48627175a07dc4dd454b807200d42af41dd8dee001c06a801503ba159c2a285e70b921734477854b10aa310a2f3c5591ce239845df85e71fd6003c1fb80da90db07ac66745e78e82027c5fb83f50bcd077637b83eb000e035400a81dd0b921734477854b0df20dec42ac00b0f030fd4589437b928a15ac1bd454b8b9a17245fb83f500110dee41888a110aa2ec443641dd802a331c740837b03ba004c13b81390a6207ac23481c91fb6086c001825883bb00540ee84cb0d0e22f42a5803883bb00540ee8cc687d71be400a80d506ce0fac2e485cd0dd20d9c6e882eb0caa15ac023825104a62a4c4c582c304023b941c343eb802a035437b8367000e0fac00a80d506ce1ba62b381f28bdb02941db80bc8a130cbc5e843eb998e1dbc17586551b010f060438085025601fc3d7827b09de17b21bdcbf7025a0fdc1fa8b11104107762d681250b162aa42698034800f1be406a83f3002a0d445a380d9063e33fc00385c903ba0c92003c0d507e6001c37b82b706a2) (q (ReplayFast.packedGroup 6 0x2dd427b85f3047d0b0627c846c85270a4c13d428782ee005432386f707820a1c0098b85001616f4095818702863dcc37c8cbb05fe2eba143c01502ee191c1e086f70df20ed43528c25058e3d8c09282c10b7a0ebc14384d304ae32ec0a142c1844a0b0477443b5802a05dc1da80850256061c1c543b58c8e1be41e086f7044a0ed4143800907d737fc5a943b58c8e0f041128011001a0ed43588dff04ce1db445986ec8783148c2938630876b176c7998028875f06140c38d50875b176c7888028871738941c742c18d7609d433a8b5309a600e214fc5bd1c1e0024143426785820af4319417782ee005413386470eda1abc29d80190de61bac14f8fb10b050d2e2438cbe864b05243b8856d09721964022426782ee0054323832504ce004c5c2800b04e304ac7444267802a05dc192876d0c8e079c14382710aa216741a58ef505d2099c00683f716ce316a1a5c177002a191c19281e7050e15441a582670f5e11641c542678c8e02141338225070d0e2e00a864702ee0c940f3828705321bdc37c86310d2a1ac43d784bd07d628ca1a5c0150c8e05dc19281e704e21634143855105321bdc37c876d07220a7402c86ed0dea1a543588541001a1ebc0958459056e3fac31b83d5080e08544798a31146620f473388b50ea621946ea43258d4a3f8c163c26f0d1219ba14ccf33197d079e09682c7154105de00a864702ee079c0078013170a0a6404386af0f1a371c5af8631040a08440e38f030066106c06f86f90ede1bcc21f843b086e1c3c1c68d350ae90bfe0338cb883cf005432382990d5e0064318858b0906079a14cc6f702ee0054323822507ee0a6217ac5210a3a2ed2163c73517fd0a6637c8dbe844b00a45498ab90c6505de00a8647044a1e340bb42258dee402400a8647044a021c04486af1b8e00645af86310906145c0418205038e31c41c7812505321dbc77a883b0dd50a6632386cf188e1be46824225802a191c0bbc22505321dbc37b9009002a191c0bb828704e23a041e08029001a11e417186b117ad089600a8647044a0a665c2800b02563faa112c6f7201200543238177050e09c411284590f5e162c35881250c6616b415e84fd09ea1bba143c037007218da138c5830b0e04ac0148459007105de80481770d4a2a44492812515d5089637b8e81002a191c31b86310d6237a413d812b0df232ec1c5420f890629a2106c1dd133106ce006800b0a9505de80480d51afe003400580391e5a333209ec633041e071c8368ee8805318dc6f486308033148428e8630802b000c00a81770eba16ec647801920d600a2030c5ff1a7d00a6206840b1e19005600182b7002a08942db8018802b000c00a85b70ac632fc01487710a9216dc2ac813d1b462f042ce8fb11dea30441c383f307ea397c41081ad0a2e1822014c003002a16dc2b185590052194c030413d8256060c7f54029802a000c2db8cbf08de158c2ac83710df20adc37b8da3178216342d08fb10b16304409580291cbe23cc33889b903663e6410683a510a900a600180150b6e32fc5e0858b0256158c6d18fb1182216842c6846f0ab21be437b8d63035e1db433886090a5614ec4108029080a26e41c38391027a08364dc883d116a21fc5e48c2b143a0d2c311413d9446293c52e8f87137e269401d849c802b1be40018015027a08342dc85bd080609c41fa8f0c84e30dc437c86f704fe06cc7868b1304e1083600a80030a92005409e83710df21bdc001820d036609c42988fe30d120a1c7d283f71e1909c64dc8a3304e21b8a143c8eb218d083600a86f904fe000a09ec0030ee20fcc1a88b47063e083409e85b90b7a0c92106c2c3057a0e3c22881ad172104f61a883f300061be447a88fd0291005637c86f700061db400a85b90b7a04f4106856d0ca615043878e2b05620a1c1b68107094a1f847d842878ca60ac445682c6841b04f400180150b7a16e42d783710df20adc37b820d0f1626e40d982871db617bc5898fa507aa19dc548886d07220bfa106c13d000600542de85b90eda1be437b865511e6011c78682e1053208341588f5d1c0214fc1268ce105461a4a106c2e10caa1be437b83ad041a21a4670429996260f5417a8a32827b000c00a85b90eda04f42b686530a821c3c77e8e2a827b000c00a85b90b7a00a42d7878b10a628cc37b8a310df23b6c4dc813d1062230c39b8271914e28b209ec3af143900a6477813c802b0dc437c86f700061cf4014801504e226e40d988a11f3109c600a800300521bdc39e876d0df20adc32a88f3008e28c413883d514660ed42c685a11f620b9c3f186950dda0a8c6828299049a0e340958f5c876b23cc32a876d0b0e04ac84a841b1eba18141708ebc84e323cc32a876d0df21bdc7f5812b024a42541068f0d0a7609c43048fb10e120b9c12982a31955083617083ad0dda13dc1da8692802b000c014873d0df20adc47c8015041a0f5466f85110b1a122c51945118a7602243b685831d62148478a448b93721f8c1a58831116a2fc47e088e886972edc50e420d9466000c014801511f20224367834b06421bdc37c873d14623fac10682b686971db438387090bd908365c88357063e07b43f840298ca60d2a00ac6f7056e1cf4001801511f200a420290091fd61db4245851111ea42545c887090c121814193853f0afe0834236845b006d) (ReplayFast.packedGroup 6 0x149c30441b385da0aec15f838682cb156406781b281b70594387876d02ca005415b813d14061bdc1d689ef0e1e374452e839b0e9e29242c88bf5116a201446889a711761e3c50a80db17262fcc51980a703161e3408680cf1e4505961aa8367147e0d841b581651465086637b8a5c82cb27644f78a15134e04f450183931ade200453d8ba3017e2cac37b87f682c70e941f08bf10282088445d4157806227da0a1c16502c60c42018c0310b76050c0ab420f8666268a0e2c689125a1bb20abc0310b7607140ab84ae838b055c83581c4833b0954331416182c204d40ce41c5838a00c42dd8f9d02ae28bc14387c880b71fd442b805a838b00c42dd81570d6a1d120abc761006300c43a78157038a00546ba86b70e8a0b1424e41c5838a055c018874f186612ba0e2c0310e9e055c200881502af00c43a781570b961d143a482cd050e41ac0d9415780621d3c0ab801507d6071410c85d108d907163a78ef90d8633a455b415782ae07120f3c1a109cd07162a8803082af1bdc51740318b9e00c40a1c46d002903f6402897080bf11642444031945e173c0f3803101fa050c0ab8f9d00be2b740c1878a82af1af42688b1114ee1b8c0918a990b59017e02f80fd1f3a173c410803080bf03f47ce805f006229140f38a590b22050c4ff8a2f0b9e27ac39386a70afe28440e28bfb162a11a445d87350f1e39e44d1405f806229140f38a590b22050c4ff8a2f01fa173c7a486b70786121c23f83d516062dc435f8a1102be060c4f58b15072a15fc2ac88b5115e3a042bc886510221e4483280e106f20ddc09982550cde1b6407f86330a9a07b46ad811919ea02ba018ca4503ce29642c8814313fe28bc07e85cf00be0ec463083d5041e2b7414484cd02ae00c43938a11105a2c541ca8f3101a20c6418e88bb1152268c39e878f03323314218833d05a226f40ef824a82af017c5178143041e0a2426185cf010e163c0ab420f945e017c5298a4503ce29642c8847b090e28847708a4c80bf294c51780fd0b9e3e741438c610d2a017c52687271422079c5228a590b22050c4ff8b15117221dc45b8899072a057c4c08947145e173c7708bfd157e288412e84bd0e6a160c2c589a31d02047c0cc806b0bd61364281868c83cf173c3cb85cf155e28bc07e85cf1f3a0a1c55841438b9e10342058a2f01fa050c2f686bd09a22c447068ac3024a04b41c2827b1151050e522840b14b2164451780fd0b9e122c39381e7010e09c41078a4d1b3228844148d83001e050a107c5cf01fa28bc205872703ce09c40438e63041e050c0078d830f1a18f43f8427184e211ec372440b81fa173c2054271890e12141388f9c84f72a44541414381fa173c0418aa11d0209ec77d81431c8920b61d88a9718c1208620881c48f171a9c6304735819e376238bc7171481017e51785cf01fa06cc02f8287830605fc39a8adc836700240d941e7945e03f42e781e7050e06ca36fc1c704291afe7a486b708222dc2338ce2115f6070c10e458f8d5a20b2206ccfb0d6603f42e78f9d025610347f54287850e04ac0098e888827163c3bc440b8eb236e45ce43a1840a371a07fc461144103f62e780fd002a1b0c55b40fd8e4e173c79e840f142220845228a590b22173c79e840b13fe2c5445d878f115e1e4445a8811072a0b34517874507aa26044a38907010a27ac1bc8e79022a268c2c380fd181e1e2c2478031149a1e0c4de8137144215a402183a109761b7c78e40fd8b16102c4ff82c9059a284404280891d1219c435f8add0aae00c43c180fd01fe104c4de4829802220a23c5c78b0db23e8a414c4771b0520862e786b515491afe008863b08b23a0a2e7c5cf0ba220844b4821900290ebe32783ae858b005435f85d10b9e172c16482c5044a2f7433a864d1d25055622584511dea0a2c152815507a1208635a8969002a33a46ae47f38b22416a3f8ca45144229642458461105e294a3f1c2091d951f8616888aa8f5f20fc23940638ca2018a200c4011ff11e2e0428089044a3d223aec8f1089d1cf652289d513fe296450889a31fde238464447358ce2162a024c64900911c1e1a9804312911b8e04384d11d051b067dd89d48ce3147422c8e888bdf0d9465b45ed90523e722bfce4d0b06161c265811f1522405a2a8c7271ff1124e23784931d19144617381e304a510fe173825305461bba0abc5cb0112121c0ab8f1f087d04a60948e88854f2efc2af423985ca112411c82a6893b173c2e88b70841f083c006448b94a619e452c448382de135c74480671cfd055e360815688db1ab455b443f9d063e0c17a8fa688770e9406d4413952e104c5498e3a88070c445918f2e87d7173c5a042198c8e08621dac3c10032162a1d7c6bb1c3d0eb6105835507171084627437b80321164014412f8b16160c0a8812e843704f410d875b1b710a1e095840d053d086e09e80150c8e1d6c254906b04331ab4774417790222cea0a1c911197504f60bb82190b7a005432382870b9a32040c3812b010a3a9c09e86a51ee637ea09ec015043205dc2de85cd0256061c32383c10dee16bc14f813d02861a541c88a3314623edc10d429f810a0e2a10cc01502ee191c1e08219047f2e140054219850e0054323876f02ee0f04014823f0bb611fc10c8485044a1be41d683eb06f508fe1e0823f00160a7a11fc6b105c6)))) (q (q (ReplayFast.packedGroup 6 0x21c04286c4906328241ed89f6814b029403f482d93ba27944ed87551139034e0a88388806b034c01a482987ce3f2a410c2cb057a1bb240ac5670c9a11fc665880d8a4e12ba3f8c1ad0ee6114a35fc4fd00b21afa3e4c2e31ea91e5e2b7860a8f170f1c2e3c76b0e5902d605a807e8b8b17142e380388717082c325838a8ec3076c52d4741802633c239ec6a90d5600e239ac3371c35106e043841a8e4f0cb456b880d15351c0e51a8751147d1b9633785210ce51b8e3a28747186a1b660c38038861b101418646c3810e022420c46bf871241cc0a8806a8d7b3934550807e860331dc18045818ee6160235ac4391e1d1a3652c8a5b142230fc4ff4683890a19c62ab85bf095f156c25785568ccf0a8c0f24659878200a2314c0890d72392a278c4f11daa18a2041c3f7007102062af855908fe15e203fc07f0106020401c46298cce18c22f7c6a50d0e1bbc275866c8bdb1a1c29f86ea8bb73bd41fb844e8baf082c3258c688bab27044d389d90ba30cec5e845cf83ae0cb45e88ae10615172e1b4856b0e1d16ee35885ba8aef181c30285410aed16ee357803886930d2467f458f95ee33ca266c56f008613320dac0431a0e03445e1817b036915462ea85d300710c4e016802f0626248a15cc73705721cea2a5c36516090d761ae853d8ee21c3a29ac4110071146e50489191369106e044841a862b030418a44f396aa1a7c287862889cf168c34144cd8a823ae201cc0091f390036175865718ad002e32a8ae88013002400a89748013002c00680090072262c3238636897315b425c414b87c20cac0a544b98ca62d3225bc59114b9032e06780cb047e00d2257c555030a00a2253c56708fe193424ec557078200a40c2855a891b34ec66b448996b60e5c0678f1688fb1dc42b6865888eb00c44f18a0914721a9c419446d92e600c44c440f5945a19e407a446588aa3002224ca330062289a21fc3d5070e10c21d8c4891e0602241d84431972a2acc811441393e21d4c500440d987a2972205ca3d0cf228e2200c46114450fae29f85f48787278c1f08a0887631abc78a43ad95660c3a1c2c26716e90d862e18b1e8667261c078429587260a5218cc913206e380a180cdab15920e2214acb3117250a2662590230e71086652d88650512292410c81d703a207644e086551312253c4878a330eee28fc06d856b134e02ac6a2859308250866248880510fe2b1431e8b6f138228cc51f821b01b6280c2b589a703ba0e6c10c428989220bbc43f8289142a09fc14a42df8c8e0522144c289074a0862144c491083e21fc14488f3052b27040eb8b6f15890a264028d2e850f005451f427b88e2299a138ce75147908e668383230642170c2df8a9282970e940a541db8c9e0eb207ac9e113ea2b3c50340f38032135a003cbd5000d02ee021836507d600dc175807d15f6262c0d080f300ca0a8c14a82a10472114c43c8183021202ec76e80f50c5e128c21f40f5896a1b5466140f3808600dc175836500fa2bec10281e881930bac7104037806e15a42b98a2e813f0d943384037813e0d94021810f019217bc05981a101e600dc0ed80f504e209ec1388037013e17bc0d0804306ca19441f5800d1cd109ee32b8e2b096e13cc288806a84e3195c04f85ef00860d9408780b3019203cc01b81a103b603d401c8479001a2f64715870303c614f403540f58aba11dc3a04037813e010c1b2810f0166195c1b2804305d614e41288afb0972070c23a803681e7010c74b809f0bde06840218365021e02cc5b180f303b6421c021809f0bde06845b180f483b7077c0ed800a81eb156c079c5d70062176a064c365016e069c65040c780a601aa04fc657018e03d4021809f010e033c06480131cd5032607a8365013e068465080c7019a010c0c18703060221ba04fc0c701ea0d94021809f063203cc66a847b08ea0a1c00780c9043a2b6a079c0f50632031c1b2804305be2bec12881df040e09ec06584770aaa152a04fc0c701ea0d9402180b3016e03cc144809f04e212dc23a847719aa037c16f893a8513004c0ef8b1900160a1c23d8e6884e3027c232828b00d60b941b040c781ea0d94021865107d6031c66a847d063212e4059851b168a2cfc06f40c78ca20d940218ead01ea031c0c181a100fe328423c80b7097212dc279828b10c201aa07ac36500860a243288ead01ea021c199828b04e20f0a07ac04306ca0a2432883eb01ea15a466a847d070a0a2c20083b10609100632883eb19aa11f45c480df002211ac62a438585121944021827107090fae10482df04a10f0e063807f08f238c2199c0f5051219441b280431d5a03e4182833319aa031c0c1807f089211e41d8c2370c6d0e1623e8535096909c607a82890ca20d940218ead08ca13ec01a827105d63c5c253428981f20d9402182eb0cae388457d81c306c20a2c0ef8385006a119402186570a7a0a2425a438586ca010c06486570a7a0a240ef84b509f60bac3778251059608721b0c33304a2112418e821c8667022404282df04a22a4c224431986ca010c65084b9096e069c27982c585163d1c035428986ca010c14480cb08f611dc0678035166a3352144c36500860bac1288afb038609ec62080c9040e335423a828684f70874044808504f50a1e01a80df03be080c127427b891a004406f4271818e068463942218a36) (ReplayFast.packedGroup 6 0x1dcc6ac42998e520a6221dc1ad0ee6152a1e0c34f0781104e59f847f101a29b21d0c47f0bf905de2a08773070a16ec5af414186a214f2097c6d70e1a1acc097899302ee104c4f886f71402050417783a1180a17144d641778d66276c12889f4825f1c344f886350dee28043598647028205dc37c876d138a1c3c21d89db025e0d545018fc7183a2fc221dc70d13e21be44e280ab0dee28040a0841308751c3631a86b30c8e1be43b78dd1138a1c3c4d6836906a2264c4ed85cf13e6129c4fa46358c6a159c4fa46358c6a15ac4fa46358c6a158c4fa4635932627cc37b8a0113f21c343a886348e1b05dc4f8870d116a1acc32386f9138a02ac3b789f90dee28047b786770e4a219c54e8e3913fa1a94714830b13591c960a08d448e1b1be44e280ab028221946a2417793f21bdc50086f912fe27120a0c1410bba1bdc82441418df21acc32389c513f2163435988e712c6249c4fa85630b821bdc3418a03140227dc2db8b2b069602fc38289f10e1a276c218832b02ee0502386c6b301ae036411f47058b6e158c3b8904d0c090eb62b583ac8daf1be44e246b3802a27da2e2c8b513fe20444fb864f138a00c407a8a030bae31a44ed81ed0119149e0d6834f08a1104628982ad0f490a6617585410cae003437a86850d2229e454681578b0206ac293849f089e0b3401c412f825e276c36385c50e921d1420886b31dad04be4ed8ce713fe04bc461886513ea0adc388904902ae17644c989f7015600546a284a713e504be0ab8ce713fe0adc4fc89db14061d444fa85d9132625fc4f8835105320c8418f89f701b2005410982111dae035c2e48f83025d0a661ea873b0b5e27dc00a82991e321c142ab45d986ae09442b580d119fe00542ad8d070a46061c2ec418f8b66063a0dac3530ad206d2209c9f1082618d60ab8a028827107c672841282e705b40b98fd68c5f35c483d4629900a35ba2fec5610ce117c608d80a48bcf159468344659a721c921e4c63f10990eb612883c8852b0cac14a429f860e0eb20e0c01308c904c637b81c081b700c406d4121824e0a7a03fc12100fd046e08d807e824f049c03f40d781ae01fa058c0b100fd02ce059807e825b04b403f4011802204c2007c00f0261037e00780de8aeb15446d88008896f12dc524455589a218a2279c931046601fa091c12300fd12be2ac855f0ac211a2241c56115a10f260688357006633ac37c8f90847303441b482388783034411c42d98c8207dc3f4880f111223041168df7182a13cc16c43a186620e821dac33103ae0a6a1d0c3a517d50c665a782f6853705041d28c9c84a30d5c2b58d0714be0a6c4988250853715ac52f84871a0e061c44742999e320ff431b8659063a3c22128cf330aaa105a121c5bb0c6907a62f381e900d2248209ec3c91322270c19c89dc81eb005432782430fc62d14018813d002a193c030820904a200e414c86f700621e341da811501e90a66327836b0ae21d342dc8019076a160c0b78f970bfa0432128c06111e600c400a806104fa090c104864f027a1bdc37c80310c6607b46a18431146217c445a89e1140e20446ad89ca81eb350c07a8a30848708240308015006204f437b869511e616ec121825104fb15ac06788ec84a3350c5198289118222c42f88a3084870dac0668afe847716dc3418b2b0696120a104c061041215ac6e84237902a2cfa104c0610dee0054327814906d600c409e876f05d6360464085830b0e2fcc5b28175007205fc2a54061802a193c37b80310df201841b3876f05d62fcc094820908fa32046c085870b06317c5b2845102fe00e2104cdd104fe15d2094c01517e6076c175876f06ce374432785630ace1e346c0804700722f5c00585cd0c5e3f6c2c34061802a0184104812919963c142e685ba8253005437c806103b6193c11d82e1025208ec023823704860b84018813d05ce09f410481c88477011c10486f9002a01840ed864f04a2093411d8013074208fc2e6824f806204f438484830ab108ee00a81e90bce01a411d85630b6e2cac14c834b113d08ee1948031027a10c437b8d430fee32cc2f88921105a22c43868d568413005437c806103b6193c1028209025108de00a86f900c2076c32782e1046e093c1028129802a00c409e86f702521e34799807f00722bc425786311d3202fc0b785630d2a12f46a18cb30be222d445b87bf11322afc6de4237806204f400a86f900c2076c218864f0dee08dc76586950dae1c3c2b18d430fee32cc56c85f080c31be400a864f006204f437b823b008e01841aa820b1b262e1c3a0829b03d101864e58431146628c477b8a0700c226641d280ab1ade0c644028a2d11ae27d211dc6f90dee0f0477b86f70df20f0400a864f006204f4452856d0eda150438781db04761a542dd82890b7a28c446086011162163482e423b8c6608ec37948a5996626645148a0712fe272a1e0c0150c9e00c406d856d0fed04a6007812900723c441e088a48253173409448a5803222f2094c011010e04a2450c453089605e4478489d890a18c20b1c33702c521be1748297093d2186430833b067226ba430c9c7067a26a22e9c5d3155917fe4cd8a37143227344f18dd713690f262ff83c9138d1fce5098a0b1a861fca42ac5a714f9214e5708bd0907f20ec4f1483d85d2248241dca19136a27342e7899a9067)) (q (ReplayFast.packedGroup 6 0x14ec2a782e90afe17d67d88a3a8aff06b430385b9144d153e0d6854f0fe1149e011839b10060bf429380ab134515b617586b308a205540d287250072011c4a44527804604a428e8f4b05d60e6c40182f70e223e543a7832910fa149c0d687f10d66153c31e8657158a28822a7c53b19561bcc65680590d91149e17587730a4d1476401839b05fa22c42a3871c85a72ca483d415588963d6c0aa4267928e241c53340978dd61bb431986310a76150413380970429095e0188a3a825300c451d80238252008c51f81290fb222c41cd87110b8209c438f8bf50cee08ec3a786a70e8e0f54169907a8253008c401839b0062041c00a864f01b600c408380f5075e193c09487610d4a30944f7851d11a23c8c4d382570afe15cc269854e8a370bbc43389ab065e2632104c5910ea22fd2011c0230ede146c00a88b10c8e15b401187110bea1d4430489b71ba20d9c10482eb0d4a30946c086ed0de614742518bde8c13200c43e839b03ae34ac4ce85451a22286a2fac39b0e220dc404c872b0cee22ca2b6c0230ee2146c00a88030bea191c0a4870f0ac6266440185f50ee20e6c323870f0ac615b41778d2b04fe26ca2fac32906ce0da42f840238a360054011872f100622c41cd871105de0dc43f986470eda176c387832905f2247405589af11e626522edc563140d146e0118a090e5e22c428d85da8be30e6c17c891d1a15146e28d880305be0e6c4cd80611a56278c0ed89b48bb71c4413885da8a3728dc011872f11620e6c5138a090a3626d46e880030ac6176e3818bf48a37200c43e81d70c82347417e40238fb222c455a83db0cee41ec12a823b083e200c458839b004635bc28d88ad0029146e401851b146a1756479899a8b5726242e0897688db192c7144295930225cc45885ab17ea200c00a846d17e21d444b38977052a191c055814912a516ae401859112ee25cc4c08015052a029c05589530ae2200c4798957123a2464194832d12ce257c6f68c3102810a5600a809107360be417e85ab12a6075c4ab864f03b61d340a4895f0e9e0a544b345ab802a0cec030895703b6257a27cc2e30ee606b43f8845100b23c920f2c1e5060904a601884f913de041c2c686550df2036c09484fd8ad628ca094c03113b21bdc52e821b020e195406d89a701560cbc1b18a330252158c6a144f98062041c3b0801489ab192c01344b38ad212cc25d847f004d12e683190590641129635988d28207004c08142a18542056403542698d5619bc1348f6288f30f0c39c446b982a1a841f18e3c86bb19fc71b90a0850f31742f84107850e041c2538a32820f041c519421984322892083c1070dee0d74235874f1a86172c323828688d7041c37b84b714ba289451f821b0df204bc4ec8bf5043222d21b1c12f07362fba1aeca25134e27045d882b68563190c5938d86820f1bdc52e8107144a270414386470df22dbc15b81d708922b14442880b0baa09440a489ef12f228520f5c0cf06c107060d285da820f194c0bb8a510ada001c1ae81490282041c4ec41778c9a15b400385410a8a0c94022817708f212ec2479020820f269c02289ef138212e42378954820719bc339852109a903ee2038405007101962b68e5d0975001e329876d0a82001c032806909f617d2032c00708d615b4329876d0e1e019425281071ca612e2032c0070ada194c3b6870f08d60d5c24781c108aa005425c80fb0ab6289a003c46b0ada194c3b6870f0a821bdc5bc8daf020e182c304852309f2001c1c28f1500721a942de85ab00ca21a42fa40078ca61db42a0856d0e1e11ac6d781070c1613e45bc86090a4603ec081835706c61bdc2e080151daa16ac03281510bea07ac4348a2708ee170c052803905623dcc003904089f301a427e85f488d715043b686530ada011425c84bb08aa13e423547458e8e3a8c3a248d787ca0634797406187362342001c5631cea1be42b3856b0006086c097906f0b2226744db8c7f139d000e73a80030b1a018245ec64f075e1a943c688150afe00e2030c64f17e61e34030881500721a942bf48b38b8a22b6352866e91570e441cd8387025d22a61668ff08b831cbc2e08448914f069401c48679a1e263c19a89c28c5f18bc5fa46d78b86374a2bace410e3912a63ad84a90ba615d227cc0670a7e13e46d2423b8e22122c11d86d68e6311f413f47078ad2010c3838bc50342341c66c80388e4b1dcc175870d8a822a22206c64103ae0bdc4038801111a29ec5e78731153500266ce85d31c3a002211dc711091608ec433812e84771034392871109160dc4323870d0ac608ec205440d8e22122c20682b6914b0fdc64f489f8b7618c424387e2911f14e401c451d8a4614742c148678436102a426c5bf0b8600e2416c6af174d20562e685c900711b163768cab0d891036388840b102a0bbc2ee87110062103240ac71101ea102a206c72518a61032406c0310df2086c07a8051025d1d061a987408cb3156c2ab80cf0cb11fde27a85428fc72fcc01c40cb890a121c06547498b761bba3a0c0d115fd1c9633c8a428e1b19e451646d7802a102a359c3fb07fa00e231ac7730516113422581ab05d201aa008c6490a721baa007c01102fa003a008d04b02fa0042045cb550d3e022a210c421063d17f609789fe878315941e045c58d4a31a40e28bd48a7b192c1758e290dde) (q (ReplayFast.packedGroup 6 0x7e039801f06ce193c35281f30ede309417584a30de501ce00f86f90c9e1a943b78c2505d609fc5eb85170de5013e13f8072803f193c61286f7009e076c37c82b700c2193c046813d003e31a40f680930436289a049c12f086228c40258023101e260c18989dd11c605344c8401f811a121424383af0072076c37b804f0c9e1a94634820518ba0d84049821b0b9a22f47c2841510d6007c2d640938dee31741b08d430d4a08dc37c813d056e01841388a3d012615643808095023631245488ece812b2f5c16880a5017a019c0a9854303121bac1ea867714de22ec3c78def1411024e37c82b70dee3a8c0c080a5014e0c041b1408d83b6013c1d7864f06d61a9431981ed040a23cc046889d1e2215ac13e80cf0ab206040bd80a5022202c411e8c490bde3b52046c6f700c228c450382b70122203c04689e081230adc458802317e204bc10d8e74811f11e410d8288809f193c35b875b0e89013637c89cc8097260402789810096255c04786f9009a05ac4c281c70e62259a026c08f012626044bb87510099023e4b780931302012c4ab809512ee158c0ed895f0df2256c0b589850e5e0244047858d12e62cac10d80bf0e0a10c44b3832b0805023e4c0804b12ae193c04a89770df2256c0ed895f01920e844a9808f12d503264c0804b11e6255a047c08f012202ac1978333019102560b58985130217742c8809502aa15ac2b3887512a625ac43280c99302351c15b40959302012c4ab80951ba2259a04ac09302d626140258957130202440ed86f912be256c1f0832b074a16442ba40939312260402589570c9e1d6c0f4407f85321c9203ec365019101c603f806a80df082c03e406d8b7e39c2025c9810096013e00a897280972604025804d8dee2612025c12912b606f44bb8093009a01c4027806f009601b40b486790386259c10c8094837b0134038804f00de012c036809302d219e411581c3037a259a115c1c312ce086419d8953012a0b7c4bb40958b222f8404a42198e9e191c10c8329065a0cec387895f12a615c458489770ea2262210cc6470e9e06f44bb8751131207a63568744837b191c04780910292254c05580f10f7a0a540de896283870e9419b81c3038f1d5c3a985aa8387239421a415592ee0254001896e8127260437c809282531be44c0409383d205544ad86a502d62614094821f18d237fc0f681c7042a070c10c8967074a024a10cc16b130a04a463481ed03861fa414a896307e63ca44c0821b06a21dbc5a382099932003a049c7ed1072024c0488337086a10ac3a7875307aa1d1c4c441e982aa0a5c0948c6917aa26040dec21b12e50556352895b02d6261409481bd03d205540e141e98722024c04887e90fda0a5441c896315ce24241ea83b712ce0cdc21541bd82521a944ad816b130a06f40f681c30fd20a544b1838d158219bc548812509e1070e0eb8093011e08ac1178337067619144b3898112a615144b541bd825231a20b5c6f7130105560f68c6882771a94342866f0cda1bb437581c50576145427582ed007229f4035872d02a22a7c2e241298c8e2602083c5070bc9036e0d285fb0e7a3e82066c35b0fe101860308a330ac60332030c061019b041c32a80db147d018603085670891018627e804700c2041c039c3670ede0bac32a800b0df2094c0e181e880c30adc68f8a15043222d437b8a5d096e301200ec0230252296c4588023025200747a5839b0e3a03343ec8a1107b641ec44081bd027601ca00ec12900461c44030801d0e9e3e5418e87d9004606b44de854b07aa22041b282eb0fe203340e588b107361c44177837102d604cc09d83d10e3e28ec152848b02aa153c12586ed1b1a1acc45486a51dfe027465a416b819a1f6401181ad137a152c1ea907b050606f40948947052a22c41cd837102d608240c384d50e3e16346c68604841306b44de854b05920d941758a93083a153c0aa82411aaa289a0b5c023137a0d9406681cb05d60bf4125401d80c203343ec88b107361c740b5801d20f606f4039401d819a0074458809907361c74274828f052a01840b58785103a008c070841f10060f9c57783411a9105ae01187d910060e6c38882ef06e204cc2cb813b05aa29141bc83290ee606b41ea882680e703344588099051e0e6c38e84e9052a00743d087f90f0a1f343ec8ba106fa0464039816b05a50186458802300c208245224061863a008c4d1848300c21c441778371137a149c4f5832f0a39149e3b9834d0ad9147601189a310060e6c5c744d58cfe007453f4483819a008c17e431d83ae0332030c0cd0046018417eca3b02ab13546a940618a761dcc06681cb0046200c1cd871105de0dc44d180ab1a56018417c89bd13d60ca4175825304961bd4023820b02aa0c7451d84831545033609480230736200c17b82fd014e14743888f951e961d3c194887d06e203344f5832d065e26f44d182eb035a11443a185270306363477f4527934606b4175845100722a4c16689a31c42288407f8ac50c3618f465e40cd804604a41cd880305ee0bf4053851d0e223e547a5874f065222c443e8527137a0cec4d181ad17021f242b780cd007214ec304857f0c7a1634721871f14a619dc39e8d730be915be084810d0ade00ca304c0230252200c1cd82fd014e1c4428e8f951e960bdc29389bd0676268c5c0874f0652) (ReplayFast.packedGroup 6 0x52e37c89cd1a2a28f40268a3500c2000c4da817d13c609c40a5867703820f543938a370c8e05dc0a4883a8383018468a8a3d0df227340be8271009a28d43b6836702962a440d58de7000638bc22782d10dba07046348a368297018468a8a3d0df227340be827106ce08240a583f518f508260308d15147a1be44e6817d04e2013451a876d06ce1cf435283f7034a28dc22782d10381052e00186f900c2345451e89cd02fa09c40268a350eda06cc16881c1146e191c0a5809683831be44e68003136a05f44f1832d009a28d418c81d703ee08b402e87e883673e8429d853f038200e20bec04d146a0c643b68003136a1be44e683671a2a28f4030820914121d4c4ac867702fa101c202873d007214ec16380c882fb1db46328387071209bc13a81b306fa085c193817d0e7a2c5c01c437d8c8e1a94376420986a22d1c1f982091e510d9e15b8d15081628e451e804d146a018400189b50632423454e88b706ce2ad450443679a2a28f400189b5009a28d418c908d110a202c43d8ac700c20d5451b8c1b1756278c0f683511de10d5600189b503ae191c0a485d113350c6600189b50c8a190450c8177146d0a3e3a887ca84e3282400189b511ee278c1e1828e809b3454026416396ee33dc1ef404d944e17740268061147a1d4451e827100c2278c00189b511ee1be415b81d7065a058c18c8a090756052c51b864100ba0a520a5c76f0006129c32385cb107d01362ee8003136a289c68a8a3d04e217644cd82b717620df450c83510dd1000e68a804d04e217040308a3d11ee19543b688f30df2266c4e680ab144e000c6e8870f14120d540a589e2809b0d9c4cd804d0f3215ac513404d9a2a28f43b78a090eb601840268a370df227343a783671336289c2b58251075d01363ad80610ede28243a78d15147a23dc1d28a191b3218fc340867f009a11845f888b510fe219456281d1046d0e963ad80611a2a1dbc3a78a3d074a0d9c4cd8573056e289c50481b5075f24344f143a58baa0d9e1b382b687071a8439c436785de038437b8a3d06fa0e0c1c8839b025e0e9445a873106ce0ebc3af83f9089a317c1c443af86ce28f4381871905aa19dc32a82eb0ede38a422583f70e790e9637b8a3d06fa0d9c05588651a8a289c62c8a1887071bdc51e837d01560bbc1d2832f13c60e0c45a88651a8a289c50c876f1d1d0e0e20f8382874b1bdc51e837d06ce02ac48a88b505f2289c404871d15ca1d3c6a28c6b14310e0e38e871f0cf211d4398870286fb02ac5048339074a245445a8bf100c2170461d8a3483a7074c09e4379866a2a6a1b5ca7d0b8d0d8e3e4803886c31a3c3964341908606f210ec087010a11a4009821c8667035c60c432b83ee2a6c58d83d50942018218ec1811a490c6e35c86748487121c12143138636029217ec40f0a6905860b0842e85bf1e342dd8ebb00710b661de825885ab08ec38c41d5937a07544f542d3832e0644167c7c702790aee136806a8537071c09e4299830204f2133d00d0c49012e0258266805700ac0258dc4852f012c0158410852b00ac16c428f809600ac1da4289809600ac14d41638056012c0b1427b8056012c13d414b8056012c0a541618056012c0b042838096342213ec02b1b51028e015804b014505c6025802b02e109a60158900826f012c01581368483012c01585b4847b012c0158d18846f012c0158a80846300ac0258df8845f012c0158ee6845700ac02588dc844f00ac3bd4219809600ac23240e98056012c07442058056012c6714001805600020f9c02b0efd071e0158776838700ac0258a64837b00ac02587a88303012c01587a482f700ac025878682df00ac025879e80ef00ac025807682d7012c3c2416980961e8202bc04b00ad0556025879c829b012c3cd413d80961de209dc04b1a0504a60258aa6821f0da4087411d91e61514003411b9c86100430c40c98de23c9417640bd8dba0b3a058c6f713d901e60d6856900f23682048c1a1019e0432027c7630ba6013a03cc5411b2a13e4426404f8e9600e2015c02b128d00be328802d88fe15a432c402b92661be4027892b005a246c058893f094e24bc322802f0056247c0488230805b013c03c8917016224fc017802b005a1be40ed891f124604f43e9404f816224fc2538079008e02f437c804e817b246c058893f094e24bc3228079122e1be448f833b1ad602463f4887d061501e6058893f0122129c497802f005600b4128856b0df2248c48f80bd12360cb403c40bd8c9e1bfa03cc64503ae01e2048c6f70e02252c058893f005a1d6c3b786f9129e24ac48f89370122246c0ed80f5124622f42c68382812302c449f864701221914209892e81231d6c4a7876f12561be448f876d005e00ac11880910fd102c64a3861f002a24da04ac353160d024e09180a480e709dc1378127023a132403540278ed21a1437b86fb13aa01cc01380930e5a02c433686730e7a34544888095114a21bc551816f16d102c668a87690d0a1bdc37d89d500e6009c049872d122216941138269012a15ec174803916ce22945b48aa280e71da434280730d4a19b4049872d09de345465489110b3e150c6b940278dee1da434280930e5a345401385a31222167c41e40958ed21bdc0138d7d122101ce3528072812729f42738d14811b195c71440738ed219243428e290275))))) (q (q (q (ReplayFast.packedGroup 6 0x86c097839b0e3e22d440289b303ae083200ac0030016001c02f80150c8e0adc0a4814113c2285c4d985cf1331017e00c800b00261d3c2b18003002a16dc08e85570c8e1214127870e803f07cc42b40198df2028c00f80130e9e001c00586a50c8e31a4318870f038a158c00c8ac1026a2f5200cc01900bd007e0478351003e004c3a7800700161a943238c690bda18c410480651daa2b02032c6a50c8e0d4463482090cde2a440d5868904363ec4032870900d1023e00f800b0b82018400987530e9e001c4e38a05135e191c63481d70c8a07b4047835712da2652047c6470d4a18c42f68c6906da15c40e2806b035208243378ac109e211647d883b100d316dc761401f803e028a009c6f90025008e03483ea8027001c388800b0b820adc04c8571020600cc3b6810b013a028c323870f06520d5c01180970c6618c4009867703da0b2416183b11156116438d8675116a21a440288111a0a0e1c21f812f061e24d2011c00b0b82042c04c876d0ae2028c323870f06ae001c0818033013a0adc0308695011e230401181b6802718cc318821500260ec2088c66f1d6a1bc204ec76d0ae205240d68369022202740ad8879030a11443738d9482b70da40d6876d06c6066a04ec571035a0da40888ded0eda021c29d819b1b2a182c28f85230582056c22d809d20fd042e051800b013207ac3b68007020600cc2b882b70e22191c3c685bb02921c3c3388225007218cc19480cb070a20842ac85f30cee042c0538301122604ba08ec5bf0695040e00588f30133040c00182b7000e026445a887f023a265c185898c823b026408e88b48133086c0978015056e002c04c867704761db432388b2823b0adc10d812f0736005400588050be234ac28d88611366158c323814082371184322861480cb1a9414a40078016019400381038206000a032c6530a82047423e8549023601142df85c300ca35020dec1d70a11046e329854102361524192852311bd0196032803909f62cda0a5c757162901367a1855e8017052c00580610ea2013410d812f002a1be40de880c836f04bc09ac21b0005002e0058a290ace194c20980a3802a000a005c0a300161dbc00180150c8e172c514400b856e011c4ce80a31436052c0308003002a086c097839b00461ef4407800b13ca076c63c89b68017000c10d812f0156107c19788d11be633cc1f3830f100207b43c8800b189a26dc5b681351b12067c3d387d4814723ec50586f9139e06dc4ce814b00c2000c10d80a2836f1be44e781b714521d6c0e0856b0f320eb4254812f0e2e008c40741b78e2201846a18a290ad606dc2ec89e4836f1be44e7890d1415028e051812e82a7054c0db40058dee00120bbc311173203b2002c289000a129c518411b88fa05da081c1030029043e0938388800b07a4002810f1446005437c89d7056226fc7e7864505a2295408d8885101628c412885d113490b4651181e9021e0ac44df86450df23f3c10d812f13ae00542008a5d05a2284c7ff83931232388c4038823153a0ddc30e82550cee22b2168c01505a2191c0878d6102810b4600a81e9021e0ac437c821b025e3a94028874f1a86191c3528c69038a3aec62082110aaa00e2158c0150bae03d214ac5c5184a3a5433a410f821e0a542b58a30821f07a4144810f137e007c07a8004821f0a544f684011446087c32280330962075c19681e914ba017430c8a3d101e221410d880b025e0bec48c8cf3014e284c05f810e852b0a2425889ed134a288c2e789bf020607a4002428983d200540024271846204f211cc82b0639085e02b885e84130b0c36f41e987fe07063ad864703d106f600f805082fb02b414d414b8062000a081c01f01e9003e3db81bc80130d042394003801e00142e08a35000626d437b8a3d0df227340048a090eae040c20589588207000c4da86f9139a0024504833703ae1bdc51e80050eb6170451a86a716021d1c081812f186a1b8c204851913c63c544bc8647100228dc53d832a82070cdc3ab8d66801300143ad8009144d003e0018005136a1d6c31e864103d228da002c00f00c2000c4da88f71a2a28f40028a0910621be44e681d7066e0a22002c2b7009a28d400189b5000a28dc1aa8177100e286454e830a800b003c0978d15147a0e6c00189b5083e013451a8061052a278c1a8800514322f1c19d899b0ae208e4513400f809a28d40308003136a345451e83670df227340a5817d141209c43a9876d0632256433b800f080e101439e80390a7631d4064400f82fa28240268a351a2a28f403087530df2273400189b50632256433b876d04e2052c17f836703820df4104806b04de36ac4848103001e1aac46642099a2a28f4030817d14121d4c1b38003136a013451a86f9139a1db418c89590cee052c13881c106fa28dc235867f0d02001c50c833703ae23dc099814f029a3dcc1868217063e0d5c4cd803b1b2220dc46b81c308e2118415841c1853a1b3c1e9814f061905f60a583b71dea013451a8771083e0e4437c89cd06ce345451e8061000626d40be81c1088208242f68c930c8e28dc14a82e3042e3bc44f1429583ae0cb417b88d5081a200c340829484131dc4369870f0ac6289a0e0c6870a7e0c643b88003136a27340eb8fa106fa1bd439e8653034a2fe422883690bfd05f677a868707ee0fd421b873d0365) (ReplayFast.packedGroup 6 0x12f41a84131869a0bac3b483d5026211440338ee3064203640d84351869a0dfc1bb81150722000c11e88a085a719a405c8093041e0184002837101460254391805107b60e4c55d88c1118e336c169822d0fb221dc01f81b506ee015412e825f0a5a07cc117434b8fa20dfa1a0c669044a0be219bc63f045a18940f6823c8663028c04a8bd3041d0a660cb81910531099633481a9024e236406a41038eb20994081415981620cc406a410d86ca114c0ac810c86571924210432584221082121c64b0416090a038c96100e1000e2c48002863b161c00143199f0a000a096c12d0005048e091800286271694001411f823e000a180c57d000504960928002825704ac00142ff898e000a17ec5a300050bde2e6800285e316f400142d18b72000a164c5b700050b162d080028583167c00142b98b3a000a15bc4d100050ac62e48002852b130c001429189a6000a144c4cb0005058e3aa816282bb1dcc2a740d382ba034a0bec679105d006e00d817c850b195c38340bb8ca202ea13fc3fb1d8909de1a2908480231abc008407f8ed601fa13ac359058901b62b0806c82f305e435a42658d8e154212bc583000509462c28002849f162c00142478bce2134103823d81a20d4c191423587264072002c0051af5028e00280a2818f00140634225800a1b020eac00503a90206002808080970014025421b800a36320b9c00502e50866002868c83a700142bb40ff800a03fa0e6c005091507160028782838300147bd41b9800a37d20d4c0051f75067e0028f94831700147a2414b800a3dda09cc0051f01049e00288da81bb00141b740d5800a26f205cc005120d02560028a1081270014529408f800a1dd202ac005144101260028578807f00144d14013800a196a003c005045a291452c85910062018420f87751f2a004c2d78003000e1a5439e868d01aa04ac1ea858b0b0e399c265866b1d020fc42554007800a00c47ca841f0eea291452c822d0026018400185b30b6216bc2c88907007e22d445788bb100a20443c8878f000e27fc34683db072a012403b811500aa06e411381c305660dda03bc0051fad0156002806113fe0f6c52c841f1f2a2c442c58aeb0b0e132c740806b016a024c62e838101ae00e44f581eb082a067a024c00514b227fc1ca803100c20f6c52280030b5e107c4ea901f1fae25fc10c811513461b042c58aeb012a175c06b81b51f1d001e03b808f0d7a01540248e81000e0e22047c961192609dc1638125071a016414240498d7a01547408007009101de04781391d0201542c584cb216a0ef40244055824a074c09640499622096457581c5007100fe0028a450062018400185af045a29642c889071f2a30ec0a5871d13aa17f41d3808f02723a04147823d0552070401c80d5025602e40e24013800a164401880610cba30e42fe803f15a62ddc39b873b057203744f5869507aa012403b822503861fe445186a30026015426c8265024e0e447758002824f00142c889070e3a2f8c457819913463b8c1a489bd13aa07341134013800a2b4c4f5873b07aa0ae45bb8013120e04f41d3871d17c622d445c819908461fac43b89a30bc20344771834904720c9c4de89d50c8607b409340499a4221cc45887190e3a19dc10d403f800a16440188061187217f4009890711862304463887f0fd622c443b800318761c6438e8bd30bca17844ea8677074e268c0c584270a56139409c814d03521e5442e861308ba183407f803f009240942b484b3137a1bd40598247194108b60028a2e844b2ddc15c8180843701c45ab40138752004a10ac0051499083e0028a44841b001405a86fc83d700144f5820f142107a600286fc83b7001452c407180e219ba0e9cba91c7d07160c381830b1621c405241c1902a14c203ac075023100c60188002836f16c460b400782ba0f4a002c007000901860308a5a828b138c2f2813d028a0e8c17c412787c62ddc2f28d21084a06040e9822c820b0344683855f090a311467f8327082e0414189812716e506a6431887d0a9a02bc3d9816b051a0a4430d403f9a22041c01f84290469007e00f84be80df0d34037404f8ec6013c2ef8550809f1d8c709804e833f0e5461b8cd706ee07b43f041578d961b343b9868f14f229f42d4815683371dcc64a836a82b737cc094407180e219b2039c77300e629f42d3853f0d1e181c22286f080e71dcc039815b14f21b8463e415b8a7e1dcc24c836b0dce24a2039c77309361cb42c08a7880e309d4137807300721314267807081070fd4041414985d60d6422541418cfe053209ac143033d04be30b82f10e35000e0018a3a823b21342f3410b85d61fc2081cab1155e0bf207ac6a50ddd02c64f580070161031e57c87828147095c6fa409d83fa0f7418740998a7614fc3b98ca70516221c0bc81ab1526031a04bc56108fe19245d9868301ae156a047c1390d7901a61b28cae80cb0d1429f853b0d6618d202fc6f71af500662a0849b1b4100561758c1e8027065c5f1400b831a0f9413140078146005400585c100c2004c3a9805f0df2271c00c8007140a08ec4d7811b0bb62214405874f0c8e1c3c194891d036d017e00585c100c2004c3a98015003203d450440158016001c00a86f904fd005600a805f00ca0adc00585710026001c38a859a80cb0adc00580150ae2017c00c823b0006)) (q (ReplayFast.packedGroup 6 0x854002867d0172028c70c88c3118220145e48895032e03543208b330c4a188c0f987f510ae0984332850b09c1065e04a822d006201840088005042a065c0da833700a9065e0e680930cfa19ec05c803f0352332202dc03100c20044002821500ea17f404981cd0cfa19ec1078677060e016c2d8873f118623044088bc9112a065c133830f0c7a190406a81dd0df608920cbc061041e16c400282150bfa024c05c81f703f603540e381f3027a1fd42c982610cca142c2818bad0c7a07740518095032e2cf20eec76905d606ec362405b845a17f433e820f017207742d9873f118222540f881fb03e6016a0f8c20f0b661cfc4618bc91022099c18b8b250c7e02fc060846f00aa2a2c01f41dd860e08b433b80b902520774448888d102e231418b830f1c321cfc05f832901461bec2d783b900f6075418982fd16b201ac2af80830a2e149460941dd8cf62c945d5863f0c1e11cc42088450fbe089c0bd84bf04b619943d6889a815b36140584011845a073403a85fd0062024c33e867b0cee1bec05683d5002212240ca81c1077201ec6ee81dd07120c4c17e88cb041204ac03582db1fea16ec79c4195820a034480380fc802319dc37d8669017200fc0088095046e0702008c6fb0cd21da41dc801100aa07745d880d4815b073403a85fd00620184049867d0cf6083c33b8669015a20dc4618195014607c211bc1ff01fa04643de8213900606a20ffcbf3080a084c06e831e83e3025433480b90e722c740f886950d3a0a6409e8265213107c65f482310e71065633480b90ed20ee403d858d032a004402a80ff03ba03546888bb110f6220c01f8a7b15ca36cc11b80b103aa07bc1874011872e00442dd808302560e220cac07b06260bf403582e907721da40e581d705b6035407e81dd064232945b385ba815b19f433d80b90cee2014056803f015606a404a8769077201ec18982fd00d60ba40ca41a981560ce469b8017053502b643f8061041e02e42448055015a16342c9813d00f604c43a0830b01a9058e07e86b11d7504c640281a90a8e005c0e340ad81fe0154070881110ca21fc10780b9046e15340e880ad1a2205ac0b480d50f721ffc3a080b102620b5c0ee809503522cec0b180c283bb1da41dc83211b861cb435787f6832b163440288650a9a373407f832909122282098c25b03a207e43e74119841e00fc04080bf1c0901d6049803100c2073433e867b041e02e433b80750b5e08b42d985b10df619a409881dd032a20140f881ff03860974138805702d621643e684e102320d2c44d42718732349c1bb81d1104a000444c885909c107fe402814d1a4e074411341f1900a1a740ff41958cd2024c05c8823112e06541bb82cf073209c20cac195012507761f381dd016104c6334822d041e01842d885b30b5e024c05c800503e21da41548823112e0b4c1f38733016204c402842d38b6216cc2d782cf04ba097c11381c2859f0dfc3328115097a093a154c09300c200140f88215100a2f240ff82a9182a035417586c50c7a195c34c862300aa02c42378337045f01242ab41ff8172070c025814d03a2349a0f8c0a3012a300c1ed839311821f641bb819584ba097c02540758126073401881f100ea332208bcf131e16192c10586c301b222a411f8f2b01ad03f617b82b1007101d607e8061032a01d4116869d0d361a5433e867b0cee077405c8117100e200454e8adf0f221cec1bf874f014608bc23681f301aa07441cb82ce822f02e40ff832101aa075c1cb8d2700aa03fc09e86451762071c30c803f10f60d3c0688afd0f5501d60ca80fd00c219f433d80b9045a077408b873f03a2230c46088050fb22254693837f00ae05ac42c87cd00ea1382167cd1100a907761ed809507aa04c406a8d17007e2ec402a864905be0bdc06c8080832b03f4030825f059e0dcc1ba822d07b602541ea813101aa075c68b867d0cf6083c05c803f015607740e38805027a164c0ca87a2859f097c32f80610cfa19ec08b41ff841e028c04a8cdb123200fc3a080d4822f083c05c873f038e230c09e8865100a164c6938613046d03f630f80610cfa19ec05c867701620f9c37d866901fa0b3c12e865f0e7e089c0e388c311821ed43f2813d100a20443ec83991a723134468832d022e07fc0618316859f03f433480b107ce02e411a82cf0e7e1a5419080d503ae0a6c1cc881f1a4d0b3e46087d9038e0ddc1cc813c846b02c41f383710146025411a8b0e81fb19a405883e706e202e412f81d1059e0b4c19080a3012a2c3c1c980fd11850c863b4846c85a702c406a81d503de24e418742cf8d2a16ec39f815f1186230440287d91a4e0b3c1bf41f1812607340188061042a00140f886fb016220a446087d911862f2440283e7119219f433d80b90cd2361406a82d3038e006c09e83991a4e313446883770c1e045c01f825d04ce188c0f6827b00aa01f41a042d384be07440fd87ac83e30734049867d0062018433d8005042a1bec33482d30172083c33e867b045a07c400d8227038e210409e859306420354098873f118621944028dcb1a4d0c862c9822d0c82075c69388071002202454e888d15be21dc56286250c461cfc0f6847307aa141479d85e3032a00fa0f8c25f03a20c8406a864103e22ccc3d688908643097c3b482eb02621cfc46188c10f9e1f6444a81ed0cca) (q (ReplayFast.packedGroup 6 0x322c4578adf190e22d443f8597026606dc0e18ac50fba197459482a30bfa0f9c317412f851e1e2422f40f585d603d43774121804e067c0ed86950e7a1aa419381a1019e17f404182f7062d03d601381db05d619a46ac80f500ce14dc09085fd064e1a54624412185d6020c624873d0daa079a07acd5912421b54336409f85d6192c04f80bb984a17bc67780f48113099c0ea8225011204bc05d81210b761ac406783f701fa0c5a090c22503aa0224097864b113a052c04187e3181204820a5c4870c6102ee0d080ba825f0ca411281d504ce0164044809f02f2018403e80b10bfa052c23682f9025d052e1f3864b05d619a43a7876903b60c9c1cd8f4110da1a5408a85af0dde14f4318825109ea33ba097c329044a075413380590112027c325807d05d611b437a89210a9616ec6ac80f989ea061c0bf8250813f192c175843b1b5a05742dd88a90b863822044c061012608940bc807d016219a41338215000a02242fe809f0e220c9c00e839b0e9e052c3a888c1035a159441485af0c0a163438f88b7115e22643c886610cc605cc286825d0481027e02c826703aa08940ed809f035a0b94180843a813f17f4107822501260854030800502f2015405880b901fe18fc30a887b15be2b1c13d8828811308540308005044a05e403e805503aa0bac13383290112076c3b483b908a6112c616808308de0ac42ab80f90abd022603081d5044a0bac02c82670e2202243a7814b035a10ec2b2808307ea08840d9408980c2001410a822502f201f402a8669016218fc097888911820a9203ec1d5044a0bac334805904ce02c40448657059601f4046809f15f608a41008cb50e9e1d8c3b4806103b63b943378005059e0c9e00e8ecc84f716cc63686250c4607f413d41658aca059218bc12b0311043e6bf89610cda0adc1488289010600e477a810e861316ec31842f38d720c5a05dc64b113d022605d808701110b963b58c1f0e5a0b945bf42a58c4a0c2439c42a38cda0b1c144806a82cb21340b2407182561cf4038425b85960232086c76b05821cb206fc25b189901660188059041e0a8c11281d504ce01a40ed86690cee01842c88c97116a21fc432854d05e6186a02cc22503aa099c194821b05d61fc402c8773054a10ec0d68d791d86182c03581870a761b6c0868a9304963b9416480de85470ca40ea8267044a0bac15180fe80d30bac53c876900d10a8e02186571cca0a8c12942678162099c334412f90fa22c409742a585ca0a9460f4069879601a218bc2b70cd90c4615b82d104ad0c2e144825686031dcc53e83cb077229e442a853f0e863c9436c819a859701f432b82eb0596027c35780ba8113195c17580890a721d2404f42f9834216ea176c76905d637243478a7914fa01a2170c12500050b7e779838885b70b0412b42d7867a0cec04a878b0cd10096831802485a711bc23885570ac2015215ec12d063903de2f386d71e1e181206ec7670a823c9407b870d0de20b2c06e40f78ece150479282e1057a03762a087670df60c9c18f80dd01ee1e5a0e6c63f00a9008601081cc853700e42dd881a80430a6c33b800f0ece1cb40bc8021045a0b2418e85e7212a181c29f8ef3029d0a76044853b0d5e1bc4375829d0c960bb2167c3870bf90aa63228c8282f305e433b800f0ee60a6c39681cc8537003c16081cc85270ae4162806a82f3003c1548178804b009401c4179804208b414d800f0ee619dc0e683c714fa066c29f81a5035a05e422184450c0201cc37a85610b76004c02382331dca09241498de8855321540e6429b801e0b241164299852a095a149c52104ad099603b803883f304ac178831c80ef14ec16886068043008403b800f0cee0734160807a8043024c01880770162003c33b8095038209943348225039a0b0433d867d0ece1cb41c88ef30a7e008469b880114f60c4405f822d0592156418e860704364252010c0b9027a05343fe81c7006201840e889711002200c53d8835061e3bbc0fc822d05ae0b24010842a80ef01dc0e64271851614fc7d74267865e00fa12fc5570abe159405f803f065e0c420bac459067d053e1648257063a053c73f8b2f0abe11645e0848709ad01de03b800f0ee619dc160872d06d60f2c11682c90336095c18e843905fe0a5473f817500e61ac42574077839a17f404a82650cd20e4c11280b107ae003c04982c10cf619f403b826703a2097c40f897080ef19a417c88010f2208b403b82c904b5099e00d866884cb1bec0e6425b822a0c7211fcc010052036413b4237849e0c7427780f2835300e411f8dff0351058e5bd816316f9084e07e831c80b70c4c02d41f1825a02920d4c12d071d03ae25e825681470fcc1c38ef109da112c638829280eb16bc04040118e721a74008405b85fa01aa008cbe9163a070a007c1cd00ea17f4049803100c219f433d820f017219dc0088215000a08b402d83d5032e028c04a81c107c20f8c1f281a9007e33240cc8213067202ac3de88c101d6026c00780c483530344771834919fe0c9c06a8669065207b432081d7095a18920cbc7690df60ee403d8ddd07120c4c17e88cb02560c0403582db1fea0ba401c812d0896113c24081b101ee157a02dc22d0cee073403a85fd00b602c40cb8769077201ec6d988cf07e60c4c17e8c5f1529065e02d80b1012600c403080750022) (ReplayFast.packedGroup 6 0x12c028812701aa175c10a873b1186231c116887f10ee06d402a80ff1a2618fc699861901921852028c0c50bfa0e4c03083db0cba22fc39d404b8026083c0308095001e00f406285fd07b606e437d866919b600fc2d7822d0b6216cc0688d070abe15a407f8055018a17f403083db00a208545e0863f049e045455d8fd10d42208c02581d11c45014606280f10bf900f60308095001e197400981b9038202c437d8669003a014401e85fd07261cec11a88c31182232440287d90f1e25c469b81a3151e313201ec00f0d0a036c007868500e200f416f8fa31641014605886fb0cd200740e080610026083c04a80b9001e06e42d7822d0b6216cc04b8051042a00f42fe80c7072603dc411883711860ddc2168c0305660a0414b8dde807b1a140388ef3007a02b2028c00f0d0a004c0dc86a5013a373c337866d0bfa3564028864b17e6302437782e704f1025e2d7809681ef2044094829e81e3175c80840c58d0a01c406280db85fa036a062c30d1de60e241c6840704de00e403582b706260b82056c097063a0c4c035409d801e1a14352866d051205fc0388d7f12c20a8c779838916420c4c15e40118ff60682007c0610022001410a80930026003c1078095037208b404e83070df619a4062803f015a16bc63388c3118e21fc43b8ad71a6603540b881b50399031605c8199067202ac07b80c518ce17a446188c110fe1efc402873501e203d413440c58b6216cc06240f7867206641f1846b1c32098c46183a310fe09f431f8170818b02ac19c816f00961ee400b80c5167102760308013041e025405c81b9038202c4011888b11862324408878f01ee038437d8669003a2cec6ad809d03f6089c3da87fd018606440d040f78162025405c803f03d606645e6809d034207ec11387fc815b0344683855f0ad211bc61680548023024c009800f012a06e411686fb002203e42fe80ad056203f407d80f681f319a4030820f07b6014466d80f8802319a41168061041e025405c81b903820074008873b1186231c464887f100a21dc3c78d370346041401f848900aa03fc689861b027a07440e34105900a083c04a80b90372066419881310289004605881c1045a01841078095037216bc2d885b3020a038424480ff0022074430d887b15be29ec1028022802302e4113804b0f6a004406188c31022365a082c11901021eec05f8a7b167503de0ca81fe81bb12243a0805502360352056c105010207fc06c85bb00720e5c243822e812f0bf4185402383821ce2009c767015a01840118685012e004c11682c101ee0564164872d0ac22f04233831c819307641414097812a04442fe83db03f9008e0308095015a004c2fe80230126001401086fb0cd20e4c1168159059212f42f38661007e18a444b4023802617f41608021012a02b43b386fb0cd2080411680970592015418e85e7171a053c84a80d50e5a1b2446c4013858202b4064876701ba060c01181df0e5a14fc009822d0592047478786068193032405640f785820b2407b872c831719dc53c86170c2a04cc115402385821d9c0c182b48027004c01140dd85821d9c0c1872d1de614fc0ef81e705a2037401c40c98df61d9c16081df0b7623640c1872d077e3bcc14e8de10a7e008c7be829b019218b47d4818b05fe13fa0c1c1df058229e4394812504b2060c18e40ad838202b40d781fd8df619a434280950ece1a94088866f0bfa09542e2839306ee18f4324864b104603fc22b80d4815b02b40d7c1fd045902b605681af045902b6056822c835f1d9c37d82c10592056418e820102ea06ba100c3cd06c107f63b382c10592056418e9093178206be0d9855f0aca2efa096c649074102b63b382c10592077c18e8721024a04b4056853f0c02181c2b281ae82231a9434287671afe0b1c5bf872d1de614fc2f6864b0221079e3008607212e0c720efc2c103f1075616485e6823b3b8c202811c83670b242ab41a18866302c217418385a200e20aec2f10071056616482da82431f6c09e40f98e8200fa07ac497092a185206dc28900e2000a056c06b1de609ac1c382c90836135c12b409f85ea0c6a048c1df040608cc191824903060afc20c407f82b2025200cc21500320b0402a863f0d2e197401080ff0c2a08b443d82c91126420412b4019842a024401f865d00420b0403f8a7902ae06ac00c8561045901fe03f80d50ece1e2c39682d70cd20e4446a40918ece024453e801501aa06b4160872d013e1b8429d86fb094a02b4334409f8436182a048c1ad0b4e086c6bc4089856e095a004c0210126018410a800518ce18945d6808b0cc616cc157800880fb0ae4149828b05d21a2406d845280b3068417586f5124203e42a5401d845a0894027807d03aa089417580b10cd2016413383290112009c0ed809f01ea042c21d83d501223e8429f853b1dea17f400e880f02fe0b24234825e8123159421d810b05d61cf435488a90b860fdc048855d1f5e3d6c150821d0da2092a07ac329044a0754133805900fa022404f8215004e076c03080550cd202e4058820f033e048407a863d036e04bc0ae81730366321c0e1814d1b3e1a040ec8c22836701640bf8225004e076c03e866904ce230c4608865003a17f44b08381025a029405380ff161505fe148866c82e70fb435081fd0ec9057664588af15be05741f6838282bb)))) (q (q (ReplayFast.packedGroup 6 0x5c13f811d109a0f0403381270b1a0ae40258d44824f019c14c801704ea028418e4125802e1dcc03e8310823f093c08f825681130ac415b824f0112047e0a88c48823b005c3e0827681e31aa407841019b2e050c08041198076059c6a5802a822705ac696410182de1f5c09a40bb802e0d141918af50abe0ff45b9404d9e32013205ac01715221a943258bf30f1a302444e8039016a0a1a052c17f014a01ac815826d063200e2052c17f023e406409140978c961a94318889d17e6302478880fd18ba0c642ac8189014a0c7408085f902a5010600b828b06b60c1405980b7057500f600b8345004a0bcc04b40358d4a192c5f98c09184a227407e8f1118ba0c64052824f01760102012c017068a0bcc35982772136418c0128b91042200e401a81850079044600b820b068e0caa087c773034a0bc40e9410d802e19241a2832508fe2b5400b878d047d021e1ec8e4680ef021c1688e5904a1019e00b8773068a019c0d582c50c6a01dc3594105802e0b243b981ad06b6159403e860481e7005c07b834501e503e60ea80f9003a040e1628a9081f3158436b81b300321cf423d84772032035a07bc0170ac21b5c85e81b281e701f406140f1856e14a2075c513055a0902074c2ef002d039e6f587e680eb02fc03a40db84de0a4a069c1f9062200e2068c47708f61acc34540c98aca19c40658018818f22c444a87190cc2163407540c58b1a030e164831104ae2f04148855f01b2392406b407197e603f403840858f1a058c04181a9010a0bdc038c78d010600e4095824f063a034c2778070818308c4651818080832a4429e400f85d6192c0204007801e001a05dc00f041902b600782188157003c0cf408f801e0f3a046c00f027101ee007808e80e7003c0ed4071801e16b2034c00f0d25018e6338c0d11820984833405f8d02050202ec01f0712096404180fd056e093a02dc2c9027e095a02cca7b15be0f9c2c7873a809f0a4433a40418cee02ec11d402f88e618aa014c6a5021d009e2cc835c803f04945488070803b0b242b085412126180c18e87732129006e2b085412126182c21e884c80330b242ac401783d2003e37d800e80271aec815400f801e009c007801b0ed6005c06a866900620b0400f80610032004c00e833b005200fc53e8729035a14fc80582648027006c00f803100c200642dd801701aa075c010822d072e004c02a85650236214c01f40298582003c3b5810d02ae29e40d580770d66113c03982e302b9006e37d8031001e009c0308669005202c4107801701aa007401080931b0a085401785fd045a006c0eb863d0c8a0154244847f007e18dc28481ed088d006e0eb80b90c2e0174442880f10e6202c4c18cf3037a33f417d81ef017e00fc2a3822700362d6c3da8055018614bc2d981430bc500be01480b10cd2005c06a80931b0a08541168669002e03540eb802901620074007802f07aa0fdc04185bb090e1e3431d863d03da01740fa402f801e0ee40cb8389024a29e2014c6fb0cd200a40308103045900a6007802702f2083c00b80d5005e17f41168041005201545d8803f01a231041a78d1706461acc1588f08805320b4324847f0052058c5d982f7063208da020c09301720854002864115ae21ec56f8ac71126188c59986250cc2089c285813b01d216cc39f402f801e1da41dc83f3119e02b4092812b069e29e40d8807b089e0ba402d401f85e2032200bc22d0df6013c030802f00b2005c007805f0ed201a4020806302f2024c107801f04290106142825a803f02e402a80ff0c7e30b430a847110f62b7c5638bab03da08f405881290b660fbc39f4017809e0184027802f00c6007c062808d14f204cc348800f05d6195c3b48b4b14fa124402d80ab008217f400b803e80830d3413f845301fa317c18e40178cd2001410a820f017200740588041002e0302055c00f024a06ec10940178156218c40188d105f6005c1468611038e091409e40c187ce203c460830f02b616c439f408d801e0bac32b8769169629f404686c50e5a20cc166875c8083087c1078093000a08540078179017201042fe81dd0d2229e40c5805b05ba0b82020c0ab07ce2aac0fd81c70f2601040bb80c1025216c441488c310fe201469c8170818b003c17586570ed22d2c53e8685011a372439e8b67093e2da200fc04f00c200bc0078059017219a402a80ff02f2024c01f8215000a18fc30a80ab185a21ec4418471158e224c5728bab0cc619846a281bf09be007a031c0630189013e027800e818b00c403040ad801e0ee40514063805e016400cc00f0032024a02cc027001d00be062864b001e0bac3b48059005e11fc5a58a7d015a16ec3798063111d02b65b3849f01010166007864b018a1da4056806905da0c846ac80590b7502b600780ad05d6192c06380490c962fcc24e80fd090a02045df82368193003c0d282c1063a066c08f8a78818f0d343a08047170d031600780ad0582192c3b48bf30f1a213401c81a50c0e066c29f8157113a03cc12b40ad801e1da4352868508d9029e0738982813f0d6c0d380b702250276359802480a3014404bc6b3097101464bd86e5013e199a025c0a704e900f6148824e8027003c3b582c102b20b240d9860109d605d2007c031001e197400981b90e2202e404a820f00c200f406285fd07b61bec3348cdb007e) (ReplayFast.packedGroup 6 0xfc19e8061011a085423580150bba17f41ed8395001a071440888371186021c015400d80e6085400080950bfa003400a801d01aa00dc01f833d00c2023423586410bba0f6c1ca80f901fe010c33b80c30b1a02b40298c38808701cc8308e4e806f007400a85dd0bfa0004046806101c200dc0ea822c806f01cc04a821501aa11ac1ed8395016201fc0e2888b101e204434f87d9106e0584626401d845a01cc0008037009607ac05880950bfa003410a803f002a177403083db072a02341648043003a015431f8173009e163405680538aea1a7c0c68240809f0b2405a831d17820a9a00ec541003a195c027404b809608b2027c58d052602b434482e71771012e08b8037042a000400a85dd012a17f4006806101f2011c048804b009e163414980ad0d1204c417386950d3e1a84124817f0482081c279815f0831013e07c82c9016a030c18e829102462a42025c073002a000404a85fd001a03e40308c29187219dc0624037845a01cc00a85dd000202542fe8395011a085403082470aca02c4164803700aa18fc0b98043009616340568b150d3e22bc120879102da3132025c56500b5010e03980b1012a17f41ca8b0f187223042c687d901bd00de2a08657099a010c25d8455005f2e2c24782568037064c2ba4015800202542fe8007001b01cc0308021000a30ba004c07300c2024c0028be4800301cc05c821500c20024006800301260084002801b0162005406a864118362224446887d112a23146e08b9f0cc2198c0e782550002054442c83d509ba1cfa00ac003000a008404981330ee600540a48083045a01cc10a806d00aa03fc023863f173e21ec5638893175619840f684bd00a60a4c05a401b800604cc3b9813f0145003600480610bfa00bc058800d01aa08b410a81f70c820f9c00d80930042001460d8aab11120ca419a887d007e046c03c8054803719041f38773020a00fc1bc8813111a2f3c34a801b00aa03fc1e4401b8ee6150400d90b10525003611680730172018401b80050042024c095802f0162002410a810b0592003402a80ff008e18fc6168099173e11c443d8ac711262eac636866103da07cc0298857052612fc2c09074801b0b243b9800d21260ae40934037805e00241168773025601f408582c9016a049418e8291177e12ba017c009042a018409f80cd005e024c0108005006e035411680730172190401f85dd01ee0b2402a80ff185a046c169887b11062b1c449884f16662afc69881c70a6500de11680f700aa03fc31f8ae3009500be09f80cd00ca019c3b9807d152203cc087807705d601aa004c07300c2083c05580090b2200bc46088b1045a017416a402f826600bc02e822c805f01cc10a80930042001416a8e19116e0f5444c819d070d0026055820f042a01842fe80090162013c248803701aa19040fb802f118623045e488b1179e189c00f869f0f5d013e03980b90b220f9c02a80ff0c7e357c0db812f026e05cc340839f029a05540e187b1190e230c463886510ee15340c780ae806f01cc05c820f0b22124401b803f009e022446188c1118e219440888b110ee353464b828f073a007c02b860d038e217c2a681fb014e041a044c0730b220f9c642809b0e721a84310817b0302217c00f88b511722194408887713063acc07180e50a9a118c083401f80e60a3c00f404f80e602e42c88173004e00bc46188c1118e2f244588877003e063c0e38223030100be03980b9004e05cc1f38c8501361cec0c0817b108a007c45a8bc902524274313401f80e602e46a6839d027900261168073042a007c06a8641041e1644055802f01260b5445a88b7115e2f2444c8adf1dc20022017c13f005e047435986ab02a61df4161804f0665007e039820f0bfa02ac10a801f00aa357c010822d04fe0474017c6a90111007e039820f0b2208b403984910156083c10a806101a209fc07e811d0a0214e407880930042001416a8be5165a22d42d983d507d22f245c1817b03da21140174003800604d400f40718c9601c2014c7810052034c35f8293011e020a04fc64b059202d40fc837b0b76302415e4017813e005a03ec07d002d024604880168293052400b40998132005a0a9d09b002d0196032801682a3376c00b414f83c2005a059c0b3002d00de01b80168297144400b405380a6005a0a2cf0b002d050e145801682833c4c00b413f868a005a09dc3c5002d02de05b801681d303a41a14139860a005a057c0e9015d04d61dd801682670ecc00b413183c6005a095c359002d045e1a3801681b70d7c00b40d786b6005a064c303002d000e1498002803f007c0648003802e007c00140c981b60e3205dc64b0191000e00180d305120b6205ac2c904ad028600b889d014202cc0f8405d802e0ecc02e408f8d720adc4824069802e192c44e8c09016601a404784f719360c12034c64b01761bcc37582e7016a01a205dc14b0a85028606780cb0611027608b8016809b005c04e86af090e16fc5da80bb009a035c260863480ef1cf454886f080d7005c06680670ee60b8c174812b052601ac0e9810f088a00e414a825100ee02840f240cd802e01943b981ad0f9204ac30382b905260a2c17480cc82570b440ae4127802e0a2c6538e330e860b34453410b802e15940d6843b0216049c0c3841d051614fc27c8d78824f005c138810a8097)) (q (ReplayFast.packedGroup 6 0x17f41ca80050021003e0398009001600340f58031038202c40038001025a011c01f85dd011a0254030864b001e024c01080110bfa027c2c6829305aa2cb409882e7116a22bc34e824d10222b7c01581ed06290046039803100c22b3c2468c29185e05b4075400f806200040018415012d003603980b9000e000409680ff00aa0b24005803f0bba00c4004808d012a01840068021001e035419e803b0c8a046c0138883153a1f0c42788b71a3618e45a18216801f00040a28141013a036412180fa801b01cc2ee803100c200042eb800301aa17f4322839507b6010c002c0730172191419e80010d4a047c14482b70cee19fc33780a5063a163438e8005116a017c4258d68801708b400380310012023403080010912075405d856500aa03fc05881c100fe03540d980190c8a121c24280cf01960e040b2862d0016008430a887d1aad002e00085bb0062000c80c8273082a02f2003c0730062002404680950002083c003859100420b5445a88b910fe1efc43b822d001600fc0cc8bd30bd616bc04080bf001a015408d80f501aa03bc194838b03d50036039820f000200c40048095011a001c2c882d5115e2b7c45c8877045a002c01f81990bd614ac0308bd30b6216bc0c788bb0f1e024c324847f001a01145be802f09690036046809500c2000410f81110162070401181eb01821a74008400b80e6002404a800700620234107859105aa22bc56f88b510fe0084049807b00c2000424480dd00aa03fc011811b02fa1a5406a863d1812036c0508068801308b400585dd001202c420f8001025a0b2402a80ff001a00fc00780d5066a191401d8013002a008408d887b110629ec3e1884f055234c423785050926157c05f80ed0152040200ac073017200040968055001e035432280b1001a00fc19a82c90062018401485fd002a005c23782a91092211c43e88630fb21c2c53d845f1a8a1a043898cf30152044c626401780021a94164855f0c762efc104831d020619ba00ac073007e02c401880610b1a1c5418e8115177e31342af882308de212c154401380e6002c000812d00aa003401f800f01aa00ec322800901620cd407f85dd0062018400980930042046c013887b11062b7c3e1884f01ce34c431c882b0182216a009c00f01aa0004006812d00aa0b242ee86a50052047c15b82910512050c00a831d05260ba43448013029e3e8401c85f718ba006200ac03100c202c42fe83e7007e00ec19a8115177e157c23782a91092211c42887d915be29ec3e2837f01ce00ac1578982801f0004096800d008e0b243b9864b02560bac04c814b0dea1bcc14985bb034a1b22006c2c90ee6035c0d685651f5e181429f829302860ba43f8400b845a01cc05c800b001a012401f820f00aa03fc01880ab001202c4030800f01aa0cd4322817d012601742fe805910f622bc688801f039e071a007c0730016003402380ff041e00c403080010c9604ac175800f04a6325c0e58ebe801b08b403980d701c2002c07f8055006202ac1078001001a0354019864502fa024c35280150c763cac00d801d002e069c2a98108803b00043528a91189219bc144897b0081006e00086a5016e03240598c4903920a24020401580021a9406b8009041219d4337828915221a240a180b712ba04e2006c073041e002c2c8803101560024058841f00c2000410f800f006a325c0498071116a22bc45c85fd10222b7c43b83e714e2321c6908231103203a4102400b845a01cc004800b007e0004324820f0b2200c405580b100c2373c16a88b5115e204456f800d01aa0cd400a80850bf90056000895100ea33ca006c073006202ac0048061041e16440008dcf05aa22bc56f80b108fe192403885fd172e29c2005c0010c9200b41164009800204fc004804d04590026039803100c2000410780ab0012015407f800b008e01bc06a864502fa024c012867720c2325a005c073001203fc02a80310156083c09f80011ca20354322817d012600f45488051016e04ec09c4009845a0434000c031000208b2002c0730752006a000c073001217740068001011a025410a80610592000c00e8093004200141ea81c107ca0f8c06388891182319c120850f01162c9432081ed01aa045c18f400980e6005401f8001012a00dc06a833d00c2023410a846b19221904107800d06e2001c03980b9042a01840498021000a00241f2800b0b662cb40a380630b2a0482004c07300c200140108093042a012c16a8009116a22dc2d8887f1132070c5cf86610fbe2d82025c0730172165c2ca8169029a1fe40e185b100c500de10f8001012a005401f820f0332023401b81eb0382001c03980b900c208540498021000a098c70c8b2d028e0e9c46088c90b2a05a444a878f0ffe198c21982ab034100de039800d0002025400a803f041e0664046821500c2045c70b80fd000e16440498021000a0b540048ee1165a031c45b85b307c621cc46088990bd6198426d8238802b00540068001011a01840ea81c1003b01cc10a82c90006024c01080051c32031c460401580e6083c000808d012a018410a801501aa1904003859101260014004817d111616bc07f8cdd01610056039820f0002023404a8061042a00540e080070b2200840028b2c802b01cc1078095036a001c02a80211abd00361168073003a03540008095006e) (q (ReplayFast.packedGroup 1 0x15407f800d016207040f5800f01aa19140018021023621ec441888515be1f0c3f7802302322b4a001c07301aa02c4000812d00aa0b2401f85dd0006) (ReplayFast.packedGroup 0 0x8b4000800b007e001c2ee80310012023404a8061025a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455899 : (runProg 6 (evenMask 217) (s2455899,get4 s2455899 0) p2455899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h41 h42 h44 h50 h58 h59 h60 h61 h120 h122 h188
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u105 := (R u41 Z2064 41)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u33 := (R u57 (R u42 (R u41 Z2072 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have good : Claims4 f s2455899 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z3563,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,⟨Z925,Z4088,Z925,Z925⟩,Z1569,Z2482⟩,⟨⟨(R u71 Z309 71),Z3780,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1060 6),Z1783,(R u50 Z2771 50)⟩,⟨⟨Z566,Z3928,Z566,Z566⟩,Z1312,Z1958,(R u122 Z3090 122)⟩,⟨⟨(R u71 Z727 71),(R Z4009 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2317,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3591,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,(R Z4110 u60 60),Z952,Z952⟩,Z1589,Z2601⟩,⟨⟨(R u65 Z399 65),Z3823,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1828,Z2824⟩,⟨⟨Z612,Z3948,Z612,Z612⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2000 71),(R u122 Z3196 122)⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,Z1492,Z2359,Z3378⟩⟩,⟨⟨⟨Z164,Z3644,Z164,Z164⟩,⟨Z987,Z4141,Z987,Z987⟩,Z1624,(R u50 Z2651 50)⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,(R u71 Z1146 71),Z1879,Z2849⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1400 u60 60),(R u120 Z2054 120),Z3247⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4047,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1517,Z2414,Z3436⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3707,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),(R u50 (R u42 Z1707 42) 50),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z527,Z3908,Z527,Z527⟩,(R u120 Z1196 120),(R u6 Z1915 6),(R u120 Z2901 120)⟩,⟨⟨(R u7 Z688 7),Z3986,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,Z2254,(R u120 Z3298 120)⟩,⟨⟨Z876,(R Z4067 u43 43),Z876,Z876⟩,Z1541,(R Z2456 u44 44),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z4093 u45 45),Z931,Z931⟩,Z1573,Z2486⟩,⟨⟨(R u71 Z313 71),Z3786,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),Z1794,(R u120 Z2783 120)⟩,⟨⟨Z574,(R Z3934 u60 60),Z574,Z574⟩,Z1327,(R u7 Z1968 7),(R u122 Z3094 122)⟩,⟨⟨Z735,Z4013,Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨Z965,(R Z4124 u43 43),Z965,Z965⟩,Z1601,(R Z2619 u59 59)⟩,⟨⟨(R u42 Z434 42),Z3861,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1110,Z1837,(R u120 Z2835 120)⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,Z1375,Z2005,(R u122 Z3202 122)⟩,⟨⟨Z778,Z4032,Z778,Z778⟩,Z1497,Z2371,Z3385⟩⟩,⟨⟨⟨Z190,Z3653,Z190,Z190⟩,⟨Z998,Z4146,Z998,Z998⟩,Z1634,(R u120 Z2679 120)⟩,⟨⟨Z503,Z3886,Z503,Z503⟩,(R u71 Z1153 71),Z1884,(R u120 Z2887 120)⟩,⟨⟨Z656,(R Z3974 u60 60),Z656,Z656⟩,Z1404,(R u42 (R u41 Z2126 41) 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4051,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2419,Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1034,(R (R Z1743 u106 106) u114 114),Z2736⟩,⟨⟨(R Z549 u44 44),Z3912,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u120 Z1204 120),(R u6 Z1925 6),(R u120 Z2905 120)⟩,⟨⟨(R u7 Z697 7),Z3990,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,Z2258,(R u120 Z3305 120)⟩,⟨⟨(R Z896 u114 114),Z4072,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1549,(R Z2460 u44 44),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,(R Z4099 u60 60),Z939,Z939⟩,Z1579,(R u50 Z2557 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3792,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),Z1799,(R u120 Z2794 120)⟩,⟨⟨Z578,Z3938,Z578,Z578⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1977 7),Z3158⟩,⟨⟨Z749,Z4017,Z749,Z749⟩,Z1481,(R u42 Z2341 42),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,(R Z4130 u43 43),Z975,Z975⟩,Z1611,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z448,Z3874,Z448,Z448⟩,(R u7 Z1124 7),Z1846,(R u120 Z2839 120)⟩,⟨⟨(R Z628 u69 69),Z3956,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,(R Z2034 u56 56),Z3220⟩,⟨⟨Z787,Z4036,Z787,Z787⟩,Z1505,Z2390,Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3660,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,Z1638,Z2683⟩,⟨⟨Z510,Z3900,Z510,Z510⟩,Z1163,Z1892,(R u120 Z2891 120)⟩,⟨⟨(R u70 Z668 70),Z3978,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1408,Z2203,Z3267⟩,⟨⟨(R u50 Z854 50),Z4057,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1532,Z2424,Z3458⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3758,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1041,Z1752,(R Z2750 u125 125)⟩,⟨⟨(R Z553 u44 44),Z3916,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1280,(R u70 Z1941 70),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z704 7),(R Z3996 u43 43),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2268,Z3309⟩,⟨⟨Z902,Z4077,Z902,Z902⟩,Z1555,Z2465,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3581,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z948,(R Z4104 u45 45),Z948,Z948⟩,Z1584,(R (R u50 (R Z2565 u49 49) 50) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3806,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),(R Z1820 u44 44),Z2819⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u45 45),Z3944,(R (R (R Z602 u5 5) u9 9) u45 45),(R (R (R Z602 u5 5) u9 9) u45 45)⟩,Z1354,(R u71 Z1993 71),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z758,(R Z4022 u43 43),Z758,Z758⟩,Z1487,(R u42 Z2346 42),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3617,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,(R Z4135 u45 45),Z979,Z979⟩,Z1616,(R Z2645 u123 123)⟩,⟨⟨(R Z469 u106 106),Z3878,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u7 Z1130 7),Z1850,Z2844⟩,⟨⟨(R u6 Z641 6),(R Z3962 u45 45),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1387,(R u120 Z2043 120),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z792,Z4042,Z792,Z792⟩,Z1511,Z2410,Z3427⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3670,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,(R Z4165 u60 60),Z1013,Z1013⟩,(R u65 Z1679 65),Z2693⟩,⟨⟨Z519,Z3904,Z519,Z519⟩,(R Z1187 u56 56),Z1905,(R u120 Z2896 120)⟩,⟨⟨(R u70 Z676 70),Z3982,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R (R Z2219 u105 105) u123 123),(R u120 Z3292 120)⟩,⟨⟨(R u50 Z863 50),Z4062,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1537,Z2432,Z3477⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3763,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1775,(R u50 Z2758 50)⟩,⟨⟨Z560,(R Z3922 u45 45),Z560,Z560⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1949 70),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z720 71),Z4000,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u25 25) u61 61),(R Z2275 u106 106),Z3318⟩,⟨⟨Z909,Z4082,Z909,Z909⟩,Z1564,Z2474,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4089,Z926,Z926⟩,Z1570,Z2483⟩,⟨⟨(R u71 Z310 71),Z3782,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),Z1784,(R Z2777 u56 56)⟩,⟨⟨Z567,Z3929,Z567,Z567⟩,(R u122 Z1315 122),(R u7 Z1962 7),(R u122 Z3091 122)⟩,⟨⟨(R u71 Z729 71),(R Z4010 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R (R Z2323 u105 105) u125 125),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3593,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z953,Z4111,Z953,Z953⟩,Z1593,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3824,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1102 70),Z1830,(R Z2829 u56 56)⟩,⟨⟨Z613,Z3949,Z613,Z613⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2002 71),(R u122 Z3197 122)⟩,⟨⟨Z772,(R Z4029 u60 60),Z772,Z772⟩,Z1493,Z2363,Z3380⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨Z988,Z4142,Z988,Z988⟩,Z1625,Z2657⟩,⟨⟨(R (R Z496 u9 9) u43 43),Z3883,(R (R Z496 u9 9) u43 43),(R (R Z496 u9 9) u43 43)⟩,(R u71 Z1148 71),Z1880,Z2850⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1401 u60 60),Z2059,Z3257⟩,⟨⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,Z2415,Z3437⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3708,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1027 u5 5),(R u50 (R u42 Z1710 42) 50),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z530,Z3909,Z530,Z530⟩,(R u120 Z1198 120),(R u6 Z1920 6),(R u120 Z2902 120)⟩,⟨⟨(R u7 Z691 7),Z3987,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,Z2255,(R u120 Z3299 120)⟩,⟨⟨Z882,(R Z4068 u45 45),Z882,Z882⟩,Z1543,(R Z2457 u44 44),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4094,Z933,Z933⟩,Z1575,Z2487⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3787,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),Z1795,Z2787⟩,⟨⟨Z575,Z3935,Z575,Z575⟩,Z1339,(R u7 Z1971 7),Z3095⟩,⟨⟨Z739,Z4014,Z739,Z739⟩,(R Z1478 u125 125),(R (R Z2328 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3598,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,(R Z4126 u43 43),Z972,Z972⟩,Z1608,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u42 Z437 42),Z3866,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u7 Z1113 7),Z1839,(R u120 Z2836 120)⟩,⟨⟨Z622,Z3953,Z622,Z622⟩,Z1376,Z2011,(R u122 Z3203 122)⟩,⟨⟨Z781,Z4033,Z781,Z781⟩,Z1499,(R Z2380 u106 106),Z3386⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3654,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4153,Z999,Z999⟩,Z1635,(R u120 Z2680 120)⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,(R u71 Z1155 71),Z1886,(R u120 Z2888 120)⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,(R u42 Z2135 42),(R Z3262 u123 123)⟩,⟨⟨Z845,(R Z4053 u43 43),Z845,Z845⟩,Z1523,Z2420,Z3445⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3715,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1035,(R (R Z1744 u106 106) u114 114),Z2742⟩,⟨⟨(R Z550 u44 44),Z3913,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u120 Z1207 120),(R u70 Z1935 70),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z700 7),Z3991,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2259,Z3306⟩,⟨⟨(R Z897 u114 114),(R Z4074 u60 60),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1550,(R Z2461 u44 44),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4100,Z942,Z942⟩,Z1581,(R u50 Z2560 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3801,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),Z1806,(R Z2804 u114 114)⟩,⟨⟨Z579,Z3940,Z579,Z579⟩,(R (R Z1346 u25 25) u59 59),(R u7 Z1978 7),Z3173⟩,⟨⟨Z751,Z4018,Z751,Z751⟩,Z1482,(R u42 Z2342 42),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z4131 u43 43),Z976,Z976⟩,Z1612,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,(R u7 Z1126 7),Z1847,(R u120 Z2840 120)⟩,⟨⟨Z633,(R Z3959 u43 43),Z633,Z633⟩,Z1381,(R Z2035 u56 56),Z3221⟩,⟨⟨Z789,(R Z4038 u43 43),Z789,Z789⟩,Z1508,Z2392,Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3661,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,(R Z4159 u60 60),Z1003,Z1003⟩,Z1639,(R u120 Z2690 120)⟩,⟨⟨Z512,Z3901,Z512,Z512⟩,Z1168,Z1895,(R u120 Z2892 120)⟩,⟨⟨(R u70 Z670 70),Z3979,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,Z2205,Z3268⟩,⟨⟨Z856,Z4058,Z856,Z856⟩,Z1533,Z2425,Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3759,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,(R (R Z1768 u33 33) u43 43),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z554,(R Z3919 u43 43),Z554,Z554⟩,Z1283,(R u70 Z1944 70),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z706 7),(R Z3997 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,Z2269,(R u120 Z3310 120)⟩,⟨⟨Z903,Z4078,Z903,Z903⟩,Z1561,Z2470,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3582,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z4105,Z949,Z949⟩,Z1585,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3809,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),(R Z1823 u44 44),Z2820⟩,⟨⟨Z607,Z3945,Z607,Z607⟩,Z1356,(R u71 Z1994 71),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z760,(R Z4023 u45 45),Z760,Z760⟩,Z1488,(R u42 Z2348 42),Z3373⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨Z982,(R (R Z4137 u45 45) u60 60),Z982,Z982⟩,Z1618,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z472 u106 106),Z3879,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u71 Z1139 71),Z1851,Z2845⟩,⟨⟨(R u6 Z642 6),Z3963,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,(R u120 Z2045 120),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u1 Z795 1),Z4043,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2411,Z3432⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3689,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1017,(R Z4166 u60 60),Z1017,Z1017⟩,(R (R Z1687 u105 105) u113 113),(R Z2697 u114 114)⟩,⟨⟨Z521,Z3905,Z521,Z521⟩,Z1191,(R u6 Z1909 6),(R u120 Z2897 120)⟩,⟨⟨(R u70 Z677 70),Z3983,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R (R Z2220 u105 105) u123 123),(R u120 Z3295 120)⟩,⟨⟨Z866,Z4063,Z866,Z866⟩,Z1538,Z2433,Z3481⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3775,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),Z1777,(R u50 Z2759 50)⟩,⟨⟨Z561,Z3923,Z561,Z561⟩,(R (R Z1293 u25 25) u58 58),(R u70 Z1950 70),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4004,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),Z2304,Z3319⟩,⟨⟨Z913,Z4084,Z913,Z913⟩,Z1565,Z2476,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4090,Z928,Z928⟩,Z1571,Z2484⟩,⟨⟨(R u71 Z311 71),Z3783,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),Z1786,(R u120 Z2781 120)⟩,⟨⟨Z569,Z3930,Z569,Z569⟩,(R Z1316 u89 89),(R u7 Z1965 7),(R u122 Z3092 122)⟩,⟨⟨(R u71 Z730 71),Z4011,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R Z2324 u105 105),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3594,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z959,Z4112,Z959,Z959⟩,Z1595,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3830,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1103 70),Z1833,(R u120 Z2833 120)⟩,⟨⟨Z616,Z3950,Z616,Z616⟩,(R Z1373 u123 123),(R u71 Z2003 71),Z3198⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1494,Z2365,Z3382⟩⟩,⟨⟨⟨Z188,Z3651,Z188,Z188⟩,⟨Z992,(R Z4144 u60 60),Z992,Z992⟩,Z1627,(R u50 Z2663 50)⟩,⟨⟨(R (R Z500 u9 9) u43 43),Z3884,(R (R Z500 u9 9) u43 43),(R (R Z500 u9 9) u43 43)⟩,(R u71 Z1150 71),Z1881,Z2858⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,(R u42 (R u41 Z2122 41) 42),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,Z2416,Z3439⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1028 u5 5),Z1720,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z533,Z3910,Z533,Z533⟩,Z1200,(R u6 Z1921 6),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z694 7),Z3988,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,Z2256,(R u120 Z3301 120)⟩,⟨⟨(R Z894 u114 114),Z4069,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1544,(R Z2458 u44 44),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4096,Z935,Z935⟩,Z1576,(R u50 Z2553 50)⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,(R u6 Z1074 6),Z1797,Z2788⟩,⟨⟨Z576,Z3936,Z576,Z576⟩,(R Z1343 u25 25),(R u7 Z1973 7),Z3097⟩,⟨⟨Z745,Z4015,Z745,Z745⟩,(R (R Z1479 u89 89) u125 125),Z2329,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3602,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z4127 u43 43),Z973,Z973⟩,Z1609,Z2630⟩,⟨⟨(R u42 Z440 42),Z3868,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u7 Z1120 7),Z1841,(R u120 Z2837 120)⟩,⟨⟨Z625,Z3954,Z625,Z625⟩,Z1377,Z2016,(R Z3208 u125 125)⟩,⟨⟨Z784,Z4034,Z784,Z784⟩,Z1500,(R Z2381 u106 106),Z3388⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3656,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,(R Z4155 u60 60),Z1000,Z1000⟩,Z1636,Z2681⟩,⟨⟨Z506,Z3897,Z506,Z506⟩,(R u71 Z1156 71),Z1889,(R u120 Z2889 120)⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z847,(R Z4054 u45 45),Z847,Z847⟩,Z1528,Z2421,Z3446⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3756,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1037,(R (R Z1745 u106 106) u114 114),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z551 u44 44),Z3914,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1210,(R u70 Z1938 70),(R u120 Z2907 120)⟩,⟨⟨(R u7 Z701 7),Z3992,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1422,Z2266,(R u120 Z3307 120)⟩,⟨⟨Z898,Z4075,Z898,Z898⟩,Z1552,Z2463,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4101,Z945,Z945⟩,Z1582,(R (R u50 (R Z2562 u49 49) 50) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3803,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),Z1812,Z2806⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,(R Z1347 u59 59),(R u71 Z1988 71),Z3174⟩,⟨⟨Z752,Z4019,Z752,Z752⟩,Z1485,Z2343,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,(R Z4132 u45 45),Z977,Z977⟩,Z1613,(R Z2643 u113 113)⟩,⟨⟨Z453,Z3876,Z453,Z453⟩,(R u7 Z1127 7),Z1848,(R u120 Z2841 120)⟩,⟨⟨(R u6 Z635 6),(R Z3960 u43 43),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,Z2038,Z3231⟩,⟨⟨Z790,(R Z4039 u45 45),Z790,Z790⟩,Z1509,(R (R Z2404 u43 43) u45 45),Z3424⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3663,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4160,Z1004,Z1004⟩,(R u65 Z1670 65),(R u120 Z2691 120)⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,Z1174,(R Z1900 u69 69),(R u120 Z2893 120)⟩,⟨⟨(R u70 Z673 70),Z3980,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2214,Z3274⟩,⟨⟨(R u50 Z858 50),(R Z4060 u60 60),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1534,Z2427,Z3470⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3760,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1045,Z1773,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z557,(R Z3920 u43 43),Z557,Z557⟩,Z1286,(R u70 Z1946 70),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z714 71),(R Z3998 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,(R Z2271 u106 106),Z3313⟩,⟨⟨Z905,(R Z4080 u43 43),Z905,Z905⟩,Z1562,Z2471,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3585,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z4107,Z950,Z950⟩,Z1586,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3810,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),(R Z1824 u44 44),Z2821⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,Z1365,(R u71 Z1997 71),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z761,Z4024,Z761,Z761⟩,Z1490,Z2357,Z3375⟩⟩,⟨⟨⟨Z162,Z3620,Z162,Z162⟩,⟨Z983,(R Z4138 u45 45),Z983,Z983⟩,Z1619,Z2647⟩,⟨⟨(R Z473 u106 106),Z3880,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u71 Z1142 71),Z1852,Z2846⟩,⟨⟨(R u6 Z644 6),Z3964,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u120 Z2049 120),(R Z3236 u59 59)⟩,⟨⟨(R u1 Z798 1),(R Z4045 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2412,Z3433⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3690,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4167,Z1019,Z1019⟩,Z1693,Z2700⟩,⟨⟨Z522,Z3906,Z522,Z522⟩,(R u120 Z1193 120),(R u6 Z1912 6),(R u120 Z2898 120)⟩,⟨⟨(R u70 Z679 70),Z3984,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,(R Z2221 u123 123),Z3296⟩,⟨⟨Z872,Z4064,Z872,Z872⟩,Z1539,Z2435,Z3483⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3776,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1054 u69 69),Z1778,(R u50 Z2760 50)⟩,⟨⟨Z562,Z3924,Z562,Z562⟩,(R (R Z1294 u25 25) u58 58),(R u70 Z1951 70),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R u71 Z723 71),Z4005,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u25 25) u61 61),Z2306,Z3320⟩,⟨⟨Z916,Z4085,Z916,Z916⟩,Z1566,Z2477,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z4092 u43 43),Z929,Z929⟩,Z1572,Z2485⟩,⟨⟨(R u71 Z312 71),Z3784,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),Z1789,(R u120 Z2782 120)⟩,⟨⟨Z570,(R Z3933 u60 60),Z570,Z570⟩,Z1322,(R u7 Z1967 7),(R u122 Z3093 122)⟩,⟨⟨(R u71 Z732 71),Z4012,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3595,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,(R (R Z4123 u43 43) u45 45),Z962,Z962⟩,Z1599,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z421,Z3854,Z421,Z421⟩,Z1105,Z1836,(R u120 Z2834 120)⟩,⟨⟨Z618,Z3951,Z618,Z618⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2004 71),(R u122 Z3201 122)⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,Z1496,Z2369,Z3384⟩⟩,⟨⟨⟨Z189,Z3652,Z189,Z189⟩,⟨Z994,Z4145,Z994,Z994⟩,Z1630,(R u120 Z2678 120)⟩,⟨⟨Z501,Z3885,Z501,Z501⟩,(R u71 Z1152 71),Z1883,(R u120 Z2886 120)⟩,⟨⟨(R u6 Z653 6),(R Z3973 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,(R u42 (R u41 Z2124 41) 42),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4050,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,Z2418,Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3712,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1032,(R Z1742 u114 114),Z2729⟩,⟨⟨Z539,Z3911,Z539,Z539⟩,(R u120 Z1202 120),(R u6 Z1923 6),(R u120 Z2904 120)⟩,⟨⟨(R u7 Z695 7),Z3989,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,Z2257,(R u120 Z3304 120)⟩,⟨⟨(R Z895 u114 114),Z4071,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1547,Z2459,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4097,Z937,Z937⟩,Z1578,(R u50 Z2554 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3791,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),Z1798,(R u120 Z2793 120)⟩,⟨⟨Z577,Z3937,Z577,Z577⟩,(R (R Z1344 u25 25) u59 59),(R u7 Z1976 7),(R Z3103 u123 123)⟩,⟨⟨Z746,Z4016,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2340 42),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R (R Z4129 u43 43) u60 60),Z974,Z974⟩,Z1610,Z2639⟩,⟨⟨(R Z442 u9 9),Z3873,(R Z442 u9 9),(R Z442 u9 9)⟩,(R u7 Z1122 7),Z1842,(R u120 Z2838 120)⟩,⟨⟨(R Z627 u69 69),Z3955,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,Z2022,Z3211⟩,⟨⟨Z786,Z4035,Z786,Z786⟩,Z1502,Z2382,Z3390⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3658,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,Z1637,Z2682⟩,⟨⟨Z507,Z3898,Z507,Z507⟩,Z1158,Z1890,(R u120 Z2890 120)⟩,⟨⟨(R u70 Z667 70),Z3977,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,Z2201,Z3264⟩,⟨⟨(R u50 Z849 50),Z4055,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1531,Z2422,Z3454⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3757,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1039,Z1746,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3915,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1269,(R u70 Z1940 70),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z703 7),(R Z3995 u43 43),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1427,Z2267,(R u120 Z3308 120)⟩,⟨⟨Z900,Z4076,Z900,Z900⟩,Z1553,Z2464,Z3515⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z947,(R Z4103 u43 43),Z947,Z947⟩,Z1583,(R (R u50 (R Z2563 u49 49) 50) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3805,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),Z1818,Z2817⟩,⟨⟨Z583,Z3943,Z583,Z583⟩,(R (R Z1348 u25 25) u59 59),(R u71 Z1991 71),Z3178⟩,⟨⟨Z755,Z4020,Z755,Z755⟩,Z1486,Z2345,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,(R Z4134 u45 45),Z978,Z978⟩,Z1615,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,(R u7 Z1129 7),Z1849,Z2843⟩,⟨⟨(R u6 Z638 6),(R Z3961 u45 45),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1386,(R u120 Z2040 120),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z791,Z4040,Z791,Z791⟩,Z1510,Z2409,Z3425⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3665,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z4161,Z1009,Z1009⟩,(R u65 Z1673 65),(R u120 Z2692 120)⟩,⟨⟨Z516,Z3903,Z516,Z516⟩,(R Z1186 u56 56),(R Z1901 u69 69),(R u120 Z2894 120)⟩,⟨⟨(R u70 Z674 70),Z3981,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,(R (R Z2217 u105 105) u123 123),Z3280⟩,⟨⟨(R u50 Z860 50),Z4061,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1535,Z2430,Z3472⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3762,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,Z1774,Z2753⟩,⟨⟨Z559,(R Z3921 u45 45),Z559,Z559⟩,(R (R Z1291 u25 25) u58 58),(R u70 Z1947 70),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z717 71),Z3999,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u25 25) u61 61),(R Z2273 u106 106),Z3317⟩,⟨⟨Z907,(R Z4081 u45 45),Z907,Z907⟩,Z1563,Z2472,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3589,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4108,Z951,Z951⟩,Z1587,Z2594⟩,⟨⟨(R u65 Z396 65),Z3817,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R Z1825 u44 44),Z2823⟩,⟨⟨Z610,Z3947,Z610,Z610⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1999 71),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z763,Z4026,Z763,Z763⟩,Z1491,Z2358,Z3376⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,⟨Z986,(R Z4139 u45 45),Z986,Z986⟩,Z1621,(R u50 Z2650 50)⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,(R u71 Z1144 71),(R (R (R Z1874 u5 5) u33 33) u45 45),Z2847⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1398 u60 60),(R u120 Z2051 120),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2413,Z3434⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3696,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1022,(R u50 Z1705 50),Z2704⟩,⟨⟨Z526,Z3907,Z526,Z526⟩,Z1194,(R u6 Z1914 6),(R u120 Z2899 120)⟩,⟨⟨Z686,Z3985,Z686,Z686⟩,Z1415,(R (R Z2222 u105 105) u123 123),Z3297⟩,⟨⟨Z873,Z4065,Z873,Z873⟩,Z1540,Z2443,Z3486⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3778,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,Z1780,(R u50 Z2770 50)⟩,⟨⟨Z563,Z3927,Z563,Z563⟩,(R Z1295 u58 58),Z1952,(R u122 Z3089 122)⟩,⟨⟨(R u71 Z726 71),Z4006,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u25 25) u61 61),Z2311,Z3321⟩,⟨⟨Z921,(R Z4087 u60 60),Z921,Z921⟩,Z1567,Z2479,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455899 ok2455899)
